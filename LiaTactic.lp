// Stdlib.List must be opened before Stdlib.ORing (see Stdlib.RingTactic)
require open Stdlib.List;
require open Stdlib.Prop Stdlib.Set Stdlib.Bool Stdlib.FOL Stdlib.Eq
             Stdlib.Comp Stdlib.RingAbstraction Stdlib.RingTactic;
require Stdlib.ORing as Rg;
require Stdlib.Nat as Nat;
require Stdlib.RingZ as RingZ;
require open Stdlib.Z;

/* Linear arithmetic on the integers of Stdlib.Z: the tactic #lia.

   #lia proves ⊥, x ≤ y, x < y, x ≥ y, x > y or x = y from the hypotheses of
   the context of the form x ≤ y, x < y, x ≥ y, x > y, x = y, and from the
   negations of the first four ones. The other hypotheses are ignored.

   As this file opens Stdlib.ORing, whose notations would hide those of
   Stdlib.Z, it should not be opened, but used as follows:

     require Stdlib.LiaTactic as Lia;
     ... eval Lia.#lia ...

   The tactic proceeds in three steps:

     1. the negation of the goal and the hypotheses are put in the form
        e ≤ 0, and the list S of these e is accumulated in the goal, which
        becomes Refute S;
     2. the solver looks for a contradiction, by Fourier-Motzkin elimination
        with integer rounding and elimination of the equalities. It returns a
        certificate, that is, the coefficients of the combinations of
        hypotheses to do. Nothing is proved on the solver;
     3. the certificate is checked by the function chk, which computes on the
        normal forms of Stdlib.RingTactic and is proved to be sound.

   Non-linear monomials are handled as variables. As Fourier-Motzkin
   elimination is done with rounding but without case analysis, the tactic is
   not complete on the integers.

   The file is organised as follows:
     1. division, gcd, operations on normal forms
     2. certificates: checker and soundness
     3. the solver
     4. the goals Refute S
     5. the tactic */

/* ------------------------------------------------------------------------
   1. Division, gcd, operations on normal forms
   ------------------------------------------------------------------------ */

// qr q r: quotient and remainder
inductive QR : TYPE ≔
| qr : ℤ → ℤ → QR;

// pdiv p k: euclidean division of p by k
symbol pdiv : ℙ → ℙ → QR;
symbol pdiv_bit : QR → ℤ → ℙ → QR; // adds a bit to the dividend
symbol pdiv_sub : 𝔹 → ℤ → ℤ → ℙ → QR;
rule pdiv H $k ↪ pdiv_bit (qr Z0 Z0) (Zpos H) $k
with pdiv (O $p) $k ↪ pdiv_bit (pdiv $p $k) Z0 $k
with pdiv (I $p) $k ↪ pdiv_bit (pdiv $p $k) (Zpos H) $k
with pdiv_bit (qr $q $r) $b $k
  ↪ pdiv_sub (isLe (Zpos $k ≐ double $r + $b)) $q (double $r + $b) $k
with pdiv_sub true $q $r $k ↪ qr (succ_double $q) ($r + Zneg $k)
with pdiv_sub false $q $r _ ↪ qr (double $q) $r;

// zdiv a k: division of a by k, rounded down (0 ≤ remainder < k)
symbol zdiv : ℤ → ℙ → QR;
symbol zdiv_neg : QR → ℙ → QR;
rule zdiv Z0 _ ↪ qr Z0 Z0
with zdiv (Zpos $p) $k ↪ pdiv $p $k
with zdiv (Zneg $p) $k ↪ zdiv_neg (pdiv $p $k) $k
with zdiv_neg (qr $q Z0) _ ↪ qr (— $q) Z0
with zdiv_neg (qr $q (Zpos $r)) $k ↪ qr (— $q + Zneg H) (Zpos $k + Zneg $r);

symbol quo : QR → ℤ;
rule quo (qr $q _) ↪ $q;
symbol rem : QR → ℤ;
rule rem (qr _ $r) ↪ $r;

// abs a, gcd a b with a ≥ 0 and b ≥ 0
symbol abs : ℤ → ℤ;
rule abs Z0 ↪ Z0
with abs (Zpos $p) ↪ Zpos $p
with abs (Zneg $p) ↪ Zpos $p;

symbol gcd : ℤ → ℤ → ℤ;
rule gcd $a Z0 ↪ $a
with gcd $a (Zpos $b) ↪ gcd (Zpos $b) (rem (zdiv $a $b));

// In a normal form, the constant is the first term: its monomial □ is the
// smallest one

// constant of a normal form, and its other terms
symbol cst : Poly → ℤ;
rule cst pnil ↪ Z0
with cst (pcons $c □ _) ↪ $c
with cst (pcons _ (_ ⸬ _) _) ↪ Z0;

symbol lin : Poly → Poly;
rule lin pnil ↪ pnil
with lin (pcons _ □ $p) ↪ $p
with lin (pcons $k ($i ⸬ $m) $p) ↪ pcons $k ($i ⸬ $m) $p;

// k * p
symbol scale (k : ℤ) (p : Poly) : Poly ≔ mulMP k □ p;

// gcd of the coefficients of p
symbol gcdP : Poly → ℤ;
rule gcdP pnil ↪ Z0
with gcdP (pcons $k _ $p) ↪ gcd (gcdP $p) (abs $k);

// quotients of the coefficients of p by k
symbol quoP : Poly → ℙ → Poly;
rule quoP pnil _ ↪ pnil
with quoP (pcons $c $m $p) $k ↪ consNZ (quo (zdiv $c $k)) $m (quoP $p $k);

/* ------------------------------------------------------------------------
   2. Certificates
   ------------------------------------------------------------------------ */

// Derivation of a constraint p ≤ 0 from a list of constraints
inductive Cert : TYPE ≔
| cHyp : ℕ → Cert                      // i-th constraint
| cComb : ℙ → Cert → ℙ → Cert → Cert   // k1 * c1 + k2 * c2
| cRound : Cert → Cert;                // division by the gcd and rounding

/* Rounding of p ≤ 0: if p = r + k * a with r > 0 then a + 1 ≤ 0. As the
   equality is tested, nothing has to be proved on a, r and k. If the test
   fails, p is unchanged. */
symbol round : ℤ → Poly → Poly;         // k is the gcd of the coefficients
symbol round1 : QR → ℙ → Poly → Poly;   // division of the constant - 1 by k
symbol round2 : ℤ → Poly → ℙ → Poly → Poly;
symbol round3 : 𝔹 → Poly → Poly → Poly;
rule round Z0 $p ↪ $p
with round (Zneg _) $p ↪ $p
with round (Zpos $k) $p ↪ round1 (zdiv (cst $p + Zneg H) $k) $k $p
with round1 (qr $q $r) $k $p
  ↪ round2 ($r + Zpos H) (consNZ $q □ (quoP (lin $p) $k)) $k $p
with round2 Z0 _ _ $p ↪ $p
with round2 (Zneg _) _ _ $p ↪ $p
with round2 (Zpos $r) $a $k $p
  ↪ round3 (eqP $p (addP (mono (Zpos $r) □) (scale (Zpos $k) $a))) $a $p
with round3 true $a _ ↪ addP $a (mono (Zpos H) □)
with round3 false _ $p ↪ $p;

// the gcd is the one of the non-constant terms
symbol roundP (p : Poly) : Poly ≔ round (gcdP (lin p)) p;

// Constraint proved by a certificate, H being the list of constraints
symbol chk : 𝕃 poly → Cert → Poly;
rule chk $H (cHyp $i) ↪ nth pnil $H $i
with chk $H (cComb $k1 $c1 $k2 $c2)
  ↪ addP (scale (Zpos $k1) (chk $H $c1)) (scale (Zpos $k2) (chk $H $c2))
with chk $H (cRound $c) ↪ roundP (chk $H $c);

// Lemmas on ℤ

opaque symbol add_≤0 (a b : ℤ) : π (a ≤ 0) → π (b ≤ 0) → π (a + b ≤ 0) ≔
begin
  assume a b ha hb;
  refine ≤_trans (a + b) (0 + b) 0 (≤_compat_add a 0 b ha) hb
end;

opaque symbol mul_≤0 (k : ℙ) (a : ℤ) : π (a ≤ 0) → π (Zpos k * a ≤ 0) ≔
begin
  assume k a h; rewrite *_com (Zpos k) a;
  refine ∧ₑ₁ (≤_compat_mul a 0 k) h
end;

opaque symbol <0_succ (a : ℤ) : π (a < 0) → π (a + 1 ≤ 0) ≔
begin
  induction
  { assume h; refine ⊥ₑ h }
  { assume p h; refine ⊥ₑ h }
  { induction
    { assume p ih h; refine ⊤ᵢ }
    { assume p ih h; refine ⊤ᵢ }
    { assume h; refine ⊤ᵢ } }
end;

opaque symbol round_≤0 (r k : ℙ) (a : ℤ) :
  π (Zpos r + Zpos k * a ≤ 0) → π (a + 1 ≤ 0) ≔
begin
  assume r k;
  induction
  { assume h; refine ⊥ₑ h }
  { assume p h; refine ⊥ₑ h }
  { assume p h; refine <0_succ (Zneg p) ⊤ᵢ }
end;

// Evaluation of normal forms in ℤ

symbol evalZ (ρ : 𝕃 int) (p : Poly) : ℤ ≔ @evalP int RingZ.ℤ_ORing ρ p;

opaque symbol evalZ_add (ρ : 𝕃 int) (p q : Poly) :
  π (evalZ ρ (addP p q) = evalZ ρ p + evalZ ρ q) ≔
begin
  assume ρ p q; refine @addP_sound int RingZ.ℤ_ORing ρ p q
end;

opaque symbol evalZ_scale (ρ : 𝕃 int) (k : ℤ) (p : Poly) :
  π (evalZ ρ (scale k p) = k * evalZ ρ p) ≔
begin
  assume ρ k p;
  have h: π (evalZ ρ (scale k p) = (k * Zpos H) * evalZ ρ p)
  { refine @mulMP_sound int RingZ.ℤ_ORing ρ p k □ };
  rewrite h; rewrite *_neutral k; reflexivity
end;

opaque symbol evalZ_mono (ρ : 𝕃 int) (k : ℤ) : π (evalZ ρ (mono k □) = k) ≔
begin
  assume ρ k;
  have h: π (evalZ ρ (mono k □) = k * Zpos H)
  { refine @mono_sound int RingZ.ℤ_ORing ρ k □ };
  rewrite h; refine *_neutral k
end;

// Soundness of round

opaque symbol round3_sound (ρ : 𝕃 int) (r k : ℙ) (a p : Poly) (b : 𝔹) :
  (π (istrue b) →
   π (evalZ ρ p = evalZ ρ (addP (mono (Zpos r) □) (scale (Zpos k) a)))) →
  π (evalZ ρ p ≤ 0) → π (evalZ ρ (round3 b a p) ≤ 0) ≔
begin
  assume ρ r k a p;
  induction
  { assume e h;
    have h1: π (evalZ ρ a + 1 ≤ 0)
    { refine round_≤0 r k (evalZ ρ a) _;
      rewrite left evalZ_scale ρ (Zpos k) a;
      rewrite left .[x in x + _ ≤ _] evalZ_mono ρ (Zpos r);
      rewrite left evalZ_add ρ (mono (Zpos r) □) (scale (Zpos k) a);
      rewrite left e ⊤ᵢ; refine h };
    have h2: π (evalZ ρ (addP a (mono (Zpos H) □)) ≤ 0)
    { rewrite evalZ_add ρ a (mono (Zpos H) □); rewrite evalZ_mono ρ (Zpos H);
      refine h1 };
    refine h2 }
  { assume e h; refine h }
end;

opaque symbol round2_sound (ρ : 𝕃 int) (a : Poly) (k : ℙ) (p : Poly) (r : ℤ) :
  π (evalZ ρ p ≤ 0) → π (evalZ ρ (round2 r a k p) ≤ 0) ≔
begin
  assume ρ a k p;
  induction
  { assume h; refine h }
  { assume r h;
    refine round3_sound ρ r k a p
      (eqP p (addP (mono (Zpos r) □) (scale (Zpos k) a))) _ h;
    assume e;
    refine @eqP_sound int RingZ.ℤ_ORing ρ p
      (addP (mono (Zpos r) □) (scale (Zpos k) a)) e }
  { assume r h; refine h }
end;

opaque symbol round1_sound (ρ : 𝕃 int) (k : ℙ) (p : Poly) (d : QR) :
  π (evalZ ρ p ≤ 0) → π (evalZ ρ (round1 d k p) ≤ 0) ≔
begin
  assume ρ k p;
  induction;
  assume q r h;
  refine round2_sound ρ (consNZ q □ (quoP (lin p) k)) k p (r + Zpos H) h
end;

opaque symbol round_sound (ρ : 𝕃 int) (p : Poly) (g : ℤ) :
  π (evalZ ρ p ≤ 0) → π (evalZ ρ (round g p) ≤ 0) ≔
begin
  assume ρ p;
  induction
  { assume h; refine h }
  { assume k h; refine round1_sound ρ k p (zdiv (cst p + Zneg H) k) h }
  { assume k h; refine h }
end;

// allP ρ H: all the constraints of H hold in ρ
symbol allP : 𝕃 int → 𝕃 poly → Prop;
rule allP _ □ ↪ ⊤
with allP $ρ ($p ⸬ $H) ↪ (evalZ $ρ $p ≤ 0) ∧ allP $ρ $H;

opaque symbol nth_sound (ρ : 𝕃 int) (H : 𝕃 poly) (i : ℕ) :
  π (allP ρ H) → π (evalZ ρ (nth pnil H i) ≤ 0) ≔
begin
  assume ρ;
  induction
  { assume i h; refine ⊤ᵢ }
  { assume p H ih;
    induction
    { assume h; refine ∧ₑ₁ h }
    { assume i ihi h; refine ih i (∧ₑ₂ h) } }
end;

opaque symbol chk_sound (ρ : 𝕃 int) (H : 𝕃 poly) :
  π (allP ρ H) → Π c, π (evalZ ρ (chk H c) ≤ 0) ≔
begin
  assume ρ H h;
  induction
  { assume i; refine nth_sound ρ H i h }
  { assume k1 c1 h1 k2 c2 h2;
    have e: π (evalZ ρ (addP (scale (Zpos k1) (chk H c1))
                             (scale (Zpos k2) (chk H c2))) ≤ 0)
    { rewrite evalZ_add ρ (scale (Zpos k1) (chk H c1))
                          (scale (Zpos k2) (chk H c2));
      rewrite evalZ_scale ρ (Zpos k1) (chk H c1);
      rewrite evalZ_scale ρ (Zpos k2) (chk H c2);
      refine add_≤0 (Zpos k1 * evalZ ρ (chk H c1))
                    (Zpos k2 * evalZ ρ (chk H c2)) _ _
      { refine mul_≤0 k1 (evalZ ρ (chk H c1)) h1 }
      { refine mul_≤0 k2 (evalZ ρ (chk H c2)) h2 } };
    refine e }
  { assume c ih;
    refine round_sound ρ (chk H c) (gcdP (lin (chk H c))) ih }
end;

/* ------------------------------------------------------------------------
   3. The solver
   ------------------------------------------------------------------------ */

/* The constraints are represented by lines c + v ≤ 0, where c is the constant
   and v the vector (list) of the coefficients of the non-constant monomials
   occurring in the system, called columns. A line also contains its
   certificate, and the set of the hypotheses it comes from, as a list of
   booleans. The coefficients of a line have no common divisor.

     - lines without variables are removed, or give a contradiction;
     - for two lines with the same vector, the strongest one is kept. The
       lines are in a search tree;
     - two opposite lines are an equality, used to eliminate a column of
       coefficient 1 or -1. If there is none, a change of variables makes the
       coefficients decrease;
     - when there is no equality anymore, a column is eliminated by combining
       the lines where it is positive with those where it is negative.

   After k eliminations, a line coming from more than k+1 hypotheses is a
   consequence of the other ones on the rationals (Kohler's criterion), and
   is removed. As the rounding of such a line may nevertheless be useful, the
   solver is called again without this criterion if it fails.

   After a change of variables, the columns do not have their original meaning
   anymore, but the certificates still are valid: the change is unimodular,
   hence preserves the gcd, and does not modify constants. An eliminated
   column is removed from the vectors. */

inductive Line : TYPE ≔
| ln : ℤ → 𝕃 int → Cert → 𝕃 bool → Line;
symbol line : Set;
rule τ line ↪ Line;

inductive Res : TYPE ≔
| found : Cert → Res
| failed : Res;

// Vectors

// k1 * v1 + k2 * v2
symbol linV : ℤ → 𝕃 int → ℤ → 𝕃 int → 𝕃 int;
rule linV _ □ _ _ ↪ □
with linV _ (_ ⸬ _) _ □ ↪ □
with linV $k1 ($a ⸬ $v) $k2 ($b ⸬ $w)
  ↪ ($k1 * $a + $k2 * $b) ⸬ linV $k1 $v $k2 $w;

symbol oppV : 𝕃 int → 𝕃 int;
rule oppV □ ↪ □
with oppV ($a ⸬ $v) ↪ — $a ⸬ oppV $v;

symbol cmpV : 𝕃 int → 𝕃 int → Comp;
symbol cmpV1 : Comp → 𝕃 int → 𝕃 int → Comp;
rule cmpV □ _ ↪ Eq
with cmpV (_ ⸬ _) □ ↪ Eq
with cmpV ($a ⸬ $v) ($b ⸬ $w) ↪ cmpV1 ($a ≐ $b) $v $w
with cmpV1 Eq $v $w ↪ cmpV $v $w
with cmpV1 Lt _ _ ↪ Lt
with cmpV1 Gt _ _ ↪ Gt;

// gcdV v g: gcd of g ≥ 0 and of the coefficients of v
symbol gcdV : 𝕃 int → ℤ → ℤ;
symbol gcdV1 : ℤ → 𝕃 int → ℤ;
rule gcdV □ $g ↪ $g
with gcdV (Z0 ⸬ $v) $g ↪ gcdV $v $g
with gcdV (Zpos $a ⸬ $v) $g ↪ gcdV1 (gcd (Zpos $a) $g) $v
with gcdV (Zneg $a ⸬ $v) $g ↪ gcdV1 (gcd (Zpos $a) $g) $v
with gcdV1 Z0 $v ↪ gcdV $v Z0
with gcdV1 (Zneg _) $v ↪ gcdV $v Z0
with gcdV1 (Zpos H) _ ↪ Zpos H
with gcdV1 (Zpos (O $k)) $v ↪ gcdV $v (Zpos (O $k))
with gcdV1 (Zpos (I $k)) $v ↪ gcdV $v (Zpos (I $k));

symbol quoV : 𝕃 int → ℙ → 𝕃 int;
rule quoV □ _ ↪ □
with quoV ($a ⸬ $v) $k ↪ quo (zdiv $a $k) ⸬ quoV $v $k;

// take v j, drop v j: the coefficient of index j, and the other ones
symbol take : 𝕃 int → ℕ → ℤ ≔ nth Z0;
symbol drop : 𝕃 int → ℕ → 𝕃 int;
rule drop □ _ ↪ □
with drop (_ ⸬ $v) _0 ↪ $v
with drop ($a ⸬ $v) ($j +1) ↪ $a ⸬ drop $v $j;

// Sets of hypotheses

symbol union : 𝕃 bool → 𝕃 bool → 𝕃 bool;
rule union □ $h ↪ $h
with union ($a ⸬ $h) □ ↪ $a ⸬ $h
with union (true ⸬ $h) (_ ⸬ $h') ↪ true ⸬ union $h $h'
with union (false ⸬ $h) ($b ⸬ $h') ↪ $b ⸬ union $h $h';

// Maximal number of hypotheses of a line
inductive Limit : TYPE ≔
| no_limit : Limit
| limit : ℕ → Limit;

symbol incr : Limit → Limit;
rule incr no_limit ↪ no_limit
with incr (limit $n) ↪ limit ($n +1);

// Are there more hypotheses than the limit?
symbol exceeds : Limit → 𝕃 bool → 𝔹;
symbol exceeds1 : 𝕃 bool → ℕ → 𝔹;
rule exceeds no_limit _ ↪ false
with exceeds (limit $n) $h ↪ exceeds1 $h $n
with exceeds1 □ _ ↪ false
with exceeds1 (false ⸬ $h) $n ↪ exceeds1 $h $n
with exceeds1 (true ⸬ _) _0 ↪ true
with exceeds1 (true ⸬ $h) ($n +1) ↪ exceeds1 $h $n;

// Lines

// Division by the gcd, with the same rounding as roundP
symbol simp : ℤ → 𝕃 int → Cert → 𝕃 bool → Line;
symbol simp1 : ℤ → ℤ → 𝕃 int → Cert → 𝕃 bool → Line;
symbol simp2 : ℙ → ℤ → 𝕃 int → Cert → 𝕃 bool → Line;
rule simp $c $v $d $h ↪ simp1 (gcdV $v Z0) $c $v $d $h
with simp1 Z0 $c $v $d $h ↪ ln $c $v $d $h
with simp1 (Zneg _) $c $v $d $h ↪ ln $c $v $d $h
with simp1 (Zpos H) $c $v $d $h ↪ ln $c $v $d $h
with simp1 (Zpos (O $k)) $c $v $d $h ↪ simp2 (O $k) $c $v $d $h
with simp1 (Zpos (I $k)) $c $v $d $h ↪ simp2 (I $k) $c $v $d $h
with simp2 $k $c $v $d $h
  ↪ ln (quo (zdiv ($c + Zneg H) $k) + Zpos H) (quoV $v $k) (cRound $d) $h;

// k1 * l1 + k2 * l2
symbol comb : ℙ → Line → ℙ → Line → Line;
rule comb $k1 (ln $c1 $v1 $d1 $h1) $k2 (ln $c2 $v2 $d2 $h2)
  ↪ simp (Zpos $k1 * $c1 + Zpos $k2 * $c2)
         (linV (Zpos $k1) $v1 (Zpos $k2) $v2)
         (cComb $k1 $d1 $k2 $d2) (union $h1 $h2);

// Search trees. The key of a node is a vector v whose first non-zero
// coefficient is positive, and the node contains the strongest lines of
// vectors v and -v

inductive MLine : TYPE ≔
| none : MLine
| some : Line → MLine;

inductive Tree : TYPE ≔
| leaf : Tree
| node : Tree → 𝕃 int → MLine → MLine → Tree → Tree;

// find v b T: line of vector v (b = true) or -v (b = false)
symbol find : 𝕃 int → 𝔹 → Tree → MLine;
symbol find1 : Comp → 𝕃 int → 𝔹 → Tree → MLine → MLine → Tree → MLine;
rule find _ _ leaf ↪ none
with find $v $b (node $T1 $w $l1 $l2 $T2)
  ↪ find1 (cmpV $v $w) $v $b $T1 $l1 $l2 $T2
with find1 Lt $v $b $T _ _ _ ↪ find $v $b $T
with find1 Gt $v $b _ _ _ $T ↪ find $v $b $T
with find1 Eq _ true _ $l _ _ ↪ $l
with find1 Eq _ false _ _ $l _ ↪ $l;

symbol strongest : Line → MLine → MLine;
symbol strongest1 : 𝔹 → Line → Line → MLine;
rule strongest $l none ↪ some $l
with strongest (ln $c $v $d $h) (some (ln $c' $v' $d' $h'))
  ↪ strongest1 (isLe ($c ≐ $c')) (ln $c $v $d $h) (ln $c' $v' $d' $h')
with strongest1 true _ $l ↪ some $l
with strongest1 false $l _ ↪ some $l;

symbol add : 𝕃 int → 𝔹 → Line → Tree → Tree;
symbol add1 : Comp → 𝕃 int → 𝔹 → Line → Tree → 𝕃 int → MLine → MLine → Tree
  → Tree;
rule add $v true $l leaf ↪ node leaf $v (some $l) none leaf
with add $v false $l leaf ↪ node leaf $v none (some $l) leaf
with add $v $b $l (node $T1 $w $l1 $l2 $T2)
  ↪ add1 (cmpV $v $w) $v $b $l $T1 $w $l1 $l2 $T2
with add1 Lt $v $b $l $T1 $w $l1 $l2 $T2
  ↪ node (add $v $b $l $T1) $w $l1 $l2 $T2
with add1 Gt $v $b $l $T1 $w $l1 $l2 $T2
  ↪ node $T1 $w $l1 $l2 (add $v $b $l $T2)
with add1 Eq _ true $l $T1 $w $l1 $l2 $T2
  ↪ node $T1 $w (strongest $l $l1) $l2 $T2
with add1 Eq _ false $l $T1 $w $l1 $l2 $T2
  ↪ node $T1 $w $l1 (strongest $l $l2) $T2;

// lines of T, followed by L
symbol flat : Tree → 𝕃 line → 𝕃 line;
symbol flat1 : MLine → 𝕃 line → 𝕃 line;
rule flat leaf $L ↪ $L
with flat (node $T1 _ $l1 $l2 $T2) $L
  ↪ flat $T1 (flat1 $l1 (flat1 $l2 (flat $T2 $L)))
with flat1 none $L ↪ $L
with flat1 (some $l) $L ↪ $l ⸬ $L;

// Column of the smallest non-zero absolute value

inductive Pivot : TYPE ≔
| pv : ℤ → ℕ → Pivot      // coefficient and index
| no_pivot : Pivot;

symbol pivot : ℕ → 𝕃 int → Pivot;
symbol pivot1 : ℤ → ℕ → Pivot → Pivot;
symbol pivot2 : 𝔹 → ℤ → ℕ → ℤ → ℕ → Pivot;
rule pivot _ □ ↪ no_pivot
with pivot $i (Z0 ⸬ $v) ↪ pivot ($i +1) $v
with pivot $i (Zpos $a ⸬ $v) ↪ pivot1 (Zpos $a) $i (pivot ($i +1) $v)
with pivot $i (Zneg $a ⸬ $v) ↪ pivot1 (Zneg $a) $i (pivot ($i +1) $v)
with pivot1 $a $i no_pivot ↪ pv $a $i
with pivot1 $a $i (pv $b $j) ↪ pivot2 (isLe (abs $a ≐ abs $b)) $a $i $b $j
with pivot2 true $a $i _ _ ↪ pv $a $i
with pivot2 false _ _ $b $j ↪ pv $b $j;

// ndiv b a: q such that |b - a * q| ≤ |a| / 2
symbol ndiv : ℤ → ℤ → ℤ;
rule ndiv $b (Zpos $k) ↪ quo (zdiv (double $b + Zpos $k) (O $k))
with ndiv $b (Zneg $k) ↪ — (quo (zdiv (double $b + Zpos $k) (O $k)));

// Vector of the ndiv b a, except 0 at the index j
symbol ndivV : ℤ → ℕ → 𝕃 int → 𝕃 int;
symbol ndivV1 : ℤ → 𝕃 int → 𝕃 int;
rule ndivV _ _ □ ↪ □
with ndivV $a _0 (_ ⸬ $v) ↪ Z0 ⸬ ndivV1 $a $v
with ndivV $a ($j +1) ($b ⸬ $v) ↪ ndiv $b $a ⸬ ndivV $a $j $v
with ndivV1 _ □ ↪ □
with ndivV1 $a ($b ⸬ $v) ↪ ndiv $b $a ⸬ ndivV1 $a $v;

// Change of variables: the column j is replaced by j - q
symbol chg (j : ℕ) (q v : 𝕃 int) : 𝕃 int ≔ linV (Zpos H) v (— (take v j)) q;
symbol chgL : ℕ → 𝕃 int → 𝕃 line → 𝕃 line;
rule chgL _ _ □ ↪ □
with chgL $j $q (ln $c $v $d $h ⸬ $L)
  ↪ ln $c (chg $j $q $v) $d $h ⸬ chgL $j $q $L;

// Elimination of the column j by the equality e = 0, where its coefficient
// is 1, l1 and l2 being the lines e ≤ 0 and -e ≤ 0 without this column
symbol subst : ℕ → Line → Line → 𝕃 line → 𝕃 line;
symbol subst1 : ℤ → Line → Line → Line → Line;
rule subst _ _ _ □ ↪ □
with subst $j $l1 $l2 (ln $c $v $d $h ⸬ $L)
  ↪ subst1 (take $v $j) $l1 $l2 (ln $c (drop $v $j) $d $h)
    ⸬ subst $j $l1 $l2 $L
with subst1 Z0 _ _ $l ↪ $l
with subst1 (Zneg $k) $l1 _ $l ↪ comb H $l $k $l1
with subst1 (Zpos $k) _ $l2 $l ↪ comb H $l $k $l2;

// Main loop. scan n L T: the lines of L are added one by one to T
symbol scan : Limit → 𝕃 line → Tree → Res;
symbol scan1 : 𝕃 int → Line → Limit → 𝕃 line → Tree → Res;
symbol scan_cst : ℤ → Cert → Limit → 𝕃 line → Tree → Res;
// scan2 l' v b l n L T: l has the key v and the sign b, l' is the opposite
// line of T if any
symbol scan2 : MLine → 𝕃 int → 𝔹 → Line → Limit → 𝕃 line → Tree → Res;
symbol scan3 : ℤ → 𝕃 int → 𝔹 → Line → Line → Limit → 𝕃 line → Tree → Res;
symbol elim : Line → Line → Limit → 𝕃 line → Res;
symbol elim1 : Pivot → Line → Line → Limit → 𝕃 line → Res;
symbol elim2 : ℕ → 𝕃 int → Line → Line → Limit → 𝕃 line → Res;
symbol fm : Limit → 𝕃 line → Res;

rule scan $n □ $T ↪ fm $n (flat $T □)
with scan $n (ln $c $v $d $h ⸬ $L) $T
  ↪ scan1 $v (ln $c $v $d $h) $n $L $T
// sign of the first non-zero coefficient
with scan1 □ (ln $c _ $d _) $n $L $T ↪ scan_cst $c $d $n $L $T
with scan1 (Z0 ⸬ $w) $l $n $L $T ↪ scan1 $w $l $n $L $T
with scan1 (Zpos _ ⸬ _) (ln $c $v $d $h) $n $L $T
  ↪ scan2 (find $v false $T) $v true (ln $c $v $d $h) $n $L $T
with scan1 (Zneg _ ⸬ _) (ln $c $v $d $h) $n $L $T
  ↪ scan2 (find (oppV $v) true $T) (oppV $v) false (ln $c $v $d $h) $n $L $T
with scan_cst (Zpos _) $d _ _ _ ↪ found $d
with scan_cst Z0 _ $n $L $T ↪ scan $n $L $T
with scan_cst (Zneg _) _ $n $L $T ↪ scan $n $L $T

with scan2 none $v $b $l $n $L $T ↪ scan $n $L (add $v $b $l $T)
with scan2 (some (ln $c' $v' $d' $h')) $w $b (ln $c $v $d $h) $n $L $T
  ↪ scan3 ($c + $c') $w $b (ln $c $v $d $h) (ln $c' $v' $d' $h') $n $L $T
with scan3 (Zpos _) _ _ (ln _ _ $d _) (ln _ _ $d' _) _ _ _
  ↪ found (cComb H $d H $d')
with scan3 (Zneg _) $v $b $l _ $n $L $T ↪ scan $n $L (add $v $b $l $T)
with scan3 Z0 _ _ $l $l' $n $L $T ↪ elim $l $l' $n (flat $T $L)

// Equality given by the opposite lines l1 and l2
with elim (ln $c $v $d $h) $l2 $n $L
  ↪ elim1 (pivot _0 $v) (ln $c $v $d $h) $l2 $n $L
with elim1 no_pivot _ _ $n $L ↪ scan $n $L leaf
with elim1 (pv (Zpos H) $j) (ln $c1 $v1 $d1 $h1) (ln $c2 $v2 $d2 $h2) $n $L
  ↪ scan (incr $n) (subst $j (ln $c1 (drop $v1 $j) $d1 $h1)
                             (ln $c2 (drop $v2 $j) $d2 $h2) $L) leaf
with elim1 (pv (Zneg H) $j) (ln $c1 $v1 $d1 $h1) (ln $c2 $v2 $d2 $h2) $n $L
  ↪ scan (incr $n) (subst $j (ln $c2 (drop $v2 $j) $d2 $h2)
                             (ln $c1 (drop $v1 $j) $d1 $h1) $L) leaf
with elim1 (pv (Zpos (O $a)) $j) (ln $c $v $d $h) $l2 $n $L
  ↪ elim2 $j (ndivV (Zpos (O $a)) $j $v) (ln $c $v $d $h) $l2 $n $L
with elim1 (pv (Zpos (I $a)) $j) (ln $c $v $d $h) $l2 $n $L
  ↪ elim2 $j (ndivV (Zpos (I $a)) $j $v) (ln $c $v $d $h) $l2 $n $L
with elim1 (pv (Zneg (O $a)) $j) (ln $c $v $d $h) $l2 $n $L
  ↪ elim2 $j (ndivV (Zneg (O $a)) $j $v) (ln $c $v $d $h) $l2 $n $L
with elim1 (pv (Zneg (I $a)) $j) (ln $c $v $d $h) $l2 $n $L
  ↪ elim2 $j (ndivV (Zneg (I $a)) $j $v) (ln $c $v $d $h) $l2 $n $L
with elim2 $j $q (ln $c1 $v1 $d1 $h1) (ln $c2 $v2 $d2 $h2) $n $L
  ↪ elim (ln $c1 (chg $j $q $v1) $d1 $h1) (ln $c2 (chg $j $q $v2) $d2 $h2)
         $n (chgL $j $q $L);

// Fourier-Motzkin elimination

// Numbers of lines where each column is positive, resp. negative
inductive Count : TYPE ≔
| ct : ℤ → ℤ → Count;
symbol count : Set;
rule τ count ↪ Count;

symbol incr_ct : 𝕃 int → 𝕃 count → 𝕃 count;
rule incr_ct □ _ ↪ □
with incr_ct (Z0 ⸬ $v) □ ↪ ct Z0 Z0 ⸬ incr_ct $v □
with incr_ct (Zpos _ ⸬ $v) □ ↪ ct (Zpos H) Z0 ⸬ incr_ct $v □
with incr_ct (Zneg _ ⸬ $v) □ ↪ ct Z0 (Zpos H) ⸬ incr_ct $v □
with incr_ct (Z0 ⸬ $v) ($n ⸬ $C) ↪ $n ⸬ incr_ct $v $C
with incr_ct (Zpos _ ⸬ $v) (ct $p $n ⸬ $C)
  ↪ ct ($p + Zpos H) $n ⸬ incr_ct $v $C
with incr_ct (Zneg _ ⸬ $v) (ct $p $n ⸬ $C)
  ↪ ct $p ($n + Zpos H) ⸬ incr_ct $v $C;

symbol counts : 𝕃 line → 𝕃 count → 𝕃 count;
rule counts □ $C ↪ $C
with counts (ln _ $v _ _ ⸬ $L) $C ↪ counts $L (incr_ct $v $C);

// Numbers of combinations: p * n, or 0 for a column that does not occur
// (see pivot), 1 being added to the other ones
symbol costs : 𝕃 count → 𝕃 int;
rule costs □ ↪ □
with costs (ct Z0 Z0 ⸬ $C) ↪ Z0 ⸬ costs $C
with costs (ct Z0 (Zpos _) ⸬ $C) ↪ Zpos H ⸬ costs $C
with costs (ct (Zpos _) Z0 ⸬ $C) ↪ Zpos H ⸬ costs $C
with costs (ct (Zpos $p) (Zpos $n) ⸬ $C)
  ↪ (Zpos $p * Zpos $n + Zpos H) ⸬ costs $C;

// A line without the column to eliminate, and the absolute value of the
// coefficient of this column
inductive CLine : TYPE ≔
| cl : ℙ → Line → CLine;
symbol cline : Set;
rule τ cline ↪ CLine;

// Combination of two lines where the column has opposite signs
symbol toPos : ℤ → ℙ;
rule toPos Z0 ↪ H
with toPos (Zneg _) ↪ H
with toPos (Zpos $p) ↪ $p;
symbol comb_opp : ℤ → ℙ → Line → ℙ → Line → Line;
rule comb_opp Z0 $a $l1 $b $l2 ↪ comb $b $l1 $a $l2
with comb_opp (Zneg _) $a $l1 $b $l2 ↪ comb $b $l1 $a $l2
with comb_opp (Zpos H) $a $l1 $b $l2 ↪ comb $b $l1 $a $l2
with comb_opp (Zpos (O $g)) $a $l1 $b $l2
  ↪ comb (toPos (quo (pdiv $b (O $g)))) $l1 (toPos (quo (pdiv $a (O $g)))) $l2
with comb_opp (Zpos (I $g)) $a $l1 $b $l2
  ↪ comb (toPos (quo (pdiv $b (I $g)))) $l1 (toPos (quo (pdiv $a (I $g)))) $l2;

// Combinations of a line with those of N, and of the lines of P with those
// of N, followed by L
symbol comb1 : Limit → ℙ → Line → 𝕃 cline → 𝕃 line → 𝕃 line;
symbol comb2 : 𝔹 → Limit → ℙ → Line → ℙ → Line → 𝕃 cline → 𝕃 line → 𝕃 line;
rule comb1 _ _ _ □ $L ↪ $L
with comb1 $n $a (ln $c $v $d $h) (cl $b (ln $c' $v' $d' $h') ⸬ $N) $L
  ↪ comb2 (exceeds $n (union $h $h')) $n $a (ln $c $v $d $h)
          $b (ln $c' $v' $d' $h') $N $L
with comb2 true $n $a $l _ _ $N $L ↪ comb1 $n $a $l $N $L
with comb2 false $n $a $l $b $l' $N $L
  ↪ comb_opp (gcd (Zpos $a) (Zpos $b)) $a $l $b $l' ⸬ comb1 $n $a $l $N $L;
symbol comb_all : Limit → 𝕃 cline → 𝕃 cline → 𝕃 line → 𝕃 line;
rule comb_all _ □ _ $L ↪ $L
with comb_all $n (cl $a $l ⸬ $P) $N $L
  ↪ comb1 $n $a $l $N (comb_all $n $P $N $L);

// split n j L P N Z: P (resp. N, Z) are the lines where the column j is
// positive (resp. negative, null)
symbol split : Limit → ℕ → 𝕃 line → 𝕃 cline → 𝕃 cline → 𝕃 line → Res;
symbol split1 : ℤ → Line → Limit → ℕ → 𝕃 line → 𝕃 cline → 𝕃 cline → 𝕃 line
  → Res;
rule split $n _ □ $P $N $Z ↪ scan $n (comb_all $n $P $N $Z) leaf
with split $n $j (ln $c $v $d $h ⸬ $L) $P $N $Z
  ↪ split1 (take $v $j) (ln $c (drop $v $j) $d $h) $n $j $L $P $N $Z
with split1 Z0 $l $n $j $L $P $N $Z ↪ split $n $j $L $P $N ($l ⸬ $Z)
with split1 (Zpos $k) $l $n $j $L $P $N $Z
  ↪ split $n $j $L (cl $k $l ⸬ $P) $N $Z
with split1 (Zneg $k) $l $n $j $L $P $N $Z
  ↪ split $n $j $L $P (cl $k $l ⸬ $N) $Z;

symbol fm1 : Pivot → Limit → 𝕃 line → Res;
rule fm _ □ ↪ failed
with fm $n ($l ⸬ $L)
  ↪ fm1 (pivot _0 (costs (counts ($l ⸬ $L) □))) $n ($l ⸬ $L)
with fm1 no_pivot _ _ ↪ failed
with fm1 (pv _ $j) $n $L ↪ split (incr $n) $j $L □ □ □;

// Initial lines

// Union of the monomials of normal forms, as the monomials of a normal form
symbol absP : Poly → Poly;
rule absP pnil ↪ pnil
with absP (pcons _ $m $p) ↪ pcons (Zpos H) $m (absP $p);
symbol cols : 𝕃 poly → Poly;
rule cols □ ↪ pnil
with cols ($p ⸬ $H) ↪ addP (absP (lin $p)) (cols $H);

// Coefficients in p of the monomials of a normal form, which contains those
// of p
symbol vec : Poly → Poly → 𝕃 int;
symbol vec1 : 𝔹 → ℤ → 𝕃 Nat.nat → Poly → Poly → 𝕃 int;
rule vec _ pnil ↪ □
with vec pnil (pcons _ _ $q) ↪ Z0 ⸬ vec pnil $q
with vec (pcons $k $m $p) (pcons _ $n $q)
  ↪ vec1 (isEq (cmpM $m $n)) $k $m $p $q
with vec1 true $k _ $p $q ↪ $k ⸬ vec $p $q
with vec1 false $k $m $p $q ↪ Z0 ⸬ vec (pcons $k $m $p) $q;

// {i}
symbol single : ℕ → 𝕃 bool;
rule single _0 ↪ true ⸬ □
with single ($i +1) ↪ false ⸬ single $i;

symbol lines : Poly → ℕ → 𝕃 poly → 𝕃 line;
rule lines _ _ □ ↪ □
with lines $q $i ($p ⸬ $H)
  ↪ simp (cst $p) (vec (lin $p) $q) (cHyp $i) (single $i)
    ⸬ lines $q ($i +1) $H;

symbol run : 𝕃 line → Res;
symbol run1 : Res → 𝕃 line → Res;
rule run $L ↪ run1 (scan (limit (_0 +1)) $L leaf) $L
with run1 (found $d) _ ↪ found $d
with run1 failed $L ↪ scan no_limit $L leaf;

symbol solve_sys (H : 𝕃 poly) : Res ≔ run (lines (cols H) _0 H);

/* ------------------------------------------------------------------------
   4. The goals Refute S
   ------------------------------------------------------------------------ */

symbol hyps : 𝕃 int → Prop;
rule hyps □ ↪ ⊤
with hyps ($e ⸬ $S) ↪ ($e ≤ 0) ∧ hyps $S;

// The constraints e ≤ 0 for e in S are contradictory. The equality S = S is
// there to let the tactic read S in the goal, and to have a proposition that
// is not an implication (whose premises would be counted by #apply).
symbol Refute (S : 𝕃 int) : Prop ≔ (S = S) ∧ (hyps S ⇒ ⊥);

opaque symbol refute_nil : π (Refute □) → π ⊥ ≔
begin
  assume h; refine ∧ₑ₂ h ⊤ᵢ
end;

opaque symbol refute_cons (e : ℤ) (S : 𝕃 int) :
  π (e ≤ 0) → π (Refute (e ⸬ S)) → π (Refute S) ≔
begin
  assume e S he h; refine ∧ᵢ (eq_refl S) _;
  assume hS; refine ∧ₑ₂ h (∧ᵢ he hS)
end;

// Hypotheses

opaque symbol le_≤0 (x y : ℤ) : π (x ≤ y) → π (x - y ≤ 0) ≔
begin
  assume x y h; rewrite left -_same y; refine ≤_compat_add x y (— y) h
end;

opaque symbol lt_≤0 (x y : ℤ) : π (x < y) → π ((x - y) + 1 ≤ 0) ≔
begin
  assume x y h; refine <0_succ (x - y) _;
  have e: π (x + — y < y + — y) { refine <_compat_add x y (— y) h };
  have e': π (y + — y = Z0 ⇒ x + — y < Z0)
  { assume i; rewrite left .[z in _ < z] i; refine e };
  refine e' (-_same y)
end;

opaque symbol hyp_le (x y : ℤ) :
  π (x ≤ y) → π (`∀ S : 𝕃 int, Refute ((x - y) ⸬ S) ⇒ Refute S) ≔
begin
  assume x y h S; refine refute_cons (x - y) S (le_≤0 x y h)
end;

opaque symbol hyp_lt (x y : ℤ) :
  π (x < y) → π (`∀ S : 𝕃 int, Refute (((x - y) + 1) ⸬ S) ⇒ Refute S) ≔
begin
  assume x y h S; refine refute_cons ((x - y) + 1) S (lt_≤0 x y h)
end;

opaque symbol hyp_ge (x y : ℤ) :
  π (x ≥ y) → π (`∀ S : 𝕃 int, Refute ((y - x) ⸬ S) ⇒ Refute S) ≔
begin
  assume x y h; refine hyp_le y x (∧ₑ₁ (≥_≤ x y) h)
end;

opaque symbol hyp_gt (x y : ℤ) :
  π (x > y) → π (`∀ S : 𝕃 int, Refute (((y - x) + 1) ⸬ S) ⇒ Refute S) ≔
begin
  assume x y h; refine hyp_lt y x (∧ₑ₂ (<_> y x) h)
end;

opaque symbol hyp_eq (x y : ℤ) :
  π (x = y) → π (`∀ S : 𝕃 int, Refute ((x - y) ⸬ (y - x) ⸬ S) ⇒ Refute S) ≔
begin
  assume x y h S h';
  refine hyp_le y x (=_≤ y x (eq_sym h)) S _;
  refine hyp_le x y (=_≤ x y h) ((y - x) ⸬ S) h'
end;

// A false comparison of constants reduces to ⊥
opaque symbol hyp_⊥ : π ⊥ → π (`∀ S : 𝕃 int, Refute (1 ⸬ S) ⇒ Refute S) ≔
begin
  assume h S; refine refute_cons 1 S (⊥ₑ h)
end;

opaque symbol ¬<_≥ (x y : ℤ) : π (¬ (x < y)) → π (x ≥ y) ≔
begin
  assume x y;
  refine ind_Comp (λ c, ¬ (istrue (isLt c)) ⇒ istrue (isGe c)) _ _ _ (x ≐ y)
  { assume h; refine ⊤ᵢ }
  { assume h; refine h ⊤ᵢ }
  { assume h; refine ⊤ᵢ }
end;

opaque symbol ¬>_≤ (x y : ℤ) : π (¬ (x > y)) → π (x ≤ y) ≔
begin
  assume x y;
  refine ind_Comp (λ c, ¬ (istrue (isGt c)) ⇒ istrue (isLe c)) _ _ _ (x ≐ y)
  { assume h; refine ⊤ᵢ }
  { assume h; refine ⊤ᵢ }
  { assume h; refine h ⊤ᵢ }
end;

// Goals: proof by contradiction

opaque symbol refute_one (e : ℤ) :
  π (Refute (e ⸬ □)) → π (e ≤ 0) → π ⊥ ≔
begin
  assume e h he; refine ∧ₑ₂ h (∧ᵢ he ⊤ᵢ)
end;

opaque symbol goal_le (x y : ℤ) :
  π (Refute (((y - x) + 1) ⸬ □)) → π (x ≤ y) ≔
begin
  assume x y h; refine ¬>_≤ x y _; assume i;
  refine refute_one ((y - x) + 1) h (lt_≤0 y x (∧ₑ₂ (<_> y x) i))
end;

opaque symbol goal_lt (x y : ℤ) : π (Refute ((y - x) ⸬ □)) → π (x < y) ≔
begin
  assume x y h; refine ¬_≥_< x y _; assume i;
  refine refute_one (y - x) h (le_≤0 y x (∧ₑ₁ (≥_≤ x y) i))
end;

opaque symbol goal_ge (x y : ℤ) :
  π (Refute (((x - y) + 1) ⸬ □)) → π (x ≥ y) ≔
begin
  assume x y h; refine ¬<_≥ x y _; assume i;
  refine refute_one ((x - y) + 1) h (lt_≤0 x y i)
end;

opaque symbol goal_gt (x y : ℤ) : π (Refute ((x - y) ⸬ □)) → π (x > y) ≔
begin
  assume x y h; refine ¬_≤_> x y _; assume i;
  refine refute_one (x - y) h (le_≤0 x y i)
end;

opaque symbol goal_eq (x y : ℤ) :
  π (Refute (((y - x) + 1) ⸬ □)) → π (Refute (((x - y) + 1) ⸬ □)) →
  π (x = y) ≔
begin
  assume x y h1 h2; refine ≤_antisym x y (goal_le x y h1) (goal_le y x h2)
end;

// Reflection

symbol evalL : 𝕃 int → 𝕃 absZ → 𝕃 int;
rule evalL _ □ ↪ □
with evalL $ρ ($e ⸬ $A)
  ↪ @toR int RingZ.ℤ_ORing $ρ $e ⸬ evalL $ρ $A;

symbol normL : 𝕃 absZ → 𝕃 poly;
rule normL □ ↪ □
with normL ($e ⸬ $A) ↪ norm $e ⸬ normL $A;

opaque symbol normL_sound (ρ : 𝕃 int) (A : 𝕃 absZ) :
  π (hyps (evalL ρ A)) → π (allP ρ (normL A)) ≔
begin
  assume ρ;
  induction
  { assume h; refine ⊤ᵢ }
  { assume e A ih h;
    refine ∧ᵢ _ (ih (∧ₑ₂ h));
    have i: π (evalZ ρ (norm e) ≤ 0)
    { have j: π (evalZ ρ (norm e) = @toR int RingZ.ℤ_ORing ρ e)
      { refine @norm_sound int RingZ.ℤ_ORing ρ e };
      rewrite j; refine ∧ₑ₁ h };
    refine i }
end;

opaque symbol refute_cert (ρ : 𝕃 int) (A : 𝕃 absZ) (c : Cert) :
  π (istrue (pGt (chk (normL A) c))) → π (Refute (evalL ρ A)) ≔
begin
  assume ρ A c h; refine ∧ᵢ (eq_refl (evalL ρ A)) _;
  assume hA;
  have h1: π (evalZ ρ (chk (normL A) c) ≤ 0)
  { refine chk_sound ρ (normL A) (normL_sound ρ A hA) c };
  have h2: π (0 < evalZ ρ (chk (normL A) c))
  { refine @pGt_sound int RingZ.ℤ_ORing ρ (chk (normL A) c) h };
  refine <_¬_≤ 0 (evalZ ρ (chk (normL A) c)) h2 h1
end;

/* ------------------------------------------------------------------------
   5. The tactic
   ------------------------------------------------------------------------ */

require open Stdlib.Univ Stdlib.Tactic;

// The certificate is put in normal form, so that the proof contains the
// coefficients found, and not the calls to the solver
symbol #with_pos : ℙ → (ℙ → Tactic) → Tactic;
rule #with_pos H $t ↪ $t H
with #with_pos (O $p) $t ↪ #with_pos $p (λ p, $t (O p))
with #with_pos (I $p) $t ↪ #with_pos $p (λ p, $t (I p));

symbol #with_nat : ℕ → (ℕ → Tactic) → Tactic;
rule #with_nat _0 $t ↪ $t _0
with #with_nat ($n +1) $t ↪ #with_nat $n (λ n, $t (n +1));

symbol #with_cert : Cert → (Cert → Tactic) → Tactic;
rule #with_cert (cHyp $i) $t ↪ #with_nat $i (λ i, $t (cHyp i))
with #with_cert (cRound $c) $t ↪ #with_cert $c (λ c, $t (cRound c))
with #with_cert (cComb $k1 $c1 $k2 $c2) $t
  ↪ #with_pos $k1 (λ k1, #with_cert $c1 (λ c1,
      #with_pos $k2 (λ k2, #with_cert $c2 (λ c2, $t (cComb k1 c1 k2 c2)))));

// Goal Refute S

symbol envL : 𝕃 int → 𝕃 int → 𝕃 int;
rule envL □ $E ↪ $E
with envL ($e ⸬ $S) $E ↪ RingZ.env $e (envL $S $E);

symbol reifyL : 𝕃 int → 𝕃 int → 𝕃 absZ;
rule reifyL _ □ ↪ □
with reifyL $E ($e ⸬ $S) ↪ RingZ.⇑ $E $e ⸬ reifyL $E $S;

symbol #refute_res : 𝕃 int → 𝕃 absZ → Res → Tactic;
rule #refute_res _ _ failed ↪ #fail
with #refute_res $E $A (found $c)
  ↪ #with_cert $c (λ c, #apply [prop] (refute_cert $E $A c) & #apply [prop] ⊤ᵢ);

symbol #refute_abs (E : 𝕃 int) (A : 𝕃 absZ) : Tactic ≔
  #refute_res E A (solve_sys (normL A));
symbol #refute_env (S E : 𝕃 int) : Tactic ≔ #refute_abs E (reifyL E S);

symbol #refute_goal : Prop → Tactic;
rule #refute_goal ((@= (list int) $S _) ∧ _) ↪ #refute_env $S (envL $S □);

symbol #refute ≔ #with_goal #refute_goal;

// Hypotheses: #add h adds the constraint(s) of h to the goal Refute S. The
// list S is found by unification: giving it would make it be typed again for
// each hypothesis.

/* The statement p of a hypothesis is inferred from its type π p. If p is
   q ⇒ ⊥ then π p reduces to the product π q → π ⊥, for which the unification
   rules of Stdlib.Univ find `∀ _ : π q, ⊥ instead of p, provided that π q is
   the type τ a of the elements of some set a: a is prf q.

   The definition Prf hides the rule of τ to the computation of the inverse of
   π by the unification. Otherwise, the statement of a goal π (p ⇒ q) would be
   found by #with_goal to be `∀ _ : π p, q too. */
symbol Prf p ≔ π p;
symbol prf : Prop → Set;
rule τ (prf $p) ↪ Prf $p;
unif_rule π $p ≡ τ $a ↪ [$a ≡ prf $p];

sequential symbol #add_prop : Π p : Prop, π p → Tactic;
rule #add_prop ⊥ $h
  ↪ #apply [prop] (hyp_⊥ $h)
with #add_prop (istrue (isLe ($x ≐ $y))) $h
  ↪ #apply [prop] (hyp_le $x $y $h)
with #add_prop (istrue (isLt ($x ≐ $y))) $h
  ↪ #apply [prop] (hyp_lt $x $y $h)
with #add_prop (istrue (isGe ($x ≐ $y))) $h
  ↪ #apply [prop] (hyp_ge $x $y $h)
with #add_prop (istrue (isGt ($x ≐ $y))) $h
  ↪ #apply [prop] (hyp_gt $x $y $h)
with #add_prop (@= int $x $y) $h
  ↪ #apply [prop] (hyp_eq $x $y $h)
with #add_prop (@∀ (prf (istrue (isLe ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #apply [prop] (hyp_gt $x $y (¬_≤_> $x $y $h))
with #add_prop (@∀ (prf (istrue (isLt ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #apply [prop] (hyp_ge $x $y (¬<_≥ $x $y $h))
with #add_prop (@∀ (prf (istrue (isGe ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #apply [prop] (hyp_lt $x $y (¬_≥_< $x $y $h))
with #add_prop (@∀ (prf (istrue (isGt ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #apply [prop] (hyp_le $x $y (¬>_≤ $x $y $h));

symbol #add : Π [l] [a : U l], η a → Tactic;
rule @#add prop $p $h ↪ #add_prop $p $h;

// The statement a of a hypothesis h is not known when #all_hyps calls its
// argument: the composition with nothing delays the call of #add until a is
// inferred from h
symbol #add_hyps ≔ #try (#all_hyps (λ l a h, nothing & @#add l a h));

// Comparisons of constants reduce to ⊤ or ⊥
sequential symbol #lia_goal : Prop → Tactic;
rule #lia_goal ⊤ ↪ #apply [prop] ⊤ᵢ
with #lia_goal ⊥ ↪ #apply [prop] refute_nil & #add_hyps & #refute
with #lia_goal (istrue (isLe ($x ≐ $y)))
  ↪ #apply [prop] (goal_le $x $y) & #add_hyps & #refute
with #lia_goal (istrue (isLt ($x ≐ $y)))
  ↪ #apply [prop] (goal_lt $x $y) & #add_hyps & #refute
with #lia_goal (istrue (isGe ($x ≐ $y)))
  ↪ #apply [prop] (goal_ge $x $y) & #add_hyps & #refute
with #lia_goal (istrue (isGt ($x ≐ $y)))
  ↪ #apply [prop] (goal_gt $x $y) & #add_hyps & #refute
with #lia_goal (@= int $x $y)
  ↪ #apply [prop] (goal_eq $x $y)
    & (#add_hyps & #refute) & (#add_hyps & #refute);

symbol #lia ≔ #with_goal #lia_goal;
