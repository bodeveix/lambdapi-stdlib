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

/* The solver works on lines, that is, normal forms p (meaning p ≤ 0) with
   their certificates. The columns are the non-constant monomials. All the
   lines are divided by the gcd of their coefficients.

     - lines without variables are removed, or give a contradiction;
     - for two lines with the same variable part, the strongest one is kept;
     - two opposite lines p ≤ 0 and -p ≤ 0 are an equality p = 0, used to
       eliminate a variable of coefficient 1 or -1. If there is none, a
       change of variables makes the coefficients decrease;
     - when there is no equality anymore, a variable is eliminated by
       combining the lines where it is positive with those where it is
       negative.

   After a change of variables, the monomials of a line do not have their
   original meaning anymore, but its certificate still is valid: the change
   is unimodular, hence preserves the gcd, and does not modify constants. */

inductive Line : TYPE ≔
| ln : Poly → Cert → Line;
symbol line : Set;
rule τ line ↪ Line;

inductive Res : TYPE ≔
| found : Cert → Res
| failed : Res;

// Division by the gcd
symbol simp : Line → Line;
symbol simp1 : ℤ → Poly → Cert → Line;
rule simp (ln $p $c) ↪ simp1 (gcdP (lin $p)) $p $c
with simp1 Z0 $p $c ↪ ln $p $c
with simp1 (Zneg _) $p $c ↪ ln $p $c
with simp1 (Zpos H) $p $c ↪ ln $p $c
with simp1 (Zpos (O $k)) $p $c ↪ ln (round (Zpos (O $k)) $p) (cRound $c)
with simp1 (Zpos (I $k)) $p $c ↪ ln (round (Zpos (I $k)) $p) (cRound $c);

// k1 * l1 + k2 * l2
symbol comb : ℙ → Line → ℙ → Line → Line;
rule comb $k1 (ln $p1 $c1) $k2 (ln $p2 $c2)
  ↪ simp (ln (addP (scale (Zpos $k1) $p1) (scale (Zpos $k2) $p2))
             (cComb $k1 $c1 $k2 $c2));

// Coefficient of the monomial m in p
symbol coef : 𝕃 Nat.nat → Poly → ℤ;
rule coef _ pnil ↪ Z0
with coef $m (pcons $k $n $p) ↪ if (isEq (cmpM $m $n)) [int] $k (coef $m $p);

symbol oppP (p : Poly) : Poly ≔ scale (Zneg H) p;

// A number and a monomial
inductive Mono : TYPE ≔
| mn : ℤ → 𝕃 Nat.nat → Mono;
symbol mono_ : Set;
rule τ mono_ ↪ Mono;

// Non-constant term of p with the smallest absolute value
symbol pivot : Poly → Mono;
symbol pivot1 : ℤ → 𝕃 Nat.nat → Mono → Mono;
rule pivot (pcons $a $m pnil) ↪ mn $a $m
with pivot (pcons $a $m (pcons $b $n $p))
  ↪ pivot1 $a $m (pivot (pcons $b $n $p))
with pivot1 $a $m (mn $b $n)
  ↪ if (isLe (abs $a ≐ abs $b)) [mono_] (mn $a $m) (mn $b $n);

// ndiv b a: q such that |b - a * q| ≤ |a| / 2
symbol ndiv : ℤ → ℤ → ℤ;
rule ndiv $b (Zpos $k) ↪ quo (zdiv (double $b + Zpos $k) (O $k))
with ndiv $b (Zneg $k) ↪ — (quo (zdiv (double $b + Zpos $k) (O $k)));

// Sum of (ndiv b a) * n for the terms b * n of p with n ≠ m
symbol ndivP : ℤ → 𝕃 Nat.nat → Poly → Poly;
rule ndivP _ _ pnil ↪ pnil
with ndivP $a $m (pcons $b $n $p)
  ↪ if (isEq (cmpM $m $n)) [poly] (ndivP $a $m $p)
       (consNZ (ndiv $b $a) $n (ndivP $a $m $p));

// Change of variables: m is replaced by m - q
symbol chg (m : 𝕃 Nat.nat) (q p : Poly) : Poly ≔ addP p (scale (— (coef m p)) q);
symbol chgL : 𝕃 Nat.nat → Poly → 𝕃 line → 𝕃 line;
rule chgL _ _ □ ↪ □
with chgL $m $q (ln $p $c ⸬ $L) ↪ ln (chg $m $q $p) $c ⸬ chgL $m $q $L;

// Elimination of m by the equality p = 0, where the coefficient of m is 1,
// c1 and c2 being certificates of p ≤ 0 and -p ≤ 0
symbol subst : 𝕃 Nat.nat → Poly → Cert → Cert → 𝕃 line → 𝕃 line;
symbol subst1 : ℤ → Poly → Cert → Cert → Line → Line;
rule subst _ _ _ _ □ ↪ □
with subst $m $p $c1 $c2 (ln $q $c ⸬ $L)
  ↪ subst1 (coef $m $q) $p $c1 $c2 (ln $q $c) ⸬ subst $m $p $c1 $c2 $L
with subst1 Z0 _ _ _ $l ↪ $l
with subst1 (Zneg $k) $p $c1 _ $l ↪ comb H $l $k (ln $p $c1)
with subst1 (Zpos $k) $p _ $c2 $l ↪ comb H $l $k (ln (oppP $p) $c2);

// Main loop. scan L L': the lines of L are added one by one to L', whose
// lines have non-constant, distinct, non-opposite variable parts
symbol run : 𝕃 line → Res;
symbol scan : 𝕃 line → 𝕃 line → Res;
symbol scan1 : Poly → Poly → Cert → 𝕃 line → 𝕃 line → Res;
symbol scan_cst : ℤ → Cert → 𝕃 line → 𝕃 line → Res;
// insert p c L1 L2 L: comparison of p with the lines of L1, L2 being the
// lines already compared
symbol insert : Poly → Cert → 𝕃 line → 𝕃 line → 𝕃 line → Res;
symbol insert1 : 𝔹 → Poly → Cert → Poly → Cert → 𝕃 line → 𝕃 line → 𝕃 line → Res;
symbol insert_same : 𝔹 → Poly → Cert → Poly → Cert → 𝕃 line → 𝕃 line → 𝕃 line → Res;
symbol insert2 : 𝔹 → Poly → Cert → Poly → Cert → 𝕃 line → 𝕃 line → 𝕃 line → Res;
symbol insert_opp : ℤ → Poly → Cert → Poly → Cert → 𝕃 line → 𝕃 line → 𝕃 line → Res;
symbol elim : Poly → Cert → Cert → 𝕃 line → Res;
symbol elim1 : Mono → Poly → Cert → Cert → 𝕃 line → Res;
symbol elim2 : 𝕃 Nat.nat → Poly → Poly → Cert → Cert → 𝕃 line → Res;
symbol fm : 𝕃 line → Res;

rule run $L ↪ scan $L □

with scan □ $L' ↪ fm $L'
with scan (ln $p $c ⸬ $L) $L' ↪ scan1 (lin $p) $p $c $L $L'
with scan1 pnil $p $c $L $L' ↪ scan_cst (cst $p) $c $L $L'
with scan1 (pcons _ _ _) $p $c $L $L' ↪ insert $p $c $L' □ $L
with scan_cst (Zpos _) $c _ _ ↪ found $c
with scan_cst Z0 _ $L $L' ↪ scan $L $L'
with scan_cst (Zneg _) _ $L $L' ↪ scan $L $L'

with insert $p $c □ $L2 $L ↪ scan $L (ln $p $c ⸬ $L2)
with insert $p $c (ln $p' $c' ⸬ $L1) $L2 $L
  ↪ insert1 (eqP (lin $p) (lin $p')) $p $c $p' $c' $L1 $L2 $L
with insert1 true $p $c $p' $c' $L1 $L2 $L
  ↪ insert_same (isLe (cst $p ≐ cst $p')) $p $c $p' $c' $L1 $L2 $L
with insert_same true _ _ $p' $c' $L1 $L2 $L
  ↪ scan $L (ln $p' $c' ⸬ ($L1 ++ $L2))
with insert_same false $p $c _ _ $L1 $L2 $L ↪ insert $p $c $L1 $L2 $L
with insert1 false $p $c $p' $c' $L1 $L2 $L
  ↪ insert2 (eqP (lin $p) (oppP (lin $p'))) $p $c $p' $c' $L1 $L2 $L
with insert2 false $p $c $p' $c' $L1 $L2 $L
  ↪ insert $p $c $L1 (ln $p' $c' ⸬ $L2) $L
with insert2 true $p $c $p' $c' $L1 $L2 $L
  ↪ insert_opp (cst $p + cst $p') $p $c $p' $c' $L1 $L2 $L
with insert_opp (Zpos _) _ $c _ $c' _ _ _ ↪ found (cComb H $c H $c')
with insert_opp (Zneg _) $p $c $p' $c' $L1 $L2 $L
  ↪ insert $p $c $L1 (ln $p' $c' ⸬ $L2) $L
with insert_opp Z0 $p $c _ $c' $L1 $L2 $L
  ↪ elim $p $c $c' ($L ++ ($L1 ++ $L2))

// Equality p = 0
with elim $p $c1 $c2 $L ↪ elim1 (pivot (lin $p)) $p $c1 $c2 $L
with elim1 (mn (Zpos H) $m) $p $c1 $c2 $L ↪ run (subst $m $p $c1 $c2 $L)
with elim1 (mn (Zneg H) $m) $p $c1 $c2 $L
  ↪ run (subst $m (oppP $p) $c2 $c1 $L)
with elim1 (mn (Zpos (O $a)) $m) $p $c1 $c2 $L
  ↪ elim2 $m (ndivP (Zpos (O $a)) $m (lin $p)) $p $c1 $c2 $L
with elim1 (mn (Zpos (I $a)) $m) $p $c1 $c2 $L
  ↪ elim2 $m (ndivP (Zpos (I $a)) $m (lin $p)) $p $c1 $c2 $L
with elim1 (mn (Zneg (O $a)) $m) $p $c1 $c2 $L
  ↪ elim2 $m (ndivP (Zneg (O $a)) $m (lin $p)) $p $c1 $c2 $L
with elim1 (mn (Zneg (I $a)) $m) $p $c1 $c2 $L
  ↪ elim2 $m (ndivP (Zneg (I $a)) $m (lin $p)) $p $c1 $c2 $L
with elim2 $m $q $p $c1 $c2 $L ↪ elim (chg $m $q $p) $c1 $c2 (chgL $m $q $L);

// Fourier-Motzkin elimination

// The monomials occurring in L, as the terms of a normal form
symbol absP : Poly → Poly;
rule absP pnil ↪ pnil
with absP (pcons $k $m $p) ↪ pcons (abs $k) $m (absP $p);
symbol cols : 𝕃 line → Poly;
rule cols □ ↪ pnil
with cols (ln $p _ ⸬ $L) ↪ addP (absP (lin $p)) (cols $L);

// cost m L i j: number of combinations for the elimination of m
symbol cost : 𝕃 Nat.nat → 𝕃 line → ℤ → ℤ → ℤ;
symbol cost1 : ℤ → 𝕃 Nat.nat → 𝕃 line → ℤ → ℤ → ℤ;
rule cost _ □ $i $j ↪ $i * $j
with cost $m (ln $p _ ⸬ $L) $i $j ↪ cost1 (coef $m $p) $m $L $i $j
with cost1 Z0 $m $L $i $j ↪ cost $m $L $i $j
with cost1 (Zpos _) $m $L $i $j ↪ cost $m $L ($i + Zpos H) $j
with cost1 (Zneg _) $m $L $i $j ↪ cost $m $L $i ($j + Zpos H);

// Monomial of minimal cost
symbol best : Poly → 𝕃 line → Mono;
symbol best1 : Mono → Mono → Mono;
rule best (pcons _ $m pnil) $L ↪ mn (cost $m $L Z0 Z0) $m
with best (pcons _ $m (pcons $k $n $p)) $L
  ↪ best1 (mn (cost $m $L Z0 Z0) $m) (best (pcons $k $n $p) $L)
with best1 (mn $i $m) (mn $j $n)
  ↪ if (isLe ($i ≐ $j)) [mono_] (mn $i $m) (mn $j $n);

// A line with the absolute value of the coefficient of the variable to
// eliminate
inductive CLine : TYPE ≔
| cl : ℙ → Line → CLine;
symbol cline : Set;
rule τ cline ↪ CLine;

// Combination of two lines where the variable has opposite signs
symbol toPos : ℤ → ℙ;
rule toPos Z0 ↪ H
with toPos (Zneg _) ↪ H
with toPos (Zpos $p) ↪ $p;
symbol comb_opp : ℤ → ℙ → Line → ℙ → Line → Line;
rule comb_opp (Zpos $g) $a $l1 $b $l2
  ↪ comb (toPos (quo (pdiv $b $g))) $l1 (toPos (quo (pdiv $a $g))) $l2;

symbol comb1 : ℙ → Line → 𝕃 cline → 𝕃 line → 𝕃 line;
rule comb1 _ _ □ $L ↪ $L
with comb1 $a $l (cl $b $l' ⸬ $N) $L
  ↪ comb_opp (gcd (Zpos $a) (Zpos $b)) $a $l $b $l' ⸬ comb1 $a $l $N $L;
symbol comb_all : 𝕃 cline → 𝕃 cline → 𝕃 line → 𝕃 line;
rule comb_all □ _ $L ↪ $L
with comb_all (cl $a $l ⸬ $P) $N $L ↪ comb1 $a $l $N (comb_all $P $N $L);

// split m L P N Z: P (resp. N, Z) are the lines where the coefficient of m
// is positive (resp. negative, null)
symbol split : 𝕃 Nat.nat → 𝕃 line → 𝕃 cline → 𝕃 cline → 𝕃 line → Res;
symbol split1 : ℤ → Line → 𝕃 Nat.nat → 𝕃 line → 𝕃 cline → 𝕃 cline → 𝕃 line → Res;
symbol fm1 : Mono → 𝕃 line → Res;
rule split _ □ $P $N $Z ↪ run (comb_all $P $N $Z)
with split $m (ln $p $c ⸬ $L) $P $N $Z
  ↪ split1 (coef $m $p) (ln $p $c) $m $L $P $N $Z
with split1 Z0 $l $m $L $P $N $Z ↪ split $m $L $P $N ($l ⸬ $Z)
with split1 (Zpos $k) $l $m $L $P $N $Z ↪ split $m $L (cl $k $l ⸬ $P) $N $Z
with split1 (Zneg $k) $l $m $L $P $N $Z ↪ split $m $L $P (cl $k $l ⸬ $N) $Z;
rule fm □ ↪ failed
with fm ($l ⸬ $L) ↪ fm1 (best (cols ($l ⸬ $L)) ($l ⸬ $L)) ($l ⸬ $L)
with fm1 (mn _ $m) $L ↪ split $m $L □ □ □;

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

opaque symbol hyp_le (x y : ℤ) (S : 𝕃 int) :
  π (x ≤ y) → π (Refute ((x - y) ⸬ S)) → π (Refute S) ≔
begin
  assume x y S h; refine refute_cons (x - y) S (le_≤0 x y h)
end;

opaque symbol hyp_lt (x y : ℤ) (S : 𝕃 int) :
  π (x < y) → π (Refute (((x - y) + 1) ⸬ S)) → π (Refute S) ≔
begin
  assume x y S h; refine refute_cons ((x - y) + 1) S (lt_≤0 x y h)
end;

opaque symbol hyp_ge (x y : ℤ) (S : 𝕃 int) :
  π (x ≥ y) → π (Refute ((y - x) ⸬ S)) → π (Refute S) ≔
begin
  assume x y S h; refine hyp_le y x S (∧ₑ₁ (≥_≤ x y) h)
end;

opaque symbol hyp_gt (x y : ℤ) (S : 𝕃 int) :
  π (x > y) → π (Refute (((y - x) + 1) ⸬ S)) → π (Refute S) ≔
begin
  assume x y S h; refine hyp_lt y x S (∧ₑ₂ (<_> y x) h)
end;

opaque symbol hyp_eq (x y : ℤ) (S : 𝕃 int) :
  π (x = y) → π (Refute ((x - y) ⸬ (y - x) ⸬ S)) → π (Refute S) ≔
begin
  assume x y S h h';
  refine hyp_le y x S (=_≤ y x (eq_sym h)) _;
  refine hyp_le x y ((y - x) ⸬ S) (=_≤ x y h) h'
end;

// A false comparison of constants reduces to ⊥
opaque symbol hyp_⊥ (S : 𝕃 int) : π ⊥ → π (Refute (1 ⸬ S)) → π (Refute S) ≔
begin
  assume S h; refine refute_cons 1 S (⊥ₑ h)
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

symbol lines : ℕ → 𝕃 absZ → 𝕃 line;
rule lines _ □ ↪ □
with lines $i ($e ⸬ $A) ↪ simp (ln (norm $e) (cHyp $i)) ⸬ lines ($i +1) $A;

symbol #refute_res : 𝕃 int → 𝕃 absZ → Res → Tactic;
rule #refute_res _ _ failed ↪ #fail
with #refute_res $E $A (found $c)
  ↪ #with_cert $c (λ c, #apply [prop] (refute_cert $E $A c) & #apply [prop] ⊤ᵢ);

symbol #refute_abs (E : 𝕃 int) (A : 𝕃 absZ) : Tactic ≔
  #refute_res E A (run (lines _0 A));
symbol #refute_env (S E : 𝕃 int) : Tactic ≔ #refute_abs E (reifyL E S);

symbol #refute_goal : Prop → Tactic;
rule #refute_goal ((@= (list int) $S _) ∧ _) ↪ #refute_env $S (envL $S □);

symbol #refute ≔ #with_goal #refute_goal;

// Hypotheses: #add h adds the constraint(s) of h to the goal Refute S

symbol #add_to : (𝕃 int → Tactic) → Prop → Tactic;
rule #add_to $t ((@= (list int) $S _) ∧ _) ↪ $t $S;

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
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_⊥ S $h)))
with #add_prop (istrue (isLe ($x ≐ $y))) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_le $x $y S $h)))
with #add_prop (istrue (isLt ($x ≐ $y))) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_lt $x $y S $h)))
with #add_prop (istrue (isGe ($x ≐ $y))) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_ge $x $y S $h)))
with #add_prop (istrue (isGt ($x ≐ $y))) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_gt $x $y S $h)))
with #add_prop (@= int $x $y) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_eq $x $y S $h)))
with #add_prop (@∀ (prf (istrue (isLe ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_gt $x $y S (¬_≤_> $x $y $h))))
with #add_prop (@∀ (prf (istrue (isLt ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_ge $x $y S (¬<_≥ $x $y $h))))
with #add_prop (@∀ (prf (istrue (isGe ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_lt $x $y S (¬_≥_< $x $y $h))))
with #add_prop (@∀ (prf (istrue (isGt ($x ≐ $y)))) (λ _, ⊥)) $h
  ↪ #with_goal (#add_to (λ S, #apply [prop] (hyp_le $x $y S (¬>_≤ $x $y $h))));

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
