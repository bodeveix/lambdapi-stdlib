// Stdlib.List must be opened before Stdlib.ORing (see Stdlib.oring_norm)
require open Stdlib.List Stdlib.RingAbstraction;
require open Stdlib.Prop Stdlib.Set Stdlib.Bool Stdlib.FOL
             Stdlib.Eq Stdlib.Comp Stdlib.ORing;
require Stdlib.Z as Int;
require Stdlib.Q as Q;
require Stdlib.Pos as Pos;
require open Stdlib.Prod Stdlib.Quotient;

/* The rationals of Stdlib.Q as an instance of ORing.

   Stdlib.Q and Stdlib.Z are not opened: the notations + - * — ≤ < ≥ >
   used below are those of ORing, resolved by the typeclass mechanism to the
   operations of Stdlib.Q. The type of the rationals must be written
   τ Q.rat, and not Q.ℚ (defined as τ rat), for the instance to be found. */

instance symbol ℚ_ORing : ORing Q.rat ≔
  mk_ORing (Q.+) (Q.-) (Q.*) (Q.—) (Q.≤) (Q.<) Q.0⫽1 Q.1⫽1 (Q.inj_z)
    Q.+_com Q.+_assoc Q.+_neutral_r Q.+_opp_r
    (λ x y, eq_refl (Q.- x y))
    Q.*_com Q.*_assoc Q.*_neutral_r Q.distr*+
    Q.≤_refl Q.≤_compat_add Q.<_compat_add
    (eq_refl Q.0⫽1) (eq_refl Q.1⫽1) Q.inj_z_add Q.inj_z_mul Q.inj_z_≤ Q.inj_z_<;

// The generic operations compute to those of Stdlib.Q

assert (x y : τ Q.rat) ⊢ x + y ≡ Q.+ x y;
assert (x y : τ Q.rat) ⊢ x - y ≡ Q.+ x (Q.— y);
assert (x y : τ Q.rat) ⊢ x ≤ y ≡ Q.≤ x y;
assert (k : Int.ℤ) ⊢ @ofZ Q.rat ℚ_ORing k ≡ Q.inj_z k;

// a half, and a comparison of constants that computes
symbol half : τ Q.rat ≔ Q./ 1 (Pos.O Pos.H);
assert ⊢ half + half ≡ Q./ 4 (Pos.O (Pos.O Pos.H));
assert ⊢ zero < half ≡ ⊤;

// From now on, half is not unfolded: otherwise, oring would compute products
// like ofZ 3 * half and abstract the results as unrelated variables.
opaque half;

/* Reification (the generic versions, in Stdlib.oring_norm, call these ones).

   The rules are on the operations of Stdlib.Q, to which those of ORing
   reduce on this instance. There is no rule for the subtraction, since
   x - y is defined as x + — y. The integer constants
   (zero, one, ofZ k) reduce to the class of k ‚ 1; the other fractions
   are abstracted. */

// env e E: E extended with the subexpressions of e to abstract
sequential symbol env : τ Q.rat → 𝕃 Q.rat → 𝕃 Q.rat;
rule env (Q.+ $e1 $e2) $E ↪ env $e1 (env $e2 $E)
with env (Q.* $e1 $e2) $E ↪ env $e1 (env $e2 $E)
with env (Q.— $e) $E ↪ env $e $E
with env (cl ($k ‚ Pos.H)) $E ↪ $E
with env $x $E ↪ add_env $x $E;

// ⇑ E e: the abstract expression of e in the environment E
sequential symbol ⇑ : 𝕃 Q.rat → τ Q.rat → AbsZ;
rule ⇑ $E (Q.+ $e1 $e2) ↪ AbsAdd (⇑ $E $e1) (⇑ $E $e2)
with ⇑ $E (Q.* $e1 $e2) ↪ AbsMul (⇑ $E $e1) (⇑ $E $e2)
with ⇑ $E (Q.— $e) ↪ AbsOpp (⇑ $E $e)
with ⇑ _ (cl ($k ‚ Pos.H)) ↪ AbsCst $k
with ⇑ $E $x ↪ AbsVar (get_idx $x $E);
