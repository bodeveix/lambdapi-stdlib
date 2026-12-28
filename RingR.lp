// Stdlib.List must be opened before Stdlib.ORing (see Stdlib.RingTactic)
require open Stdlib.List Stdlib.RingAbstraction;
require open Stdlib.Prop Stdlib.Set Stdlib.Bool Stdlib.FOL
             Stdlib.Eq Stdlib.ORing;
require Stdlib.Z as Int;
require Stdlib.Real as Re;

/* The axiomatic reals of Stdlib.Real as an instance of ORing.

   Stdlib.Real and Stdlib.Z are not opened: the notations + - * — ≤ < ≥ >
   used below are those of ORing, resolved by the typeclass mechanism to the
   operations of Stdlib.Real. The integers are embedded by Re.of_int. */

instance symbol ℝ_ORing : ORing Re.real ≔
  mk_ORing (Re.+) (Re.-) (Re.*) (Re.—) (Re.≤) (Re.<) Re._0 Re._1 Re.of_int
    Re.add_com Re.add_assoc Re.add_0_r Re.add_opp_r
    (λ x y, eq_refl (Re.- x y))
    Re.mul_com Re.mul_assoc Re.mul_1_r Re.mul_distr_l
    Re.le_reflexive (λ x y z, Re.add_le_mono_r z x y) (λ x y z, Re.lt_add_mono_r z x y)
    (eq_refl Re._0) (eq_refl Re._1) Re.of_int_add Re.of_int_mul
    Re.of_int_le Re.of_int_lt;

// The generic operations compute to those of Stdlib.Real

assert (x y : τ Re.real) ⊢ x + y ≡ Re.+ x y;
assert (x y : τ Re.real) ⊢ x - y ≡ Re.+ x (Re.— y);
assert (x y : τ Re.real) ⊢ x ≤ y ≡ Re.≤ x y;
assert (x y : τ Re.real) ⊢ x < y ≡ Re.< x y;
assert ⊢ @ofZ Re.real ℝ_ORing 3 ≡ Re.+ (Re.+ Re._1 Re._1) Re._1;

/* Reification (the generic versions, in Stdlib.RingTactic, call these ones).

   The rules are on the operations of Stdlib.Real, to which those of ORing
   reduce on this instance. There is no rule for the subtraction, since
   x - y is defined as x + — y. */

// env e E: E extended with the subexpressions of e to abstract
sequential symbol env : τ Re.real → 𝕃 Re.real → 𝕃 Re.real;
rule env (Re.+ $e1 $e2) $E ↪ env $e1 (env $e2 $E)
with env (Re.* $e1 $e2) $E ↪ env $e1 (env $e2 $E)
with env (Re.— $e) $E ↪ env $e $E
with env Re._0 $E ↪ $E
with env Re._1 $E ↪ $E
with env (Re.of_int _) $E ↪ $E
with env $x $E ↪ add_env $x $E;

// ⇑ E e: the abstract expression of e in the environment E
sequential symbol ⇑ : 𝕃 Re.real → τ Re.real → AbsZ;
rule ⇑ $E (Re.+ $e1 $e2) ↪ AbsAdd (⇑ $E $e1) (⇑ $E $e2)
with ⇑ $E (Re.* $e1 $e2) ↪ AbsMul (⇑ $E $e1) (⇑ $E $e2)
with ⇑ $E (Re.— $e) ↪ AbsOpp (⇑ $E $e)
with ⇑ _ Re._0 ↪ AbsZero
with ⇑ _ Re._1 ↪ AbsOne
with ⇑ _ (Re.of_int $k) ↪ AbsCst $k
with ⇑ $E $x ↪ AbsVar (get_idx $x $E);
