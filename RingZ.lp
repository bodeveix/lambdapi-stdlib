// Stdlib.List must be opened before Stdlib.ORing (see Stdlib.RingTactic)
require open Stdlib.List Stdlib.RingAbstraction;
require open Stdlib.Prop Stdlib.Set Stdlib.Bool Stdlib.FOL
             Stdlib.Eq Stdlib.Comp Stdlib.ORing;
require Stdlib.Z as Int;

/* The integers of Stdlib.Z as an instance of ORing.

   Stdlib.Z is not opened: the notations + - * — ≤ < ≥ > used below are
   those of ORing, resolved by the typeclass mechanism to the operations of
   Stdlib.Z. */

instance symbol ℤ_ORing : ORing Int.int ≔
  mk_ORing (Int.+) (Int.-) (Int.*) (Int.—) (Int.≤) (Int.<) 0 1 (λ k, k)
    Int.+_com Int.+_assoc Int.+Z0 Int.-_same
    (λ x y, eq_refl (Int.- x y))
    Int.*_com Int.*_assoc Int.*_neutral Int.*_distr_l
    Int.≤_refl Int.≤_compat_add Int.<_compat_add
    (eq_refl 0) (eq_refl 1)
    (λ a b, eq_refl (Int.+ a b)) (λ a b, eq_refl (Int.* a b))
    (λ k h, h) (λ k h, h);

/* Reification (the generic versions, in Stdlib.RingTactic, call these ones).

   The rules are on the operations of Stdlib.Z, to which those of ORing
   reduce on this instance. There is no rule for the subtraction, since
   x - y is defined as x + — y. */

// env e E: E extended with the subexpressions of e to abstract
sequential symbol env : τ Int.int → 𝕃 Int.int → 𝕃 Int.int;
rule env (Int.+ $e1 $e2) $E ↪ env $e1 (env $e2 $E)
with env (Int.* $e1 $e2) $E ↪ env $e1 (env $e2 $E)
with env (Int.— $e) $E ↪ env $e $E
with env Int.Z0 $E ↪ $E
with env (Int.Zpos _) $E ↪ $E
with env (Int.Zneg _) $E ↪ $E
with env $x $E ↪ add_env [Int.int] $x $E;

// ⇑ E e: the abstract expression of e in the environment E
sequential symbol ⇑ : 𝕃 Int.int → τ Int.int → AbsZ;
rule ⇑ $E (Int.+ $e1 $e2) ↪ AbsAdd (⇑ $E $e1) (⇑ $E $e2)
with ⇑ $E (Int.* $e1 $e2) ↪ AbsMul (⇑ $E $e1) (⇑ $E $e2)
with ⇑ $E (Int.— $e) ↪ AbsOpp (⇑ $E $e)
with ⇑ _ Int.Z0 ↪ AbsZero
with ⇑ _ (Int.Zpos $p) ↪ AbsCst (Int.Zpos $p)
with ⇑ _ (Int.Zneg $p) ↪ AbsCst (Int.Zneg $p)
with ⇑ $E $x ↪ AbsVar (get_idx $x $E);
