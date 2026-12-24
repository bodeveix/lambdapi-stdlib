require open Stdlib.Prop Stdlib.Set Stdlib.Bool Stdlib.FOL
             Stdlib.Eq Stdlib.Comp Stdlib.ORing;
require Stdlib.Z as Int;
require Stdlib.Q as Q;
require Stdlib.Pos as Pos;

/* The rationals of Stdlib.Q as an instance of ORing.

   Stdlib.Q and Stdlib.Z are not opened: the notations + - * — ≤ < ≥ >
   used below are those of ORing, resolved by the typeclass mechanism to the
   operations of Stdlib.Q. The type of the rationals must be written
   τ Q.rat, and not Q.ℚ (defined as τ rat), for the instance to be found. */

instance symbol ℚ_ORing : ORing Q.rat ≔
  mk_ORing (λ x y, Q.+ x y) (λ x y, Q.- x y) (λ x y, Q.* x y)
    (λ x, Q.— x) (λ x y, Q.≤ x y) (λ x y, Q.< x y) Q.0⫽1 Q.1⫽1 (λ k, Q.inj_z k)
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
