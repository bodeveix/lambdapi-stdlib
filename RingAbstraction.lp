require open Stdlib.Prop Stdlib.Set Stdlib.Nat Stdlib.List;
require Stdlib.Z as Z;

inductive AbsZ : TYPE ≔
| AbsAdd: AbsZ → AbsZ → AbsZ
| AbsSub: AbsZ → AbsZ → AbsZ
| AbsOpp: AbsZ → AbsZ
| AbsMul: AbsZ → AbsZ → AbsZ
| AbsVar: ℕ → AbsZ     // abstracted expression (variable)
| AbsCst: Z.ℤ → AbsZ   // constant ofZ k
| AbsZero: AbsZ          // zero of the ring
| AbsOne: AbsZ;          // unit of the ring

symbol absZ : Set;
rule τ absZ ↪ AbsZ;

/* Environments, used by the reification functions env and ⇑ of Stdlib.RingZ,
   Stdlib.RingQ, Stdlib.RingR and Stdlib.RingTactic: the list of the
   abstracted expressions, the i-th one being represented by AbsVar i. */

// add_env x E: E with x added at the end, unless x already is in E
sequential symbol add_env[R] : τ R → 𝕃 R → 𝕃 R;
rule add_env $x □ ↪ $x ⸬ □
with add_env $x ($x ⸬ $E) ↪ $x ⸬ $E
with add_env $x ($y ⸬ $E) ↪ $y ⸬ add_env $x $E;

// get_idx x E: index of x in E
sequential symbol get_idx[R] : τ R → 𝕃 R → ℕ;
rule get_idx $x □ ↪ _0
with get_idx $x ($x ⸬ _) ↪ _0
with get_idx $x ($y ⸬ $E) ↪ get_idx $x $E +1;
