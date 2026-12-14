import Mhd.Bridges.RankOneKypWideLimbs
import Mhd.Bridges.WideWitnessReplay

/-! End-to-end soundness of the extracted denominator-clearing witness checker. -/

namespace Mhd.RankOneKypWideWitnessBridge

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.RankOneKypWideWitness.grid_witness.kernel
open Mhd.Generated.RankOneKypWideWitness.wide_witness.kernel
open RankOneKypWitness RankOneKypWideWitness RankOneKypWideLimbs

private theorem on_success {α : Type} {m : Result α} {out : α} {post : α → Prop}
    (h : m = ok out) (hs : spec m post) : post out := by
  simpa only [h, spec_ok] using hs

private noncomputable def signedValues : Arithmetic where
  val x := (value x : ℝ)
  from_i128 {a z} h := by exact_mod_cast on_success h (from_i128_spec a)
  neg {a z} h := by exact_mod_cast on_success h (neg_spec a)
  add {a b z} h := by exact_mod_cast (on_success h (add_spec a b)) z rfl
  sub {a b z} h := by exact_mod_cast (on_success h (sub_spec a b)) z rfl
  mul {a b z} h := by exact_mod_cast (on_success h (mul_spec a b)) z rfl
  positive {a} h := by
    have hp : 0 < value a := of_decide_eq_true (on_success h (positive_spec a)).symm
    exact_mod_cast hp

/-- Acceptance of the generated Rust checker proves strict normalized feasibility. In
particular both endpoint pencils, at the input W and its exact product with ρ, stay
positive definite after subtracting the claimed positive margin times the identity. -/
theorem verify_witness_sound {w : Witness} (h : verify_witness w = ok (.Ok ())) :
    StrictFeasible (storageValue w) ((w.a_num.val : ℝ) / w.skew_den.val)
      ((w.b_num.val : ℝ) / w.skew_den.val) (ratioValue w.w) (ratioValue w.rho)
      (ratioValue w.t) (ratioValue w.margin) :=
  replay_strict signedValues h

end Mhd.RankOneKypWideWitnessBridge
