import Navier.FreeSurfaceResponseCurl.Continuation.KickField
import Navier.FreeSurfaceResponseCurl.Continuation.StageState

/-! The graph difference is a full-period mean square of the last-stage height. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Projection
open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def resetGraph (p : Parameters) (a : StageState) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 (a.coefficients m heightRow))

def carriedGraph (p : Parameters) (a b : StageState) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 (carryCoefficients a b m heightRow))

def nativeHeightMse (b : StageState) : ℚ :=
  (∑ m, ∑ ph, (b.height m ph) ^ 2) / 2

private theorem carriedGraph_sub_resetGraph (p : Parameters) (a b : StageState) (x : Horizontal) :
    carriedGraph p a b x - resetGraph p a x =
      physicalHeight p (fun m => WithLp.toLp 2 (fun ph => inverseRootTwo * (b.height m ph : ℝ))) x := by
  simp only [carriedGraph, resetGraph, physicalHeight, bandHeight, height_apply,
    carryCoefficients, Pi.add_apply, Pi.smul_apply, smul_eq_mul, StageState.coefficients,
    StageState.coordinate_height, inverseRootTwo, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The rational graph norm uses all three frequencies, both phases, and the
area measure over a period in physical metres. -/
theorem nativeHeightMse_eq (p : Parameters) (a b : StageState) :
    (nativeHeightMse b : ℝ) =
      normalizedMean p (fun x => (carriedGraph p a b x - resetGraph p a x) ^ 2) := by
  simp_rw [carriedGraph_sub_resetGraph, pow_two]
  rw [physicalHeight_mean_pair]
  simp only [nativeHeightMse, Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_ofNat]
  rw [div_eq_inv_mul, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← pow_two, mul_pow, inverseRootTwo_sq, one_div]

theorem carriedGraph_eq_resetGraph_of_height_zero (p : Parameters) (a b : StageState) (zero : b.height = 0) :
    carriedGraph p a b = resetGraph p a := by
  funext x
  apply sub_eq_zero.mp
  simp [carriedGraph_sub_resetGraph, zero, physicalHeight, bandHeight, height_apply]

/-- A frozen convection kick changes the velocity stored in a stage, while the
stage height continues to give the free-surface graph. -/
def StageState.kick (state : StageState) (duration : ℚ) (rate : Rate) : StageState :=
  { state with velocity := state.velocity + durationRate duration rate }

@[simp] theorem resetGraph_kick (p : Parameters) (a : StageState) (dt : ℚ) (rate : Rate) :
    resetGraph p (a.kick dt rate) = resetGraph p a := rfl

@[simp] theorem carriedGraph_kick (p : Parameters) (a b : StageState) (dt : ℚ) (r s : Rate) :
    carriedGraph p (a.kick dt r) (b.kick dt s) = carriedGraph p a b := rfl

end
end Navier.FreeSurfaceResponseCurl.Continuation
