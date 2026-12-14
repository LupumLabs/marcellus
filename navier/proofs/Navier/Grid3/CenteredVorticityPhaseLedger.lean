import Navier.Grid3.CenteredMomentumTransport
import Navier.Grid3.VorticityPhaseLedger

/-! Signed mean enstrophy rates for spatially centered, backward-Euler transport. -/

namespace Navier.Grid3.CenteredVorticityPhaseLedger

open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable
open VorticityPhaseLedger (backwardEulerRate backward_euler_balance curlField
  curlField_gradient_zero diffusionRate meanEnstrophy meanPair midpoint_polarization
  reconstructedResidual)
open Navier.Semantics.TransientStokes (dot dot_self_nonnegative dot_sub)
open scoped NNReal

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

structure EnstrophyRates where
  change : ℝ
  advection : ℝ
  diffusion : ℝ
  backwardEuler : ℝ
  force : ℝ
  residual : ℝ
  defect : ℝ

/-- The endpoint supplies the curl for every work pairing. Midpoint polarization
is used only for the endpoint change. -/
def phaseRatesWithConvection (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (previous committed external residual convection : Faces grid → ℝ) : EnstrophyRates :=
  let κ := curlField grid admitted spacing
  let w₀ := κ previous
  let w₁ := κ committed
  let change := meanPair grid ((1 / 2 : ℝ) • (w₀ + w₁)) (w₁ - w₀) / dt
  let advection := -meanPair grid w₁ (κ convection)
  let diffusion := diffusionRate grid admitted rate w₁
  let backwardEuler := backwardEulerRate grid dt w₀ w₁
  let force := meanPair grid w₁ (κ external)
  let residual := meanPair grid w₁ (κ residual)
  ⟨change, advection, diffusion, backwardEuler, force, residual,
    change - advection - diffusion - backwardEuler - force - residual⟩

def phaseRates (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (previous committed external residual : Faces grid → ℝ) : EnstrophyRates :=
  phaseRatesWithConvection grid admitted spacing rate dt previous committed external residual
    (CenteredMomentumTransport.transport grid admitted spacing committed)

theorem phase_change (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (previous committed external residual : Faces grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous committed external residual).change =
      (meanEnstrophy grid (curlField grid admitted spacing committed) -
        meanEnstrophy grid (curlField grid admitted spacing previous)) / dt := by
  simp only [phaseRates, phaseRatesWithConvection, midpoint_polarization]

/-- Exact centered convection remains in the original-state residual after
the centered curl annihilates the exact periodic pressure gradient. -/
theorem curl_residual (spacing rate : Axis3 → ℝ≥0) (dt : ℝ)
    (previous committed external : Faces grid → ℝ) (pressure : Cells grid → ℝ) :
    curlField grid admitted spacing
        (CenteredMomentumTransport.residual grid admitted spacing rate dt previous committed external pressure) =
      curlField grid admitted spacing (reconstructedResidual grid admitted rate dt previous committed
        (external - CenteredMomentumTransport.transport grid admitted spacing committed)) := by
  have split :
      CenteredMomentumTransport.residual grid admitted spacing rate dt previous committed external pressure =
        reconstructedResidual grid admitted rate dt previous committed
          (external - CenteredMomentumTransport.transport grid admitted spacing committed) +
        (FaceTable.model grid admitted spacing).gradient pressure := by
    funext face
    simp only [CenteredMomentumTransport.residual, reconstructedResidual, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [split, map_add, curlField_gradient_zero, add_zero]

/-- Closure is signed work against the gap between the exact original-state
residual and the supplied residual. -/
theorem phase_defect (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : dt ≠ 0)
    (previous committed external residual : Faces grid → ℝ) (pressure : Cells grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous committed external residual).defect =
      meanPair grid (curlField grid admitted spacing committed)
        (curlField grid admitted spacing
          (CenteredMomentumTransport.residual grid admitted spacing rate dt previous committed external pressure -
            residual)) := by
  have balance := backward_euler_balance grid admitted spacing rate dt time previous committed
    (external - CenteredMomentumTransport.transport grid admitted spacing committed)
  simp only [phaseRates, phaseRatesWithConvection]
  rw [midpoint_polarization]
  simp only [map_sub, curl_residual, meanPair, dot_sub, sub_div]
  simp only [map_sub, meanPair, dot_sub, sub_div] at balance
  linear_combination balance

/-- Re-evaluating the centered convection with different arithmetic changes the
signed defect by the work against that convection gap. -/
theorem phase_defect_convection_gap (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : dt ≠ 0)
    (previous committed external residual convection : Faces grid → ℝ) (pressure : Cells grid → ℝ) :
    (phaseRatesWithConvection grid admitted spacing rate dt previous committed external residual convection).defect =
      meanPair grid (curlField grid admitted spacing committed)
        (curlField grid admitted spacing
          (CenteredMomentumTransport.residual grid admitted spacing rate dt previous committed external pressure -
            residual)) +
      meanPair grid (curlField grid admitted spacing committed)
        (curlField grid admitted spacing
          (convection - CenteredMomentumTransport.transport grid admitted spacing committed)) := by
  rw [← phase_defect grid admitted spacing rate dt time previous committed external residual pressure]
  simp only [phaseRates, phaseRatesWithConvection, map_sub, meanPair, dot_sub, sub_div]
  ring

theorem reconstructed_defect_zero (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : dt ≠ 0)
    (previous committed external : Faces grid → ℝ) (pressure : Cells grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous committed external
      (CenteredMomentumTransport.residual grid admitted spacing rate dt previous committed external pressure)).defect =
      0 := by
  rw [phase_defect grid admitted spacing rate dt time _ _ _ _ pressure]
  simp [meanPair, dot]

theorem losses_nonpositive (spacing rate : Axis3 → ℝ≥0) (dt : ℝ) (time : 0 < dt)
    (previous committed external residual : Faces grid → ℝ) :
    (phaseRates grid admitted spacing rate dt previous committed external residual).diffusion ≤ 0 ∧
    (phaseRates grid admitted spacing rate dt previous committed external residual).backwardEuler ≤ 0 := by
  refine ⟨?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Viscosity.dissipation_nonnegative grid admitted rate _)) (Nat.cast_nonneg _)
  · exact neg_nonpos.mpr (div_nonneg
      (div_nonneg (div_nonneg (dot_self_nonnegative _) (by norm_num)) (Nat.cast_nonneg _)) time.le)

end

end Navier.Grid3.CenteredVorticityPhaseLedger
