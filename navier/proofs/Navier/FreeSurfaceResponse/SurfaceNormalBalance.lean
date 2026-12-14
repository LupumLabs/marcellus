import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Conditional surface-normal balance for one Fourier mode and real phase.

The weak boundary balance and the physical height-energy premise concern the
same load, side, parameters and reference. This module constructs no continuum
envelope. In particular, a finite residual certificate is not such a premise.
-/

namespace Navier.FreeSurfaceResponse.SurfaceNormalBalance

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The balance-centered stress uses the actual load and reference height. -/
def center (normal restoring referenceHeight : ℝ) : ℝ :=
  normal - restoring * referenceHeight

/-- The signed normal defect; the diagnostic traction residual has its opposite sign. -/
def defect (normal restoring referenceHeight referenceStress : ℝ) : ℝ :=
  center normal restoring referenceHeight - referenceStress

theorem diagnostic_sign (normal restoring referenceHeight referenceStress : ℝ) :
    referenceStress + restoring * referenceHeight - normal =
      -defect normal restoring referenceHeight referenceStress := by
  simp only [defect, center]
  ring

/-- Only the weak surface balance is needed; separate pressure and slope traces
are not premises. All four terms belong to the same modal/phase coefficient. -/
theorem error_identity (normal restoring height referenceHeight stress referenceStress : ℝ)
    (boundaryBalance : stress = normal - restoring * height) :
    stress - referenceStress =
      defect normal restoring referenceHeight referenceStress -
        restoring * (height - referenceHeight) := by
  rw [boundaryBalance]
  simp only [defect, center]
  ring

theorem height_traction_bound (restoring height referenceHeight errorRoot : ℝ)
    (restoringPositive : 0 < restoring) (rootNonnegative : 0 ≤ errorRoot)
    (heightEnergy : restoring * (height - referenceHeight) ^ 2 / 2 ≤ errorRoot ^ 2) :
    |restoring * (height - referenceHeight)| ≤ Real.sqrt (2 * restoring) * errorRoot := by
  have twiceNonnegative : 0 ≤ 2 * restoring := by positivity
  have multiplied := mul_le_mul_of_nonneg_left heightEnergy twiceNonnegative
  have squareBound : (restoring * (height - referenceHeight)) ^ 2 ≤
      (Real.sqrt (2 * restoring) * errorRoot) ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt twiceNonnegative]
    nlinarith
  exact abs_le_of_sq_le_sq squareBound (mul_nonneg (Real.sqrt_nonneg _) rootNonnegative)

/-- A conditional continuum surface-stress enclosure at the balance center.
`heightEnergy` is the physical error-energy premise, not an arbitrary radius. -/
theorem balance_center_bound
    (normal restoring height referenceHeight stress errorRoot : ℝ)
    (boundaryBalance : stress = normal - restoring * height)
    (restoringPositive : 0 < restoring) (rootNonnegative : 0 ≤ errorRoot)
    (heightEnergy : restoring * (height - referenceHeight) ^ 2 / 2 ≤ errorRoot ^ 2) :
    |stress - center normal restoring referenceHeight| ≤
      Real.sqrt (2 * restoring) * errorRoot := by
  have identity : stress - center normal restoring referenceHeight =
      -(restoring * (height - referenceHeight)) := by
    rw [boundaryBalance]
    simp only [center]
    ring
  rw [identity, abs_neg]
  exact height_traction_bound restoring height referenceHeight errorRoot
    restoringPositive rootNonnegative heightEnergy

/-- The current bulk-reference center pays the signed normal defect as well.
This theorem supplies no point-pressure or interior-stress conclusion. -/
theorem bulk_reference_bound
    (normal restoring height referenceHeight stress referenceStress errorRoot : ℝ)
    (boundaryBalance : stress = normal - restoring * height)
    (restoringPositive : 0 < restoring) (rootNonnegative : 0 ≤ errorRoot)
    (heightEnergy : restoring * (height - referenceHeight) ^ 2 / 2 ≤ errorRoot ^ 2) :
    |stress - referenceStress| ≤
      |defect normal restoring referenceHeight referenceStress| +
        Real.sqrt (2 * restoring) * errorRoot := by
  rw [error_identity normal restoring height referenceHeight stress referenceStress boundaryBalance]
  exact (abs_sub _ _).trans (add_le_add le_rfl
    (height_traction_bound restoring height referenceHeight errorRoot
      restoringPositive rootNonnegative heightEnergy))

end
end Navier.FreeSurfaceResponse.SurfaceNormalBalance
