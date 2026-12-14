import Navier.Spatial.Geometry
import Navier.Transport.Flow

/-! Nominal physical exposures use exact geometry and physical parameters. -/

namespace Navier.Spatial

open scoped NNReal
open Transport

noncomputable section

variable {domain : Domain}

def Grid.nominalExposure (grid : Grid domain) (diffusion : ℝ≥0) (velocity : ℝ)
    (duration : ℝ≥0) : Exposure where
  right := .mk ((duration : ℝ) * ((diffusion : ℝ) / grid.spacing ^ 2 + max velocity 0 / grid.spacing))
    (mul_nonneg duration.property (add_nonneg (div_nonneg diffusion.property (sq_nonneg _))
      (div_nonneg (le_max_right _ _) grid.spacing_positive.le)))
  left := .mk ((duration : ℝ) * ((diffusion : ℝ) / grid.spacing ^ 2 + max (-velocity) 0 / grid.spacing))
    (mul_nonneg duration.property (add_nonneg (div_nonneg diffusion.property (sq_nonneg _))
      (div_nonneg (le_max_right _ _) grid.spacing_positive.le)))

def Grid.drift (grid : Grid domain) (exposure : Exposure) : ℝ :=
  grid.spacing * ((exposure.right : ℝ) - exposure.left)

def Grid.variance (grid : Grid domain) (exposure : Exposure) : ℝ≥0 :=
  .mk (grid.spacing ^ 2 * ((exposure.right : ℝ) + exposure.left))
    (mul_nonneg (sq_nonneg _) (add_nonneg exposure.right.property exposure.left.property))

theorem Grid.nominal_drift (grid : Grid domain) (diffusion : ℝ≥0) (velocity : ℝ)
    (duration : ℝ≥0) :
    grid.drift (grid.nominalExposure diffusion velocity duration) = velocity * duration := by
  have split : max velocity 0 - max (-velocity) 0 = velocity := by
    rcases le_total 0 velocity with positive | negative
    · simp [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive)]
    · simp [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative)]
  simp only [drift, nominalExposure, NNReal.coe_mk]
  conv_rhs => rw [← split]
  field_simp [grid.spacing_positive.ne']
  ring

theorem Grid.nominal_variance (grid : Grid domain) (diffusion : ℝ≥0) (velocity : ℝ)
    (duration : ℝ≥0) :
    (grid.variance (grid.nominalExposure diffusion velocity duration) : ℝ) =
      2 * diffusion * duration + grid.spacing * |velocity| * duration := by
  have split : max velocity 0 + max (-velocity) 0 = |velocity| := by
    rcases le_total 0 velocity with positive | negative
    · simp [max_eq_left positive, max_eq_right (neg_nonpos.mpr positive), abs_of_nonneg positive]
    · simp [max_eq_right negative, max_eq_left (neg_nonneg.mpr negative), abs_of_nonpos negative]
  simp only [variance, nominalExposure, NNReal.coe_mk]
  rw [← split]
  field_simp [grid.spacing_positive.ne']
  ring

theorem Grid.nominal_add (grid : Grid domain) (diffusion : ℝ≥0) (velocity : ℝ)
    (first second : ℝ≥0) :
    grid.nominalExposure diffusion velocity (first + second) =
      (grid.nominalExposure diffusion velocity first).add (grid.nominalExposure diffusion velocity second) := by
  unfold nominalExposure Exposure.add
  congr 1 <;> apply NNReal.coe_injective <;> simp only [NNReal.coe_add, NNReal.coe_mk] <;> ring

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.nominalExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.nominalExposure


/-- info: 'Navier.Spatial.Grid.drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.drift


/-- info: 'Navier.Spatial.Grid.variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.variance


/-- info: 'Navier.Spatial.Grid.nominal_drift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.nominal_drift


/-- info: 'Navier.Spatial.Grid.nominal_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.nominal_variance


/-- info: 'Navier.Spatial.Grid.nominal_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.nominal_add
