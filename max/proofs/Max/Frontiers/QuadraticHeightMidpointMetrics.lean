import Max.Frontiers.QuadraticHeightMidpointGeometry

/-! Full-parent volume energy for the quadratic reference-height field. -/

namespace Max.QuadraticHeightMidpointMetrics

open Matrix MeasureTheory Max.MixedPairing Max.MaskedPairing
open Max.IndependentSlabGeometry (Point fieldSlope fiberCell integral_fiberCell_xz)
open Max.NearTangentSlabGeometry (fieldChart fieldDomain integral_field_parent)
open Max.HeightDependentSlabGeometry (integral_monomials)
open Max.QuadraticHeightMidpointGeometry (field field_chart)

set_option autoImplicit false

noncomputable section

def volumeMetric : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1 / 3; -1 / 3, 167 / 150]

theorem volume_metric_eq (e : Fin 2 → ℝ) :
    energy volumeMetric e = 2 * (e 0)^2 - (2 / 3) * e 0 * e 1 + (167 / 150) * (e 1)^2 := by
  simp [volumeMetric, mixed, dotProduct, mulVec, Fin.sum_univ_two]
  ring

private def fieldDensity (e : Fin 2 → ℝ) (x t : ℝ) : ℝ :=
  (e 0 - fieldSlope x * (e 1 * t ^ 2))^2 + (e 1 * t ^ 2)^2

private theorem field_chart_norm_sq (e : Fin 2 → ℝ) (p : Point) :
    ‖field e (fieldChart p)‖^2 = fieldDensity e p.1 p.2.2 := by
  rw [field_chart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [fieldDensity, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem integral_field_fiber (e : Fin 2 → ℝ) (x : ℝ) :
    (∫ t in (0 : ℝ)..1, fieldDensity e x t) =
      (e 0)^2 - (2 / 3) * e 0 * e 1 * fieldSlope x + (e 1)^2 * ((fieldSlope x)^2 + 1) / 5 := by
  let coeff : Fin 3 → ℝ :=
    ![(e 0)^2, -2 * e 0 * e 1 * fieldSlope x, (e 1)^2 * ((fieldSlope x)^2 + 1)]
  let degree : Fin 3 → ℕ := ![0, 2, 4]
  have polynomial (t : ℝ) : fieldDensity e x t = ∑ k : Fin 3, coeff k * t ^ degree k := by
    norm_num [fieldDensity, coeff, degree, Fin.sum_univ_succ]
    ring
  simp_rw [polynomial]
  rw [integral_monomials]
  norm_num [coeff, degree, Fin.sum_univ_succ]
  ring

private theorem integral_field_profile (e : Fin 2 → ℝ) :
    (∫ x in (-1 : ℝ)..1,
      (e 0)^2 - (2 / 3) * e 0 * e 1 * fieldSlope x + (e 1)^2 * ((fieldSlope x)^2 + 1) / 5) =
      2 * (e 0)^2 - (2 / 3) * e 0 * e 1 + (167 / 150) * (e 1)^2 := by
  let coeff : Fin 5 → ℝ :=
    ![(e 0)^2 + (e 1)^2 / 5, -(4 / 3) * e 0 * e 1, -(e 0 * e 1) + (4 / 5) * (e 1)^2,
      (6 / 5) * (e 1)^2, (9 / 20) * (e 1)^2]
  let degree : Fin 5 → ℕ := ![0, 1, 2, 3, 4]
  have polynomial (x : ℝ) :
      (e 0)^2 - (2 / 3) * e 0 * e 1 * fieldSlope x + (e 1)^2 * ((fieldSlope x)^2 + 1) / 5 =
        ∑ k : Fin 5, coeff k * x ^ degree k := by
    norm_num [fieldSlope, coeff, degree, Fin.sum_univ_succ]
    ring
  simp_rw [polynomial]
  rw [integral_monomials]
  norm_num [coeff, degree, Fin.sum_univ_succ]
  ring

/-- Integrate the transported norm on the reference cell of the unit-determinant chart. -/
theorem volume_metric_physical (e : Fin 2 → ℝ) :
    energy volumeMetric e = volumeEnergy (volume.restrict fieldDomain) (field e) := by
  rw [volumeEnergy, integral_field_parent]
  simp_rw [field_chart_norm_sq]
  change energy volumeMetric e = ∫ p in fiberCell (-1) 1 (fun _ => 0) (fun _ => 1),
    fieldDensity e p.1 p.2.2
  have continuous : Continuous (fun p : ℝ × ℝ => fieldDensity e p.1 p.2) := by
    unfold fieldDensity fieldSlope
    fun_prop
  rw [integral_fiberCell_xz (-1) 1 continuous_const continuous_const continuous (by norm_num)
    (fun _ _ => by norm_num)]
  simp_rw [integral_field_fiber, integral_field_profile]
  exact volume_metric_eq e

theorem volume_metric_ge_sq (e : Fin 2 → ℝ) :
    (e 0)^2 + (e 1)^2 ≤ energy volumeMetric e := by
  rw [volume_metric_eq]
  apply sub_nonneg.mp
  have slack : (2 * (e 0)^2 - (2 / 3) * e 0 * e 1 + (167 / 150) * (e 1)^2) -
      ((e 0)^2 + (e 1)^2) = (e 0 - e 1 / 3)^2 + (e 1)^2 / 450 := by ring
  rw [slack]
  positivity

end

end Max.QuadraticHeightMidpointMetrics

/-- info: 'Max.QuadraticHeightMidpointMetrics.volume_metric_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointMetrics.volume_metric_physical

/-- info: 'Max.QuadraticHeightMidpointMetrics.volume_metric_ge_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightMidpointMetrics.volume_metric_ge_sq
