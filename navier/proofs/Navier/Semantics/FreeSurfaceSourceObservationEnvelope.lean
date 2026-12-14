import Navier.Semantics.FreeSurfaceSourceSpatialObservation

/-! Finite-shutter accuracy, preserving original normalization and missing mass.
This is an accuracy contract for the admitted primary mode, not a class gain. -/

namespace Navier.Semantics.FreeSurfaceSourceObservationEnvelope

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfacePhysical
  FreeSurfaceSourceHeightExposure FreeSurfaceSourceSpatialObservation
  FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem heightScale_ge_one (p : FreeSurfaceHilbert.Point) :
    1 ≤ FreeSurfaceStateSpace.heightScale p := by
  have lower := (kappa_bounds p.2).1
  have square := FreeSurfaceStateSpace.heightScale_sq p
  have nonnegative := (FreeSurfaceStateSpace.heightScale_pos p).le
  norm_num [FreeSurfacePhysical.lower] at lower
  nlinarith

theorem physicalHeight_error_le_state (p : FreeSurfaceHilbert.Point)
    (x y : FreeSurfaceStateSpace.X p) :
    ‖FreeSurfaceStateSpace.physicalHeight p x - FreeSurfaceStateSpace.physicalHeight p y‖ ≤ ‖x - y‖ := by
  exact (height_difference_norm_le p x y).trans
    (div_le_self (norm_nonneg _) (heightScale_ge_one p))

theorem rectangle_mean_abs_le (r : Rectangle) (f : Horizontal → ℝ) (B : ℝ)
    (bounded : ∀ x, |f x| ≤ B) : |r.mean f| ≤ B := by
  have widths (i : Fin 2) : 0 < r.upper i - r.lower i := sub_pos.mpr (r.positive i)
  have inner (u : ℝ) :
      |(r.upper 1 - r.lower 1)⁻¹ * ∫ v in r.lower 1..r.upper 1, f ![u, v]| ≤ B := by
    have estimate := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := r.lower 1) (b := r.upper 1) (f := fun v => f ![u, v])
      (fun v _ => by simpa only [Real.norm_eq_abs] using bounded ![u, v])
    rw [abs_of_pos (widths 1)] at estimate
    rw [abs_mul, abs_of_pos (inv_pos.2 (widths 1))]
    have scaled := mul_le_mul_of_nonneg_left estimate (inv_nonneg.2 (widths 1).le)
    have cancel : (r.upper 1 - r.lower 1)⁻¹ * (B * (r.upper 1 - r.lower 1)) = B := by
      field_simp [(widths 1).ne']
    simpa only [Real.norm_eq_abs, cancel] using scaled
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := r.lower 0) (b := r.upper 0)
    (f := fun u => (r.upper 1 - r.lower 1)⁻¹ * ∫ v in r.lower 1..r.upper 1, f ![u, v])
    (fun u _ => by simpa only [Real.norm_eq_abs] using inner u)
  rw [abs_of_pos (widths 0)] at estimate
  unfold Rectangle.mean
  rw [abs_mul, abs_of_pos (inv_pos.2 (widths 0))]
  have scaled := mul_le_mul_of_nonneg_left estimate (inv_nonneg.2 (widths 0).le)
  have cancel : (r.upper 0 - r.lower 0)⁻¹ * (B * (r.upper 0 - r.lower 0)) = B := by
    field_simp [(widths 0).ne']
  simpa only [Real.norm_eq_abs, cancel] using scaled

theorem height_row_bound (r : Rectangle) (a : PhaseVector) :
    |observation r .height a| ≤ 2 * ‖a‖ := by
  rw [← observation_denotes]
  apply rectangle_mean_abs_le
  intro x
  have root : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact (height_bound primaryWavevector a x).trans (mul_le_mul_of_nonneg_right root (norm_nonneg _))

theorem slope_x_row_bound (r : Rectangle) (a : PhaseVector) :
    |observation r (.slope ![1, 0]) a| ≤ 2 * ‖a‖ := by
  change |slopeFunctional r primaryWavevector ![1, 0] a| ≤ _
  rw [slopeFunctional_apply]
  have factor : directionFactor primaryWavevector ![1, 0] = 1 := by
    norm_num [directionFactor, angle, primaryWavevector]
  rw [factor, one_mul]
  exact (height_row_bound r (rotate a)).trans_eq (by rw [rotate_norm])

theorem slope_y_null (r : Rectangle) (a : PhaseVector) :
    observation r (.slope ![0, 1]) a = 0 := by
  change slopeFunctional r primaryWavevector ![0, 1] a = 0
  rw [slopeFunctional_apply]
  norm_num [directionFactor, angle, primaryWavevector]

/-- The scalar transfer applies to the retained exact source observation. All
three terms have named intermediate observations, so discrepancy is charged once. -/
theorem accuracy_compose (physical full covered source : ℝ)
    (coveredError missingError physicalError : ℝ)
    (sourceComparison : |covered - source| ≤ coveredError)
    (missingCoverage : |full - covered| ≤ missingError)
    (physicalComparison : |physical - full| ≤ physicalError) :
    |physical - source| ≤ coveredError + missingError + physicalError := by
  calc
    |physical - source| ≤ |physical - full| + |full - source| := abs_sub_le _ _ _
    _ ≤ physicalError + (|full - covered| + |covered - source|) :=
      add_le_add physicalComparison (abs_sub_le _ _ _)
    _ ≤ physicalError + (missingError + coveredError) :=
      add_le_add (le_refl _) (add_le_add missingCoverage sourceComparison)
    _ = _ := by ring

/-- A finite density shutter retains the original mass in both error terms.
The uncovered part concerns the full reference, not a renormalized source. -/
theorem density_accuracy (shutter observed reference source : ℝ → ℝ)
    (coveredIntegral : Integrable (fun t => observed t * reference t))
    (sourceIntegral : Integrable (fun t => observed t * source t))
    (fullIntegral : Integrable (fun t => shutter t * reference t))
    (shutterIntegrable : Integrable shutter) (observedIntegrable : Integrable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t)
    (mass : 0 < originalMass shutter) (C H E : ℝ)
    (error : ∀ t, observed t ≠ 0 → |reference t - source t| ≤ C * E)
    (height : ∀ t, shutter t - observed t ≠ 0 → |reference t| ≤ C * (H + E)) :
    |(originalMass shutter)⁻¹ * (∫ t, shutter t * reference t) -
      (originalMass shutter)⁻¹ * (∫ t, observed t * source t)| ≤
      (C * E * (∫ t, observed t) + C * (H + E) * (∫ t, shutter t - observed t)) /
        originalMass shutter := by
  have retained : ‖∫ t, observed t * (reference t - source t)‖ ≤
      C * E * ∫ t, observed t := by
    have bound (t : ℝ) : ‖observed t * (reference t - source t)‖ ≤ observed t * (C * E) := by
      by_cases zero : observed t = 0
      · simp [zero]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coverage t).1]
        exact mul_le_mul_of_nonneg_left (error t zero) (coverage t).1
    have estimate := MeasureTheory.norm_integral_le_of_norm_le (observedIntegrable.mul_const (C * E))
      (Filter.Eventually.of_forall bound)
    simpa only [integral_mul_const, mul_comm] using estimate
  have missingIntegrable := shutterIntegrable.sub observedIntegrable
  have missing : ‖∫ t, (shutter t - observed t) * reference t‖ ≤
      C * (H + E) * ∫ t, shutter t - observed t := by
    have bound (t : ℝ) : ‖(shutter t - observed t) * reference t‖ ≤
        (shutter t - observed t) * (C * (H + E)) := by
      by_cases zero : shutter t - observed t = 0
      · simp [zero]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (coverage t).2)]
        exact mul_le_mul_of_nonneg_left (height t zero) (sub_nonneg.mpr (coverage t).2)
    have estimate := MeasureTheory.norm_integral_le_of_norm_le
      (missingIntegrable.mul_const (C * (H + E))) (Filter.Eventually.of_forall bound)
    change ‖∫ t, (shutter t - observed t) * reference t‖ ≤
      ∫ t, (shutter t - observed t) * (C * (H + E)) at estimate
    rw [integral_mul_const] at estimate
    simpa only [mul_comm] using estimate
  have retainedIntegrable : Integrable (fun t => observed t * (reference t - source t)) := by
    convert coveredIntegral.sub sourceIntegral using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have missingWeighted : Integrable (fun t => (shutter t - observed t) * reference t) := by
    convert fullIntegral.sub coveredIntegral using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have decomposition : (∫ t, shutter t * reference t) - (∫ t, observed t * source t) =
      (∫ t, observed t * (reference t - source t)) +
        (∫ t, (shutter t - observed t) * reference t) := by
    rw [← integral_sub fullIntegral sourceIntegral, ← integral_add retainedIntegrable missingWeighted]
    congr 1
    ext t
    ring
  rw [← mul_sub, decomposition, abs_mul, abs_of_pos (inv_pos.2 mass)]
  have triangle := norm_add_le (∫ t, observed t * (reference t - source t))
    (∫ t, (shutter t - observed t) * reference t)
  have estimate := triangle.trans (add_le_add retained missing)
  have scaled := mul_le_mul_of_nonneg_left estimate (inv_nonneg.2 mass.le)
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using scaled

end
end Navier.Semantics.FreeSurfaceSourceObservationEnvelope
