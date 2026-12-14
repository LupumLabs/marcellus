import Navier.Stokes3Analytic.Observation.Tail
import Navier.Stokes3Analytic.Reference.FinitePath

/-! Both wave projections sharpen the actual mixed pressure row. -/

namespace Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry

open Bilinear Pressure Trace Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

private theorem dot_wave (L : Lengths) (l n : Mode) :
    dot L l (kappaC L n) = ((inner ℝ (kappa L l) (kappa L n) : ℝ) : ℂ) := by
  simp [dot, kappaC, PiLp.inner_apply, mul_comm]

private theorem projected_wave_cross (L : Lengths) {l : Mode} (nonzero : l ≠ 0) (n : Mode) :
    ‖leray L l (kappaC L n)‖ * ‖kappa L l‖ = ‖cross L l n‖ := by
  have pos : 0 < ‖kappa L l‖ :=
    norm_pos_iff.mpr fun h => nonzero ((Pressure.kappa_eq_zero_iff L l).mp h)
  have split := Submodule.norm_sq_eq_add_norm_sq_starProjection (kappaC L n) (ℂ ∙ kappaC L l)
  rw [Submodule.starProjection_singleton, ← leray_eq_starProjection L nonzero,
    ← dot_eq_inner, norm_smul, norm_div] at split
  simp only [RCLike.ofReal_pow, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), norm_kappaC] at split
  have scalar : ‖dot L l (kappaC L n)‖ / ‖kappa L l‖ ^ 2 * ‖kappa L l‖ =
      ‖dot L l (kappaC L n)‖ / ‖kappa L l‖ := by field_simp
  rw [scalar, dot_wave, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs] at split
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, norm_cross_sq]
  have identity := congrArg (fun x : ℝ => x * ‖kappa L l‖ ^ 2) split
  field_simp at identity
  nlinarith only [identity]

private theorem cross_output (L : Lengths) (n l : Mode) :
    ‖cross L n l‖ ^ 2 ≤ ‖kappa L n‖ ^ 2 * ‖kappa L (n + l)‖ ^ 2 := by
  obtain ⟨cross_sq, sum_sq, -, -, -⟩ := cross_data L n l
  rw [cross_sq, sum_sq]
  nlinarith only [sq_nonneg (‖kappa L n‖ ^ 2 + inner ℝ (kappa L n) (kappa L l))]

private theorem angular_product {L : Lengths} {U : Coeff}
    (solenoidal : Solenoidal L U) {l : Mode} (nonzero : l ≠ 0) (n : Mode) :
    ‖dot L (n + l) (U n)‖ * ‖leray L l (kappaC L n)‖ * ‖kappa L l‖ ≤
      ‖kappa L n‖ * ‖U n‖ * ‖kappa L (n + l)‖ ^ 2 := by
  by_cases zero : n = 0
  · have wave_zero : kappaC L (0 : Mode) = 0 := by ext i; simp [kappaC, kappa_zero]
    simp [zero, wave_zero, kappa_zero, leray]
  have pos : 0 < ‖kappa L n‖ :=
    norm_pos_iff.mpr fun h => zero ((Pressure.kappa_eq_zero_iff L n).mp h)
  have dot_bound := norm_dot_mul_le (q := l) (solenoidal n)
  have projected := projected_wave_cross L nonzero n
  rw [norm_cross_comm] at projected
  rw [show dot L (n + l) (U n) = dot L l (U n) from by
    simpa only [add_comm] using dot_input_frequency solenoidal l n,
    mul_assoc, projected]
  calc
    _ ≤ (‖cross L n l‖ * ‖U n‖ / ‖kappa L n‖) * ‖cross L n l‖ :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ pos).mpr dot_bound) (norm_nonneg _)
    _ = ‖cross L n l‖ ^ 2 * ‖U n‖ / ‖kappa L n‖ := by ring
    _ ≤ (‖kappa L n‖ ^ 2 * ‖kappa L (n + l)‖ ^ 2) * ‖U n‖ / ‖kappa L n‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cross_output L n l) (norm_nonneg _)) pos.le
    _ = _ := by field_simp

/-- One actual row summand, including a shifted zero output, has the angular gain. -/
theorem projected_pressure_term_le {L : Lengths} {U : Coeff}
    (P : Patch) (solenoidal : Solenoidal L U) {l : Mode} (nonzero : l ≠ 0) (n : Mode) :
    ‖leray L l ((patchIntegral L P (n + l) * dot L (n + l) (U n) /
      ((‖kappa L (n + l)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (n + l))‖ ≤
        P.area * ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖) := by
  have uniform := (norm_leray_le L l _).trans (norm_rowPress_term_le L P U l n)
  have ratio : ‖leray L l ((patchIntegral L P (n + l) * dot L (n + l) (U n) /
      ((‖kappa L (n + l)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (n + l))‖ ≤
        P.area * ‖U n‖ * (‖kappa L n‖ / ‖kappa L l‖) := by
    by_cases output : n + l = 0
    · have term_zero : (patchIntegral L P (n + l) * dot L (n + l) (U n) /
          ((‖kappa L (n + l)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (n + l) = 0 := by
        simp [output, kappa_zero]
      rw [term_zero, show leray L l 0 = 0 from by simp [leray], norm_zero]
      exact mul_nonneg (mul_nonneg P.area_nonneg (norm_nonneg _))
        (div_nonneg (norm_nonneg _) (norm_nonneg _))
    have input_pos : 0 < ‖kappa L l‖ :=
      norm_pos_iff.mpr fun h => nonzero ((Pressure.kappa_eq_zero_iff L l).mp h)
    have output_pos : 0 < ‖kappa L (n + l)‖ :=
      norm_pos_iff.mpr fun h => output ((Pressure.kappa_eq_zero_iff L (n + l)).mp h)
    have geometry :
        (‖dot L (n + l) (U n)‖ * ‖leray L l (kappaC L n)‖) / ‖kappa L (n + l)‖ ^ 2 ≤
          (‖kappa L n‖ * ‖U n‖) / ‖kappa L l‖ :=
      (div_le_div_iff₀ (pow_pos output_pos 2) input_pos).mpr (angular_product solenoidal nonzero n)
    rw [leray_smul, leray_kappaC_add, norm_smul, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ = ‖patchIntegral L P (n + l)‖ *
          ((‖dot L (n + l) (U n)‖ * ‖leray L l (kappaC L n)‖) / ‖kappa L (n + l)‖ ^ 2) := by ring
      _ ≤ P.area * ((‖kappa L n‖ * ‖U n‖) / ‖kappa L l‖) :=
        mul_le_mul (patch_integral_norm_le L P _) geometry (by positivity) P.area_nonneg
      _ = _ := by ring
  by_cases high : 1 ≤ ‖kappa L n‖ / ‖kappa L l‖
  · rw [min_eq_left high, mul_one]
    exact uniform
  · rw [min_eq_right (le_of_not_ge high)]
    exact ratio

private theorem min_mass_summable {L : Lengths} {U : Coeff} (finite : InX 0 L U) (l : Mode) :
    Summable (fun n => ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖)) := by
  apply (summable_norm finite).of_nonneg_of_le
  · intro n
    exact mul_nonneg (norm_nonneg _)
      (le_min zero_le_one (div_nonneg (norm_nonneg _) (norm_nonneg _)))
  · intro n
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)

/-- The complete actual pressure row uses every frozen reference mode and both orders. -/
theorem projected_rowPress_le (L : Lengths) (P : Patch) {U : Coeff}
    (solenoidal : Solenoidal L U) (finite : InX 0 L U) (i : Fin 3) {l : Mode}
    (nonzero : l ≠ 0) :
    ‖leray L l (rowPress L P U i l)‖ ≤
      2 * P.area * (∑' n, ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖)) := by
  let f (n : Mode) := (patchIntegral L P (n + l) * dot L (n + l) (U n) /
    ((‖kappa L (n + l)‖ ^ 2 : ℝ) : ℂ)) • kappaC L (n + l)
  have series : ‖∑' n, leray L l (f n)‖ ≤
      P.area * (∑' n, ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖)) := by
    rw [← tsum_mul_left]
    apply tsum_of_norm_bounded ((min_mass_summable finite l).mul_left P.area).hasSum
    intro n
    exact (projected_pressure_term_le P solenoidal nonzero n).trans_eq (by ring)
  rw [rowPress, leray_smul, leray_tsum L l (rowPress_summable L P finite l), norm_smul]
  exact (mul_le_mul (norm_rowPress_scalar_le P i) series (norm_nonneg _) zero_le_two).trans_eq (by ring)

/-- A finite frozen reference specializes the complete min bound without changing the row. -/
theorem projected_rowPress_le_finset (L : Lengths) (P : Patch) {U : Coeff} {S : Finset Mode}
    (solenoidal : Solenoidal L U) (finite : OnCarrier S U) (i : Fin 3) {l : Mode}
    (nonzero : l ≠ 0) :
    ‖leray L l (rowPress L P U i l)‖ ≤
      2 * P.area * (∑ n ∈ S, ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖)) := by
  have bound := projected_rowPress_le L P solenoidal (inX finite 0 L) i nonzero
  rwa [tsum_eq_sum (s := S) (fun n hn => by simp only [finite n hn, norm_zero, zero_mul])] at bound

/-- The first Fourier moment prices the derivative at every output, including the mean. -/
theorem projected_rowPress_derivative_le (L : Lengths) (P : Patch) {U : Coeff}
    (solenoidal : Solenoidal L U) (finite : InX 0 L U) (moment : InH 0 L U) (i : Fin 3) (l : Mode) :
    ‖kappa L l‖ * ‖leray L l (rowPress L P U i l)‖ ≤ 2 * P.area * H 0 L U := by
  by_cases zero : l = 0
  · simp only [zero, kappa_zero, norm_zero, zero_mul]
    exact mul_nonneg (mul_nonneg zero_le_two P.area_nonneg) (H_nonneg 0 L U)
  have input_pos : 0 < ‖kappa L l‖ :=
    norm_pos_iff.mpr fun h => zero ((Pressure.kappa_eq_zero_iff L l).mp h)
  have point (n : Mode) :
      ‖kappa L l‖ * (‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖)) ≤ ‖kappa L n‖ * ‖U n‖ := by
    calc
      _ ≤ ‖kappa L l‖ * (‖U n‖ * (‖kappa L n‖ / ‖kappa L l‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖U n‖ * ((‖kappa L n‖ / ‖kappa L l‖) * ‖kappa L l‖) := by ring
      _ = ‖U n‖ * ‖kappa L n‖ := by rw [div_mul_cancel₀ _ input_pos.ne']
      _ = _ := mul_comm _ _
  have momentPlain : Summable (fun n => ‖kappa L n‖ * ‖U n‖) := by
    simpa only [InH, weight_zero, one_mul] using moment
  have summed : ‖kappa L l‖ * (∑' n, ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖)) ≤ H 0 L U := by
    simpa only [tsum_mul_left, H, weight_zero, one_mul] using
      ((min_mass_summable finite l).mul_left ‖kappa L l‖).tsum_le_tsum point momentPlain
  calc
    _ ≤ ‖kappa L l‖ * (2 * P.area * (∑' n, ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖))) :=
      mul_le_mul_of_nonneg_left (projected_rowPress_le L P solenoidal finite i zero) (norm_nonneg _)
    _ = (2 * P.area) * (‖kappa L l‖ * (∑' n, ‖U n‖ * min 1 (‖kappa L n‖ / ‖kappa L l‖))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left summed (mul_nonneg zero_le_two P.area_nonneg)

end
end Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_pressure_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_pressure_term_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_rowPress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_rowPress_le

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_rowPress_le_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_rowPress_le_finset

/-- info: 'Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_rowPress_derivative_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatMixedPressureGeometry.projected_rowPress_derivative_le
