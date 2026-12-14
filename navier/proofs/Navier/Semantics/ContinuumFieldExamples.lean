import Navier.Semantics.ContinuumFeedback

/-! Spatial normalization, signed emission, and the causal source-point value. -/

namespace Navier.Semantics.ContinuumFieldExamples

open Set MeasureTheory FourierBackground CyclicTransport
open scoped NNReal

noncomputable section

private def singleMode (mode : ℤ) (value : ℂ) : Profile where
  amplitude k := if k = mode then value else 0
  summable_norm := summable_of_ne_finset_zero (s := {mode}) (by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [hk])

private theorem single_observation (k : ℤ) (a : ℂ) (field : ℤ → ℂ) :
    (singleMode k a).observe field = (a * star (field k)).re := by
  rw [Profile.observe, tsum_eq_single k]
  · simp [singleMode]
  · intro j hj
    simp [singleMode, hj]

theorem nonunit_length_inventory :
    (∫ x in 0..(2 : ℝ), (singleMode 0 3).density ⟨2, by norm_num⟩ x) = 6 := by
  rw [Profile.density_integral]
  norm_num [singleMode]

theorem signed_sine_integral :
    (∫ x in 0..(2 : ℝ), (singleMode 1 Complex.I).density ⟨2, by norm_num⟩ x *
      (singleMode 1 (Complex.I / 4)).density ⟨2, by norm_num⟩ x) = 1 / 4 := by
  rw [Profile.integral_density_mul, single_observation]
  norm_num [Profile.observedAmplitude, singleMode, Complex.mul_re, Complex.mul_im]

theorem opposite_sine_integral :
    (∫ x in 0..(2 : ℝ), (singleMode (-1) Complex.I).density ⟨2, by norm_num⟩ x *
      (singleMode 1 (Complex.I / 4)).density ⟨2, by norm_num⟩ x) = -1 / 4 := by
  rw [Profile.integral_density_mul, single_observation]
  norm_num [Profile.observedAmplitude, singleMode, Complex.mul_re, Complex.mul_im]

theorem negative_mode_zero_mean (length : {L : ℝ // 0 < L}) :
    (∫ x in 0..(length : ℝ), phase length (-3) x) = 0 := by
  rw [phase_integral]
  norm_num

theorem periodic_seam (p : Profile) (length : {L : ℝ // 0 < L}) :
    p.density length (length : ℝ) = p.density length 0 := by
  simpa using p.density_periodic length 0

theorem zero_mode_accumulates (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L})
    (position t : ℝ) : sourceCoefficient D v length position 0 (fun _ => 1) t = (t : ℂ) := by
  simpa [fieldCoefficient] using fieldCoefficient_zero_mode D v length position 0 (fun _ => 1) t

theorem negative_mode_diffusion_bound {t : ℝ} (time : 0 ≤ t) (position : ℝ) :
    ‖sourceCoefficient 1 (-2) ⟨2, by norm_num⟩ position (-1) (fun _ => 1) t‖ ≤ 1 / Real.pi ^ 2 := by
  have bound := sourceCoefficient_diffusion_bound 1 (by norm_num) (-2)
    ⟨2, by norm_num⟩ position (k := -1) (by norm_num) (rate := fun _ => 1) time 1 continuousOn_const
    (fun _ _ => by norm_num)
  norm_num [waveNumber] at bound ⊢
  have square : (-(2 * Real.pi) / 2)^2 = Real.pi^2 := by ring
  rwa [square] at bound

theorem terminal_lag_value_irrelevant (kernel rate : ℝ → ℝ) (endpoint : ℝ)
    {t : ℝ} (time : 0 ≤ t) :
    (∫ u in 0..t, (if t-u = 0 then endpoint else kernel (t-u)) * rate u) =
      ∫ u in 0..t, kernel (t-u) * rate u := by
  apply intervalIntegral.integral_congr_Ioo_of_le time
  intro u hu
  simp [(sub_pos.mpr hu.2).ne']

theorem zero_duration_source_feedback (p : Profile) (position : ℝ) :
    (p.fieldProfile 1 (by norm_num) (-2) ⟨2, by norm_num⟩ position
      (t := 0) le_rfl 1 (rate := fun _ => 1) continuousOn_const (fun _ _ => by norm_num)).density
        ⟨2, by norm_num⟩ position = p.density ⟨2, by norm_num⟩ position := by
  rw [Profile.fieldProfile_at_source, Profile.background_zero, intervalIntegral.integral_same, add_zero]

private theorem constant_background (position t : ℝ) :
    (singleMode 0 3).background 1 (-2) ⟨2, by norm_num⟩ position t = 3 := by
  change (∑' k, ((singleMode 0 3).amplitude k * Complex.exp (((max t 0 : ℝ) : ℂ) *
    continuumSymbol 1 (-2) (waveNumber ⟨2, by norm_num⟩ k)) * phase ⟨2, by norm_num⟩ k position).re) = 3
  rw [tsum_eq_single 0]
  · simp [singleMode, continuumSymbol, waveNumber, phase]
    change (Complex.exp (((max t 0 : ℝ) : ℂ) * 0)).re = 1
    simp
  · intro k hk
    simp [singleMode, hk]

theorem negative_emission_feedback (position : ℝ) {t : ℝ} (time : 0 ≤ t) :
    ((singleMode 0 3).fieldProfile 1 (by norm_num) (-2) ⟨2, by norm_num⟩ position time 1
      (rate := fun _ => -1) continuousOn_const (fun _ _ => by norm_num)).density ⟨2, by norm_num⟩ position =
        3 - ∫ u in 0..t, continuumSelfKernel 1 (-2) ⟨2, by norm_num⟩ (t-u) := by
  rw [Profile.fieldProfile_at_source]
  rw [constant_background]
  simp only [mul_neg_one, intervalIntegral.integral_neg, sub_eq_add_neg]

theorem translated_source_feedback (x y : ℝ) :
    ((singleMode 0 3).fieldProfile 1 (by norm_num) (-2) ⟨2, by norm_num⟩ x
      (t := 1) (by norm_num) 1 (rate := fun _ => 1) continuousOn_const (fun _ _ => by norm_num)).density
        ⟨2, by norm_num⟩ x =
    ((singleMode 0 3).fieldProfile 1 (by norm_num) (-2) ⟨2, by norm_num⟩ y
      (t := 1) (by norm_num) 1 (rate := fun _ => 1) continuousOn_const (fun _ _ => by norm_num)).density
        ⟨2, by norm_num⟩ y := by
  rw [Profile.fieldProfile_at_source, Profile.fieldProfile_at_source]
  rw [constant_background, constant_background]

end
end Navier.Semantics.ContinuumFieldExamples

/-- info: 'Navier.Semantics.ContinuumFieldExamples.nonunit_length_inventory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.nonunit_length_inventory

/-- info: 'Navier.Semantics.ContinuumFieldExamples.signed_sine_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.signed_sine_integral

/-- info: 'Navier.Semantics.ContinuumFieldExamples.opposite_sine_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.opposite_sine_integral

/-- info: 'Navier.Semantics.ContinuumFieldExamples.negative_mode_zero_mean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.negative_mode_zero_mean

/-- info: 'Navier.Semantics.ContinuumFieldExamples.periodic_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.periodic_seam

/-- info: 'Navier.Semantics.ContinuumFieldExamples.zero_mode_accumulates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.zero_mode_accumulates

/-- info: 'Navier.Semantics.ContinuumFieldExamples.negative_mode_diffusion_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.negative_mode_diffusion_bound

/-- info: 'Navier.Semantics.ContinuumFieldExamples.terminal_lag_value_irrelevant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.terminal_lag_value_irrelevant

/-- info: 'Navier.Semantics.ContinuumFieldExamples.zero_duration_source_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.zero_duration_source_feedback

/-- info: 'Navier.Semantics.ContinuumFieldExamples.negative_emission_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.negative_emission_feedback

/-- info: 'Navier.Semantics.ContinuumFieldExamples.translated_source_feedback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumFieldExamples.translated_source_feedback
