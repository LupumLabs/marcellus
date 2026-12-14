import Max.Remeshing.NearTangentSlabBounds

/-! Physical counterexamples on the strip between the two grid cuts. -/

namespace Max.NearTangentSlabRegressions

open MeasureTheory Set Max.MixedPairing Max.MaskedPairing
open Max.NearTangentSlabGeometry Max.NearTangentSlabBounds
open Max.IndependentSlabMetrics (fieldDensity)

set_option autoImplicit false

noncomputable section

/-- Assigning either branch to the entire strip overstates its physical volume. -/
theorem inward_cut_rejected :
    omittedA < (∫ x in stripLower..stripUpper, 1 - gap x) ∧
    omittedA < ∫ x in stripLower..stripUpper, 1 + gap x := by
  rw [omitted_a_integral]
  obtain ⟨l, r, left, right, _, negative, positive⟩ := strip_has_both_signs
  constructor
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt strip_order
      strip_width_continuous.continuousOn (continuous_const.sub gap_continuous).continuousOn
    · intro x _
      exact sub_le_sub_left (le_abs_self (gap x)) 1
    · refine ⟨l, Ioo_subset_Icc_self left, ?_⟩
      rw [stripWidth, abs_of_neg negative]
      linarith only [negative]
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt strip_order
      strip_width_continuous.continuousOn (continuous_const.add gap_continuous).continuousOn
    · intro x _
      change stripWidth x ≤ 1 + gap x
      unfold stripWidth
      linarith only [neg_le_abs (gap x)]
    · refine ⟨r, Ioo_subset_Icc_self right, ?_⟩
      change stripWidth r < 1 + gap r
      rw [stripWidth, abs_of_pos positive]
      linarith only [positive]

/-- The constant first-coordinate field has strictly positive strip energy,
strictly below the unit-width Gram evaluated on the same field. -/
theorem upper_width_lower_gram_rejected :
    0 < volumeEnergy (volume.restrict omittedStrip) (field ![1, 0]) ∧
    volumeEnergy (volume.restrict omittedStrip) (field ![1, 0]) < energy stripFieldUpper ![1, 0] := by
  constructor
  · refine lt_of_lt_of_le ?_ (omitted_field_energy_bounds ![1, 0]).1
    norm_num [gamma, strip_field_upper_eq]
  · rw [omitted_field_integral, strip_field_upper_integral]
    have constant (x : ℝ) : fieldDensity ![1, 0] x = 1 := by
      simp [fieldDensity, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp_rw [constant, one_mul]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt strip_order
      strip_width_continuous.continuousOn continuous_const.continuousOn
    · intro x _
      exact sub_le_self 1 (abs_nonneg (gap x))
    · refine ⟨(5 / 256 : ℝ), by norm_num [stripLower, stripUpper], ?_⟩
      rw [stripWidth, gap_at_positive_test]
      norm_num

/-- On the b-only mode the omitted physical work is negative, so the
retained-minus-full signed contribution is strictly positive. -/
theorem zero_signed_moment_rejected :
    (0 : ℝ) < -omittedWork ![1] ![0, 1] ∧
    (41619929747 / 9007199254740992 : ℝ) ≤ -omittedWork ![1] ![0, 1] ∧
    -omittedWork ![1] ![0, 1] ≤ 9923 / 2147483648 := by
  change 0 < -omittedB ∧ _ ≤ -omittedB ∧ -omittedB ≤ _
  have lower : (41619929747 / 9007199254740992 : ℝ) ≤ -omittedB := by
    linarith only [omitted_b_bounds.2]
  have upper : -omittedB ≤ (9923 / 2147483648 : ℝ) := by
    linarith only [omitted_b_bounds.1]
  exact ⟨(by norm_num : (0 : ℝ) < 41619929747 / 9007199254740992).trans_le lower, lower, upper⟩

end

end Max.NearTangentSlabRegressions

/-- info: 'Max.NearTangentSlabRegressions.inward_cut_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabRegressions.inward_cut_rejected

/-- info: 'Max.NearTangentSlabRegressions.upper_width_lower_gram_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabRegressions.upper_width_lower_gram_rejected

/-- info: 'Max.NearTangentSlabRegressions.zero_signed_moment_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabRegressions.zero_signed_moment_rejected
