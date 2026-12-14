import Navier.Semantics.VolterraSpatialExamples

/-! Positive source histories and nonconstant observations of the constitutive field. -/

namespace Navier.Semantics.FieldPositivityExamples

open Set MeasureTheory CoupledAmount FourierBackground VolterraComparison CyclicTransport
open scoped NNReal

noncomputable section

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

theorem growing_source_nonnegative {cells : ℕ} (m : Model cells Unit)
    {t : ℝ} (time : 0 ≤ t) (j : Fin cells) :
    0 ≤ m.sourceField () (fun u => u ^ 2) t j :=
  m.sourceField_nonnegative () time (by fun_prop) (fun _ _ => sq_nonneg _) j

theorem zero_duration_source {cells : ℕ} (m : Model cells Unit) (rate : ℝ → ℝ) :
    m.sourceField () rate 0 = 0 := by simp [Model.sourceField]

/-- Signed emission remains permitted by the linear model and need not preserve positivity. -/
theorem negative_one_cell_source (m : Model 1 Unit) {t : ℝ} (time : 0 ≤ t) :
    m.sourceField () (fun _ => -1) t 0 = -t := by
  simpa using m.sourceField_mass () time (rate := fun _ => -1) continuousOn_const

theorem positive_family_weighted_integral (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (field : Icc (0 : ℝ) (1 / 2 : ℝ) → Profile),
      1 / 4 ≤ reference.rate 0 ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) = reference.sample t) ∧
      WeakBalance 1 (-2) ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) (1 / 2) reference.rate field ∧
      ∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        0 ≤ ∫ z in 0..(2 : ℝ), (1 + Real.sin (Real.pi * z)) ^ 2 * (field t).density ⟨2, by norm_num⟩ z := by
  obtain ⟨reference, _, field, _, _, _, _, emission, _, _, _, _, _, feedback, balance, _, _, positive, _⟩ :=
    VolterraSpatialExamples.double_length_sine_integrals position
  have periodic : Function.Periodic (fun z => (1 + Real.sin (Real.pi * z)) ^ 2) (2 : ℝ) := by
    intro z
    dsimp only
    rw [show Real.pi * (z + 2) = Real.pi * z + 2 * Real.pi by ring, Real.sin_add_two_pi]
  obtain ⟨test, density⟩ := exists_test_of_contDiff_periodic (by norm_num) periodic
    (by fun_prop : ContDiff ℝ 4 (fun z => (1 + Real.sin (Real.pi * z)) ^ 2))
  refine ⟨reference, field, emission, fun t => (feedback t).1, balance, ?_⟩
  intro t
  have nonnegative (z : ℝ) : 0 ≤ test.toProfile.density ⟨2, by norm_num⟩ z := by
    rw [density]
    exact sq_nonneg _
  simpa only [density] using positive test.toProfile nonnegative t

theorem positive_family_pointwise (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (field : Icc (0 : ℝ) (1 / 2 : ℝ) → Profile),
      1 / 4 ≤ reference.rate 0 ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (∫ z in 0..(2 : ℝ), (field t).density ⟨2, by norm_num⟩ z) + reference.stock t = 2) ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) = reference.sample t) ∧
      WeakBalance 1 (-2) ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) (1 / 2) reference.rate field ∧
      ∀ t : Icc (0 : ℝ) (1 / 2 : ℝ), ∀ z, 0 ≤ (field t).density ⟨2, by norm_num⟩ z := by
  obtain ⟨reference, _, field, _, _, _, _, emission, _, _, _, _, inventory,
    feedback, balance, _, positive, _, _⟩ := VolterraSpatialExamples.double_length_sine_integrals position
  exact ⟨reference, field, emission, inventory, fun t => (feedback t).1, balance, positive⟩

private def negativeDip (center : ℝ) : Profile where
  amplitude k := if k = 0 then 1 else if k = 1 then -2 * star (phase ⟨2, by norm_num⟩ 1 center) else 0
  summable_norm := summable_of_ne_finset_zero (s := {0, 1}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2])

private theorem negativeDip_at_center (center : ℝ) :
    (negativeDip center).density ⟨2, by norm_num⟩ center = -1 := by
  rw [Profile.density, tsum_eq_sum (s := {0, 1}) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [negativeDip, hk.1, hk.2])]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change (1 * phase ⟨2, by norm_num⟩ 0 center).re +
    ((-2 * star (phase ⟨2, by norm_num⟩ 1 center)) * phase ⟨2, by norm_num⟩ 1 center).re = -1
  rw [one_mul, mul_assoc, mul_comm (star _) (phase _ _ _), phase_mul_star]
  norm_num [phase, waveNumber]

/-- Positive total amount does not exclude a negative concentration, including at a periodic seam. -/
theorem positive_inventory_negative_pairing (center : ℝ) :
    ∃ field probe : Profile,
      (∫ z in 0..(2 : ℝ), field.density ⟨2, by norm_num⟩ z) = 2 ∧
      field.density ⟨2, by norm_num⟩ center = -1 ∧
      (∀ z, 0 ≤ probe.density ⟨2, by norm_num⟩ z) ∧
      (∫ z in 0..(2 : ℝ), probe.density ⟨2, by norm_num⟩ z * field.density ⟨2, by norm_num⟩ z) < 0 := by
  obtain ⟨probe, positive, pairing⟩ := (negativeDip center).exists_nonnegative_probe_of_density_neg
    ⟨2, by norm_num⟩ (by rw [negativeDip_at_center]; norm_num)
  refine ⟨negativeDip center, probe, ?_, negativeDip_at_center center, positive, pairing⟩
  rw [Profile.density_integral]
  norm_num [negativeDip]

end
end Navier.Semantics.FieldPositivityExamples

/-- info: 'Navier.Semantics.FieldPositivityExamples.growing_source_nonnegative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldPositivityExamples.growing_source_nonnegative

/-- info: 'Navier.Semantics.FieldPositivityExamples.zero_duration_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldPositivityExamples.zero_duration_source

/-- info: 'Navier.Semantics.FieldPositivityExamples.negative_one_cell_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldPositivityExamples.negative_one_cell_source

/-- info: 'Navier.Semantics.FieldPositivityExamples.positive_family_weighted_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldPositivityExamples.positive_family_weighted_integral

/-- info: 'Navier.Semantics.FieldPositivityExamples.positive_family_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldPositivityExamples.positive_family_pointwise

/-- info: 'Navier.Semantics.FieldPositivityExamples.positive_inventory_negative_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.FieldPositivityExamples.positive_inventory_negative_pairing
