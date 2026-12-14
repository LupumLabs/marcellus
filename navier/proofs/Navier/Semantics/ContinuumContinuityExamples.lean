import Navier.Semantics.VolterraSpatialExamples

/-! Startup, signed emission, seam traversal and the same constitutive field. -/

namespace Navier.Semantics.ContinuumContinuityExamples

open Set FourierBackground VolterraComparison
open scoped NNReal

noncomputable section

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private def signedField (p : Profile) (position : ℝ) (T : ℝ≥0) :
    Icc (0 : ℝ) (T : ℝ) → Profile := fun t =>
  p.fieldProfile 1 (by norm_num) (-2) ⟨2, by norm_num⟩ position t.property.1 1
    (rate := fun _ => -1) continuousOn_const (fun _ _ => by norm_num)

theorem signed_field_continuous (p : Profile) (position : ℝ) (T : ℝ≥0) :
    Continuous (fun z : Icc (0 : ℝ) (T : ℝ) × ℝ =>
      (signedField p position T z.1).density ⟨2, by norm_num⟩ z.2) :=
  p.fieldProfile_continuous 1 (by norm_num) (-2) ⟨2, by norm_num⟩ position T 1
    continuousOn_const (fun _ _ => by norm_num)

theorem signed_initial_uniform (p : Profile) (position : ℝ) (T : ℝ≥0) :
    ∀ ε > 0, ∃ δ > 0, ∀ t : Icc (0 : ℝ) (T : ℝ), (t : ℝ) < δ →
      ∀ x : Icc (0 : ℝ) (2 : ℝ),
        |(signedField p position T t).density ⟨2, by norm_num⟩ x - p.density ⟨2, by norm_num⟩ x| < ε := by
  apply Profile.density_initial_uniform ⟨2, by norm_num⟩ T (signedField p position T) p
    (signed_field_continuous p position T)
  intro x
  exact p.fieldProfile_zero 1 (by norm_num) (-2) ⟨2, by norm_num⟩ position 1 _ _ x

/-- The observation crosses the seam at t = 1/8; the emitting source remains fixed. -/
theorem moving_probe_continuous (p : Profile) (position : ℝ) (T : ℝ≥0) :
    Continuous (fun t : Icc (0 : ℝ) (T : ℝ) =>
      (signedField p position T t).density ⟨2, by norm_num⟩ (2 * t + 7 / 4)) := by
  exact Profile.density_along_continuous_path ⟨2, by norm_num⟩ T (signedField p position T)
    (signed_field_continuous p position T) (fun t => 2 * t + 7 / 4)
    ((continuous_subtype_val.const_mul 2).add_const _)

theorem wrapped_probe_continuous (p : Profile) (position : ℝ) (T : ℝ≥0) :
    Continuous (fun t : Icc (0 : ℝ) (T : ℝ) =>
      (signedField p position T t).density ⟨2, by norm_num⟩
        (if (t : ℝ) < 1 / 8 then 2 * t + 7 / 4 else 2 * t - 1 / 4)) := by
  apply (moving_probe_continuous p position T).congr
  intro t
  split_ifs
  · rfl
  · have periodic := (signedField p position T t).density_periodic ⟨2, by norm_num⟩
      (2 * t - 1 / 4)
    convert periodic using 1
    congr 1
    ring

theorem zero_duration_preserves_profile (p : Profile) (position : ℝ) :
    ∀ t : Icc (0 : ℝ) (0 : ℝ), ∀ x,
      (signedField p position 0 t).density ⟨2, by norm_num⟩ x = p.density ⟨2, by norm_num⟩ x := by
  intro t x
  have zero : t = ⟨0, by simp⟩ := Subtype.ext (by exact le_antisymm t.property.2 t.property.1)
  subst t
  exact p.fieldProfile_zero 1 (by norm_num) (-2) ⟨2, by norm_num⟩ position 1 _ _ x

theorem positive_family_uniform_time (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (field : Icc (0 : ℝ) (1 / 2 : ℝ) → Profile),
      1 / 4 ≤ reference.rate 0 ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) = reference.sample t) ∧
      WeakBalance 1 (-2) ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) (1 / 2) reference.rate field ∧
      ∀ ε > 0, ∃ δ > 0, ∀ s t : Icc (0 : ℝ) (1 / 2 : ℝ), |(s : ℝ) - t| < δ →
        ∀ x : Icc (0 : ℝ) (2 : ℝ),
          |(field s).density ⟨2, by norm_num⟩ x - (field t).density ⟨2, by norm_num⟩ x| < ε := by
  obtain ⟨reference, _, field, _, _, _, _, emission, _, _, _, _, _, feedback, balance, continuous, _, _, _⟩ :=
    VolterraSpatialExamples.double_length_sine_integrals position
  exact ⟨reference, field, emission, fun t => (feedback t).1, balance,
    Profile.density_uniform_time_continuous ⟨2, by norm_num⟩ (1 / 2) field continuous⟩

end
end Navier.Semantics.ContinuumContinuityExamples

/-- info: 'Navier.Semantics.ContinuumContinuityExamples.signed_field_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumContinuityExamples.signed_field_continuous

/-- info: 'Navier.Semantics.ContinuumContinuityExamples.signed_initial_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumContinuityExamples.signed_initial_uniform

/-- info: 'Navier.Semantics.ContinuumContinuityExamples.moving_probe_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumContinuityExamples.moving_probe_continuous

/-- info: 'Navier.Semantics.ContinuumContinuityExamples.wrapped_probe_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumContinuityExamples.wrapped_probe_continuous

/-- info: 'Navier.Semantics.ContinuumContinuityExamples.zero_duration_preserves_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumContinuityExamples.zero_duration_preserves_profile

/-- info: 'Navier.Semantics.ContinuumContinuityExamples.positive_family_uniform_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumContinuityExamples.positive_family_uniform_time
