import Navier.Semantics.VolterraSpatialExamples

/-! Weak-balance regressions for inventory, drift, smooth tests and signed emission. -/

namespace Navier.Semantics.ContinuumWeakExamples

open Set MeasureTheory CyclicTransport FourierBackground VolterraComparison
open scoped NNReal

noncomputable section

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

theorem constant_probe (D : ℝ≥0) (v : ℝ) (length : {L : ℝ // 0 < L}) (position : ℝ)
    (T : ℝ≥0) (rate : ℝ → ℝ) (field : Icc (0 : ℝ) (T : ℝ) → Profile)
    (balance : WeakBalance D v length position T rate field) (t : Icc (0 : ℝ) (T : ℝ)) :
    HasDerivWithinAt (IccExtend T.coe_nonneg (fun u => ∫ x in 0..(length : ℝ), (field u).density length x))
      (rate t) (Icc 0 (T : ℝ)) t := by
  simpa using balance (fun _ => 1) (fun _ => rfl) contDiff_const t

theorem nonlinear_smooth_test :
    ∃ test : Test, test.toProfile.density ⟨2, by norm_num⟩ = fun x => Real.exp (Real.cos (Real.pi * x)) := by
  apply exists_test_of_contDiff_periodic (by norm_num)
  · intro x
    dsimp only
    rw [show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · fun_prop

private theorem sine_first : deriv (fun x => Real.sin (Real.pi * x)) = fun x => Real.pi * Real.cos (Real.pi * x) := by
  funext x
  simp [mul_comm]

private theorem sine_second : deriv (deriv (fun x => Real.sin (Real.pi * x))) =
    fun x => -Real.pi^2 * Real.sin (Real.pi * x) := by
  rw [sine_first]
  funext x
  have derivative := ((Real.hasDerivAt_cos (Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul Real.pi)).const_mul Real.pi
  convert! derivative.deriv using 1
  ring

theorem reverse_drift_sine (position : ℝ) (T : ℝ≥0) (rate : ℝ → ℝ)
    (field : Icc (0 : ℝ) (T : ℝ) → Profile)
    (balance : WeakBalance 1 (-2) ⟨2, by norm_num⟩ position T rate field)
    (t : Icc (0 : ℝ) (T : ℝ)) :
    HasDerivWithinAt
      (IccExtend T.coe_nonneg (fun u => ∫ x in 0..(2 : ℝ), Real.sin (Real.pi * x) * (field u).density ⟨2, by norm_num⟩ x))
      ((∫ x in 0..(2 : ℝ),
        (-Real.pi^2 * Real.sin (Real.pi * x) - 2 * Real.pi * Real.cos (Real.pi * x)) * (field t).density ⟨2, by norm_num⟩ x) +
          rate t * Real.sin (Real.pi * position)) (Icc 0 (T : ℝ)) t := by
  have periodic : Function.Periodic (fun x => Real.sin (Real.pi * x)) (2 : ℝ) := by
    intro x
    dsimp only
    rw [show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have derivative := balance (fun x => Real.sin (Real.pi * x)) periodic (by fun_prop) t
  rw [sine_second, sine_first] at derivative
  simpa [mul_assoc, sub_eq_add_neg] using derivative

theorem signed_emission_zero_mode (initial : ℂ) (t : Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun u => (fieldCoefficient 1 (-2) ⟨2, by norm_num⟩ (1 / 3) 0 initial (fun _ => -2) u).re)
      (-2) (Icc 0 1) t := by
  have derivative := fieldCoefficient_derivative 1 (-2) ⟨2, by norm_num⟩ (1 / 3) 0 initial
    (rate := fun _ => -2) continuousOn_const t.property
  have real_derivative := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ) derivative
  convert! real_derivative using 1
  simp [continuumSymbol, waveNumber, phase]

theorem zero_duration_balance (profile : Profile) (position : ℝ) :
    WeakBalance 1 (-2) ⟨2, by norm_num⟩ position 0 (fun _ => 1) (fun _ => profile) := by
  refine weakBalance_of_coefficients 1 (-2) ⟨2, by norm_num⟩ position
    (fun k => (2 : ℂ) * profile.observedAmplitude k) 0 1
    ⟨2 * ∑' k, ‖profile.amplitude k‖, mul_nonneg (by norm_num) (tsum_nonneg (fun _ => norm_nonneg _))⟩
    ?_ continuousOn_const (by intro u hu; norm_num) (fun _ => profile) ?_
  · intro k
    change ‖(2 : ℂ) * profile.observedAmplitude k‖ ≤ 2 * ∑' j, ‖profile.amplitude j‖
    rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (profile.observedAmplitude_bound k) (by norm_num : (0 : ℝ) ≤ 2)
  · intro t k
    have time : (t : ℝ) = 0 := le_antisymm t.property.2 t.property.1
    rw [time, fieldCoefficient_zero]
    exact profile.density_coefficient ⟨2, by norm_num⟩ k

/-- The nonuniform positive-emission family retains the spatial weak balance. -/
theorem positive_family_balance (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (field : Icc (0 : ℝ) (1 / 2 : ℝ) → Profile),
      1 / 4 ≤ reference.rate 0 ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) = reference.sample t) ∧
      WeakBalance 1 (-2) ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) (1 / 2) reference.rate field := by
  obtain ⟨reference, _, field, _, _, _, _, emission, _, _, _, _, _, feedback, balance, _, _, _, _⟩ :=
    VolterraSpatialExamples.double_length_sine_integrals position
  exact ⟨reference, field, emission, fun t => (feedback t).1, balance⟩

theorem positive_family_sine_balance (position : AddCircle (2 : ℝ)) :
    ∃ (reference : History (1 / 2)) (field : Icc (0 : ℝ) (1 / 2 : ℝ) → Profile),
      1 / 4 ≤ reference.rate 0 ∧
      (∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        (field t).density ⟨2, by norm_num⟩ (AddCircle.equivIco 2 0 position : ℝ) = reference.sample t) ∧
      ∀ t : Icc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivWithinAt
          (IccExtend (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (fun u => ∫ x in 0..(2 : ℝ), Real.sin (Real.pi * x) * (field u).density ⟨2, by norm_num⟩ x))
          ((∫ x in 0..(2 : ℝ),
            (-Real.pi^2 * Real.sin (Real.pi * x) - 2 * Real.pi * Real.cos (Real.pi * x)) *
              (field t).density ⟨2, by norm_num⟩ x) +
            reference.rate t * Real.sin (Real.pi * (AddCircle.equivIco 2 0 position : ℝ)))
          (Icc 0 (1 / 2 : ℝ)) t := by
  obtain ⟨reference, field, emission, feedback, balance⟩ := positive_family_balance position
  exact ⟨reference, field, emission, feedback,
    fun t => reverse_drift_sine _ (1 / 2) reference.rate field balance t⟩

end
end Navier.Semantics.ContinuumWeakExamples

/-- info: 'Navier.Semantics.ContinuumWeakExamples.constant_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.constant_probe

/-- info: 'Navier.Semantics.ContinuumWeakExamples.nonlinear_smooth_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.nonlinear_smooth_test

/-- info: 'Navier.Semantics.ContinuumWeakExamples.reverse_drift_sine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.reverse_drift_sine

/-- info: 'Navier.Semantics.ContinuumWeakExamples.signed_emission_zero_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.signed_emission_zero_mode

/-- info: 'Navier.Semantics.ContinuumWeakExamples.zero_duration_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.zero_duration_balance

/-- info: 'Navier.Semantics.ContinuumWeakExamples.positive_family_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.positive_family_balance

/-- info: 'Navier.Semantics.ContinuumWeakExamples.positive_family_sine_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ContinuumWeakExamples.positive_family_sine_balance
