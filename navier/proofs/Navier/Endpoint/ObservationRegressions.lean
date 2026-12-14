import Navier.Endpoint.Probe
import Navier.Endpoint.Threshold

namespace Navier.Endpoint.ObservationRegressions

open scoped NNRat

private def uncertain : ObservationWindow := ⟨1, 1 / 2⟩
private def exact : ObservationWindow := ⟨1, 0⟩

theorem lower_boundary : uncertain.audit (1 / 2) = .atOrAbove := by
  norm_num [uncertain, exact, ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem upper_boundary : uncertain.audit (3 / 2) = .unresolved := by
  norm_num [uncertain, exact, ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem separated_below : uncertain.audit 2 = .below := by
  norm_num [uncertain, exact, ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem exact_threshold : exact.audit 1 = .atOrAbove := by
  norm_num [uncertain, exact, ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem signed_window : (ObservationWindow.mk (-2) 1).audit (-1) = .unresolved := by
  norm_num [uncertain, exact, ObservationWindow.audit, ObservationWindow.lower, ObservationWindow.upper]

theorem uncertain_has_opposite_outcomes :
    uncertain.Contains (1 / 2) ∧ uncertain.Contains (3 / 2) ∧
      (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 3 / 2 := by
  norm_num [ObservationWindow.Contains, uncertain]

noncomputable section

private def signed : Probe 3 where
  weight := ![1, -2, 0]
  bound := 2
  bounded i := by fin_cases i <;> norm_num

theorem signed_probe : signed.observe ![2, 1, 4] = 0 := by
  norm_num [Probe.observe, signed, Fin.sum_univ_succ]

theorem coordinate_concentration (h : ℚ) (field : Fin 3 → ℝ) :
    (Probe.single (0 : Fin 3) (1 / h)).observe field = (1 / h : ℝ) * field 0 := by
  simpa using Probe.single_observe (0 : Fin 3) (1 / h) field

/-- Arbitrarily small nonnegative field error can still change a threshold. -/
theorem threshold_without_margin (epsilon : ℝ) (positive : 0 < epsilon) :
    distance (fun _ : Fin 1 => 0) (fun _ : Fin 1 => epsilon) = epsilon ∧
      ¬ epsilon / 2 ≤ (Probe.inventory 1).observe (fun _ => 0) ∧
      epsilon / 2 ≤ (Probe.inventory 1).observe (fun _ => epsilon) := by
  simp only [distance, Fin.sum_univ_one, zero_sub, abs_neg, abs_of_pos positive,
    Probe.inventory_observe]
  constructor
  · trivial
  constructor <;> linarith

/-- A zero probe can resolve its threshold despite nonzero field uncertainty. -/
theorem zero_probe_exact (field : Fin 3 → ℝ) :
    (Probe.single (0 : Fin 3) 0).observe field = 0 := by
  rw [Probe.single_observe]
  simp

/-- A real target need not have a rational representation. -/
theorem real_coefficients (alpha : ℝ) (lower : 0 ≤ alpha) (upper : alpha ≤ 1) :
    |signed.observe ![3, 2, 0] - ∑ i : Fin 3, ![1 + alpha, -2, 0] i * ![3, 2, 0] i| ≤ 5 := by
  let coefficients : CoefficientApproximation signed ![1 + alpha, -2, 0] :=
    ⟨1, by intro i; fin_cases i <;> simp [signed, abs_of_nonneg lower, upper]⟩
  have bound := signed.coefficient_error _ coefficients ![3, 2, 0]
    (by intro i; fin_cases i <;> norm_num)
  convert bound using 1
  norm_num [coefficients, Fin.sum_univ_succ]

theorem exact_coefficients (probe : Probe 3) (field : Fin 3 → ℝ) (nonnegative : ∀ i, 0 ≤ field i) :
    |probe.observe field - ∑ i, (probe.weight i : ℝ) * field i| ≤ 0 := by
  let coefficients : CoefficientApproximation probe (fun i => (probe.weight i : ℝ)) :=
    ⟨0, by intro i; simp⟩
  simpa [coefficients] using probe.coefficient_error _ coefficients field nonnegative

end
end Navier.Endpoint.ObservationRegressions

/-- info: 'Navier.Endpoint.ObservationRegressions.lower_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.lower_boundary

/-- info: 'Navier.Endpoint.ObservationRegressions.upper_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.upper_boundary

/-- info: 'Navier.Endpoint.ObservationRegressions.separated_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.separated_below

/-- info: 'Navier.Endpoint.ObservationRegressions.exact_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.exact_threshold

/-- info: 'Navier.Endpoint.ObservationRegressions.signed_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.signed_window

/-- info: 'Navier.Endpoint.ObservationRegressions.uncertain_has_opposite_outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.uncertain_has_opposite_outcomes

/-- info: 'Navier.Endpoint.ObservationRegressions.signed_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.signed_probe

/-- info: 'Navier.Endpoint.ObservationRegressions.coordinate_concentration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.coordinate_concentration

/-- info: 'Navier.Endpoint.ObservationRegressions.threshold_without_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.threshold_without_margin

/-- info: 'Navier.Endpoint.ObservationRegressions.zero_probe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.zero_probe_exact

/-- info: 'Navier.Endpoint.ObservationRegressions.real_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.real_coefficients

/-- info: 'Navier.Endpoint.ObservationRegressions.exact_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Endpoint.ObservationRegressions.exact_coefficients
