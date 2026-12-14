import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the response in a fixed named metric and transfer the decision by congruence. -/

namespace Navier.RegisteredSchur.MetricBudget

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- An invertible mass-whitening map gives the exact raw shifted-form decision. -/
theorem normalized_iff_raw (toRaw : V ≃ₗ[ℝ] W) (score metric : W → ℝ)
    (metric_eq : ∀ q, metric (toRaw q) = ‖q‖ ^ 2) :
    (∀ q, -(‖q‖ ^ 2 / 100) ≤ score (toRaw q)) ↔ ∀ z, 0 ≤ score z + metric z / 100 := by
  constructor
  · intro normalized z
    obtain ⟨q, rfl⟩ := toRaw.surjective z
    rw [metric_eq]
    linarith only [normalized q]
  · intro raw q
    have decision := raw (toRaw q)
    rw [metric_eq] at decision
    linarith only [decision]

omit [NormedSpace ℝ V] in
/-- A bound on the moving mass pays only its share of the shifted form. -/
theorem raw_decision_of_reference (score reference metric : V → ℝ) {margin u ζ : ℝ}
    (reference_floor : ∀ z, margin * ‖z‖ ^ 2 ≤ reference z)
    (score_debit : ∀ z, reference z - (312 * u + 1600 * u ^ 2) * ‖z‖ ^ 2 ≤ score z)
    (metric_floor : ∀ z, (1 - ζ) * ‖z‖ ^ 2 ≤ metric z)
    (reserve : 312 * u + 1600 * u ^ 2 + ζ / 100 ≤ margin + 1 / 100) :
    ∀ z, 0 ≤ score z + metric z / 100 := by
  intro z
  have paid : 0 ≤ (margin + 1 / 100 - (312 * u + 1600 * u ^ 2) - ζ / 100) * ‖z‖ ^ 2 :=
    mul_nonneg (by linarith only [reserve]) (sq_nonneg ‖z‖)
  nlinarith only [reference_floor z, score_debit z, metric_floor z, paid]

end Navier.RegisteredSchur.MetricBudget

/-- info: 'Navier.RegisteredSchur.MetricBudget.raw_decision_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.MetricBudget.raw_decision_of_reference
