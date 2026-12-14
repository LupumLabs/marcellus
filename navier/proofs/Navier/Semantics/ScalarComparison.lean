import Navier.Semantics.AmountComparison

/-! Absolute-error comparison with a dissipative scalar term. -/

namespace Navier.Semantics.ScalarComparison

theorem dissipative_step {d : ℝ} (nonneg : 0 ≤ d) (e forcing : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, 0 ≤ h → h ≤ δ →
      |e + h * (-d * e + forcing)| ≤ |e| + h * |forcing| := by
  refine ⟨1 / (1 + d), by positivity, ?_⟩
  intro h positive small
  have cap : h * (1 + d) ≤ 1 := (le_div_iff₀ (by positivity)).mp small
  have diagonal : 0 ≤ 1 - h * d := by nlinarith
  have split : e + h * (-d * e + forcing) = (1 - h * d) * e + h * forcing := by ring
  rw [split]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg diagonal, abs_of_nonneg positive]
  nlinarith [mul_nonneg (mul_nonneg positive nonneg) (abs_nonneg e)]

/-- The scalar damping need not be uniformly bounded or differentiable. -/
theorem dissipative_bound {e v B D : ℝ → ℝ} {a b : ℝ}
    (continuous : ContinuousOn e (Set.Icc a b))
    (derivative : ∀ t ∈ Set.Ico a b, HasDerivWithinAt e (v t) (Set.Ici t) t)
    (forcing : ∀ t ∈ Set.Ico a b, ∃ d f : ℝ,
      0 ≤ d ∧ v t = -d * e t + f ∧ |f| ≤ D t)
    (initial : |e a| ≤ B a)
    (budget_continuous : ContinuousOn B (Set.Icc a b))
    (budget_derivative : ∀ t ∈ Set.Ico a b, HasDerivWithinAt B (D t) (Set.Ici t) t) :
    ∀ t ∈ Set.Icc a b, |e t| ≤ B t := by
  have bound := AmountComparison.trajectory_bound
    (e := fun t (_ : Unit) => e t) (v := fun t _ => v t)
    (fun _ => continuous) (fun t ht _ => derivative t ht) ?_
    (by simpa [AmountComparison.amount] using initial) budget_continuous budget_derivative
  · simpa [AmountComparison.amount] using bound
  · intro t ht
    obtain ⟨d, f, nonneg, equation, upper⟩ := forcing t ht
    obtain ⟨δ, positive, step⟩ := dissipative_step nonneg (e t) f
    refine ⟨δ, positive, ?_⟩
    intro h hh small
    simpa [AmountComparison.amount, equation] using
      (step h hh small).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left upper hh))

end Navier.Semantics.ScalarComparison

/-- info: 'Navier.Semantics.ScalarComparison.dissipative_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ScalarComparison.dissipative_step

/-- info: 'Navier.Semantics.ScalarComparison.dissipative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.ScalarComparison.dissipative_bound
