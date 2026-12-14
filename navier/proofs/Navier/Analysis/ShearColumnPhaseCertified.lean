import Navier.Analysis.ShearColumnPhasePrice
import Navier.Analysis.ShearColumnPhaseBoundWide
import Navier.Analysis.ShearColumnPhaseExchange
import Navier.Analysis.ShearColumnPhasePhysical

/-!
# Budget-four estimates uniform in second-harmonic phase and constant vertical drift

The first cosine is anchored to the detector. The launch of the real scalar
is unrestricted except for the joint launch budget.
-/

namespace Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

open Set Certificate Replay

set_option autoImplicit false
noncomputable section

variable {a b c d T : ℝ} {f : ℝ → Sector} {u : ℝ → Physical.RealScalar}

theorem Evolution.price (flow : Evolution a b c d T f) (peak : LinearPeak T) (trial : Trial) :
    (f T 1).re - 0.192 * (a^2 + b^2 + c^2 + d^2/2 + ‖f 0‖^2) ≤
      eval (coefficients trial T a b c d) (a-1.72) (b+0.53) c d := by
  have first : knotAt T count 0 = 0 := by simp [knotAt]
  have last : knotAt T count count = T := by rw [knotAt, mul_div_cancel₀ _ (by norm_num [count])]
  have order : ∀ i < count, knotAt T count i < knotAt T count (i+1) := by
    intro i _
    exact mul_lt_mul_of_pos_right (by simp) (div_pos (Replay.positive peak) (by norm_num [count]))
  have h := grid_bound (cap := cap trial a b c d)
    (flow.projected (S := strip) mem_strip (primal_support trial peak d) (dual_support trial peak))
    first last order (seed trial peak d) (primal_cont trial peak d) (dual_cont trial peak)
    (fun _ hi _ ht => check_cell trial peak a b c d hi ht)
  rw [sample_price] at h
  rw [price_eq trial peak]
  linarith only [h]

theorem ClassicalSolution.price (sol : ClassicalSolution a b c d T u) (peak : LinearPeak T)
    (trial : Trial) :
    Physical.observation (u T) - 0.192 * (spend a b c d + Physical.launch (u 0)) ≤
      eval (coefficients trial T a b c d) (a-1.72) (b+0.53) c d := by
  obtain ⟨f,flow,energy,reading⟩ := sol.sector
  rw [reading, spend_eq]
  linarith only [energy, flow.price peak trial]

private theorem admissible (sol : ClassicalSolution a b c d T u)
    (budget : spend a b c d + Physical.launch (u 0) ≤ 4) :
    a ≤ 2 ∧ a^2 + b^2 + c^2 + d^2/2 ≤ 4 := by
  obtain ⟨f,_,energy,_⟩ := sol.sector
  rw [spend_eq] at budget
  have h := (le_add_of_nonneg_right ((sq_nonneg _).trans energy)).trans budget
  exact ⟨by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d], h⟩

theorem ClassicalSolution.budget_four (sol : ClassicalSolution a b c d T u)
    (peak : LinearPeak T) (ha : 1.6 ≤ a)
    (budget : spend a b c d + Physical.launch (u 0) ≤ 4) :
    Physical.observation (u T) ≤ 2.4291 := by
  obtain ⟨top,h⟩ := admissible sol budget
  have bound := dominate (ranges .high peak a b c d) ⟨ha,top⟩ h
  linarith only [budget, (sol.price peak .high).trans bound]

theorem ClassicalSolution.budget_four_wide (sol : ClassicalSolution a b c d T u)
    (peak : LinearPeak T) (ha : 1.4224 ≤ a)
    (budget : spend a b c d + Physical.launch (u 0) ≤ 4) :
    Physical.observation (u T) ≤ 2.44799 := by
  obtain ⟨top,h⟩ := admissible sol budget
  have bound := dominate_wide (ranges .high peak a b c d) ⟨ha,top⟩ h
  linarith only [budget, (sol.price peak .high).trans bound]

theorem ClassicalSolution.budget_four_polar {ρ θ : ℝ}
    (sol : ClassicalSolution a (ρ*Real.cos θ) (ρ*Real.sin θ) d T u)
    (peak : LinearPeak T) (ha : 1.4224 ≤ a)
    (budget : a^2 + ρ^2 + d^2/2 + Physical.launch (u 0) ≤ 4) :
    Physical.observation (u T) ≤ 2.44799 :=
  sol.budget_four_wide peak ha (by rwa [spend_polar])

end
end Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.budget_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.budget_four

/-- info: 'Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.budget_four_polar' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Column.Galerkin.Band.TwoRoll.Phased.ClassicalSolution.budget_four_polar
