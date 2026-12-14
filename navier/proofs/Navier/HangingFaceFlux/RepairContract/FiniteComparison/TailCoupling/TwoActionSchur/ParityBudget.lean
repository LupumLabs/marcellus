import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conditional uniform floors from a one-sided comparison in physical mass.

Each step can change its coordinate system. The witness must cover every
direction in the later space and preserve its physical mass. The local
score comparison is an input from the registered operator.
-/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur

namespace ParityBudget

set_option autoImplicit false

variable {X Y : Type*}

/-- A change of retained coordinates with its one-sided score loss. -/
structure Step (mass : X → ℝ) (nextMass : Y → ℝ) (score : X → ℝ) (nextScore : Y → ℝ)
    (loss : ℝ) where
  transport : X ≃ Y
  mass_eq : ∀ x, nextMass (transport x) = mass x
  score_le : ∀ x, score x - loss * mass x ≤ nextScore (transport x)

theorem Step.transfer {mass : X → ℝ} {nextMass : Y → ℝ} {score : X → ℝ}
    {nextScore : Y → ℝ} {loss floor : ℝ} (step : Step mass nextMass score nextScore loss)
    (lower : ∀ x, floor * mass x ≤ score x) (y : Y) :
    (floor - loss) * nextMass y ≤ nextScore y := by
  obtain ⟨x, rfl⟩ := step.transport.surjective y
  rw [step.mass_eq]
  linarith only [lower x, step.score_le x]

/-- For an enclosed change of mass, a negative floor uses the lower mass scale. -/
theorem floor_of_mass_enclosure {oldMass newMass score floor lo hi : ℝ}
    (loPos : 0 < lo) (hiPos : 0 < hi) (lowerMass : lo * oldMass ≤ newMass)
    (upperMass : newMass ≤ hi * oldMass) (lowerScore : floor * oldMass ≤ score) :
    (if 0 ≤ floor then floor / hi else floor / lo) * newMass ≤ score := by
  by_cases nonnegative : 0 ≤ floor
  · rw [if_pos nonnegative]
    have cmp : newMass / hi ≤ oldMass := (div_le_iff₀ hiPos).2 (mul_comm hi oldMass ▸ upperMass)
    calc
      floor / hi * newMass = floor * (newMass / hi) := by ring
      _ ≤ floor * oldMass := mul_le_mul_of_nonneg_left cmp nonnegative
      _ ≤ score := lowerScore
  · rw [if_neg nonnegative]
    have cmp : oldMass ≤ newMass / lo := (le_div_iff₀ loPos).2 (mul_comm lo oldMass ▸ lowerMass)
    calc
      floor / lo * newMass = floor * (newMass / lo) := by ring
      _ ≤ floor * oldMass := mul_le_mul_of_nonpos_left cmp (le_of_not_ge nonnegative)
      _ ≤ score := lowerScore

noncomputable def budget (p : ℕ) : ℝ := 4 / (5 * (p : ℝ))

noncomputable def stepLoss (p : ℕ) : ℝ := (8 / 5) / ((p : ℝ) * ((p : ℝ) + 2))

theorem budget_difference {p : ℕ} (positive : 0 < p) :
    budget p - budget (p + 2) = stepLoss p := by
  have pPos : (0 : ℝ) < p := by exact_mod_cast positive
  unfold budget stepLoss
  push_cast
  field_simp [pPos.ne', (show (p : ℝ) + 2 ≠ 0 by positivity)]
  ring

variable {Coordinate : ℕ → Type*}

/-- The unspent part of the tail budget stays available at every finite degree. -/
theorem parity_floor (mass score : ∀ p, Coordinate p → ℝ) {start : ℕ} (positive : 0 < start)
    {anchor : ℝ} (initial : ∀ x, anchor * mass start x ≤ score start x)
    (step : ∀ p, start ≤ p → Step (mass p) (mass (p + 2)) (score p) (score (p + 2)) (stepLoss p))
    (n : ℕ) : ∀ x : Coordinate (start + 2 * n),
      (anchor - budget start + budget (start + 2 * n)) * mass (start + 2 * n) x ≤
        score (start + 2 * n) x := by
  induction n with
  | zero =>
      simpa only [Nat.mul_zero, Nat.add_zero, sub_add_cancel] using initial
  | succ n ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have degree : start ≤ start + 2 * n := Nat.le_add_right ..
      have current : 0 < start + 2 * n := positive.trans_le degree
      have next := (step _ degree).transfer ih
      rw [← budget_difference current] at next
      have eq : anchor - budget start + budget (start + 2 * n) -
          (budget (start + 2 * n) - budget (start + 2 * n + 2)) =
          anchor - budget start + budget (start + 2 * n + 2) := by ring
      rw [eq] at next
      exact next

/-- At losses of at most `stepLoss p`, the two finite anchors yield the inclusive target. -/
theorem uniform_floor (mass score : ∀ p, Coordinate p → ℝ)
    (nonnegative : ∀ p x, 0 ≤ mass p x)
    (evenAnchor : ∀ x, (9 / 100) * mass 8 x ≤ score 8 x)
    (oddAnchor : ∀ x, (9 / 100) * mass 9 x ≤ score 9 x)
    (step : ∀ p, 8 ≤ p → Step (mass p) (mass (p + 2)) (score p) (score (p + 2)) (stepLoss p))
    (p : ℕ) (large : 8 ≤ p) (x : Coordinate p) : (-1 / 100) * mass p x ≤ score p x := by
  have parity : ∃ n : ℕ, p = 8 + 2 * n ∨ p = 9 + 2 * n := ⟨(p - 8) / 2, by omega⟩
  obtain ⟨n, rfl | rfl⟩ := parity
  · apply le_trans _ (parity_floor mass score (by decide) evenAnchor step n x)
    apply mul_le_mul_of_nonneg_right _ (nonnegative _ _)
    have remain : 0 ≤ budget (8 + 2 * n) := by unfold budget; positivity
    norm_num [show budget 8 = 1 / 10 by norm_num [budget]]
    linarith only [remain]
  · have moves (degree : ℕ) (fromNine : 9 ≤ degree) :=
      step degree ((by decide : 8 ≤ 9).trans fromNine)
    apply le_trans _ (parity_floor mass score (by decide) oddAnchor moves n x)
    apply mul_le_mul_of_nonneg_right _ (nonnegative _ _)
    have remain : 0 ≤ budget (9 + 2 * n) := by unfold budget; positivity
    norm_num [show budget 9 = 4 / 45 by norm_num [budget]]
    linarith only [remain]

namespace Controls

/-- An isometric embedding can carry every old witness while hiding a bad new direction. -/
theorem embedding_hides_direction :
    (∀ x : ℝ, (x, (0 : ℝ)).1 ^ 2 + (x, (0 : ℝ)).2 ^ 2 = x ^ 2) ∧
    (∀ x : ℝ, (9 / 100) * x ^ 2 ≤
      (9 / 100) * (x, (0 : ℝ)).1 ^ 2 - (1 / 50) * (x, (0 : ℝ)).2 ^ 2) ∧
    (∃ y : ℝ × ℝ, (9 / 100) * y.1 ^ 2 - (1 / 50) * y.2 ^ 2 <
      (-1 / 100) * (y.1 ^ 2 + y.2 ^ 2)) := by
  refine ⟨fun x => by simp, fun x => by simp, ⟨(0, 1), ?_⟩⟩
  norm_num

/-- A raw score comparison can spend exactly the old budget and fail in the new mass. -/
theorem mismatched_mass_fails :
    (∀ x : ℝ, (9 / 100) * x ^ 2 - (1 / 10) * x ^ 2 = (-1 / 100) * x ^ 2) ∧
    (∃ x : ℝ, (-1 / 100) * x ^ 2 < (-1 / 100) * (x ^ 2 / 2)) := by
  refine ⟨fun _ => by ring, ⟨1, by norm_num⟩⟩

end Controls

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ParityBudget.Step.transfer' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.transfer

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ParityBudget.floor_of_mass_enclosure' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms floor_of_mass_enclosure

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ParityBudget.budget_difference' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms budget_difference

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ParityBudget.uniform_floor' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform_floor

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ParityBudget.Controls.embedding_hides_direction' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.embedding_hides_direction

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.ParityBudget.Controls.mismatched_mass_fails' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Controls.mismatched_mass_fails


end ParityBudget
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
