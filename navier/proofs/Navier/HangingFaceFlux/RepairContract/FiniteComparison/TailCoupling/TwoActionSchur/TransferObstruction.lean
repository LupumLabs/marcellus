import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.SpectralBudget
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.TransferEvidence

/-! The directed inertia counts at the finite endpoints refute the prescribed loss
budgets. The physical, normalized two-action forms must be in the checked enclosures. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur

namespace TransferObstruction

open SpectralBudget TransferEvidence

set_option autoImplicit false

/-- The outward bounds transport the packet's signed evidence to the physical scores. -/
structure Enclosed (score : ℕ → QuadraticForm ℝ Coordinates) : Prop where
  below : ∀ (degree : Degree) x, lower degree x ≤ score degree.value x
  above : ∀ (degree : Degree) x, score degree.value x ≤ upper degree x

variable {score : ℕ → QuadraticForm ℝ Coordinates} {loss : ℕ → ℝ}

private theorem mass_nonneg (x : Coordinates) : 0 ≤ mass x := by
  rw [mass_apply]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem odd_first_step (enclosure : Enclosed score) (step : Step mass (score 9) (score 11) (loss 9)) :
    (226966 : ℝ) / 10000000 < loss 9 := by
  have h := step.forced_loss mass_nonneg (enclosure.below .p9)
    (enclosure.above .p11) lower_9_count (Nat.lt_of_succ_le upper_11_count)
  norm_num at h ⊢
  exact h

theorem odd_candidate_rate_fails (enclosure : Enclosed score)
    (step : Step mass (score 9) (score 11) (loss 9)) : 8 / 495 < loss 9 := by
  linarith only [odd_first_step enclosure step]

theorem odd_prefix (enclosure : Enclosed score)
    (steps : ∀ p, 9 ≤ p → Step mass (score p) (score (p + 2)) (loss p)) :
    (1008768 : ℝ) / 10000000 < spent loss 9 9 := by
  have first := odd_first_step enclosure (steps 9 (by decide))
  have tail : Step mass (score 11) (score 27) (spent loss 11 8) :=
    prefixStep (start := 11) (by decide) steps 8
  have rest := tail.forced_loss mass_nonneg (enclosure.below .p11)
    (enclosure.above .p27) lower_11_count (Nat.lt_of_succ_le upper_27_count)
  rw [spent_add loss 9 1 8, spent_one]
  change _ < loss 9 + spent loss 11 8
  linarith only [first, rest]

theorem even_prefix (enclosure : Enclosed score) (first_nonneg : 0 ≤ loss 8)
    (steps : ∀ p, 8 ≤ p → Step mass (score p) (score (p + 2)) (loss p)) :
    (1013569 : ℝ) / 10000000 < spent loss 8 11 := by
  have second := (steps 10 (by decide)).forced_loss mass_nonneg
    (enclosure.below .p10) (enclosure.above .p12)
    lower_10_count (Nat.lt_of_succ_le upper_12_count)
  have third := (steps 12 (by decide)).forced_loss mass_nonneg
    (enclosure.below .p12) (enclosure.above .p14)
    lower_12_count (Nat.lt_of_succ_le upper_14_count)
  have fourth := (steps 14 (by decide)).forced_loss mass_nonneg
    (enclosure.below .p14) (enclosure.above .p16)
    lower_14_count (Nat.lt_of_succ_le upper_16_count)
  have tail : Step mass (score 16) (score 30) (spent loss 16 7) :=
    prefixStep (start := 16) (by decide) steps 7
  have rest := tail.forced_loss mass_nonneg (enclosure.below .p16)
    (enclosure.above .p30) lower_16_count (Nat.lt_of_succ_le upper_30_count)
  calc _ < loss 8 + (loss 10 + (loss 12 + (loss 14 + spent loss 16 7))) := by
         linarith only [first_nonneg, second, third, fourth, rest]
       _ = spent loss 8 11 := by
         rw [spent_add loss 8 1 10, spent_one]
         change _ = loss 8 + spent loss 10 10
         rw [spent_add loss 10 1 9, spent_one]
         change _ = loss 8 + (loss 10 + spent loss 12 9)
         rw [spent_add loss 12 1 8, spent_one]
         change _ = loss 8 + (loss 10 + (loss 12 + spent loss 14 8))
         rw [spent_add loss 14 1 7, spent_one]

theorem requested_budgets_fail (enclosure : Enclosed score) (first_nonneg : 0 ≤ loss 8)
    (steps : ∀ p, 8 ≤ p → Step mass (score p) (score (p + 2)) (loss p)) :
    (1 / 10 < spent loss 8 11) ∧ (1 / 10 < spent loss 9 9) := by
  have even := even_prefix enclosure first_nonneg steps
  have odd := odd_prefix enclosure fun p hp => steps p ((by decide : 8 ≤ 9).trans hp)
  constructor <;> linarith only [even, odd]

/-- The finite contradiction applies to the physical comparison across any exact mass frames. -/
theorem requested_physical_budgets_fail
    (physicalMass physicalScore : ℕ → QuadraticForm ℝ Coordinates)
    (frame : ∀ p, (physicalMass p).IsometryEquiv mass)
    (enclosure : Enclosed (fun p => (physicalScore p).comp (frame p).symm.toLinearEquiv.toLinearMap))
    (loss : ℕ → ℝ) (first_nonneg : 0 ≤ loss 8)
    (transport : ∀ p, 8 ≤ p → (physicalMass p).IsometryEquiv (physicalMass (p + 2)))
    (comparison : ∀ p (hp : 8 ≤ p) x,
      physicalScore p x - loss p * physicalMass p x ≤
        physicalScore (p + 2) (transport p hp x)) :
    (1 / 10 < spent loss 8 11) ∧ (1 / 10 < spent loss 9 9) :=
  requested_budgets_fail enclosure first_nonneg fun p hp =>
    Step.ofCoordinates (frame p) (frame (p + 2)) (transport p hp) (comparison p hp)

/-- info: 'Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur.TransferObstruction.requested_physical_budgets_fail' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms requested_physical_budgets_fail

end TransferObstruction

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.TwoActionSchur
