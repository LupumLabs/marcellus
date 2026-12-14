import Navier.PathOccupation.PathInformation

/-! An upper receipt can enclose each reference occupation and local charge
instead of carrying the exact reference law in the checker. -/

namespace Navier.PathOccupation.PathInformation

open scoped BigOperators

variable {α : Type*} [Fintype α]

/-- Each link bounds the charge at the current stage and propagates the
occupation enclosure through the same reference kernel. -/
inductive Budget (α : Type*) [Fintype α] : List (Stage α) → (α → ℝ) → Type _ where
  | done (bound : α → ℝ) : Budget α [] bound
  | step {stage : Stage α} {rest : List (Stage α)} {bound next : α → ℝ}
      (charge : α → ℝ)
      (charge_le : ∀ i, stage.chiSquareRow i ≤ charge i)
      (carry_le : ∀ i, carry bound stage.reference i ≤ next i)
      (tail : Budget α rest next) : Budget α (stage :: rest) bound

/-- The quadratic cost uses the occupation enclosure before each stage. -/
noncomputable def Budget.cost : {stages : List (Stage α)} → {bound : α → ℝ} →
    Budget α stages bound → ℝ
  | _, _, .done _ => 0
  | _, bound, .step charge _ _ tail => (∑ i, bound i * charge i) + tail.cost

private theorem Budget.occupation_le {stages : List (Stage α)} {bound : α → ℝ}
    (budget : Budget α stages bound) {μ : α → ℝ} (nonneg : ∀ i, 0 ≤ μ i)
    (start : ∀ i, μ i ≤ bound i) :
    occupationSum Stage.chiSquareRow μ stages ≤ budget.cost := by
  induction budget generalizing μ with
  | done _ => exact le_rfl
  | @step stage rest bound next charge charge_le carry_le tail ih =>
    have next_le (j : α) : carry μ stage.reference j ≤ next j := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans (carry_le j)
      exact mul_le_mul_of_nonneg_right (start i) (stage.reference.nonneg i j)
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (ih (carry_nonneg nonneg _) next_le)
    have local_nonneg := stage.chiSquareRow_nonneg i
    exact (mul_le_mul_of_nonneg_left (charge_le i) (nonneg i)).trans
      (mul_le_mul_of_nonneg_right (start i) (local_nonneg.trans (charge_le i)))

theorem Budget.chiSquare_le {stages : List (Stage α)} {bound ℓ : α → ℝ}
    (budget : Budget α stages bound) (start : ∀ i, |ℓ i| ≤ bound i) :
    chiSquareBudget ℓ stages ≤ budget.cost :=
  budget.occupation_le (fun i => abs_nonneg (ℓ i)) start

/-- This is the comparison checked against the claimed row tolerance. -/
theorem Budget.rowDistance_le {stages : List (Stage α)} {bound ℓ : α → ℝ}
    (budget : Budget α stages bound) (start : ∀ i, |ℓ i| ≤ bound i)
    (mass : rowMass ℓ ≤ 3 / 16) {ε : ℝ} (tolerance : 0 ≤ ε)
    (paid : (3 / 8) * budget.cost ≤ ε ^ 2) :
    rowDistance (transportActual ℓ stages) (transportReference ℓ stages) ≤ ε := by
  have nonneg : 0 ≤ rowDistance (transportActual ℓ stages) (transportReference ℓ stages) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (sq_le_sq₀ nonneg tolerance).mp
  exact (signedRow_sq_le_three_eighths_mul_chiSquare ℓ stages mass).trans <|
    (mul_le_mul_of_nonneg_left (budget.chiSquare_le start) (by norm_num)).trans paid

end Navier.PathOccupation.PathInformation
