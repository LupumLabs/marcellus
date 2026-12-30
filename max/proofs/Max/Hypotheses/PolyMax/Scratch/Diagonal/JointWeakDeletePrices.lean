import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSlots

/-! # Geometric prices on the same signed and weighted inventory

The upper price is the number of opposing donors missed by a
well-conditioned plane at each row. The lower price subtracts
the greatest possible overlap of the finite normal menu, with a
two-label allowance. It bounds the cost of the local certification
method only. A missing certificate does not imply a stopped branch.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePrices

open Electrostatics Resolution.SplitScale Level JointTailCensus
open JointWeakFloor JointMixedRoot JointMixedStrong JointMixedBalance
open JointWeakDeleteCharge JointWeakDeletePlane JointWeakDeleteSlots
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {s : Sample p q 0 z} {τ c : ℝ} {j : Fin n}
  {ask : Space → ℕ}

def Plan (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) (ask : Space → ℕ) :=
  ∀ x ∈ strong s τ r, 0 < JointMixedRoot.weight s τ x →
    ∃ G L : ℕ, ∃ e : Space, Gain p q x G ∧ ‖e‖ = 1 ∧ JointWeakDeleteFast.Plane p q x L e ∧
      missed p q x j G L e ≤ ask x

def cost (s : Sample p q 0 z) (τ : ℝ) (r : ℕ) (ask : Space → ℕ) :=
  ∑ x ∈ strong s τ r, (ask x : ℝ≥0∞) * JointMixedRoot.weight s τ x

def bill (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :=
  cost s τ r (fun x => lack p q x j (JointWeakDeleteHeavy.depth n))

theorem upper (active : ∃ i, q i ≠ 0) (plan : Plan s τ j r ask) :
    residual s τ j r ≤ cost s τ r ask := by
  apply Finset.sum_le_sum
  intro x hx
  rcases eq_or_lt_of_le (show 0 ≤ JointMixedRoot.weight s τ x from bot_le) with zero|pos
  · rw [← zero,mul_zero,mul_zero]
  obtain ⟨G,L,e,gain,unit,fast,price⟩ := plan x hx pos
  have root := JointTailCensus.regular s x (Finset.mem_filter.mp hx).1
  exact mul_le_mul_left (Nat.cast_le.mpr
    ((JointWeakDeleteSlots.upper active root gain unit fast j).trans price)) _

theorem actual (active : ∃ i, q i ≠ 0) (plan : Plan s τ j r ask) :
    score s τ j r ≤ cost s τ r ask :=
  (JointWeakDeleteCharge.bound active s τ j r).trans (upper active plan)

theorem lower (hn : 512 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (f : Floor p q τ) (hc : 0 ≤ c) (th : Thick p q c) (s : Sample p q 0 z) (j : Fin n)
    (r : ℕ) : bill s τ j r ≤ residual s τ j r := by
  unfold bill cost
  apply Finset.sum_le_sum
  intro x hx
  rcases eq_or_lt_of_le (show 0 ≤ JointMixedRoot.weight s τ x from bot_le) with zero|pos
  · rw [← zero,mul_zero,mul_zero]
  have row := (Finset.mem_filter.mp hx).1
  have root := JointTailCensus.regular s x row
  have low := JointWeakDeleteHeavy.thin hn hp hq f s row pos
  exact mul_le_mul_left (Nat.cast_le.mpr (JointWeakDeleteSlots.lower hc th root low j)) _

theorem necessary (hn : 512 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (f : Floor p q τ) (hc : 0 ≤ c) (th : Thick p q c) (plan : Plan s τ j r ask) :
    bill s τ j r ≤ cost s τ r ask :=
  (lower hn hp hq f hc th s j r).trans (upper ⟨j,hq j⟩ plan)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePrices
