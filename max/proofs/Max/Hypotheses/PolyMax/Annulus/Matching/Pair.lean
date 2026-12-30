import Max.Hypotheses.PolyMax.Annulus.Matching.Sampling
import Mathlib.Data.Fintype.Sigma

/-! # A pair separated by little total weight

Sample from the family in proportion to integer weights. At a suitable
sample length, the packing bound forces a pair distinguished by at most
a constant times the reciprocal cube root of the number of labels.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {n C : ℕ} {R : Set (Set (Fin n))} {S : Finset (Fin n)}

/-- Sample length chosen just before the cubic bound becomes comparable to `m`. -/
private theorem length_exists (m C : ℕ) :
    ∃ k : ℕ, m < 16 * (C+1) * (k+1)^3 ∧ (k = 0 ∨ 2 * (C * (k+1)^3) ≤ m) := by
  have ex : ∃ k : ℕ, m < 16 * (C+1) * (k+1)^3 := by
    refine ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) ?_⟩
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases h : Nat.find ex with
  | zero => exact Or.inl rfl
  | succ k =>
    have lower := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
    right
    calc
      _ ≤ 2 * (C * (2*(k+1))^3) := by
        apply Nat.mul_le_mul_left
        exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _)
      _ = 16 * C * (k+1)^3 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.le_succ C))).trans lower

private theorem sep_bound {m P k L W d : ℕ} (pos : 0 < m) (le : L ≤ W)
    (small : k = 0 ∨ 2 * P ≤ m)
    (est : k * (m * L) ≤ k * (P * L) + 2 * W * (d * m)) :
    (k+1) * L ≤ (4*d+1) * W := by
  have core : k * L ≤ 4 * d * W := by
    rcases small with rfl | hp
    · simp
    apply Nat.le_of_mul_le_mul_left _ pos
    linarith only [est, Nat.mul_le_mul_left k (Nat.mul_le_mul_right L hp)]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add core le

private theorem least {α : Type} [Fintype α] [Nonempty α]
    (h : Cubic R C) (many : 1 < S.card)
    (A : α → Set (Fin n)) (ok : ∀ a, A a ∈ R) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ k : ℕ, S.card < 16 * (C+1) * (k+1)^3 ∧
      (k+1) * separation A x y ≤ (4*dimension C+1) * Fintype.card α := by
  let P := (S ×ˢ S).filter fun u => u.1 ≠ u.2
  have ne : P.Nonempty := by
    obtain ⟨x, hx, y, hy, neq⟩ := one_lt_card.mp many
    exact ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,neq⟩⟩
  obtain ⟨⟨x,y⟩, hp, min⟩ := exists_min_image P (fun u => separation A u.1 u.2) ne
  obtain ⟨mem, neq⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp mem
  have bound : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → separation A x y ≤ separation A u v :=
    fun u hu v hv uv => min (u,v) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩, uv⟩)
  obtain ⟨k, hk, small⟩ := length_exists S.card C
  refine ⟨x, hx, y, hy, neq, k, hk, sep_bound (by omega) ?_ small (h.packing ok bound k)⟩
  exact (card_filter_le _ _).trans (le_of_eq card_univ)

/-- Combined weight of the ranges that distinguish a particular pair. -/
def cost [Fintype R] (w : R → ℕ) (x y : Fin n) : ℕ :=
  ∑ r, if ¬ (x ∈ r.val ↔ y ∈ r.val) then w r else 0

/-- The quantitative pair lemma. The parameter `k+1` records the useful scale
without rounding real cube roots. -/
theorem Cubic.pair [Fintype R] [Nonempty R] (h : Cubic R C) (many : 1 < S.card)
    (w : R → ℕ) (pos : ∀ r, 0 < w r) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ k : ℕ, S.card < 16 * (C+1) * (k+1)^3 ∧
      (k+1) * cost w x y ≤ (4*dimension C+1) * ∑ r, w r := by
  let T := Σ r : R, Fin (w r)
  let A := fun t : T => t.1.val
  have ne : Nonempty T :=
    ⟨⟨Classical.arbitrary R, ⟨0, pos _⟩⟩⟩
  obtain ⟨x, hx, y, hy, xy, k, hk, bound⟩ := least h many A (fun t => t.1.property)
  refine ⟨x, hx, y, hy, xy, k, hk, ?_⟩
  have eq : separation A x y = cost w x y := by
    rw [separation, card_filter, Fintype.sum_sigma, cost]
    exact sum_congr rfl fun r _ => by
      by_cases b : x ∈ r.val ↔ y ∈ r.val
      · simp [A, b]
      · simp [A, b]
  rwa [eq, Fintype.card_sigma, show (∑ r, Fintype.card (Fin (w r))) = ∑ r, w r by simp] at bound

end

end Max.Hypotheses.PolyMax.Annulus.Matching
