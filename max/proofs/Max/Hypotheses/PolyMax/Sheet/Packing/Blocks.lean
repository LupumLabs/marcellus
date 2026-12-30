import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large disjoint blocks in a directed graph with one neighbor per vertex

A uniform random two-coloring cuts a quarter of the edges in a specified
direction. Their tails form an independent set. Split it into any fixed
number of disjoint blocks, losing only a constant factor in their sizes.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

private theorem quarter (i j : Fin n) (ne : i ≠ j) :
    Fintype.card (Fin n → Bool) ≤
      4 * #{f : Fin n → Bool | f i = true ∧ f j = false} := by
  let good (f : Fin n → Bool) := f i = true ∧ f j = false
  let fix (f : Fin n → Bool) (k : Fin n) :=
    if k = i then true else if k = j then false else f k
  let code (f : Fin n → Bool) : (Bool × Bool) × {g // good g} :=
    ((f i, f j), ⟨fix f, by simp [good,fix, Ne.symm ne]⟩)
  have inj : Function.Injective code := by
    intro f g eq
    have hi : f i = g i := congrArg (fun c => c.1.1) eq
    have hj : f j = g j := congrArg (fun c => c.1.2) eq
    have rest : fix f = fix g := congrArg (fun c => c.2.val) eq
    funext k
    by_cases h : k = i
    · exact h ▸ hi
    by_cases h' : k = j
    · exact h' ▸ hj
    simpa [fix, h, h'] using congrFun rest k
  have le := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype good,
    show 2 * 2 = (4 : ℕ) by decide] using le

/-- Many labels other than j have their prescribed neighbor outside one common set. -/
theorem independent (h : Fin n → Fin n) (move : ∀ i, h i ≠ i) (j : Fin n) :
    ∃ S : Finset (Fin n), j ∉ S ∧ n - 1 ≤ 4 * S.card ∧ ∀ i ∈ S, h i ∉ S := by
  let A := (univ : Finset (Fin n)).erase j
  let cut (f : Fin n → Bool) := A.filter fun i => f i = true ∧ f (h i) = false
  have total : (∑ _ : Fin n → Bool, (n-1)) ≤ ∑ f : Fin n → Bool, 4 * (cut f).card := by
    rw [← mul_sum]
    have he : ∑ f : Fin n → Bool, (cut f).card =
        ∑ i ∈ A, #{f : Fin n → Bool | f i = true ∧ f (h i) = false} := by
      have count {α : Type} (B : Finset α) (P : α → Prop) [DecidablePred P] :
          (B.filter P).card = ∑ x ∈ B, if P x then 1 else 0 := by simp
      simp only [cut, count]
      rw [sum_comm]
    rw [he, mul_sum, sum_const, nsmul_eq_mul, card_univ, mul_comm]
    have size : A.card = n - 1 := by simp [A]
    rw [← size]
    simpa using sum_le_sum (s := A) (fun i _ => quarter i (h i) (move i).symm)
  obtain ⟨f, -, size⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨cut f, by simp [cut, A], size, ?_⟩
  intro i hi hm
  exact (by decide : true ≠ false) ((mem_filter.mp hm).2.1.symm.trans (mem_filter.mp hi).2.2)

/-- Disjoint subsets of a common specified size. -/
theorem divide (S : Finset (Fin n)) (b k : ℕ) (pos : 0 < k) (enough : b * k ≤ S.card) :
    ∃ F : Finset (Finset (Fin n)), F.card = b ∧
      (∀ E ∈ F, E ⊆ S ∧ E.card = k) ∧ (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
  induction b generalizing S with
  | zero => exact ⟨∅, by simp⟩
  | succ b ih =>
    rw [Nat.succ_mul] at enough
    obtain ⟨E, sub, size⟩ := exists_subset_card_eq (s := S) (n := k) (by omega)
    obtain ⟨F, card, subs, pair⟩ := ih (S \ E) (by
      rw [card_sdiff_of_subset sub, size]
      omega)
    have disjoint (B) (hB : B ∈ F) : Disjoint E B := by
      exact Finset.disjoint_left.mpr fun _ he hb => (mem_sdiff.mp ((subs B hB).1 hb)).2 he
    have fresh : E ∉ F := by
      intro mem
      have empty := disjoint_self.mp (disjoint E mem)
      simp [empty] at size
      omega
    refine ⟨insert E F, by rw [card_insert_of_notMem fresh, card], ?_, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | old
      · exact ⟨sub, size⟩
      exact ⟨(subs B old).1.trans sdiff_subset, (subs B old).2⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨pair, fun B hB _ => disjoint B hB⟩

end
end Max.Hypotheses.PolyMax.Sheet.Packing
