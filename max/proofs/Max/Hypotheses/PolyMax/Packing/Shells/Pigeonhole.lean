import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.NormNum

/-! # Counting simultaneous slow steps of two nondecreasing sequences -/

namespace Max.Hypotheses.PolyMax.Packing.Shells

open Finset

set_option autoImplicit false
noncomputable section

private def jumps (A : ℕ → ℝ) (m : ℕ) := (range m).filter fun j => 2 * A j < A (j+1)

private theorem jump_bound {A : ℕ → ℝ} {m d : ℕ} (pos : 0 < A 0)
    (mono : ∀ j < m, A j ≤ A (j+1)) (bound : A m ≤ 2^d * A 0) :
    (jumps A m).card ≤ d := by
  have step (k : ℕ) (hk : k ≤ m) : 2^(jumps A k).card * A 0 ≤ A k := by
    induction k with
    | zero => simp [jumps]
    | succ k ih =>
      have a := ih (by omega)
      have eq : jumps A (k+1) =
          if 2 * A k < A (k+1) then insert k (jumps A k) else jumps A k := by
        rw [jumps, range_add_one, filter_insert]
        rfl
      rw [eq]
      split_ifs with h
      · have out : k ∉ jumps A k := by simp [jumps]
        rw [card_insert_of_notMem out, pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left a (by norm_num)).trans h.le
      exact a.trans (mono k hk)
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((mul_le_mul_iff_left₀ pos).mp ((step m le_rfl).trans bound))

theorem good_steps {A B : ℕ → ℝ} {m d : ℕ}
    (pa : 0 < A 0) (pb : 0 < B 0)
    (ma : ∀ j < m, A j ≤ A (j+1)) (mb : ∀ j < m, B j ≤ B (j+1))
    (ba : A m ≤ 2^d * A 0) (bb : B m ≤ 2^d * B 0) :
    ∃ S : Finset ℕ, m - 2*d ≤ S.card ∧
      ∀ j ∈ S, j < m ∧ A (j+1) ≤ 2 * A j ∧ B (j+1) ≤ 2 * B j := by
  let bad := jumps A m ∪ jumps B m
  have sub : bad ⊆ range m := union_subset (filter_subset _ _) (filter_subset _ _)
  have card : bad.card ≤ d + d := (card_union_le _ _).trans
    (Nat.add_le_add (jump_bound pa ma ba) (jump_bound pb mb bb))
  refine ⟨range m \ bad, ?_, ?_⟩
  · have e := card_sdiff_add_card_eq_card sub
    rw [card_range] at e
    omega
  intro j hj
  obtain ⟨h, out⟩ := mem_sdiff.mp hj
  exact ⟨mem_range.mp h, le_of_not_gt (fun a => out (mem_union_left _ (mem_filter.mpr ⟨h,a⟩))),
    le_of_not_gt (fun b => out (mem_union_right _ (mem_filter.mpr ⟨h,b⟩)))⟩

end
end Max.Hypotheses.PolyMax.Packing.Shells
