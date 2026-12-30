import Max.Hypotheses.PolyMax.Annulus.Matching.Budget
import Max.Hypotheses.PolyMax.Annulus.Matching.Ordering

/-! # A low-crossing path for ranges of cubic dual shatter growth

Choose a cheap pair by the finite packing argument, delete the first label,
and quadruple the weights of ranges distinguishing it from the second.
After recursion, insert it next to the second label. The factor of four
pays for the at most two new crossings on each affected range.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Matching

open Finset
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {n C : ℕ} {R : Set (Set (Fin n))}

private def bump (w : R → ℕ) (x y : Fin n) (r : R) :=
  w r * 2 ^ (2 * step r.val x y)

private theorem bump_sum [Fintype R] (w : R → ℕ) (x y : Fin n) :
    ∑ r, bump w x y r = (∑ r, w r) + 3 * cost w x y := by
  rw [cost, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold bump step
  split <;> norm_num
  ring

private theorem insert_bound (w : R → ℕ) (r : R) {l t : List (Fin n)} {x y : Fin n}
    (h : toll r.val t ≤ toll r.val l + 2 * step r.val x y) :
    (w r : ℝ) * 2 ^ toll r.val t ≤ (bump w x y r : ℝ) * 2 ^ toll r.val l := by
  calc
    _ ≤ (w r : ℝ) * 2 ^ (toll r.val l + 2 * step r.val x y) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (Nat.cast_nonneg _)
    _ = _ := by rw [bump, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

private theorem short (S : Finset (Fin n)) (small : S.card ≤ 1) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = S ∧ ∀ s, toll s l = 0 := by
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [card_eq_zero.mp h]
    exact ⟨[], by simp [toll]⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp (le_antisymm small h)
    exact ⟨[i], by simp [toll]⟩

private theorem construct [Fintype R] [Nonempty R] (h : Cubic R C)
    (S : Finset (Fin n)) (w : R → ℕ) (pos : ∀ r, 0 < w r) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = S ∧ ∀ r : R,
      (w r : ℝ) * 2 ^ toll r.val l ≤ ((∑ r, w r : ℕ) : ℝ) * factor C S.card := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases small : S.card ≤ 1
    · obtain ⟨l, uniq, enum, no⟩ := short S small
      refine ⟨l, uniq, enum, fun r => ?_⟩
      rw [no, pow_zero, mul_one]
      exact (Nat.cast_le.mpr (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ r))).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_factor _ _))
    obtain ⟨x, hx, y, hy, xy, k, size, cheap⟩ := h.pair (lt_of_not_ge small) w pos
    have positive (r : R) : 0 < bump w x y r := Nat.mul_pos (pos _) (by positivity)
    obtain ⟨l, uniq, enum, estimate⟩ := ih (S.erase x) (erase_ssubset hx) _ positive
    have ox : x ∉ l := by rw [← List.mem_toFinset, enum]; exact notMem_erase _ _
    have iy : y ∈ l := by rw [← List.mem_toFinset, enum]; exact mem_erase.mpr ⟨xy.symm, hy⟩
    obtain ⟨t, unique, eq, add⟩ := insert_near uniq ox iy
    refine ⟨t, unique, by rw [eq, enum, insert_erase hx], fun r => ?_⟩
    refine ((insert_bound w r (add r.val)).trans (estimate r)).trans ?_
    rw [bump_sum, ← card_erase_add_one hx]
    rw [← card_erase_add_one hx] at size
    exact factor_step size cheap

/-- For a fixed cubic shatter bound one permutation of the labels cuts
every range at most a constant times `n^(2/3)` times. The inequality is
cubed so that the conclusion involves only natural numbers. -/
theorem path (C : ℕ) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ R : Set (Set (Fin n)), Cubic R C →
      ∃ e : Equiv.Perm (Fin n), ∀ s ∈ R, Path.crossings (e ⁻¹' s) ^ 3 ≤ K * n^2 := by
  refine ⟨budget C, fun n R h => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · exact ⟨Equiv.refl _, fun _ _ => by simp [Path.crossings]⟩
  rcases R.eq_empty_or_nonempty with rfl | ne
  · exact ⟨Equiv.refl _, by simp⟩
  haveI : Nonempty R := ne.to_subtype
  obtain ⟨l, uniq, all, bound⟩ := construct h univ (fun _ => 1) (fun _ => Nat.one_pos)
  obtain ⟨e, order⟩ := ordering uniq all
  refine ⟨e, fun s hs => ?_⟩
  rw [order]
  apply budget_bound pos h.card_le
  simpa using bound ⟨s, hs⟩

end

end Max.Hypotheses.PolyMax.Annulus.Matching
