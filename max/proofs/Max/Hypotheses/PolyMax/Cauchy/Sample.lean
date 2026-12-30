import Max.Hypotheses.PolyMax.Cauchy.Gap

/-! # Choosing the two orders to remove

If a sample of total multiplicity at least `n` exists, keep exactly `n`
conditions. Either all remaining points are in one projective gap, or two
consecutive points separate one pole from another.
-/

namespace Max.Hypotheses.PolyMax.Cauchy

open Finset
open scoped ENat

set_option autoImplicit false

variable {s : Finset ℝ}

private theorem distribute {n : ℕ} {f : ℝ → ℕ∞} (enough : n ≤ ∑ x ∈ s, f x) :
    ∃ k : ℝ → ℕ, ∑ x ∈ s, k x = n ∧ ∀ x ∈ s, ↑(k x) ≤ f x := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    have lt : (n : ℕ∞) < ∑ x ∈ s, f x := (ENat.coe_lt_coe.mpr (Nat.lt_succ_self n)).trans_le enough
    obtain ⟨k, size, fit⟩ := ih lt.le
    rw [← size, Nat.cast_sum] at lt
    obtain ⟨y, hy, hy'⟩ := exists_lt_of_sum_lt lt
    refine ⟨fun x => k x + if x = y then 1 else 0, ?_, ?_⟩
    · rw [sum_add_distrib, sum_ite_eq', if_pos hy, size]
    intro x hx
    by_cases eq : x = y
    · subst x
      simpa using (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr hy'
    · simpa [eq] using fit x hx

theorem select_orders {n : ℕ} {f : ℝ → ℕ∞} (enough : n ≤ ∑ x ∈ s, f x) :
    ∃ (t : Finset ℝ) (k : ℝ → ℕ), t ⊆ s ∧ ∑ x ∈ t, k x = n ∧
      (∀ x ∈ t, 0 < k x) ∧ (∀ x ∈ t, ↑(k x) ≤ f x) := by
  obtain ⟨k, size, fit⟩ := distribute enough
  exact ⟨s.filter (fun x => 0 < k x), k, filter_subset _ _,
    (sum_filter_of_ne fun _ _ h => Nat.pos_of_ne_zero h).trans size,
    fun _ h => (mem_filter.mp h).2, fun _ h => fit _ (mem_filter.mp h).1⟩

theorem reduce_orders {k : ℝ → ℕ} {r t : ℝ} (hr : r ∈ s) (ht : t ∈ s)
    (lt : r < t) (pos : ∀ x ∈ s, 0 < k x) :
    ∃ l : ℝ → ℕ, (∑ x ∈ s, l x) + 2 = ∑ x ∈ s, k x ∧
      (∀ x ∈ s, l x ≤ k x) ∧ l r + 1 = k r ∧ l t + 1 = k t := by
  let l (x) := if x = r ∨ x = t then k x - 1 else k x
  have eq (x) (hx : x ∈ s) :
      l x + (if x = r then 1 else 0) + (if x = t then 1 else 0) = k x := by
    have h := pos x hx
    have ne := lt.ne
    unfold l
    split_ifs <;> grind
  refine ⟨l, ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [← sum_congr rfl eq, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
      if_pos hr, if_pos ht, add_assoc]
  · exact le_trans (Nat.le_add_right _ _) ((Nat.le_add_right _ _).trans (eq x hx).le)
  · simpa [lt.ne] using eq r hr
  · simpa [lt.ne'] using eq t ht

variable {ι : Type*} {I : Finset ι} {a : ι → ℝ}

private theorem separating_pair (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i)
    (mixed : ¬ ProjectiveGap I a s) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ x ∈ s, ∃ y ∈ s,
      x < a i ∧ a i < y ∧ (a j < x ∨ y < a j) := by
  unfold ProjectiveGap at mixed
  push Not at mixed
  obtain ⟨x, hx, y, hy, i, hi, j, hj, bad⟩ := mixed
  have p := away x hx i hi
  have q := away x hx j hj
  have u := away y hy i hi
  have v := away y hy j hj
  by_cases sep : (x < a i ↔ y < a i)
  · refine ⟨j, hj, i, hi, ?_⟩
    by_cases h : x < a j
    · exact ⟨x, hx, y, hy, by grind⟩
    · exact ⟨y, hy, x, hx, by grind⟩
  · refine ⟨i, hi, j, hj, ?_⟩
    by_cases h : x < a i
    · exact ⟨x, hx, y, hy, by grind⟩
    · exact ⟨y, hy, x, hx, by grind⟩

theorem adjacent_pair (away : ∀ x ∈ s, ∀ i ∈ I, x ≠ a i)
    (mixed : ¬ ProjectiveGap I a s) :
    ∃ i ∈ I, ∃ j ∈ I, ∃ r ∈ s, ∃ t ∈ s,
      r < a i ∧ a i < t ∧ (a j < r ∨ t < a j) ∧ ∀ z ∈ Set.Ioo r t, z ∉ s := by
  obtain ⟨i, hi, j, hj, x, hx, y, hy, p, q, outside⟩ := separating_pair away mixed
  let L := s.filter (· < a i)
  let R := s.filter (a i < ·)
  have lx : x ∈ L := mem_filter.mpr ⟨hx, p⟩
  have ry : y ∈ R := mem_filter.mpr ⟨hy, q⟩
  let l : L.Nonempty := ⟨x, lx⟩
  let r : R.Nonempty := ⟨y, ry⟩
  have left := mem_filter.mp (L.max'_mem l)
  have right := mem_filter.mp (R.min'_mem r)
  refine ⟨i, hi, j, hj, L.max' l, left.1, R.min' r, right.1, left.2, right.2,
    outside.imp (fun h => h.trans_le (L.le_max' x lx)) (fun h => (R.min'_le y ry).trans_lt h), ?_⟩
  intro z hz h
  rcases (away z h i hi).lt_or_gt with lt | lt
  · exact hz.1.not_ge (L.le_max' z (mem_filter.mpr ⟨h, lt⟩))
  · exact hz.2.not_ge (R.min'_le z (mem_filter.mpr ⟨h, lt⟩))

end Max.Hypotheses.PolyMax.Cauchy
