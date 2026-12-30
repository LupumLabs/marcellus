import Max.Hypotheses.PolyMax.Annulus.Path.Basic
import Mathlib.Data.Finset.Max

/-! # Level crossings and variation of an ordered finite sample

Clip at the second-highest value. Only edges crossing this level lose
variation, and each loses the same amount. This gives a finite argument
for arbitrary real levels, including ties.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Path

open Finset

set_option autoImplicit false

variable {n k : ℕ}

private theorem clip_edge {a c x y : ℝ} (ca : c < a)
    (hx : x ≤ c ∨ x = a) (hy : y ≤ c ∨ y = a) :
    |x - y| = |min x c - min y c| + if ¬ (x ≤ c ↔ y ≤ c) then a-c else 0 := by
  rcases hx with hx | rfl <;> rcases hy with hy | rfl
  · simp [hx, hy]
  · rw [min_eq_left hx, min_eq_right ca.le, abs_of_nonpos (sub_nonpos.mpr (hx.trans ca.le)),
      abs_of_nonpos (sub_nonpos.mpr hx), if_pos (by simp [hx, ca.not_ge])]
    ring
  · rw [min_eq_left hy, min_eq_right ca.le, abs_of_nonneg (sub_nonneg.mpr (hy.trans ca.le)),
      abs_of_nonneg (sub_nonneg.mpr hy), if_pos (by simp [hy, ca.not_ge])]
    ring
  · simp

private theorem clip_delta (f : Fin n → ℝ) {a c : ℝ} (ca : c < a)
    (h : ∀ i, f i ≤ c ∨ f i = a) :
    ∑ i, |f (src i) - f (dst i)| =
      (∑ i, |min (f (src i)) c - min (f (dst i)) c|) +
        (crossings {i | f i ≤ c} : ℝ) * (a-c) := by
  classical
  rw [crossings, ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => clip_edge ca (h (src i)) (h (dst i))

private theorem levels (s : Finset ℝ) {l u : ℝ} (lu : l ≤ u)
    (hs : ∀ a ∈ s, l < a ∧ a ≤ u) (f : Fin n → ℝ)
    (vals : ∀ i, f i ∈ insert l s)
    (cut : ∀ t : ℝ, crossings {i | f i ≤ t} ≤ k) :
    ∑ i, |f (src i) - f (dst i)| ≤ (k : ℝ) * (u-l) := by
  induction s using Finset.induction_on_max generalizing u f with
  | empty =>
    have h : ∀ i, f i = l := by simpa using vals
    simp only [h, sub_self, abs_zero, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lu)
  | insert a s ha ih =>
    obtain ⟨la, au⟩ := hs a (mem_insert_self _ _)
    have ne : (insert l s).Nonempty := ⟨l, mem_insert_self _ _⟩
    let c := (insert l s).max' ne
    have hc : c ∈ insert l s := max'_mem _ ne
    have le (x : ℝ) (hx : x ∈ insert l s) : x ≤ c := le_max' _ x hx
    have ca : c < a := by
      rcases mem_insert.mp hc with eq | h
      · exact eq.symm ▸ la
      · exact ha _ h
    have val (i : Fin n) : f i ∈ insert l s ∨ f i = a := by
      simpa only [mem_insert, or_left_comm, or_assoc, or_comm] using vals i
    have edge (i : Fin n) : f i ≤ c ∨ f i = a := (val i).imp_left (le _)
    have clipped : ∑ i, |min (f (src i)) c - min (f (dst i)) c| ≤ (k : ℝ) * (c-l) := by
      apply ih (le l (mem_insert_self _ _)) _ (fun i => min (f i) c)
      · intro i
        rcases val i with hx | hx
        · rwa [min_eq_left (le _ hx)]
        · rwa [hx, min_eq_right ca.le]
      · intro t
        by_cases h : c ≤ t
        · simp [crossings, fun i => (min_le_right (f i) c).trans h]
        · simpa only [min_le_iff, h, or_false] using cut t
      · intro x hx
        exact ⟨(hs _ (mem_insert_of_mem hx)).1, le _ (mem_insert_of_mem hx)⟩
    rw [clip_delta f ca edge]
    calc
      _ ≤ (k : ℝ) * (c-l) + k * (a-c) := add_le_add clipped
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cut c)) (sub_nonneg.mpr ca.le))
      _ = (k : ℝ) * (a-l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right au _) (Nat.cast_nonneg _)

/-- If every sublevel set cuts at most `k` edges, total variation is bounded by
`k` times the length of the containing interval. -/
theorem sum_abs_sub_le {f : Fin n → ℝ} {l u : ℝ} (lu : l ≤ u)
    (lo : ∀ i, l ≤ f i) (hi : ∀ i, f i ≤ u)
    (cut : ∀ t : ℝ, crossings {i | f i ≤ t} ≤ k) :
    ∑ i, |f (src i) - f (dst i)| ≤ (k : ℝ) * (u-l) := by
  refine levels ((univ.image f).filter (l < ·)) lu ?_ f ?_ cut
  · intro a ha
    obtain ⟨ha, lt⟩ := mem_filter.mp ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact ⟨lt, hi i⟩
  · intro i
    rcases (lo i).eq_or_lt with eq | lt
    · exact mem_insert.mpr (Or.inl eq.symm)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem f (mem_univ i), lt⟩)

end Max.Hypotheses.PolyMax.Annulus.Path
