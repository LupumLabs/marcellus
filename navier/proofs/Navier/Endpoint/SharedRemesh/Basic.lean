import Navier.Endpoint.JointProbeBudget

/-! A shared remesh acts on both amount columns with the same transfer matrix. -/

namespace Navier.Endpoint.SharedRemesh

open JointProbeBudget Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The positive part of a thresholded difference, summed over the mesh. -/
def hinge {n : ℕ} (a r : Amount n) (t : ℝ) : ℝ :=
  ∑ i, max ((1 - t) * a i - t * r i) 0

theorem hinge_transfer {n m : ℕ} (T : Transfer n m) (a r : Amount n) (t : ℝ) :
    hinge (T.matrix *ᵥ a) (T.matrix *ᵥ r) t ≤ hinge a r t := by
  let d := (1 - t) • a - t • r
  have linear : (1 - t) • (T.matrix *ᵥ a) - t • (T.matrix *ᵥ r) = T.matrix *ᵥ d := by
    simp only [d, Matrix.mulVec_sub, Matrix.mulVec_smul]
  change (∑ i, max (((1 - t) • (T.matrix *ᵥ a) - t • (T.matrix *ᵥ r)) i) 0) ≤
    ∑ j, max (d j) 0
  rw [linear]
  calc
    _ ≤ ∑ i, (T.matrix *ᵥ (fun j => max (d j) 0)) i := by
      apply Finset.sum_le_sum
      intro i _
      refine max_le ?_ ?_
      · change (∑ j, T.matrix i j * d j) ≤ ∑ j, T.matrix i j * max (d j) 0
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (T.nonneg i j)
      · change 0 ≤ ∑ j, T.matrix i j * max (d j) 0
        exact Finset.sum_nonneg fun j _ => mul_nonneg (T.nonneg i j) (le_max_right _ _)
    _ = _ := T.preserves_mass _

private theorem mix_threshold (a r s t x y : ℝ) (hsum : x + y = 1) :
    (1 - (x * s + y * t)) * a - (x * s + y * t) * r =
      x * ((1 - s) * a - s * r) + y * ((1 - t) * a - t * r) := by
  have h : 1 - (x * s + y * t) = x * (1 - s) + y * (1 - t) := by
    linear_combination -hsum
  rw [h]
  ring

private theorem hinge_mix_le {n : ℕ} (a r : Amount n) (s t : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 1) :
    hinge a r (x * s + y * t) ≤ x * hinge a r s + y * hinge a r t := by
  simp only [hinge, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mix_threshold _ _ _ _ _ _ hsum]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hx)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hy))
    (add_nonneg (mul_nonneg hx (le_max_right _ _)) (mul_nonneg hy (le_max_right _ _)))

private theorem hinge_mix_eq {n : ℕ} {a r : Amount n} (ha : ∀ i, 0 ≤ a i)
    (hr : ∀ i, 0 ≤ r i) {s t x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 1)
    (hs : s ≤ t) (noKnot : ∀ i, 0 < a i + r i → a i / (a i + r i) ≤ s ∨ t ≤ a i / (a i + r i)) :
    hinge a r (x * s + y * t) = x * hinge a r s + y * hinge a r t := by
  simp only [hinge, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mix_threshold _ _ _ _ _ _ hsum]
  by_cases hw : 0 < a i + r i
  · have factored (u : ℝ) : (1 - u) * a i - u * r i = (a i + r i) * (a i / (a i + r i) - u) := by
      rw [mul_sub, mul_div_cancel₀ _ hw.ne']
      ring
    rcases noKnot i hw with left | right
    · have lo : (1 - s) * a i - s * r i ≤ 0 := by
        rw [factored]
        exact mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr left)
      have hi : (1 - t) * a i - t * r i ≤ 0 := by
        rw [factored]
        exact mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr (left.trans hs))
      rw [max_eq_right (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx lo)
        (mul_nonpos_of_nonneg_of_nonpos hy hi)), max_eq_right lo, max_eq_right hi]
      simp
    · have lo : 0 ≤ (1 - s) * a i - s * r i := by
        rw [factored]
        exact mul_nonneg hw.le (sub_nonneg.mpr (hs.trans right))
      have hi : 0 ≤ (1 - t) * a i - t * r i := by
        rw [factored]
        exact mul_nonneg hw.le (sub_nonneg.mpr right)
      rw [max_eq_left (add_nonneg (mul_nonneg hx lo) (mul_nonneg hy hi)),
        max_eq_left lo, max_eq_left hi]
  · have hza : a i = 0 := by linarith [ha i, hr i]
    have hzr : r i = 0 := by linarith [ha i, hr i]
    simp [hza, hzr]

private theorem hinge_zero {n : ℕ} {a r : Amount n} (ha : ∀ i, 0 ≤ a i) :
    hinge a r 0 = ∑ i, a i := by
  apply Finset.sum_congr rfl
  intro i _
  simp [max_eq_left (ha i)]

private theorem hinge_one {n : ℕ} {a r : Amount n} (hr : ∀ i, 0 ≤ r i) :
    hinge a r 1 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [max_eq_right (neg_nonpos.mpr (hr i))]

/-- The two endpoints follow from nonnegativity and the actual mass equality.
Between source knots the source hinge is affine and the target hinge is convex. -/
theorem hinge_le_of_source_knots {n m : ℕ} {a r : Amount n} {A R : Amount m}
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hR : ∀ i, 0 ≤ R i)
    (hmass : (∑ i, a i) = ∑ i, A i)
    (hknots : ∀ i, 0 < a i → 0 < r i →
      hinge A R (a i / (a i + r i)) ≤ hinge a r (a i / (a i + r i))) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, hinge A R t ≤ hinge a r t := by
  classical
  let knots := insert 0 (insert 1 ((Finset.univ.filter fun i => 0 < a i + r i).image
    fun i => a i / (a i + r i)))
  have atZero : hinge A R 0 ≤ hinge a r 0 := by rw [hinge_zero ha, hinge_zero hA, hmass]
  have atOne : hinge A R 1 ≤ hinge a r 1 := by rw [hinge_one hr, hinge_one hR]
  have atKnot {u : ℝ} (hu : u ∈ knots) : hinge A R u ≤ hinge a r u := by
    simp only [knots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu
    rcases hu with rfl | rfl | ⟨i, _, rfl⟩
    · exact atZero
    · exact atOne
    · rcases (ha i).eq_or_lt with hzero | hai
      · simpa only [← hzero, zero_div] using atZero
      · rcases (hr i).eq_or_lt with hzero | hri
        · simpa only [← hzero, add_zero, div_self hai.ne'] using atOne
        · exact hknots i hai hri
  intro t ht
  let lower := knots.filter (· ≤ t)
  let upper := knots.filter (t ≤ ·)
  have lowerNonempty : lower.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp [knots], ht.1⟩⟩
  have upperNonempty : upper.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨by simp [knots], ht.2⟩⟩
  let lo := lower.max' lowerNonempty
  let hi := upper.min' upperNonempty
  obtain ⟨loKnot, loLe⟩ := Finset.mem_filter.mp (Finset.max'_mem lower lowerNonempty)
  obtain ⟨hiKnot, hiLe⟩ := Finset.mem_filter.mp (Finset.min'_mem upper upperNonempty)
  change lo ≤ t at loLe
  change t ≤ hi at hiLe
  by_cases heq : lo = hi
  · have h : t = lo := le_antisymm (heq ▸ hiLe) loLe
    exact h ▸ atKnot loKnot
  have hlt := lt_of_le_of_ne (loLe.trans hiLe) heq
  have width : 0 < hi - lo := sub_pos.mpr hlt
  let y := (t - lo) / (hi - lo)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr loLe) width.le
  have hx : 0 ≤ 1 - y := sub_nonneg.mpr ((div_le_one width).mpr (sub_le_sub_right hiLe lo))
  have hsum : 1 - y + y = 1 := by ring
  have mix : (1 - y) * lo + y * hi = t := by
    calc
      _ = lo + y * (hi - lo) := by ring
      _ = lo + (t - lo) := by rw [show y * (hi - lo) = t - lo from div_mul_cancel₀ _ width.ne']
      _ = _ := by ring
  have noKnot (i : Fin (n + 1)) (hw : 0 < a i + r i) :
      a i / (a i + r i) ≤ lo ∨ hi ≤ a i / (a i + r i) := by
    have hk : a i / (a i + r i) ∈ knots := by
      simp only [knots, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr (Or.inr ⟨i, hw, rfl⟩)
    rcases le_total (a i / (a i + r i)) t with h | h
    · exact Or.inl (Finset.le_max' lower _ (Finset.mem_filter.mpr ⟨hk, h⟩))
    · exact Or.inr (Finset.min'_le upper _ (Finset.mem_filter.mpr ⟨hk, h⟩))
  calc
    hinge A R t ≤ (1 - y) * hinge A R lo + y * hinge A R hi := by
      rw [← mix]
      exact hinge_mix_le A R lo hi hx hy hsum
    _ ≤ (1 - y) * hinge a r lo + y * hinge a r hi :=
      add_le_add (mul_le_mul_of_nonneg_left (atKnot loKnot) hx)
        (mul_le_mul_of_nonneg_left (atKnot hiKnot) hy)
    _ = hinge a r t := by rw [← hinge_mix_eq ha hr hx hy hsum hlt.le noKnot, mix]

end

end Navier.Endpoint.SharedRemesh
