import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # At most one upward crossing in a gap

On the perpendicular bisector a nondegenerate maximum is an upward crossing of
the normalized vertical field. For any positive charge mixture, the scaled
derivative T has no interior dip on a source-free interval. Hence two upward
crossings of one level require a source strictly between them.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGap

open RidgeAxisScalar Set Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {a y l r : ℝ} {s : Finset ι} {q z : ι → ℝ}

/-- Superposition over all unmarked sites. -/
def blend (s : Finset ι) (q z : ι → ℝ) (a : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (y : ℝ) :=
  ∑ j ∈ s, q j * F a (z j) y

/-- The normalized vertical field is differentiable away from all sites. -/
theorem first (ha : 0 < a) (hy : 0 < y) (away : ∀ j ∈ s, y ≠ z j) (q : ι → ℝ) :
    HasDerivAt (blend s q z a W) (blend s q z a T y / y ^ 2) y := by
  unfold blend
  rw [sum_div]
  apply HasDerivAt.fun_sum
  intro j hj
  rw [mul_div_assoc]
  exact (hW ha hy (away j hj)).const_mul (q j)

/-- Differentiating the scaled derivative preserves a common factor. -/
theorem second (ha : 0 < a) (away : ∀ j ∈ s, y ≠ z j) (q : ι → ℝ) :
    HasDerivAt (blend s q z a T) (scale a y * blend s q z a U y) y := by
  unfold blend
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j hj
  rw [mul_left_comm]
  exact (hT ha (away j hj)).const_mul (q j)

/-- Third-stage monotonicity for the whole mixture, including an empty mixture. -/
theorem decreasing (ha : 0 < a) (hq : ∀ j ∈ s, 0 ≤ q j)
    (gap : ∀ y ∈ Icc l r, ∀ j ∈ s, y ≠ z j) :
    AntitoneOn (blend s q z a U) (Icc l r) := by
  intro x hx y hy xy
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hq j hj)
  have anti : StrictAntiOn (U a (z j)) (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro t ht
      obtain ⟨_, hd, _⟩ := hU ha (gap t ht j hj)
      exact hd.continuousAt.continuousWithinAt
    intro t ht
    obtain ⟨_, hd, hn⟩ := hU ha (gap t (interior_subset ht) j hj)
    rwa [hd.deriv]
  exact anti.antitoneOn hx hy xy

private theorem nodip {f g c : ℝ → ℝ}
    (hd : ∀ t ∈ Icc l r, HasDerivAt f (c t * g t) t)
    (hc : ∀ t ∈ Icc l r, 0 < c t) (hg : AntitoneOn g (Icc l r))
    (hl : 0 < f l) (hr : 0 < f r) (hy : y ∈ Icc l r) : 0 < f y := by
  have hcont : ContinuousOn f (Icc l r) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  rcases le_total 0 (g y) with hp | hn
  · have sub : Icc l y ⊆ Icc l r := Icc_subset_Icc_right hy.2
    have inc : MonotoneOn f (Icc l y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (hcont.mono sub)
      · exact fun t ht => (hd t (sub (interior_subset ht))).differentiableAt.differentiableWithinAt
      intro t ht
      have hs := sub (interior_subset ht)
      rw [(hd t hs).deriv]
      exact mul_nonneg (hc t hs).le (hp.trans (hg hs hy (interior_subset ht).2))
    exact hl.trans_le (inc (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1) hy.1)
  have sub : Icc y r ⊆ Icc l r := Icc_subset_Icc_left hy.1
  have dec : AntitoneOn f (Icc y r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (hcont.mono sub)
    · exact fun t ht => (hd t (sub (interior_subset ht))).differentiableAt.differentiableWithinAt
    intro t ht
    have hs := sub (interior_subset ht)
    rw [(hd t hs).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (hc t hs).le ((hg hy hs (interior_subset ht).1).trans hn)
  exact hr.trans_le (dec (left_mem_Icc.mpr hy.2) (right_mem_Icc.mpr hy.2) hy.2)

/-- Two positive scaled endpoint slopes force strict growth throughout the gap. -/
theorem increasing (ha : 0 < a) (hq : ∀ j ∈ s, 0 ≤ q j)
    (gap : ∀ y ∈ Icc l r, ∀ j ∈ s, y ≠ z j) (pl : 0 < l)
    (hl : 0 < blend s q z a T l) (hr : 0 < blend s q z a T r) :
    StrictMonoOn (blend s q z a W) (Icc l r) := by
  have pos (t) (ht : t ∈ Icc l r) := pl.trans_le ht.1
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · exact fun t ht => (first ha (pos t ht) (gap t ht) q).continuousAt.continuousWithinAt
  intro y hy
  have hs := interior_subset hy
  rw [(first ha (pos y hs) (gap y hs) q).deriv]
  exact div_pos (nodip (fun t ht => second ha (gap t ht) q)
    (fun t ht => scale_pos ha (pos t ht)) (decreasing ha hq gap) hl hr hs)
    (pow_pos (pos y hs) 2)

/-- Equal levels at two upward crossings require an intervening source. -/
theorem between (ha : 0 < a) (hq : ∀ j ∈ s, 0 ≤ q j)
    (pl : 0 < l) (lr : l < r) (al : ∀ j ∈ s, l ≠ z j) (ar : ∀ j ∈ s, r ≠ z j)
    (eq : blend s q z a W l = blend s q z a W r)
    (hl : 0 < blend s q z a T l) (hr : 0 < blend s q z a T r) :
    ∃ j ∈ s, l < z j ∧ z j < r := by
  by_contra h
  have gap : ∀ y ∈ Icc l r, ∀ j ∈ s, y ≠ z j := by
    rintro _ hy j hj rfl
    exact h ⟨j, hj, hy.1.lt_of_ne (al j hj), hy.2.lt_of_ne (ar j hj).symm⟩
  exact (increasing ha hq gap pl hl hr (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr).ne eq

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGap
