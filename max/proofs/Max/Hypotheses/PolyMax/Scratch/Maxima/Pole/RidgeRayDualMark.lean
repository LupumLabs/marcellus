import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualMax

/-! # Supporting the source triangle at a prescribed mark

The lower vertical Hessian coefficient is fixed to one. Choose the gradient
coefficient k to make the restriction to v = r t stationary at the marked
distance ratio T. No sign condition on k is needed. Positive k uses the
compact maximum principle. For nonpositive k, decreasing v always increases
the support. On the marked boundary a single derivative comparison suffices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualMark

open RidgeRayDualPoly RidgeRayDualMax Set

set_option autoImplicit false
noncomputable section

variable {k r t u T : ℝ}

/-- Support after normalizing the lower vertical Hessian coefficient to one. -/
def value (k t v : ℝ) :=
  (t ^ 2 + k * v * t + (k - 1) * v ^ 2) * f t - 3 * v ^ 2 * t ^ 3 + 3 - 3 * k

/-- Derivative of t² f(t). -/
def D (t : ℝ) := 3 * t ^ 2 + df t

/-- The gradient comparison coefficient, with either sign allowed. -/
def scale (r T : ℝ) := (15 * r ^ 2 * T ^ 4 / D T - (1 - r ^ 2)) / (r + r ^ 2)

/-- Value at either mark. -/
def cap (r T : ℝ) := value (scale r T) T (r * T)

private theorem factor (hk : 0 < k) (t v : ℝ) : value k t v = k * E (1 / k) t v := by
  unfold value E
  field_simp

private theorem nonpositive (hk : k ≤ 0) (hr : 0 < r) {v : ℝ} (ht : 0 ≤ t) (le : r * t ≤ v) :
    value k t v ≤ value k t (r * t) := by
  have hf : 0 ≤ f t := by unfold f; positivity
  have hv := (mul_nonneg hr.le ht).trans le
  have neg := neg_nonneg.mpr hk
  have one : 0 ≤ 1 - k := by linarith
  rw [← sub_nonneg]
  refine (mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ (-k * t + (1 - k) * (v + r * t)) * f t + 3 * (v + r * t) * t ^ 3
      by positivity)).trans_eq ?_
  unfold value
  ring

private theorem dpos (ht : 0 < t) : 0 < D t := by
  apply add_pos_of_pos_of_nonneg (by positivity : 0 < 3 * t ^ 2)
  rw [df, sub_nonneg, div_le_one (by positivity)]
  nlinarith

set_option maxHeartbeats 800000 in
private theorem comparison (ht : 0 ≤ t) (tu : t ≤ u) : D u * t ^ 4 ≤ D t * u ^ 4 := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le tu
  rw [← sub_nonneg]
  unfold D df
  field_simp
  ring_nf
  positivity

private theorem along (r k : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => value k s (r * s))
      ((1 - r ^ 2 + k * (r + r ^ 2)) * D t - 15 * r ^ 2 * t ^ 4) t := by
  have h := hasDerivAt_id' t
  have R := h.const_mul r
  have d1 := ((h.fun_pow 2).fun_add ((R.const_mul k).fun_mul h)).fun_add
    ((R.fun_pow 2).const_mul (k - 1))
  have d2 := ((R.fun_pow 2).const_mul 3).fun_mul (h.fun_pow 3)
  convert! ((((d1.fun_mul (hf ht)).fun_sub d2).add_const 3).sub_const (3 * k)) using 1
  unfold D df f
  have hn : 0 < t + 1 := by positivity
  field_simp
  ring

private theorem normalized (hr : 0 < r) (hT : 0 < T) (ht : 0 ≤ t) :
    HasDerivAt (fun s => value (scale r T) s (r * s))
      (15 * r ^ 2 / D T * (D t * T ^ 4 - D T * t ^ 4)) t := by
  convert! along r (scale r T) ht using 1
  have hd := dpos hT
  unfold scale
  field_simp
  ring

theorem marked (hr : 0 < r) (hT : 0 < T) (ht : 0 ≤ t) :
    value (scale r T) t (r * t) ≤ cap r T := by
  have d := dpos hT
  let F (s : ℝ) := value (scale r T) s (r * s)
  rcases le_total t T with le | le
  · have inc : MonotoneOn F (Icc t T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      · exact fun _ h => (normalized hr hT (ht.trans h.1)).continuousAt.continuousWithinAt
      · exact fun _ h => (normalized hr hT
          (ht.trans (interior_subset h).1)).differentiableAt.differentiableWithinAt
      intro y hy
      have mem := interior_subset hy
      have pos := ht.trans mem.1
      rw [show F = _ from rfl, (normalized hr hT pos).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (comparison pos mem.2))
    exact inc (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) le
  have dec : AntitoneOn F (Icc T t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun _ h => (normalized hr hT (hT.le.trans h.1)).continuousAt.continuousWithinAt
    · exact fun _ h => (normalized hr hT
        (hT.le.trans (interior_subset h).1)).differentiableAt.differentiableWithinAt
    intro y hy
    have mem := interior_subset hy
    rw [show F = _ from rfl,(normalized hr hT (hT.le.trans mem.1)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (comparison hT.le mem.1))
  exact dec (left_mem_Icc.mpr le) (right_mem_Icc.mpr le) le

private theorem reduction (hr : 0 < r) (hr1 : r < 1) {v C : ℝ}
    (mem : (t,v) ∈ triangle r) (bound : ∀ s, 0 ≤ s → value k s (r * s) ≤ C) :
    value k t v ≤ C := by
  rcases le_or_gt k 0 with hk | hk
  · exact (nonpositive hk hr mem.1 mem.2.1).trans (bound t mem.1)
  obtain ⟨s,hs,hsup⟩ := reduce (one_div_pos.mpr hk) hr hr1
  refine le_trans ?_ (bound s hs)
  rw [factor hk,factor hk]
  exact mul_le_mul_of_nonneg_left (hsup (t,v) mem) hk.le

/-- Uniform upper support for the whole triangle. -/
theorem support (hr : 0 < r) (hr1 : r < 1) (hT : 0 < T) {v : ℝ}
    (mem : (t,v) ∈ triangle r) : value (scale r T) t v ≤ cap r T :=
  reduction hr hr1 mem (fun _ => marked hr hT)

/-- The upper curvature and mass coefficients are nonnegative. -/
theorem signs (hr : 0 < r) (hr' : r < 1) (hT : 0 < T) :
    0 ≤ cap r T ∧ 0 ≤ scale r T - 1 + cap r T / 3 := by
  have pt : ((1,1) : ℝ × ℝ) ∈ triangle r := by simp [triangle,hr'.le]
  have h0 := support hr hr' hT pt
  have h1 := marked hr hT le_rfl
  norm_num [value,f] at h0 h1
  constructor <;> linarith

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualMark
