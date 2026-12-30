import Max.Hypotheses.PolyMax.Local
import Max.Hypotheses.PolyMax.Lone.Minimum
import Max.Hypotheses.PolyMax.Offplane.Hessian

/-! # Turning an approximate crest into a genuine maximum

In a closed ball free of sites, suppose the plane Hessian is bounded above
by −δ times the identity. If the central field has norm below δ times the
radius, a maximum over the closed disk is interior. This criterion needs
no invertible Hessian for a limiting unperturbed configuration.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbBall

open Electrostatics Challenge Offplane Filter Topology Set Metric Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x y : Space} {b r δ : ℝ}

/-- Stationarity, both the analytic and quadratic maximum tests, and the plane equation. -/
def Peak (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (b : ℝ) (x : Space) : Prop :=
  x ∈ equilibria q p ∧ ⟪v, x⟫ = b ∧
    IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} x ∧
    ∀ w : Space, ⟪v, w⟫ = 0 → w ≠ 0 → iteratedFDeriv ℝ 2 (potential q p) x ![w, w] < 0

/-- Lower bound for the derivative of the field on the tangent plane. -/
def Bound (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) (δ : ℝ) : Prop :=
  (∀ j, x ≠ p j) ∧ ∀ u : Space, ⟪v, u⟫ = 0 →
    δ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (field p q) x u, u⟫

theorem bound_of_unit (away : ∀ j, x ≠ p j)
    (h : ∀ u : Space, ⟪v, u⟫ = 0 → ‖u‖ = 1 →
      iteratedFDeriv ℝ 2 (potential q p) x ![u, u] < -δ) : Bound p q v x δ := by
  refine ⟨away, fun u hu => ?_⟩
  by_cases h₀ : u = 0
  · simp [h₀]
  have hn := norm_pos_iff.mpr h₀
  have hb := h (‖u‖⁻¹ • u) (by simp [real_inner_smul_right, hu])
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne'])
  rw [hessian_apply away, map_smul, real_inner_smul_left, real_inner_smul_right,
    neg_lt_neg_iff] at hb
  field_simp at hb
  linarith only [hb]

private theorem outward (hr : 0 < r) (hc : ⟪v, x⟫ = b) (hy : ⟪v, y⟫ = b)
    (on : dist y x = r) (small : ‖field p q x‖ < δ * r)
    (good : ∀ z ∈ closedBall x r, Bound p q v z δ) :
    0 < ⟪field p q y, y - x⟫ := by
  let u := y - x
  let X (s : ℝ) := x + s • u
  let g (s : ℝ) := ⟪field p q (X s), u⟫
  let h (s : ℝ) := ⟪fderiv ℝ (field p q) (X s) u, u⟫
  have hu : ‖u‖ = r := (dist_eq_norm y x).symm.trans on
  have tan : ⟪v, u⟫ = 0 := by rw [show u = y - x from rfl, inner_sub_right, hy, hc, sub_self]
  have mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : X s ∈ closedBall x r := by
    unfold X
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hs.1, hu]
    exact mul_le_of_le_one_left hr.le hs.2
  have dg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt g (h s) s := by
    have hd := (hasStrictFDerivAt_field (q := q) (good _ (mem s hs)).1).hasFDerivAt
    have der : HasDerivAt (field p q ∘ X) (jacobian p q (X s) u) s :=
      hd.comp_hasDerivAt s (Local.along x u s)
    unfold h
    rw [fderiv_field (good _ (mem s hs)).1]
    simpa [g] using der.inner ℝ (hasDerivAt_const s u)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g h (show (0 : ℝ) < 1 by simp)
    (fun s ht => (dg s ht).continuousAt.continuousWithinAt)
    (fun s ht => dg s (Ioo_subset_Icc_self ht))
  have lb : δ * ‖u‖ ^ 2 ≤ h s := (good _ (mem s (Ioo_subset_Icc_self hs))).2 _ tan
  have X₁ : X 1 = y := by simp [X, u]
  have X₀ : X 0 = x := by simp [X]
  have a := (neg_le_abs _).trans (abs_real_inner_le_norm (field p q x) u)
  rw [hu] at a
  rw [hu, hslope] at lb
  simp only [g, X₁, X₀, sub_zero, div_one] at lb
  change 0 < ⟪field p q y, u⟫
  linarith only [a, lb, mul_lt_mul_of_pos_right small hr]

private theorem equilibrium (level : ∀ j, ⟪v, p j⟫ = b) (hy : ⟪v, y⟫ = b)
    (away : ∀ j, y ≠ p j) (hm : IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} y) :
    y ∈ equilibria q p := by
  have tan : ⟪v, field p q y⟫ = 0 := by
    simp [field, inner_sum, real_inner_smul_right, inner_sub_right, hy, level]
  have dir : -field p q y ∈ posTangentConeAt {z | ⟪v, z⟫ = b} y := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards with t
    simp [inner_add_right, real_inner_smul_right, hy, tan]
  have hd := (Lone.smooth (q := q) away).differentiableAt (by decide)
  have h := hm.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt dir
  rw [fderiv_kelvin_potential away] at h
  change -⟪field p q y, -field p q y⟫ ≤ 0 at h
  rw [inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at h
  exact mem_iff.mpr ⟨away, norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))⟩

/-- Quantitative existence of an actual crest inside a disk in the site plane. -/
theorem exists_peak (level : ∀ j, ⟪v, p j⟫ = b) (hc : ⟪v, x⟫ = b)
    (hr : 0 < r) (hd : 0 < δ) (small : ‖field p q x‖ < δ * r)
    (good : ∀ z ∈ closedBall x r, Bound p q v z δ) :
    ∃ y ∈ ball x r, Peak p q v b y := by
  let D := closedBall x r ∩ {z | ⟪v, z⟫ = b}
  have cpt : IsCompact D := (isCompact_closedBall x r).inter_right
    (isClosed_eq (by fun_prop) continuous_const)
  have mem : x ∈ D := ⟨mem_closedBall_self hr.le, hc⟩
  have cont : ContinuousOn (potential q p) D := fun y hy =>
    (Lone.smooth (q := q) (good y hy.1).1).continuousAt.continuousWithinAt
  obtain ⟨y, hy, top⟩ := cpt.exists_isMaxOn ⟨x, mem⟩ cont
  have out : Bound p q v y δ := good y hy.1
  have interior : dist y x < r := by
    refine lt_of_le_of_ne hy.1 fun eq => ?_
    have cv : Convex ℝ D := (convex_closedBall x r).inter
      (convex_hyperplane (innerSL ℝ v).isLinear b)
    have hd := (Lone.smooth (q := q) out.1).differentiableAt (by decide)
    have hn := top.localize.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (cv.segment_subset hy mem))
    rw [fderiv_kelvin_potential out.1] at hn
    change -⟪field p q y, x - y⟫ ≤ 0 at hn
    rw [← neg_sub y x, inner_neg_right, neg_neg] at hn
    exact (outward hr hc hy.2 eq small good).not_ge hn
  have hm : IsLocalMaxOn (potential q p) {z | ⟪v, z⟫ = b} y := by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr interior)] with z hz plane
    exact isMaxOn_iff.mp top _ ⟨ball_subset_closedBall hz, plane⟩
  refine ⟨y, interior, equilibrium level hy.2 out.1 hm, hy.2, hm, fun u hu ne => ?_⟩
  rw [hessian_apply out.1]
  exact neg_neg_of_pos ((mul_pos hd (pow_pos (norm_pos_iff.mpr ne) 2)).trans_le (out.2 _ hu))

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PerturbBall
