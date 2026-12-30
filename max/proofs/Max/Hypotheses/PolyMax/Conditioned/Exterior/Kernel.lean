import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A smooth equation at infinity

For each site the inverted equation depends smoothly on the site, the
dipole direction and the inverted variable. A compact parameter set gives
one bound for the change of the spatial derivative for all sites.
-/

namespace Max.Hypotheses.PolyMax.Conditioned.Exterior

open scoped RealInnerProductSpace
open Metric

set_option autoImplicit false
noncomputable section

private theorem uniform {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (comp : IsCompact s)
    (conv : Convex ℝ s) {f : E → F} (smooth : ∀ x ∈ s, ContDiffAt ℝ 2 f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ o ∈ s, ∀ r : ℝ, ∀ x ∈ s, ∀ y ∈ s,
      ‖x - o‖ ≤ r → ‖y - o‖ ≤ r →
      ‖f x - f y - fderiv ℝ f o (x - y)‖ ≤ K * r * ‖x - y‖ := by
  have d1 (x) (hx : x ∈ s) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
    (smooth x hx).fderiv_right le_rfl
  have d2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) s := fun x hx =>
    ((d1 x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := comp.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) d2
  refine ⟨max K 0, le_max_right _ _, fun o ho r x hx y hy lx ly => ?_⟩
  apply (conv.inter (convex_closedBall o r)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (smooth z hz.1).differentiableAt (by norm_num)) _
    ⟨hy,mem_closedBall.mpr (by rw [dist_eq_norm]; exact ly)⟩
    ⟨hx,mem_closedBall.mpr (by rw [dist_eq_norm]; exact lx)⟩
  intro z hz
  have bound := conv.norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (d1 t ht).differentiableAt one_ne_zero) hK ho hz.1
  refine bound.trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_right _ _))
  rw [← dist_eq_norm]
  exact mem_closedBall.mp hz.2

def denominator (p y : Space) : ℝ := 1 - 2 * ⟪p,y⟫ + ‖p‖^2 * ‖y‖^2

def kernel (p e y : Space) : Space :=
  ((Real.sqrt (denominator p y))^3)⁻¹ •
    (⟪e,p⟫ • y - ⟪e,y⟫ • p + ((1 - ⟪p,y⟫)/2) • e)

def linear (p e v : Space) : Space :=
  ⟪e,p⟫ • v - ⟪e,v⟫ • p + ⟪p,v⟫ • e

private def joint (a : Space × Space × Space) : Space := kernel a.1 a.2.1 a.2.2

private theorem smooth {a : Space × Space × Space} (hp : ‖a.1‖ ≤ 2) (hy : ‖a.2.2‖ ≤ 1/8) :
    ContDiffAt ℝ 2 joint a := by
  have pos : 0 < denominator a.1 a.2.2 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm a.1 a.2.2)
    have u := mul_le_mul hp hy (norm_nonneg _) (by norm_num)
    unfold denominator
    linarith [show 0 ≤ ‖a.1‖^2 * ‖a.2.2‖^2 by positivity]
  have P : ContDiffAt ℝ 2 (fun t : Space × Space × Space => t.1) a := contDiffAt_fst
  have E : ContDiffAt ℝ 2 (fun t : Space × Space × Space => t.2.1) a := contDiffAt_snd.fst
  have Y : ContDiffAt ℝ 2 (fun t : Space × Space × Space => t.2.2) a := contDiffAt_snd.snd
  have den : ContDiffAt ℝ 2 (fun t : Space × Space × Space => denominator t.1 t.2.2) a := by
    unfold denominator
    exact (contDiffAt_const.sub (contDiffAt_const.mul (P.inner ℝ Y))).add
      ((P.norm_sq ℝ).mul (Y.norm_sq ℝ))
  unfold joint kernel
  exact (((den.sqrt pos.ne').pow 3).inv (by exact pow_ne_zero _ (Real.sqrt_pos.mpr pos).ne')).smul
    ((((E.inner ℝ P).smul Y).sub ((E.inner ℝ Y).smul P)).add
      (((contDiffAt_const.sub (P.inner ℝ Y)).div_const _).smul E))

private theorem along (p e v : Space) :
    HasDerivAt (fun t : ℝ => kernel p e (t • v)) (linear p e v) 0 := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have P := hasDerivAt_const (0 : ℝ) p
  have E := hasDerivAt_const (0 : ℝ) e
  have D : HasDerivAt (fun t : ℝ => denominator p (t • v)) (-2 * ⟪p,v⟫) 0 := by
    have d := (((P.inner ℝ hv).const_mul 2).const_sub 1).add (hv.norm_sq.const_mul (‖p‖^2))
    simpa [denominator] using! d
  have B := (((hv.const_smul ⟪e,p⟫).sub ((E.inner ℝ hv).smul_const p))).add
    ((((P.inner ℝ hv).const_sub 1).div_const 2).smul_const e)
  have R := ((D.sqrt (by simp [denominator])).pow 3).inv (by simp [denominator])
  have h := R.smul B
  convert! h using 1
  simp [linear,denominator]
  module

private theorem derivative (p e v : Space) (hp : ‖p‖ ≤ 2) :
    fderiv ℝ joint (p,e,0) (0,0,v) = linear p e v := by
  have line : HasDerivAt (fun t : ℝ => (p,e,t • v)) ((0,0,v) : Space × Space × Space) 0 := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, Prod.smul_def] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const ((0,0,v) : Space × Space × Space)).const_add
        ((p,e,0) : Space × Space × Space))
  have diff : DifferentiableAt ℝ joint (p,e,(0 : ℝ) • v) := by
    apply (smooth (a := (p,e,(0 : ℝ) • v)) hp _).differentiableAt (by norm_num)
    simp
  have h := diff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) line
  simpa using h.unique (along p e v)

/-- The remainder on a radius-r ball is Lipschitz with constant K times r,
uniformly for bounded sites and every dipole direction. -/
theorem kernel_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p e : Space), ‖p‖ ≤ 2 → ‖e‖ ≤ 1 →
      ∀ r : ℝ, r ≤ 1/8 → ∀ x y : Space, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖kernel p e x - kernel p e y - linear p e (x - y)‖ ≤ K * r * ‖x - y‖ := by
  let S := closedBall (0 : Space) 2 ×ˢ closedBall (0 : Space) 1 ×ˢ closedBall (0 : Space) (1/8)
  have comp : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have conv : Convex ℝ S := (convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have c2 (a) (ha : a ∈ S) : ContDiffAt ℝ 2 joint a := by
    apply smooth
    · simpa only [mem_closedBall, dist_zero_right] using ha.1
    · simpa only [mem_closedBall, dist_zero_right] using ha.2.2
  obtain ⟨K,hK,bound⟩ := uniform comp conv c2
  refine ⟨K,hK, fun p e hp he r hr x y hx hy => ?_⟩
  have mem (z : Space) (hz : ‖z‖ ≤ 1/8) : (p,e,z) ∈ S := by
    simpa [S, hp, he] using hz
  have close (z : Space) (hz : ‖z‖ ≤ r) : ‖(p,e,z) - (p,e,0)‖ ≤ r := by
    simpa [Prod.norm_def] using hz
  have h := bound (p,e,0) (mem _ (by simp)) r _ (mem _ (hx.trans hr)) _ (mem _ (hy.trans hr))
    (close _ hx) (close _ hy)
  rw [show (p,e,x) - (p,e,y) = (0,0,x-y) by simp [Prod.mk_sub_mk],
    derivative _ _ _ hp] at h
  simpa [joint, Prod.norm_def] using h

end
end Max.Hypotheses.PolyMax.Conditioned.Exterior
