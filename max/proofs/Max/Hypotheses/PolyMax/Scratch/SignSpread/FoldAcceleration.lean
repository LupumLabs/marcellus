import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldParameter
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # The second-order equation in the real chart

The curve has zero strength speed and prescribed spatial speed. Its
acceleration solves the second derivative equation with only spatial
directions in the quadratic term. This statement makes no choice of a
spatial inverse at the singular point.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAcceleration

open Filter Topology FoldParameter

set_option autoImplicit false
noncomputable section

variable {F : X → Space} {z : X} {v : Space} {A : X →L[ℝ] ℝ} {γ : ℝ → X}

def acc (γ : ℝ → X) (s : ℝ) := deriv (deriv γ) s

theorem twice {s : ℝ} (h : ContDiffAt ℝ 2 γ s) :
    HasDerivAt (deriv γ) (acc γ s) s :=
  ((h.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt

theorem chain (h : Chart F z v A γ) (sm : ContDiffAt ℝ 2 F z) :
    fderiv ℝ (fderiv ℝ F) z (0,v) (0,v) + fderiv ℝ F z (acc γ (A z)) = 0 := by
  have base := h.center
  have smooth : ContDiffAt ℝ 2 F (γ (A z)) := by rwa [base]
  have d := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dd := (d.hasFDerivAt.comp_hasDerivAt _ h.speed).clm_apply (twice h.smooth)
  have eq : (fun r => fderiv ℝ F (γ r) (deriv γ r)) =ᶠ[𝓝 (A z)] fun _ => 0 := by
    filter_upwards [h.smooth.eventually (by simp),
      h.smooth.continuousAt.eventually (smooth.eventually (by simp)),
      h.branch.eventually_nhds] with r c e b
    have z' : F ∘ γ =ᶠ[𝓝 r] fun _ => 0 := b.mono fun _ k => k.2
    have k := (e.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _
      (c.differentiableAt (by norm_num)).hasDerivAt
    exact k.unique ((hasDerivAt_const r (0:Space)).congr_of_eventuallyEq z')
  have val := dd.unique ((hasDerivAt_const (A z) (0:Space)).congr_of_eventuallyEq eq)
  simpa only [Function.comp_apply,h.speed.deriv,base] using val

theorem coordinate {s : ℝ} (sm : ContDiffAt ℝ 2 γ s) (L : X →L[ℝ] ℝ) :
    deriv (deriv (L ∘ γ)) s = L (acc γ s) := by
  have eq : deriv (L ∘ γ) =ᶠ[𝓝 s] L ∘ deriv γ := by
    filter_upwards [sm.eventually (by simp)] with r c
    exact (L.hasFDerivAt.comp_hasDerivAt _ (c.differentiableAt (by norm_num)).hasDerivAt).deriv
  exact ((L.hasFDerivAt.comp_hasDerivAt _ (twice sm)).congr_of_eventuallyEq eq).deriv

theorem spatial {u : ℝ} {x : Space} (sm : ContDiffAt ℝ 2 F (u,x)) (v : Space) :
    fderiv ℝ (fderiv ℝ F) (u,x) (0,v) (0,v) =
      fderiv ℝ (fderiv ℝ (fun y => F (u,y))) x v v := by
  let l := fun y : Space => (u,y)
  have dl := hasFDerivAt_prodMk_right (𝕜 := ℝ) u x
  have d := (sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (d.hasFDerivAt.comp x dl).clm_apply (hasFDerivAt_const ((0:ℝ),v) x)
  have eq : (fun y => fderiv ℝ (fun w => F (u,w)) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ F (u,y) (0,v) := by
    filter_upwards [dl.continuousAt.eventually (sm.eventually (by simp))] with y e
    change fderiv ℝ (F ∘ Prod.mk u) y v = _
    rw [((e.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right u y)).fderiv]
    rfl
  have e := (hd.congr_of_eventuallyEq eq).fderiv
  have right := ((sm.comp (f := l) x (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have same := ((right.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv).symm.trans e
  have h := DFunLike.congr_fun same v
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] at h
  exact h.symm

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldAcceleration
