import Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Gap
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # A stationary section with varying parameters

For a scalar parameter the stationary value has the explicit parameter derivative. The derivative
of that slope is the pure parameter curvature minus the slice Hessian evaluated on the
motion of the critical point. Thus a negative semidefinite slice Hessian only increases
the curvature of a convex family. An implicit-function argument supplies a local smooth
branch at every nondegenerate slice maximum, including for vector parameters.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Envelope

open Chart Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

abbrev State := ℝ × Param

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slice (F : E × Param → ℝ) (t : E) (z : Param) : ℝ := F (t, z)

/-- Differential with the parameter held fixed. -/
def station (F : E × Param → ℝ) (p : E × Param) : Param →L[ℝ] ℝ := fderiv ℝ (slice F p.1) p.2

/-- Pure parameter direction. -/
def axis : State := (1, 0)

/-- Partial derivative with the point in the chart held fixed. -/
def rate (F : State → ℝ) (t : ℝ) (z : Param) : ℝ := fderiv ℝ F (t, z) axis

section
variable {F : E × Param → ℝ} {t : E} {z : Param}

theorem slice_smooth (hs : ContDiffAt ℝ 2 F (t, z)) : ContDiffAt ℝ 2 (slice F t) z :=
  hs.comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_deriv (hs : ContDiffAt ℝ 2 F (t, z)) :
    fderiv ℝ (slice F t) z = fderiv ℝ F (t, z) ∘L ContinuousLinearMap.inr ℝ E Param := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  exact ((hs.differentiableAt (by decide)).hasFDerivAt.comp z h).fderiv

theorem vertical (hs : ContDiffAt ℝ 2 F (t, z)) (w : Param) :
    fderiv ℝ F (t, z) (0, w) = fderiv ℝ (slice F t) z w := by
  rw [slice_deriv hs]
  rfl

theorem station_smooth (hs : ContDiffAt ℝ 2 F (t, z)) : ContDiffAt ℝ 1 (station F) (t, z) := by
  apply ((hs.fderiv_right (m := 1) (by decide)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ E Param))).congr_of_eventuallyEq
  filter_upwards [hs.eventually (by decide)] with p hp using slice_deriv hp

/-- Differentiating a component of the joint differential along a path. -/
theorem moving {g : ℝ → E × Param} {v : E × Param} {s : ℝ}
    (dg : HasDerivAt g v s)
    (hs : ContDiffAt ℝ 2 F (g s)) (w : E × Param) :
    HasDerivAt (fun s => fderiv ℝ F (g s) w) (Local.hess F (g s) v w) s := by
  have d := (hs.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h := (d.hasFDerivAt.comp_hasDerivAt s dg).clm_apply (hasDerivAt_const s w)
  rw [map_zero, add_zero] at h
  exact h

theorem hess_slice (hs : ContDiffAt ℝ 2 F (t, z)) (v w : Param) :
    Local.hess (slice F t) z v w = Local.hess F (t, z) (0, v) (0, w) := by
  let g (s : ℝ) := (t, z + s • v)
  have dg : HasDerivAt g (0, v) 0 := (hasDerivAt_const 0 t).prodMk (Local.along z v 0)
  have h0 : ContDiffAt ℝ 2 F (g 0) := by simpa [g]
  have he : (fun s : ℝ => fderiv ℝ F (g s) (0, w)) =ᶠ[𝓝 0]
      fun s => fderiv ℝ (slice F t) (z + s • v) w := by
    filter_upwards [dg.continuousAt.eventually (h0.eventually (by decide))] with s hl
    exact vertical hl w
  have d := he.deriv_eq
  rw [(moving dg h0 (0, w)).deriv, (Local.slope_deriv (x := z) (v := v) (t := 0)
    (slice_smooth h0) w).deriv] at d
  simpa [g] using d.symm

end

section
variable {F : State → ℝ} {t : ℝ} {z : Param} {u : ℝ → Param}

theorem parameter_deriv (hs : ContDiffAt ℝ 2 F (t, z)) :
    HasDerivAt (fun s => F (s, z)) (rate F t z) t := by
  have h := (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  exact (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t h

theorem value_deriv (hs : ContDiffAt ℝ 2 F (t, u t)) (du : DifferentiableAt ℝ u t)
    (stat : station F (t, u t) = 0) :
    HasDerivAt (fun s => F (s, u s)) (rate F t (u t)) t := by
  have d := (hasDerivAt_id' t).prodMk du.hasDerivAt
  have h := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t d
  refine h.congr_deriv ?_
  change fderiv ℝ (slice F t) (u t) = 0 at stat
  rw [show ((1 : ℝ), deriv u t) = axis + (0, deriv u t) by simp [axis],
    map_add, vertical hs, stat, zero_apply, add_zero]
  rfl

/-- The exact change of slope along any differentiable stationary branch. -/
theorem rate_deriv (hs : ContDiffAt ℝ 2 F (t, u t)) (du : DifferentiableAt ℝ u t)
    (stat : ∀ᶠ s in 𝓝 t, station F (s, u s) = 0) :
    HasDerivAt (fun s => rate F s (u s))
      (Local.hess F (t, u t) axis axis -
        Local.hess (slice F t) (u t) (deriv u t) (deriv u t)) t := by
  let v := deriv u t
  have d : HasDerivAt (fun s => (s, u s)) (1, v) t :=
    (hasDerivAt_id' t).prodMk du.hasDerivAt
  have e : (fun s => fderiv ℝ F (s, u s) (0, v)) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [stat, d.continuousAt.eventually (hs.eventually (by decide))] with s hs' h
    change fderiv ℝ (slice F s) (u s) = 0 at hs'
    rw [vertical h, hs', zero_apply]
  have h₁ := e.deriv_eq
  rw [(moving d hs (0, v)).deriv, deriv_const] at h₁
  refine (moving d hs axis).congr_deriv ?_
  rw [hess_slice hs]
  have symm := (hs.isSymmSndFDerivAt (by simp)).eq (0, v) axis
  have e₁ : ((1 : ℝ), v) = axis + (0, v) := by simp [axis]
  change Local.hess F (t, u t) (1, v) axis =
    Local.hess F (t, u t) axis axis - Local.hess F (t, u t) (0, v) (0, v)
  unfold Local.hess at h₁ ⊢
  rw [e₁, map_add, add_apply] at h₁ ⊢
  linarith only [h₁, symm]

/-- A strictly positive pure parameter curvature forces increasing slope along a
stationary branch, even with a degenerate local maximum at the point of interest. -/
theorem rate_pos (hs : ContDiffAt ℝ 2 F (t, u t)) (du : DifferentiableAt ℝ u t)
    (stat : ∀ᶠ s in 𝓝 t, station F (s, u s) = 0) (mx : IsLocalMax (slice F t) (u t))
    (pos : 0 < Local.hess F (t, u t) axis axis) :
    0 < deriv (fun s => rate F s (u s)) t := by
  rw [(rate_deriv hs du stat).deriv]
  exact sub_pos.mpr ((Local.hess_nonpos (slice_smooth hs) mx _).trans_lt pos)

end

variable {F : E × Param → ℝ} {t : E} {z : Param}

private theorem negative_near (hs : ContDiffAt ℝ 2 F (t, z))
    (mx : Local.NondegenerateLocalMax (slice F t) z) :
    ∀ᶠ p in 𝓝 (t, z), ∀ v ≠ 0, Local.hess (slice F p.1) p.2 v v < 0 := by
  have hc : ContinuousAt (fderiv ℝ (fderiv ℝ F)) (t, z) :=
    ((hs.fderiv_right (m := 1) (by decide)).fderiv_right (m := 0) (by decide)).continuousAt
  have uni : ∀ᶠ p in 𝓝 (t, z), ∀ v ∈ sphere (0 : Param) 1,
      Local.hess F p (0, v) (0, v) < 0 := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v hv => ?_
    have neg : Local.hess F (t, z) (0, v) (0, v) < 0 := by
      rw [← hess_slice hs]
      exact Local.hess_neg (slice_smooth hs) mx v
        (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).trans_ne one_ne_zero))
    have vc : ContinuousAt (fun p : (E × Param) × Param => ((0 : E), p.2)) ((t, z), v) := by
      fun_prop
    have hc' := hc.comp (f := Prod.fst) (x := ((t, z), v)) continuousAt_fst
    exact ((hc'.clm_apply vc).clm_apply vc).eventually (gt_mem_nhds neg)
  filter_upwards [uni, hs.eventually (by decide)] with p hneg hp v hv
  let w := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have h : w ∈ sphere (0 : Param) 1 := by
    rw [mem_sphere_zero_iff_norm, show w = _ from rfl, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hw := hneg w h
  rw [← hess_slice hp] at hw
  have eq : v = ‖v‖ • w := (smul_inv_smul₀ hn.ne' v).symm
  rw [eq]
  simp only [Local.hess, map_smul, smul_apply, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hn (mul_neg_of_pos_of_neg hn hw)

private theorem invertible (hs : ContDiffAt ℝ 2 F (t, z))
    (mx : Local.NondegenerateLocalMax (slice F t) z) :
    (fderiv ℝ (station F) (t, z) ∘L ContinuousLinearMap.inr ℝ E Param).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ (slice F t)) z
  have eq : fderiv ℝ (station F) (t, z) ∘L ContinuousLinearMap.inr ℝ E Param = L := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
    exact (((station_smooth hs).differentiableAt one_ne_zero).hasFDerivAt.comp z h).fderiv.symm
  have inj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra ne
    obtain ⟨w, hw⟩ := mx.2 v ne
    rw [iteratedFDeriv_two_apply] at hw
    exact hw (congrArg (fun R : Param →L[ℝ] ℝ => R w) hv)
  have dim : Module.finrank ℝ Param = Module.finrank ℝ (Param →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Param) (F' := ℝ)).finrank_eq,
      Module.finrank_linearMap_self]
  have bij : Function.Bijective L.toLinearMap :=
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  rw [eq]
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv, rfl⟩

/-- A nondegenerate local maximum continues to nondegenerate local maxima of nearby
slices. No regularity or branch hypothesis is required away from the initial point. -/
theorem persist [CompleteSpace E] (hs : ContDiffAt ℝ 2 F (t, z))
    (mx : Local.NondegenerateLocalMax (slice F t) z) :
    ∃ u : E → Param, u t = z ∧ ContDiffAt ℝ 1 u t ∧
      ∀ᶠ s in 𝓝 t, Local.NondegenerateLocalMax (slice F s) (u s) := by
  have h := station_smooth hs
  have inv := invertible hs mx
  let f := h.implicitFunction one_ne_zero inv
  have hf : f t = z := h.implicitFunction_apply_self _ _
  have hc : ContDiffAt ℝ 1 f t := h.contDiffAt_implicitFunction _ _
  refine ⟨f, hf, hc, ?_⟩
  have lim : Tendsto (fun s => (s, f s)) (𝓝 t) (𝓝 (t, z)) := by
    rw [← hf]
    exact tendsto_id.prodMk_nhds hc.continuousAt.tendsto
  filter_upwards [lim.eventually (negative_near hs mx), lim.eventually (hs.eventually (by decide)),
    h.eventually_apply_implicitFunction one_ne_zero inv] with s neg sm eq
  exact (Local.nondegenerate_iff (slice_smooth sm)).mpr ⟨eq.trans mx.1.fderiv_eq_zero, neg⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cells.Envelope
