import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The second derivative test for a nondegenerate local maximum

For a C² function on a proper real normed space, local maximality with trivial
Hessian kernel is equivalent to stationarity with negative definite Hessian.
The necessary tests hold on any real normed space. Using ordered pairs in the
nondegeneracy test agrees with `Challenge.HasNondegenerateHessianAt` in three
dimensions and allows the same criterion in local coordinates on a surface.
-/

namespace Max.Hypotheses.PolyMax.Local

open Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- A local maximum where every nonzero direction pairs nontrivially with some direction
under the second Fréchet derivative. -/
def NondegenerateLocalMax (f : E → ℝ) (x : E) : Prop :=
  IsLocalMax f x ∧ ∀ v ≠ 0, ∃ w, iteratedFDeriv ℝ 2 f x ![v, w] ≠ 0

/-- The second derivative evaluated on an ordered pair. -/
abbrev hess (f : E → ℝ) (x v w : E) : ℝ := fderiv ℝ (fderiv ℝ f) x v w

/-- The affine line through x in direction v has constant velocity v. -/
theorem along (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const v).const_add x

/-- The derivative of the slope along a fixed vector is a Hessian entry. -/
theorem slope_deriv {v : E} {t : ℝ} (sm : ContDiffAt ℝ 2 f (x + t • v)) (w : E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) w) (hess f (x + t • v) v w) t := by
  have d := (sm.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  let g (s : ℝ) := x + s • v
  have h : HasDerivAt (fderiv ℝ f ∘ g) (fderiv ℝ (fderiv ℝ f) (g t) v) t :=
    d.hasFDerivAt.comp_hasDerivAt (f := g) t (along x v t)
  have hh := h.clm_apply (hasDerivAt_const t w)
  rw [map_zero, add_zero] at hh
  exact hh

/-- At a local maximum of a twice continuously differentiable function, every
directional second derivative is nonpositive. -/
theorem hess_nonpos (sm : ContDiffAt ℝ 2 f x) (mx : IsLocalMax f x) (v : E) :
    hess f x v v ≤ 0 := by
  let g (t : ℝ) := x + t • v
  have g0 : g 0 = x := by simp [g]
  have hg : ContinuousAt g 0 := (along x v 0).continuousAt
  have mt : IsLocalMax (f ∘ g) 0 := by
    apply IsLocalMax.comp_continuous _ hg
    rwa [g0]
  have near : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ 2 f (g t) := by
    apply hg.eventually
    rw [g0]
    exact sm.eventually (by decide)
  have de : deriv (f ∘ g) =ᶠ[𝓝 0] fun t => fderiv ℝ f (g t) v := by
    filter_upwards [near] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (along x v t)).deriv
  have dd : deriv (deriv (f ∘ g)) 0 = hess f x v v := by
    rw [de.deriv_eq, ← g0]
    exact (slope_deriv (x := x) (v := v) (t := 0) near.self_of_nhds v).deriv
  by_contra! pos
  have mn := isLocalMin_of_deriv_deriv_pos (dd.symm ▸ pos) mt.deriv_eq_zero
    (near.self_of_nhds.continuousAt.comp hg)
  have eq : f ∘ g =ᶠ[𝓝 0] fun _ => (f ∘ g) 0 := by
    filter_upwards [mt, mn] with t ht ht' using le_antisymm ht ht'
  have zz := eq.deriv.deriv_eq
  rw [dd] at zz
  exact pos.ne' (by simpa using zz)

/-- For a twice continuously differentiable function, nondegeneracy at a local maximum
makes every nonzero directional second derivative strictly negative. -/
theorem hess_neg (sm : ContDiffAt ℝ 2 f x) (mx : NondegenerateLocalMax f x)
    (v : E) (hv : v ≠ 0) : hess f x v v < 0 := by
  refine lt_of_le_of_ne (hess_nonpos sm mx.1 v) fun flat => ?_
  obtain ⟨w, hw⟩ := mx.2 v hv
  rw [iteratedFDeriv_two_apply] at hw
  change hess f x v w ≠ 0 at hw
  let a := (1 - hess f x w w) / (2 * hess f x v w)
  have test := hess_nonpos sm mx.1 (a • v + w)
  have symm := (sm.isSymmSndFDerivAt (by simp)).eq w v
  unfold hess at flat hw test
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, flat, symm] at test
  have id : a * (2 * hess f x v w) = 1 - hess f x w w := by
    apply div_mul_cancel₀
    exact mul_ne_zero (by norm_num) hw
  unfold hess at id
  linarith only [test, id]

private theorem descent {v : E} {r : ℝ} (hr : 0 < r) (crit : fderiv ℝ f x = 0)
    (near : ∀ t ∈ Icc (0 : ℝ) r,
      ContDiffAt ℝ 2 f (x + t • v) ∧ hess f (x + t • v) v v < 0) :
    f (x + r • v) < f x := by
  let g (t : ℝ) := x + t • v
  let d (t : ℝ) := fderiv ℝ f (g t) v
  have d1 (t) (ht : t ∈ Icc 0 r) : HasDerivAt (f ∘ g) (d t) t :=
    ((near t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (along x v t)
  have d2 (t) (ht : t ∈ Icc 0 r) : HasDerivAt d (hess f (g t) v v) t :=
    slope_deriv (near t ht).1 v
  have down : StrictAntiOn d (Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun t ht => (d2 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(d2 t (interior_subset ht)).deriv]
    exact (near t (interior_subset ht)).2
  have drop : StrictAntiOn (f ∘ g) (Icc 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ..)
      (fun t ht => (d1 t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(d1 t (interior_subset ht)).deriv]
    have d0 : d 0 = 0 := by simp [d, g, crit]
    rw [interior_Icc] at ht
    exact (down (left_mem_Icc.mpr hr.le) (Ioo_subset_Icc_self ht) ht.1).trans_eq d0
  simpa [g] using drop (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr

/-- A critical point with negative definite Hessian is a strict local maximum.
Compactness of the unit sphere gives a single neighborhood for all directions. -/
theorem strict_of_hess_neg [ProperSpace E] (sm : ContDiffAt ℝ 2 f x)
    (crit : fderiv ℝ f x = 0) (neg : ∀ v ≠ 0, hess f x v v < 0) :
    ∀ᶠ y in 𝓝 x, y ≠ x → f y < f x := by
  have uniform : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v ∈ sphere (0 : E) 1,
      ContDiffAt ℝ 2 f (x + t • v) ∧ hess f (x + t • v) v v < 0 := by
    refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v hv => ?_
    have v0 : v ≠ 0 := by rintro rfl; simp at hv
    let g (p : ℝ × E) := x + p.1 • p.2
    have c : ContinuousAt g (0, v) := by unfold g; fun_prop
    have eq : g (0, v) = x := by simp [g]
    have near : ∀ᶠ p in 𝓝 (0, v), ContDiffAt ℝ 2 f (g p) :=
      c.eventually (eq.symm ▸ sm.eventually (by decide))
    have dh := (sm.fderiv_right (m := 1) (by decide)).continuousAt_fderiv (by decide)
    have ct : ContinuousAt (fun p : ℝ × E => hess f (g p) p.2 p.2) (0, v) :=
      ((dh.comp_of_eq c eq).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact near.and (ct.eventually (gt_mem_nhds (by simpa [eq] using neg v v0)))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp uniform
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun y hy ne => ?_⟩
  let v := ‖y - x‖⁻¹ • (y - x)
  have hd : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hv : v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, show v = _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']
  rw [dist_eq_norm] at hy
  have step := descent (f := f) (v := v) hd crit fun t ht =>
    h (y := t) (by simpa [Real.dist_eq, abs_of_nonneg ht.1] using ht.2.trans_lt hy) v hv
  simpa [v, smul_smul, mul_inv_cancel₀ hd.ne'] using step

/-- Over a proper real normed space the analytic and Hessian tests agree at C² points. -/
theorem nondegenerate_iff [ProperSpace E] (sm : ContDiffAt ℝ 2 f x) :
    NondegenerateLocalMax f x ↔ fderiv ℝ f x = 0 ∧ ∀ v ≠ 0, hess f x v v < 0 := by
  refine ⟨fun mx => ⟨mx.1.fderiv_eq_zero, hess_neg sm mx⟩, ?_⟩
  rintro ⟨crit, neg⟩
  constructor
  · filter_upwards [strict_of_hess_neg sm crit neg] with y hy
    exact (eq_or_ne y x).elim (fun e => le_of_eq (congrArg f e)) fun e => (hy e).le
  · intro v hv
    refine ⟨v, ?_⟩
    rw [iteratedFDeriv_two_apply]
    exact (neg v hv).ne

end
end Max.Hypotheses.PolyMax.Local
