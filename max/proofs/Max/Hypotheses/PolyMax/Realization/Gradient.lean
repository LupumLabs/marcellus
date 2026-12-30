import Max.Hypotheses.PolyMax.Realization.Model

/-! # Spatial gradients in coordinates

The polynomial model uses coordinate triples with the product norm.
The Coulomb field uses Euclidean space. One fixed linear equivalence
identifies the coordinates throughout the rescaling.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics HarmonicJet Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def pack : V ≃L[ℝ] Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm

def point (s : ℝ) (x : V) := s • pack x

theorem point_injective {s : ℝ} (hs : s ≠ 0) : Function.Injective (point s) :=
  (smul_right_injective Space hs).comp pack.injective

theorem point_continuous : Continuous (Function.uncurry point) :=
  continuous_fst.smul (pack.continuous.comp continuous_snd)

theorem point_tendsto (x : V) :
    Tendsto (Function.uncurry point) (𝓝 (0,x)) (𝓝 (0 : Space)) := by
  simpa only [Function.uncurry, point, zero_smul] using
    (point_continuous.continuousAt (x := (0,x))).tendsto

theorem lift_partial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → V → E} {s : ℝ} {x : V}
    (h : DifferentiableAt ℝ (Function.uncurry f) (s,x)) : DifferentiableAt ℝ (f s) x :=
  h.comp x (f := fun y => (s,y)) (differentiableAt_const s |>.prodMk differentiableAt_id)

namespace Model

variable {D N : ℕ} {t : ℝ} (F : Model D N t)

theorem admissible (x : V) : ∀ᶠ z : ℝ × V in 𝓝 (0,x),
    ContDiffAt ℝ 2 F.chart (point z.1 z.2) ∧
    Function.Bijective (fderiv ℝ F.chart (point z.1 z.2)) ∧
    ∀ i, F.chart (point z.1 z.2) ≠ F.p z.1 i := by
  have off : ∀ᶠ z : ℝ × V in 𝓝 (0,x), ∀ i, F.chart (point z.1 z.2) ≠ F.p z.1 i := by
    refine eventually_all.mpr fun i => ?_
    have lhs : ContinuousAt (fun z : ℝ × V => F.chart (point z.1 z.2)) (0,x) :=
      ContinuousAt.comp (f := Function.uncurry point) (g := F.chart) (x := (0,x))
        (by simpa [Function.uncurry, point] using F.regular.continuousAt) point_continuous.continuousAt
    have rhs : ContinuousAt (fun z : ℝ × V => F.p z.1 i) (0,x) :=
      (continuous_apply i).continuousAt.comp (F.continuous.comp (f := Prod.fst) (x := (0,x)) continuousAt_fst)
    exact (lhs.ne_iff_eventually_ne rhs).mp (by simpa [point] using F.off i)
  exact ((point_tendsto x).eventually (F.regular.eventually (by simp))).and
    (((point_tendsto x).eventually F.bijective).and off)

def scalar (s : ℝ) (x : V) := F.data.value (s, pack x)

def grad (s : ℝ) (x : V) : V :=
  fun i => fderiv ℝ (F.scalar s) x (Pi.single i 1)

theorem scalar_smooth {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry F.scalar) (0,x) :=
  (F.data.smooth (pack.map_ne_zero_iff.mpr hx)).comp (0,x)
    (f := fun z : ℝ × V => (z.1, pack z.2))
    (contDiffAt_fst.prodMk (pack.contDiff.contDiffAt.comp _ contDiffAt_snd))

theorem grad_smooth {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (Function.uncurry F.grad) (0,x) := by
  have joint : ContDiffAt ℝ 2 (Function.uncurry (fun y : ℝ × V => F.scalar y.1)) ((0,x),x) :=
    (F.scalar_smooth hx).comp ((0,x),x) (f := fun z : (ℝ × V) × V => (z.1.1,z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact contDiffAt_pi.mpr fun _ =>
    (joint.fderiv (contDiffAt_snd (n := 1)) (by norm_num)).clm_apply contDiffAt_const

theorem grad_zero : F.grad 0 = gradient D t := by
  have he : F.scalar 0 = nested D t := funext fun x => F.data.limit (pack x)
  ext x i
  rw [grad, he, derivative_nested, dotProduct_single_one]

private theorem compare_at {s : ℝ} {x : V}
    (h : ContDiffAt ℝ 2 F.chart (point s x)) (off : ∀ i, F.chart (point s x) ≠ F.p s i)
    (hd : DifferentiableAt ℝ (F.scalar s) x)
    (eq : ∀ᶠ y in 𝓝 x, F.data.scale * Kelvin.potential (F.p s) (F.charges s) (F.chart (point s y)) =
      F.data.mass + s^D * F.scalar s y) :
    s^D • F.grad s x = (-s) • pack.symm (F.force s (point s x)) := by
  have left := F.potential_deriv s h off
  have lhs := left.comp x (pack.hasFDerivAt.fun_const_smul s)
  have rhs := (hd.hasFDerivAt.fun_const_smul (s^D)).const_add F.data.mass
  have der := (lhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm eq)).unique rhs
  ext i
  have h := DFunLike.congr_fun der (Pi.single i 1)
  have axis : pack (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    neg_apply, innerSL_apply_apply, ContinuousLinearEquiv.coe_coe,
    real_inner_smul_right, axis, EuclideanSpace.inner_single_right, one_mul,
    smul_eq_mul] at h
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, grad, neg_mul]
  exact h.symm

theorem compare {x : V} (hx : x ≠ 0) :
    ∀ᶠ z : ℝ × V in 𝓝 (0,x), z.1 ≠ 0 →
      z.1^D • F.grad z.1 z.2 =
        (-z.1) • pack.symm (F.force z.1 (point z.1 z.2)) := by
  have lift : Tendsto (fun z : ℝ × V => (z.1,pack z.2)) (𝓝 (0,x)) (𝓝 (0,pack x)) :=
    (continuous_fst.prodMk (pack.continuous.comp continuous_snd)).continuousAt
  have joint : ∀ᶠ z : ℝ × V in 𝓝 (0,x), z.1 ≠ 0 →
      F.data.scale * Kelvin.potential (F.p z.1) (F.charges z.1) (F.chart (point z.1 z.2)) =
        F.data.mass + z.1^D * F.scalar z.1 z.2 := by
    exact lift.eventually (F.data.realizes (pack.map_ne_zero_iff.mpr hx))
  filter_upwards [joint.eventually_nhds, F.admissible x, (F.scalar_smooth hx).eventually (by simp)]
    with z he ⟨h, _, off⟩ hd hs
  refine F.compare_at h off (lift_partial (hd.differentiableAt (by norm_num))) ?_
  exact ((continuous_const.prodMk continuous_id).continuousAt.eventually he).mono fun _ hy => hy hs

end Model
end
end Max.Hypotheses.PolyMax.Realization
