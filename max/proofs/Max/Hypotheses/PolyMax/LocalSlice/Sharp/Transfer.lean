import Max.Hypotheses.PolyMax.LocalSlice.Sharp.Profile
import Max.Hypotheses.PolyMax.Persistence

/-! # From the polynomial gradient to the physical field -/

namespace Max.Hypotheses.PolyMax.LocalSlice.Sharp

open Realization Electrostatics HarmonicJet Filter Topology Polynomial
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {k n : ℕ} {β : ℝ}

namespace Rule

variable (R : Rule k n β)

theorem off (i : Fin n) : (0 : Space) ≠ R.p i :=
  Ne.symm (norm_ne_zero_iff.mp (by rw [R.unit]; norm_num))

theorem away (x : V) :
    ∀ᶠ z : ℝ × V in 𝓝 (0,x), ∀ i, point z.1 z.2 ≠ R.p i :=
  eventually_all.mpr fun i => (point_tendsto x).eventually (isOpen_ne.mem_nhds (R.off i))

theorem scalar_smooth (P : ℝ[X]) (x : V) :
    ContDiffAt ℝ 2 (Function.uncurry (R.scalar P)) (0,x) :=
  (R.smooth P (pack x)).comp (0,x) (f := fun z : ℝ × V => (z.1,pack z.2))
    (contDiffAt_fst.prodMk (pack.contDiff.contDiffAt.comp _ contDiffAt_snd))

theorem grad_smooth (P : ℝ[X]) (x : V) :
    ContDiffAt ℝ 1 (Function.uncurry (R.grad P)) (0,x) := by
  have joint : ContDiffAt ℝ 2
      (Function.uncurry (fun y : ℝ × V => R.scalar P y.1)) ((0,x),x) :=
    (R.scalar_smooth P x).comp ((0,x),x) (f := fun z : (ℝ × V) × V => (z.1.1,z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact contDiffAt_pi.mpr fun _ =>
    (joint.fderiv (contDiffAt_snd (n := 1)) (by norm_num)).clm_apply contDiffAt_const

private theorem compare_at (P : ℝ[X]) {s : ℝ} {x : V}
    (off : ∀ i, point s x ≠ R.p i) (hd : DifferentiableAt ℝ (R.scalar P s) x)
    (eq : ∀ᶠ y in 𝓝 x, Kelvin.potential R.p (R.charge P s) (point s y) =
      s^(k+1) * R.scalar P s y) (hs : s ≠ 0) :
    field R.p (R.charge P s) (point s x) = -(s^k) • pack (R.grad P s x) := by
  have left := ((potential_smooth off (R.charge P s)).differentiableAt (by norm_num)).hasFDerivAt
  rw [fderiv_kelvin_potential off] at left
  have lhs := left.comp x (pack.hasFDerivAt.fun_const_smul s)
  have rhs := hd.hasFDerivAt.fun_const_smul (s^(k+1))
  have der := (lhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm eq)).unique rhs
  ext i
  have h := DFunLike.congr_fun der (Pi.single i 1)
  have axis : pack (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
  simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply, innerSL_apply_apply,
    ContinuousLinearEquiv.coe_coe, real_inner_smul_right, axis,
    EuclideanSpace.inner_single_right, one_mul, smul_eq_mul, pow_succ] at h
  change -(s * field R.p (R.charge P s) (point s x) i) = _ at h
  change _ = -(s^k) * fderiv ℝ (R.scalar P s) x (Pi.single i 1)
  apply mul_left_cancel₀ hs
  linear_combination -h

theorem compare (P : ℝ[X]) (x : V) :
    ∀ᶠ z : ℝ × V in 𝓝 (0,x), z.1 ≠ 0 →
      field R.p (R.charge P z.1) (point z.1 z.2) = -(z.1^k) • pack (R.grad P z.1 z.2) := by
  have lift : Tendsto (fun z : ℝ × V => (z.1,pack z.2)) (𝓝 (0,x)) (𝓝 (0,pack x)) :=
    (continuous_fst.prodMk (pack.continuous.comp continuous_snd)).continuousAt
  have h := lift.eventually (R.realizes P (pack x))
  filter_upwards [h.eventually_nhds, R.away x, (R.scalar_smooth P x).eventually (by simp)]
    with z he off hd hs
  exact R.compare_at P off (lift_partial (hd.differentiableAt (by norm_num)))
    ((continuous_const.prodMk continuous_id).continuousAt.eventually he) hs

theorem restore (P : ℝ[X]) (x : V) :
    ∀ᶠ z : ℝ × V in 𝓝 (0,x), z.1 ≠ 0 → R.grad P z.1 z.2 = 0 →
      Function.Bijective (fderiv ℝ (R.grad P z.1) z.2) →
      Nondegenerate R.p (R.charge P z.1) (point z.1 z.2) := by
  filter_upwards [(R.compare P x).eventually_nhds, R.away x,
    (R.grad_smooth P x).eventually (by simp)] with z hc off hd hs hz bij
  have eq : ∀ᶠ y in 𝓝 z.2, field R.p (R.charge P z.1) (point z.1 y) =
      -(z.1^k) • pack (R.grad P z.1 y) :=
    ((continuous_const.prodMk continuous_id).continuousAt.eventually hc).mono fun _ h => h hs
  refine ⟨⟨off, by rw [eq.self_of_nhds, hz, map_zero, smul_zero]⟩, ?_⟩
  have df := (hasStrictFDerivAt_field (q := R.charge P z.1) off).hasFDerivAt
  rw [← fderiv_field off] at df
  have dg := (lift_partial (hd.differentiableAt one_ne_zero)).hasFDerivAt
  have der := (df.comp z.2 (pack.hasFDerivAt.fun_const_smul z.1)).unique
    (((pack.hasFDerivAt.comp z.2 dg).fun_const_smul (-(z.1^k))).congr_of_eventuallyEq eq)
  suffices surj : Function.Surjective
      (fderiv ℝ (field R.p (R.charge P z.1)) (point z.1 z.2)).toLinearMap from
    ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩
  intro y
  obtain ⟨v,hv⟩ := bij.2 (pack.symm ((-(z.1^k))⁻¹ • y))
  refine ⟨z.1 • pack v, ?_⟩
  have e := DFunLike.congr_fun der v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    hv, pack.apply_symm_apply, smul_inv_smul₀ (neg_ne_zero.mpr (pow_ne_zero _ hs))] at e
  exact e

end Rule
end
end Max.Hypotheses.PolyMax.LocalSlice.Sharp
