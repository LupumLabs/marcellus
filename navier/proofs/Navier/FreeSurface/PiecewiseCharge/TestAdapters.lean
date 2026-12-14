import Navier.FreeSurface.PiecewiseCharge.Charges

/-! AC representatives of the full clamped H2 / bottom-zero H1 test spaces.
No polynomial-test restriction, density argument or fourth derivative is used.
-/

namespace Navier.FreeSurface.PiecewiseCharge.TestAdapters

open Set Filter MeasureTheory
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open TensorCell

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

structure H1Test where
  value : ℝ → ℝ
  derivative : ℝ → ℝ
  value_ac : AbsolutelyContinuousOnInterval value 0 1
  derivative_ae : ∀ᵐ r ∂unitMeasure,HasDerivAt value (derivative r) r
  value_memLp : MemLp value 2 unitMeasure
  derivative_memLp : MemLp derivative 2 unitMeasure
  bottom : value 0=0

def H1Test.valueL2 (p : H1Test) : L2 := p.value_memLp.toLp p.value
def H1Test.derivativeL2 (p : H1Test) : L2 := p.derivative_memLp.toLp p.derivative

theorem H1Test.value_integral (p : H1Test) {y : ℝ} (hy : y∈Icc (0 : ℝ) 1) :
    p.value y=∫ s in (0 : ℝ)..y,p.derivative s := by
  have ac := p.value_ac.mono (by
    rw [uIcc_of_le hy.1,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hy.2)
  have h := ac.integral_deriv_eq_sub
  rw [p.bottom,sub_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr_ae_restrict
  have hs : uIoc (0 : ℝ) y⊆Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le hy.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hy.2)
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) p.derivative_ae] with s hs
  exact hs.deriv

theorem H1Test.primitive_value (p : H1Test) {y : ℝ} (hy : y∈Icc (0 : ℝ) 1) :
    primitive p.derivativeL2 y=p.value y := by
  rw [primitive_eq_interval _ hy,p.value_integral hy]
  apply intervalIntegral.integral_congr_ae_restrict
  have hs : uIoc (0 : ℝ) y⊆Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le hy.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hy.2)
  exact ae_mono (Measure.restrict_mono hs le_rfl) (MemLp.coeFn_toLp p.derivative_memLp)

theorem H1Test.canonical (p : H1Test) : K p.derivativeL2=p.valueL2 := by
  apply Lp.ext
  filter_upwards [K_coe p.derivativeL2,MemLp.coeFn_toLp p.value_memLp,
    ae_restrict_mem measurableSet_Icc] with y hK hv hy
  change p.valueL2 y=p.value y at hv
  rw [hK,hv,p.primitive_value hy]

def H1Test.ofDerivative (f : L2) : H1Test where
  value := primitive f
  derivative := zeroExtend f
  value_ac := primitive_ac f
  derivative_ae := primitive_derivative f
  value_memLp := continuous_memLp (primitive_continuous f)
  derivative_memLp := (memLp_congr_ae (zeroExtend_ae f)).mpr (Lp.memLp f)
  bottom := primitive_zero f

theorem H1Test.ofDerivative_derivative (f : L2) : (H1Test.ofDerivative f).derivativeL2=f := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp (H1Test.ofDerivative f).derivative_memLp).trans (zeroExtend_ae f)

theorem H1Test.full_derivative_space : Function.Surjective H1Test.derivativeL2 :=
  fun f => ⟨H1Test.ofDerivative f,H1Test.ofDerivative_derivative f⟩

theorem poloidal_profile_all_tests (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (phi : Profile) :
    poloidalResidual (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (scalarCurve (scalarPowers b.eta) theta) (scalarCurve (affinePowers b.N) theta)
      (scalarCurve (affinePowers b.S) theta) phi.secondL2 =
      inner ℝ (fieldCurve b.alpha theta) phi.slopeL2+
        inner ℝ (fieldCurve b.beta theta) (phi.secondL2+(b.physical.real hp).Q • phi.valueL2) := by
  rw [b.poloidal_all_tests hp,K_second,K_slope]

theorem transverse_H1_all_tests (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (psi : H1Test) :
    transverseResidual (b.physical.real hp) (powerValue b.d theta) (powerValue b.dt theta)
      (scalarCurve (affinePowers b.gt) theta) psi.derivativeL2 =
      inner ℝ (fieldCurve b.fluxA theta) psi.derivativeL2+
        inner ℝ (fieldCurve b.fluxB theta) psi.valueL2 := by
  rw [b.transverse_all_tests hp,psi.canonical]

def primalProfile (a : Primal) : Profile := ofSecond (denote (derivativePieces (primalLocal a)))

theorem primalProfile_second (a : Primal) :
    (primalProfile a).secondL2=denote (derivativePieces (primalLocal a)) := ofSecond_second _

theorem primalProfile_slope (a : Primal) : (primalProfile a).slopeL2=denote (primalLocal a) := by
  rw [primalProfile,ofSecond_slope,primal_canonical]

theorem primalProfile_value (a : Primal) :
    (primalProfile a).valueL2=denote (forwardPieces (primalLocal a)) := by
  rw [primalProfile,ofSecond_value,primal_canonical,K_denote]

theorem inner_representatives (f g : ℝ → ℝ) (hf : MemLp f 2 unitMeasure)
    (hg : MemLp g 2 unitMeasure) :
    inner ℝ (hf.toLp f) (hg.toLp g)=∫ r,f r*g r ∂unitMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf,MemLp.coeFn_toLp hg] with r hfr hgr
  simp only [hfr,hgr,RCLike.inner_apply,conj_trivial,mul_comm]

theorem transverse_H1_integral (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (psi : H1Test) :
    transverseResidual (b.physical.real hp) (powerValue b.d theta) (powerValue b.dt theta)
      (scalarCurve (affinePowers b.gt) theta) psi.derivativeL2 =
      ∫ r,((fieldCurve b.fluxA theta : L2) r)*psi.derivative r+
        ((fieldCurve b.fluxB theta : L2) r)*psi.value r ∂unitMeasure := by
  rw [transverse_H1_all_tests]
  rw [integral_add (integrable_product (Lp.memLp _) psi.derivative_memLp)
    (integrable_product (Lp.memLp _) psi.value_memLp)]
  congr 1
  · rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp psi.derivative_memLp] with r hr
    simp only [H1Test.derivativeL2] at hr ⊢
    simp only [hr,RCLike.inner_apply,conj_trivial,mul_comm]
  · rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp psi.value_memLp] with r hr
    simp only [H1Test.valueL2] at hr ⊢
    simp only [hr,RCLike.inner_apply,conj_trivial,mul_comm]

theorem poloidal_profile_integral (b : BlockData) (hp : b.physical.Positive)
    (theta : ℝ) (phi : Profile) :
    poloidalResidual (b.physical.real hp) (powerValue b.c theta) (powerValue b.ct theta)
      (scalarCurve (scalarPowers b.eta) theta) (scalarCurve (affinePowers b.N) theta)
      (scalarCurve (affinePowers b.S) theta) phi.secondL2 =
      ∫ r,((fieldCurve b.alpha theta : L2) r)*phi.slope r+
        ((fieldCurve b.beta theta : L2) r)*(phi.second r+(b.physical.real hp).Q*phi.value r)
          ∂unitMeasure := by
  rw [poloidal_profile_all_tests]
  have hfirst : Integrable (fun r => ((fieldCurve b.alpha theta : L2) r)*phi.slope r) unitMeasure :=
    integrable_product (Lp.memLp _) phi.slope_memLp
  have hsecond : Integrable (fun r => ((fieldCurve b.beta theta : L2) r)*
      (phi.second r+(b.physical.real hp).Q*phi.value r)) unitMeasure :=
    integrable_product (Lp.memLp _) (phi.second_memLp.add (phi.value_memLp.const_mul _))
  rw [integral_add hfirst hsecond]
  congr 1
  · rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp phi.slope_memLp] with r hr
    simp only [Profile.slopeL2] at hr ⊢
    simp only [hr,RCLike.inner_apply,conj_trivial,mul_comm]
  · rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp phi.second_memLp,MemLp.coeFn_toLp phi.value_memLp,
      Lp.coeFn_add phi.secondL2 ((b.physical.real hp).Q • phi.valueL2),
      Lp.coeFn_smul (b.physical.real hp).Q phi.valueL2] with r hs hv ha hm
    change phi.secondL2 r=phi.second r at hs
    change phi.valueL2 r=phi.value r at hv
    simp only [ha,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,hs,hv,
      RCLike.inner_apply,conj_trivial,mul_comm]

theorem full_curvature_space : Function.Surjective Profile.secondL2 :=
  fun f => ⟨ofSecond f,ofSecond_second f⟩

/-- The inherited primitive has a C1 extension across every mesh interface:
its globally continuous derivative is the canonical continuous V. -/
theorem primalProfile_C1_extension (a : Primal) :
    ∃ F : ℝ → ℝ,Continuous F ∧ Continuous (primalProfile a).slope ∧
      (∀ r,HasDerivAt F ((primalProfile a).slope r) r) ∧
        EqOn F (primalProfile a).value (Icc (0 : ℝ) 1) := by
  have hs : Continuous (primalProfile a).slope := primitive_continuous _
  refine ⟨(fun r => ∫ s in (0 : ℝ)..r,(primalProfile a).slope s),
    (intervalIntegral.differentiable_integral_of_continuous hs).continuous,hs,?_,?_⟩
  · intro r
    exact intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable _ _)
      hs.aestronglyMeasurable.stronglyMeasurableAtFilter hs.continuousAt
  · intro r hr
    exact (Navier.Semantics.FreeSurfacePhysical.value_eq_integral (primalProfile a) hr).symm

end
end Navier.FreeSurface.PiecewiseCharge.TestAdapters
