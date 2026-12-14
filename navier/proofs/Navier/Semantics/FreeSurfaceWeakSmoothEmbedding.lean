import Navier.Semantics.FreeSurfaceWeakPhysicalWork
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Concrete admission of the original actual periodic bottom-zero C1 fields,
and agreement with their independently defined acceleration-plus-viscous work.
This does not supply the remaining general horizontal trace separation proof.
-/
namespace Navier.Semantics.FreeSurfaceWeakSmoothEmbedding
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakTrace FreeSurfaceWeakFTC FreeSurfaceWeakPrimitive
open FreeSurfaceWeakSlabLift FreeSurfaceWeakSlabMoments FreeSurfaceWeakPeriodic
open FreeSurfaceWeakPhysicalWork
open scoped Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def testScalar (φ : Point → ℝ) (smooth : ContDiff ℝ ∞ φ) : ScalarC1 where
  value := φ
  dx p := fderiv ℝ φ p ((1,0),0)
  dy p := fderiv ℝ φ p ((0,1),0)
  dr p := fderiv ℝ φ p ((0,0),1)
  continuous_value := smooth.continuous
  continuous_dx := (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  continuous_dy := (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  continuous_dr := (smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  derivative_x x y r := by
    have lift : HasDerivAt (fun v : ℝ => ((v,y),r)) ((1,0),0) x :=
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x r)
    simpa only [Function.comp_def] using
      ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x lift)
  derivative_y x y r := by
    have lift : HasDerivAt (fun v : ℝ => ((x,v),r)) ((0,1),0) y :=
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y r)
    simpa only [Function.comp_def] using
      ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt y lift)
  derivative_r x y r := by
    have lift : HasDerivAt (fun v : ℝ => ((x,y),v)) ((0,0),1) r :=
      (hasDerivAt_const r (x,y)).prodMk (hasDerivAt_id r)
    simpa only [Function.comp_def] using
      ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt r lift)

def scalarPartial (f : ScalarC1) (j : Fin 3) (p : Point) : ℝ :=
  if j=0 then f.dx p else if j=1 then f.dy p else f.dr p

theorem scalarPartial_continuous (f : ScalarC1) (j : Fin 3) : Continuous (scalarPartial f j) := by
  unfold scalarPartial
  split_ifs
  · exact f.continuous_dx
  · exact f.continuous_dy
  · exact f.continuous_dr

theorem scalarPartial_mul (f g : ScalarC1) (j : Fin 3) (p : Point) :
    scalarPartial (f.mul g) j p = scalarPartial f j p*g.value p+f.value p*scalarPartial g j p := by
  unfold scalarPartial
  split_ifs <;> rfl

theorem scalarPartial_test (φ : Point → ℝ) (smooth : ContDiff ℝ ∞ φ) (j : Fin 3) (p : Point) :
    scalarPartial (testScalar φ smooth) j p = testPartial φ j p := by
  fin_cases j
  · exact ((testScalar φ smooth).derivative_x p.1.1 p.1.2 p.2).deriv.symm
  · exact ((testScalar φ smooth).derivative_y p.1.1 p.1.2 p.2).deriv.symm
  · exact ((testScalar φ smooth).derivative_r p.1.1 p.1.2 p.2).deriv.symm

theorem testPartial_continuous (φ : Point → ℝ) (smooth : ContDiff ℝ ∞ φ) (j : Fin 3) :
    Continuous (testPartial φ j) := by
  have same : testPartial φ j = scalarPartial (testScalar φ smooth) j :=
    funext (fun p => (scalarPartial_test φ smooth j p).symm)
  rw [same]
  exact scalarPartial_continuous _ _

theorem periodic_test_actions_integrable (u : SlabL2) {φ : Point → ℝ}
    (test : IsPeriodicTest φ) (j : Fin 3) :
    Integrable (fun p => u p*testPartial φ j p) slabMeasure ∧
      Integrable (fun p => u p*φ p) slabMeasure := by
  constructor
  · apply (FreeSurfaceWeakStressGreen.continuous_mul_integrable _
      (testPartial_continuous φ test.1 j) u).congr
    exact Filter.Eventually.of_forall (fun p => mul_comm (testPartial φ j p) (u p))
  · apply (FreeSurfaceWeakStressGreen.continuous_mul_integrable _ test.1.continuous u).congr
    exact Filter.Eventually.of_forall (fun p => mul_comm (φ p) (u p))

theorem periodic_test_endpoints {φ : Point → ℝ} (test : IsPeriodicTest φ) (x : ℝ×ℝ) :
    φ (x,0)=0 ∧ φ (x,1)=0 := by
  obtain ⟨a,b,ha,hb,support⟩ := test.2.2.2
  constructor
  · apply support
    intro h
    linarith [h.1]
  · apply support
    intro h
    linarith [h.2]

theorem c1_weak_partial (w : C1Field) (i j : Fin 3) :
    HasWeakPartial
      (slabL2 (w.component i).value (w.component i).continuous_value)
      (slabL2 (w.derivative i j) (w.derivative_continuous i j)) j := by
  intro φ test
  let s := testScalar φ test.1
  let product := (w.component i).mul s
  have periodicX : product.PeriodicX := by
    intro x y r
    change (w.component i).value ((x+period,y),r)*φ ((x+period,y),r) =
      (w.component i).value ((x,y),r)*φ ((x,y),r)
    rw [w.periodic_x i, test.2.1]
  have periodicY : product.PeriodicY := by
    intro x y r
    change (w.component i).value ((x,y+period),r)*φ ((x,y+period),r) =
      (w.component i).value ((x,y),r)*φ ((x,y),r)
    rw [w.periodic_y i, test.2.2.1]
  have integralProduct : slabIntegral (scalarPartial product j)=0 := by
    fin_cases j
    · exact product.integral_dx_zero periodicX
    · exact product.integral_dy_zero periodicY
    · have identity := product.integral_dr
      have boundary : (fun x => product.value (x,1)-product.value (x,0)) = fun _ => (0:ℝ) := by
        funext x
        change (w.component i).value (x,1)*φ (x,1)-(w.component i).value (x,0)*φ (x,0)=0
        rw [(periodic_test_endpoints test x).1, (periodic_test_endpoints test x).2]
        ring
      rw [boundary] at identity
      change slabIntegral product.dr=0
      simpa only [horizontalIntegral, integral_zero, mul_zero] using identity
  have pointwise (p : Point) : scalarPartial product j p =
      w.derivative i j p*φ p+(w.component i).value p*testPartial φ j p := by
    rw [scalarPartial_mul, scalarPartial_test]
    change scalarPartial (w.component i) j p*φ p+(w.component i).value p*testPartial φ j p = _
    unfold scalarPartial C1Field.derivative
    split_ifs <;> rfl
  have raw : (∫ p, w.derivative i j p*φ p+(w.component i).value p*testPartial φ j p ∂slabMeasure)=0 := by
    change period^(-2:ℤ)*(∫ p, scalarPartial product j p ∂slabMeasure)=0 at integralProduct
    have unscaled := (mul_eq_zero.mp integralProduct).resolve_left (ne_of_gt (zpow_pos period_pos (-2:ℤ)))
    simpa only [pointwise] using unscaled
  have testContinuous := testPartial_continuous φ test.1 j
  have first : Integrable (fun p => w.derivative i j p*φ p) slabMeasure :=
    continuous_integrable ((w.derivative_continuous i j).mul test.1.continuous)
  have second : Integrable (fun p => (w.component i).value p*testPartial φ j p) slabMeasure :=
    continuous_integrable ((w.component i).continuous_value.mul testContinuous)
  rw [integral_add first second] at raw
  have valueAction :
      (∫ p, slabL2 (w.component i).value (w.component i).continuous_value p*testPartial φ j p ∂slabMeasure) =
        ∫ p, (w.component i).value p*testPartial φ j p ∂slabMeasure := by
    apply integral_congr_ae
    filter_upwards [(continuous_memLp (w.component i).continuous_value).coeFn_toLp] with p hp
    change slabL2 (w.component i).value (w.component i).continuous_value p = (w.component i).value p at hp
    rw [hp]
  have derivativeAction :
      (∫ p, slabL2 (w.derivative i j) (w.derivative_continuous i j) p*φ p ∂slabMeasure) =
        ∫ p, w.derivative i j p*φ p ∂slabMeasure := by
    apply integral_congr_ae
    filter_upwards [(continuous_memLp (w.derivative_continuous i j)).coeFn_toLp] with p hp
    change slabL2 (w.derivative i j) (w.derivative_continuous i j) p = w.derivative i j p at hp
    rw [hp]
  rw [valueAction, derivativeAction]
  linarith

def embedC1 (w : C1Field) : WeakField where
  value i := slabL2 (w.component i).value (w.component i).continuous_value
  derivative i j := slabL2 (w.derivative i j) (w.derivative_continuous i j)
  weak i j := c1_weak_partial w i j

theorem c1_bottomTrace_ae (w : C1Field) (i : Fin 3) :
    bottomTrace ((embedC1 w).value i) ((embedC1 w).derivative i 2) =ᵐ[horizontalMeasure]
      fun x => (w.component i).value (x,0) := by
  have valueSlices := Measure.ae_ae_of_ae_prod
    (continuous_memLp (w.component i).continuous_value).coeFn_toLp
  have derivativeSlices := Measure.ae_ae_of_ae_prod
    (continuous_memLp (w.derivative_continuous i 2)).coeFn_toLp
  filter_upwards [bottomTrace_ae_formula ((embedC1 w).value i) ((embedC1 w).derivative i 2),
    valueSlices, derivativeSlices] with x formula values derivatives
  change bottomTrace ((embedC1 w).value i) ((embedC1 w).derivative i 2) x =
    bottomFormula (fun r => (embedC1 w).value i (x,r))
      (fun r => (embedC1 w).derivative i 2 (x,r)) at formula
  change (fun r => (embedC1 w).value i (x,r)) =ᵐ[depthMeasure]
    (fun r => (w.component i).value (x,r)) at values
  change (fun r => (embedC1 w).derivative i 2 (x,r)) =ᵐ[depthMeasure]
    (fun r => w.derivative i 2 (x,r)) at derivatives
  rw [formula, bottomFormula_congr_depth values derivatives]
  exact bottomFormula_of_hasDerivAt
    ((w.component i).continuous_value.comp (continuous_const.prodMk continuous_id))
    ((w.derivative_continuous i 2).comp (continuous_const.prodMk continuous_id))
    (fun r => by simpa [C1Field.derivative] using (w.component i).derivative_r x.1 x.2 r)

theorem c1_topTrace_ae (w : C1Field) (i : Fin 3) :
    topTrace ((embedC1 w).value i) ((embedC1 w).derivative i 2) =ᵐ[horizontalMeasure]
      fun x => (w.component i).value (x,1) := by
  have valueSlices := Measure.ae_ae_of_ae_prod
    (continuous_memLp (w.component i).continuous_value).coeFn_toLp
  have derivativeSlices := Measure.ae_ae_of_ae_prod
    (continuous_memLp (w.derivative_continuous i 2)).coeFn_toLp
  filter_upwards [topTrace_ae_formula ((embedC1 w).value i) ((embedC1 w).derivative i 2),
    valueSlices, derivativeSlices] with x formula values derivatives
  change topTrace ((embedC1 w).value i) ((embedC1 w).derivative i 2) x =
    topFormula (fun r => (embedC1 w).value i (x,r))
      (fun r => (embedC1 w).derivative i 2 (x,r)) at formula
  change (fun r => (embedC1 w).value i (x,r)) =ᵐ[depthMeasure]
    (fun r => (w.component i).value (x,r)) at values
  change (fun r => (embedC1 w).derivative i 2 (x,r)) =ᵐ[depthMeasure]
    (fun r => w.derivative i 2 (x,r)) at derivatives
  rw [formula, topFormula_congr_depth values derivatives]
  exact topFormula_of_hasDerivAt
    ((w.component i).continuous_value.comp (continuous_const.prodMk continuous_id))
    ((w.derivative_continuous i 2).comp (continuous_const.prodMk continuous_id))
    (fun r => by simpa [C1Field.derivative] using (w.component i).derivative_r x.1 x.2 r)

theorem embedC1_zero_bottom (w : C1Field) : FreeSurfaceWeakPhysicalWork.HasZeroBottom (embedC1 w) := by
  intro i
  apply Lp.ext
  filter_upwards [c1_bottomTrace_ae w i, Lp.coeFn_zero ℝ 2 horizontalMeasure] with x hx hzero
  change (0 : TopL2) x = (0:ℝ) at hzero
  rw [hx, w.bottom_zero, hzero]

theorem weakJet_embedC1 (w : C1Field) : weakJet (embedC1 w)=c1Jet w := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · apply (WithLp.equiv 2 (Fin 3 → TopL2)).injective
      funext i
      apply Lp.ext
      have topContinuous : Continuous (fun x : ℝ×ℝ => (w.component i).value (x,1)) :=
        (w.component i).continuous_value.comp (continuous_id.prodMk continuous_const)
      have actual := (top_continuous_memLp topContinuous).coeFn_toLp
      filter_upwards [c1_topTrace_ae w i, actual] with x hx hactual
      change topTrace ((embedC1 w).value i) ((embedC1 w).derivative i 2) x = _
      rw [hx]
      exact hactual.symm

theorem physicalWork_smooth_agreement (a b : Coeff) (w : C1Field) :
    physicalWork a b (weakJet (embedC1 w))=physicalWorkC1 a b w := by
  rw [weakJet_embedC1, physicalWork_c1]

end
end Navier.Semantics.FreeSurfaceWeakSmoothEmbedding
