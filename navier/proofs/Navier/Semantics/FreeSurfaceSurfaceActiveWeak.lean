import Navier.Semantics.FreeSurfaceSurfaceActiveConvection
import Navier.Semantics.FreeSurfaceSurfaceActiveWork
import Navier.Semantics.FreeSurfacePoloidalTriadWeak

/-! Independent loaded linear-reference and full nonlinear slab actions on the
unchanged compatible weak space. Candidate top-normal activity places no new
restriction on the top trace of a test. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveWeak
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments
open FreeSurfaceSurfaceActiveWork FreeSurfaceSurfaceActiveConvection
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakSmoothEmbedding
open FreeSurfaceWeakSlabGreen FreeSurfaceWeakSlabMoments
open FreeSurfacePoloidalTriadMoments (series)
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def candidateScalar (a : Coeff) (i : Fin 3) : ScalarC1 where
  value p := velocity a p.1.1 p.1.2 p.2 i
  dx p := velocityGradient a p.1.1 p.1.2 p.2 i 0
  dy p := velocityGradient a p.1.1 p.1.2 p.2 i 1
  dr p := velocityGradient a p.1.1 p.1.2 p.2 i 2
  continuous_value := velocity_continuous a i
  continuous_dx := gradient_continuous a i 0
  continuous_dy := gradient_continuous a i 1
  continuous_dr := gradient_continuous a i 2
  derivative_x x y r := velocity_dx a x y r i
  derivative_y x y r := velocity_dy a x y r i
  derivative_r x y r := velocity_dr a x y r i

def candidate (a : Coeff) : C1Field where
  component := candidateScalar a
  periodic_x i x y r := by
    change velocity a (x+period) y r i=velocity a x y r i
    rw [velocity_series,velocity_series]
    unfold series
    apply Finset.sum_congr rfl
    intro m _
    rw [FreeSurfacePoloidalTriadWeak.sine_period_x,FreeSurfacePoloidalTriadWeak.cosine_period_x]
  periodic_y i x y r := by
    change velocity a x (y+period) r i=velocity a x y r i
    rw [velocity_series,velocity_series]
    unfold series
    apply Finset.sum_congr rfl
    intro m _
    rw [FreeSurfacePoloidalTriadWeak.sine_period_y,FreeSurfacePoloidalTriadWeak.cosine_period_y]
  bottom_zero p i := bottom_zero a p.1 p.2 i

theorem candidate_derivative (a : Coeff) (i j : Fin 3) (p : Point) :
    (candidate a).derivative i j p=velocityGradient a p.1.1 p.1.2 p.2 i j := by
  fin_cases j <;> rfl

theorem candidate_compatible (a : Coeff) : embedC1 (candidate a)∈CompatibleWeakFields := by
  refine ⟨embedC1_intrinsic_zero_bottom _,?_⟩
  rw [weakJet_embedC1]
  apply c1Jet_solenoidal
  intro p
  simp_rw [candidate_derivative]
  exact divergence_zero a p.1.1 p.1.2 p.2

theorem candidate_top_normal (a : Coeff) (p : ℝ×ℝ) :
    ((candidate a).component 2).value (p,1)=topNormal a p.1 p.2 := top_normal a p.1 p.2

def acceleration (a b : Coeff) (p : Point) (i : Fin 3) : ℝ :=
  velocity b p.1.1 p.1.2 p.2 i+convection a p.1.1 p.1.2 p.2 i
def viscous (a : Coeff) (p : Point) (i j : Fin 3) : ℝ :=
  velocityGradient a p.1.1 p.1.2 p.2 i j+velocityGradient a p.1.1 p.1.2 p.2 j i
def boundaryValue (z n : Height) (s : Shear) (p : ℝ×ℝ) (i : Fin 3) : ℝ :=
  traction n s p.1 p.2 i-if i.val=2 then restoring z p.1 p.2 else 0

@[fun_prop] theorem acceleration_continuous (a b : Coeff) (i : Fin 3) :
    Continuous (fun p => acceleration a b p i) :=
  (velocity_continuous b i).add (convection_continuous a i)
@[fun_prop] theorem viscous_continuous (a : Coeff) (i j : Fin 3) :
    Continuous (fun p => viscous a p i j) :=
  (gradient_continuous a i j).add (gradient_continuous a j i)
@[fun_prop] theorem boundary_continuous (z n : Height) (s : Shear) (i : Fin 3) :
    Continuous (fun p => boundaryValue z n s p i) := by
  unfold boundaryValue
  apply (traction_continuous n s i).sub
  split_ifs
  · unfold restoring
    fun_prop
  · exact continuous_const

def velocityVector (b : Coeff) : VectorL2 :=
  vectorL2 (fun i p => velocity b p.1.1 p.1.2 p.2 i) (velocity_continuous b)
def convectionVector (a : Coeff) : VectorL2 :=
  vectorL2 (fun i p => convection a p.1.1 p.1.2 p.2 i) (convection_continuous a)
def accelerationVector (a b : Coeff) : VectorL2 :=
  vectorL2 (fun i p => acceleration a b p i) (acceleration_continuous a b)
def viscousTensor (a : Coeff) : TensorL2 :=
  tensorL2 (fun i j p => viscous a p i j) (viscous_continuous a)
def boundaryVector (z n : Height) (s : Shear) : TopVectorL2 :=
  WithLp.toLp 2 (fun i => topL2 (fun p => boundaryValue z n s p i) (boundary_continuous z n s i))

/-- Coupled linear-reference residual, independently defined from physical
velocity time derivative, symmetric strain, restoring load and prescribed load. -/
def linearAction (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField) : ℝ :=
  period^(-2:ℤ)*(inner ℝ (boundaryVector z n s) (weakJet w).top-
    inner ℝ (velocityVector b) (weakJet w).velocity-
      inner ℝ (viscousTensor a) (strainL2 (weakJet w).derivative))
/-- Complete nonlinear bulk action on the same original weak space. -/
def fullAction (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField) : ℝ :=
  period^(-2:ℤ)*(inner ℝ (boundaryVector z n s) (weakJet w).top-
    inner ℝ (accelerationVector a b) (weakJet w).velocity-
      inner ℝ (viscousTensor a) (strainL2 (weakJet w).derivative))

theorem accelerationVector_split (a b : Coeff) :
    accelerationVector a b=velocityVector b+convectionVector a := by
  apply PiLp.ext
  intro i
  change slabL2 (fun p => acceleration a b p i) (acceleration_continuous a b i)=
    slabL2 (fun p => velocity b p.1.1 p.1.2 p.2 i) (velocity_continuous b i)+
      slabL2 (fun p => convection a p.1.1 p.1.2 p.2 i) (convection_continuous a i)
  exact slabL2_add _ _ (velocity_continuous b i) (convection_continuous a i)

theorem nonlinear_action_difference (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField) :
    fullAction a b z n s w=linearAction a b z n s w-
      period^(-2:ℤ)*inner ℝ (convectionVector a) (weakJet w).velocity := by
  unfold fullAction linearAction
  rw [accelerationVector_split,inner_add_left]
  ring

def c1LinearAction (a b : Coeff) (z n : Height) (s : Shear) (w : C1Field) : ℝ :=
  horizontalIntegral (fun p => ∑ i,boundaryValue z n s p i*(w.component i).value (p,1))-
    slabIntegral (fun p => ∑ i,velocity b p.1.1 p.1.2 p.2 i*(w.component i).value p)-
      slabIntegral (fun p => ∑ i,∑ j,viscous a p i j*
        FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j)
def c1FullAction (a b : Coeff) (z n : Height) (s : Shear) (w : C1Field) : ℝ :=
  horizontalIntegral (fun p => ∑ i,boundaryValue z n s p i*(w.component i).value (p,1))-
    slabIntegral (fun p => ∑ i,acceleration a b p i*(w.component i).value p)-
      slabIntegral (fun p => ∑ i,∑ j,viscous a p i j*
        FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j)

theorem topL2_inner (f g : (ℝ×ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (topL2 f hf) (topL2 g hg)=∫ p,f p*g p ∂horizontalMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(top_continuous_memLp hf).coeFn_toLp,(top_continuous_memLp hg).coeFn_toLp] with p h₁ h₂
  change inner ℝ ((top_continuous_memLp hf).toLp f p) ((top_continuous_memLp hg).toLp g p)=_
  rw [h₁,h₂]
  simp [mul_comm]

theorem boundary_pairing (z n : Height) (s : Shear) (w : C1Field) :
    period^(-2:ℤ)*inner ℝ (boundaryVector z n s) (c1Jet w).top=
      horizontalIntegral (fun p => ∑ i,boundaryValue z n s p i*(w.component i).value (p,1)) := by
  rw [PiLp.inner_apply]
  change period^(-2:ℤ)*(∑ i,inner ℝ
    (topL2 (fun p => boundaryValue z n s p i) (boundary_continuous z n s i))
    (topL2 (fun p => (w.component i).value (p,1))
      ((w.component i).continuous_value.comp (by fun_prop))))=_
  simp_rw [topL2_inner]
  unfold horizontalIntegral
  rw [integral_finsetSum (f := fun i p => boundaryValue z n s p i*(w.component i).value (p,1)) _
    (fun i _ => horizontal_continuous_integrable
    ((boundary_continuous z n s i).mul ((w.component i).continuous_value.comp (by fun_prop))))]

theorem velocity_pairing (b : Coeff) (w : C1Field) :
    period^(-2:ℤ)*inner ℝ (velocityVector b) (c1Jet w).velocity=
      slabIntegral (fun p => ∑ i,velocity b p.1.1 p.1.2 p.2 i*(w.component i).value p) := by
  change period^(-2:ℤ)*inner ℝ
    (vectorL2 (fun i p => velocity b p.1.1 p.1.2 p.2 i) (velocity_continuous b))
    (vectorL2 (fun i => (w.component i).value) (fun i => (w.component i).continuous_value))=_
  rw [vectorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => velocity b p.1.1 p.1.2 p.2 i*(w.component i).value p) _
    (fun i _ => continuous_integrable ((velocity_continuous b i).mul (w.component i).continuous_value))]

theorem acceleration_pairing (a b : Coeff) (w : C1Field) :
    period^(-2:ℤ)*inner ℝ (accelerationVector a b) (c1Jet w).velocity=
      slabIntegral (fun p => ∑ i,acceleration a b p i*(w.component i).value p) := by
  change period^(-2:ℤ)*inner ℝ
    (vectorL2 (fun i p => acceleration a b p i) (acceleration_continuous a b))
    (vectorL2 (fun i => (w.component i).value) (fun i => (w.component i).continuous_value))=_
  rw [vectorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => acceleration a b p i*(w.component i).value p) _
    (fun i _ => continuous_integrable ((acceleration_continuous a b i).mul (w.component i).continuous_value))]

theorem linearAction_embed (a b : Coeff) (z n : Height) (s : Shear) (w : C1Field) :
    linearAction a b z n s (embedC1 w)=c1LinearAction a b z n s w := by
  have tensor := tensor_action_c1 (fun i j p => viscous a p i j) (viscous_continuous a) w
  unfold linearAction c1LinearAction
  rw [weakJet_embedC1,mul_sub,mul_sub,boundary_pairing,velocity_pairing]
  unfold viscousTensor
  rw [tensor]

theorem fullAction_embed (a b : Coeff) (z n : Height) (s : Shear) (w : C1Field) :
    fullAction a b z n s (embedC1 w)=c1FullAction a b z n s w := by
  have tensor := tensor_action_c1 (fun i j p => viscous a p i j) (viscous_continuous a) w
  unfold fullAction c1FullAction
  rw [weakJet_embedC1,mul_sub,mul_sub,boundary_pairing,acceleration_pairing]
  unfold viscousTensor
  rw [tensor]

theorem raw_mean_action_zero (a : Coeff) (w : WeakField) (compatible : w∈CompatibleWeakFields) :
    period^(-2:ℤ)*(∫ p,mean a p.2 2*w.value 2 p ∂slabMeasure)=0 := by
  have potential_cont : Continuous (meanPotential a) := by
    unfold meanPotential firstVertical secondVertical
    fun_prop
  have derivative_cont : Continuous (fun r => mean a r 2) := by
    simp_rw [raw_mean]
    change Continuous (fun r => firstVertical a r*firstVerticalDerivative a r+
      secondVertical a r*secondVerticalDerivative a r)
    unfold firstVertical firstVerticalDerivative secondVertical secondVerticalDerivative
    fun_prop
  have horizontal (j : Fin 3) (hj : j≠2) :
      (∫ p,meanPotential a p.2*w.derivative j j p ∂slabMeasure)=0 := by
    have h := horizontal_green FreeSurfacePoloidalTriadWeak.constant_horizontal_test continuous_const j hj
      (show ∀ p : Point,testPartial (fun _ => (1:ℝ)) j p=0 by intro p; fin_cases j <;> simp [testPartial])
      (w.weak j j) (meanPotential a) potential_cont
    simpa only [zero_mul,integral_zero,zero_add,one_mul] using h
  have solenoidal : ∑ i,w.derivative i i=0 := compatible.2
  have diagonal : (∑ i,∫ p,meanPotential a p.2*w.derivative i i p ∂slabMeasure)=0 := by
    simp_rw [←coefficient_inner (fun p : Point => meanPotential a p.2) (potential_cont.comp continuous_snd)]
    rw [←inner_sum,solenoidal,inner_zero_right]
  rw [Fin.sum_univ_three,horizontal 0 (by decide),horizontal 1 (by decide),zero_add,zero_add] at diagonal
  have vertical := vertical_green FreeSurfacePoloidalTriadWeak.constant_horizontal_test (w.weak 2 2)
    potential_cont derivative_cont (meanPotential_derivative a)
  have bottom := ((intrinsic_zero_bottom_iff w).mp compatible.1) 2
  rw [meanPotential_top,bottom] at vertical
  simp only [one_mul,zero_mul,inner_zero_right,mul_zero,sub_zero] at vertical
  rw [diagonal,add_zero] at vertical
  rw [vertical,mul_zero]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveWeak
