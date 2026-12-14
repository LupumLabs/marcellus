import Navier.Semantics.FreeSurfacePoloidalTriadMoments
import Navier.Semantics.FreeSurfacePairedWork
import Navier.Semantics.FreeSurfaceWeakSmoothEmbedding

/-! The candidate inhabits the existing independently defined weak realization.
The zero-load action is defined by acceleration and viscous work, independently
of a stress witness. Candidate impermeability does not constrain the top of V. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadWeak
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceWeakSmoothEmbedding FreeSurfaceWeakSlabGreen
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem sine_period_x (m : Fin 7) (x y : ℝ) :
    Real.sin (phase m (x+period) y)=Real.sin (phase m x y) := by
  rw [show phase m (x+period) y=phase m x y+(wave m 0)*(2*Real.pi) by unfold phase period; ring,
    Real.sin_add_int_mul_two_pi]
theorem cosine_period_x (m : Fin 7) (x y : ℝ) :
    Real.cos (phase m (x+period) y)=Real.cos (phase m x y) := by
  rw [show phase m (x+period) y=phase m x y+(wave m 0)*(2*Real.pi) by unfold phase period; ring,
    Real.cos_add_int_mul_two_pi]
theorem sine_period_y (m : Fin 7) (x y : ℝ) :
    Real.sin (phase m x (y+period))=Real.sin (phase m x y) := by
  rw [show phase m x (y+period)=phase m x y+(wave m 1)*(2*Real.pi) by unfold phase period; ring,
    Real.sin_add_int_mul_two_pi]
theorem cosine_period_y (m : Fin 7) (x y : ℝ) :
    Real.cos (phase m x (y+period))=Real.cos (phase m x y) := by
  rw [show phase m x (y+period)=phase m x y+(wave m 1)*(2*Real.pi) by unfold phase period; ring,
    Real.cos_add_int_mul_two_pi]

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
    rw [sine_period_x,cosine_period_x]
  periodic_y i x y r := by
    change velocity a x (y+period) r i=velocity a x y r i
    rw [velocity_series,velocity_series]
    unfold series
    apply Finset.sum_congr rfl
    intro m _
    rw [sine_period_y,cosine_period_y]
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
    ((candidate a).component 2).value (p,1)=0 := top_normal_zero a p.1 p.2

def acceleration (a b : Coeff) (p : Point) (i : Fin 3) : ℝ :=
  velocity b p.1.1 p.1.2 p.2 i+convection a p.1.1 p.1.2 p.2 i
def viscous (a : Coeff) (p : Point) (i j : Fin 3) : ℝ :=
  velocityGradient a p.1.1 p.1.2 p.2 i j+velocityGradient a p.1.1 p.1.2 p.2 j i

theorem acceleration_continuous (a b : Coeff) (i : Fin 3) : Continuous (fun p => acceleration a b p i) :=
  (velocity_continuous b i).add (convection_continuous a i)
theorem viscous_continuous (a : Coeff) (i j : Fin 3) : Continuous (fun p => viscous a p i j) :=
  (gradient_continuous a i j).add (gradient_continuous a j i)

def accelerationVector (a b : Coeff) : VectorL2 :=
  vectorL2 (fun i p => acceleration a b p i) (acceleration_continuous a b)
def viscousTensor (a : Coeff) : TensorL2 :=
  tensorL2 (fun i j p => viscous a p i j) (viscous_continuous a)

/-- The complete zero-prescribed-load weak action. The tests retain their
independent weak derivatives and actual intrinsic top trace. -/
def action (a b : Coeff) (w : WeakField) : ℝ := -period^(-2:ℤ)*
  (inner ℝ (accelerationVector a b) (weakJet w).velocity+
    inner ℝ (viscousTensor a) (strainL2 (weakJet w).derivative))

def c1Action (a b : Coeff) (w : C1Field) : ℝ :=
  -slabIntegral (fun p => ∑ i,acceleration a b p i*(w.component i).value p)-
    slabIntegral (fun p => ∑ i,∑ j,viscous a p i j*
      FreeSurfaceTriadGreen.strain (fun k l => w.derivative k l p) i j)

theorem acceleration_pairing (a b : Coeff) (w : C1Field) :
    period^(-2:ℤ)*inner ℝ (accelerationVector a b) (c1Jet w).velocity=
      slabIntegral (fun p => ∑ i,acceleration a b p i*(w.component i).value p) := by
  change period^(-2:ℤ)*inner ℝ
    (vectorL2 (fun i p => acceleration a b p i) (acceleration_continuous a b))
    (vectorL2 (fun i => (w.component i).value) (fun i => (w.component i).continuous_value))=_
  rw [vectorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => acceleration a b p i*(w.component i).value p) _ (fun i _ => continuous_integrable
    ((acceleration_continuous a b i).mul (w.component i).continuous_value))]

theorem action_embed (a b : Coeff) (w : C1Field) : action a b (embedC1 w)=c1Action a b w := by
  have tensor := tensor_action_c1 (fun i j p => viscous a p i j) (viscous_continuous a) w
  unfold action c1Action
  rw [weakJet_embedC1,neg_mul,mul_add,acceleration_pairing]
  unfold viscousTensor
  rw [tensor]
  ring

/-- An arbitrary L2 pressure correction is null by the existing independently
admitted divergence. This is not a fluid-pressure reconstruction. -/
theorem pressure_invariance (a b : Coeff) (q : SlabL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    action a b w-FreeSurfacePairedWork.tensorAction (FreeSurfacePairedWork.isotropic q) w=action a b w := by
  rw [FreeSurfacePairedWork.isotropic_action_zero q w compatible.2,sub_zero]

def meanPotential (d r : ℝ) : ℝ := d^2*f r^2/2

theorem meanPotential_derivative (d r : ℝ) :
    HasDerivAt (meanPotential d) (d^2*f r*fp r) r := by
  unfold meanPotential
  convert! (((f_derivative r).pow 2).const_mul (d^2)).div_const 2 using 1
  all_goals first | rfl | ring

theorem meanPotential_endpoints (d : ℝ) : meanPotential d 0=0 ∧ meanPotential d 1=0 := by
  norm_num [meanPotential,f]

theorem constant_horizontal_test : IsHorizontalTest (fun _ => (1:ℝ)) :=
  ⟨contDiff_const,fun _ _ => rfl,fun _ _ => rfl⟩

/-- The raw vertical convective mean is retained, then proved work-null on
all admitted solenoidal weak fields. No positive lower bound is inferred from it. -/
theorem raw_mean_action_zero (d : ℝ) (w : WeakField) (compatible : w∈CompatibleWeakFields) :
    period^(-2:ℤ)*(∫ p,(d^2*f p.2*fp p.2)*w.value 2 p ∂slabMeasure)=0 := by
  have potential_cont : Continuous (meanPotential d) := by unfold meanPotential; fun_prop
  have derivative_cont : Continuous (fun r => d^2*f r*fp r) := by fun_prop
  have horizontal (j : Fin 3) (hj : j≠2) :
      (∫ p,meanPotential d p.2*w.derivative j j p ∂slabMeasure)=0 := by
    have h := horizontal_green constant_horizontal_test continuous_const j hj
      (show ∀ p : Point,testPartial (fun _ => (1:ℝ)) j p=0 by
        intro p; fin_cases j <;> simp [testPartial])
      (w.weak j j) (meanPotential d) potential_cont
    simpa only [zero_mul,integral_zero,zero_add,one_mul] using h
  have solenoidal : ∑ i,w.derivative i i=0 := compatible.2
  have diagonal : (∑ i,∫ p,meanPotential d p.2*w.derivative i i p ∂slabMeasure)=0 := by
    simp_rw [←coefficient_inner (fun p : Point => meanPotential d p.2)
      (potential_cont.comp continuous_snd)]
    rw [←inner_sum,solenoidal,inner_zero_right]
  rw [Fin.sum_univ_three,horizontal 0 (by decide),horizontal 1 (by decide),zero_add,zero_add] at diagonal
  have vertical := vertical_green constant_horizontal_test (w.weak 2 2) potential_cont derivative_cont
    (meanPotential_derivative d)
  rw [(meanPotential_endpoints d).1,(meanPotential_endpoints d).2] at vertical
  simp only [one_mul,mul_zero,sub_self] at vertical
  rw [diagonal,add_zero] at vertical
  rw [vertical,mul_zero]

end
end Navier.Semantics.FreeSurfacePoloidalTriadWeak
