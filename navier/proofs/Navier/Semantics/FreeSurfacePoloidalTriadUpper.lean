import Navier.Semantics.FreeSurfacePoloidalTriadStress
import Navier.Semantics.FreeSurfacePoloidalTriadHistory

/-! Constructive all-test complete-tensor work certificate on the original
independent weak fields. No finite-test restriction or supplied majorant. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadUpper
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadConvection
open FreeSurfacePoloidalTriadMoments FreeSurfacePoloidalTriadWeak FreeSurfacePoloidalTriadStress
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakPhysicalWork FreeSurfaceWeakSlabGreen
open scoped BigOperators Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem profileDerivative_continuous (a b : Coeff) (i j : Fin 3) (m : Mode) :
    Continuous (profileDerivative a b i j m) := by
  have same : profileDerivative a b i j m=deriv (profile a b i j m) := by
    funext r
    exact (profile_derivative a b i j m r).deriv.symm
  rw [same]
  exact (profile_smooth a b i j m).continuous_deriv (by simp)

theorem horizontalDerivative_continuous (i j : Fin 3) (m : Mode) (k : Fin 3) :
    Continuous (horizontalDerivative i j m k) := by
  cases m <;> unfold horizontalDerivative
  · exact continuous_const
  · split_ifs <;> dsimp only [phase] <;> fun_prop

def separated (a b : Coeff) (i j : Fin 3) (m : Mode) (p : Point) : ℝ :=
  horizontal i j m p.1*profile a b i j m p.2
def separatedDerivative (a b : Coeff) (i j : Fin 3) (m : Mode) (p : Point) : ℝ :=
  if j=2 then horizontal i j m p.1*profileDerivative a b i j m p.2
  else horizontalDerivative i j m j p.1*profile a b i j m p.2

theorem separated_continuous (a b : Coeff) (i j : Fin 3) (m : Mode) :
    Continuous (separated a b i j m) :=
  ((horizontal_test i j m).1.continuous.comp continuous_fst).mul
    ((profile_smooth a b i j m).continuous.comp continuous_snd)
theorem separatedDerivative_continuous (a b : Coeff) (i j : Fin 3) (m : Mode) :
    Continuous (separatedDerivative a b i j m) := by
  unfold separatedDerivative
  split_ifs
  · exact ((horizontal_test i j m).1.continuous.comp continuous_fst).mul
      ((profileDerivative_continuous a b i j m).comp continuous_snd)
  · exact ((horizontalDerivative_continuous i j m j).comp continuous_fst).mul
      ((profile_smooth a b i j m).continuous.comp continuous_snd)

theorem stress_continuous (a b : Coeff) (i j : Fin 3) : Continuous (fun p => stress a b p i j) :=
  continuous_finsetSum _ (fun m _ => separated_continuous a b i j m)
theorem stressDivergenceEntry_continuous (a b : Coeff) (i j : Fin 3) :
    Continuous (fun p => stressDerivative a b p i j j) := by
  have same : (fun p => stressDerivative a b p i j j)=fun p => ∑ m,separatedDerivative a b i j m p := by
    funext p
    by_cases hj : j=2 <;> simp [stressDerivative,separatedDerivative,hj]
  rw [same]
  exact continuous_finsetSum _ (fun m _ => separatedDerivative_continuous a b i j m)

theorem horizontal_partial (i j : Fin 3) (m : Mode) (k : Fin 3) (hk : k≠2) (p : Point) :
    testPartial (fun z : Point => horizontal i j m z.1) k p=horizontalDerivative i j m k p.1 := by
  fin_cases k
  · exact (horizontal_dx i j m p.1.1 p.1.2).deriv
  · exact (horizontal_dy i j m p.1.1 p.1.2).deriv
  · exact (hk rfl).elim

theorem green_component (a b : Coeff) (w : WeakField)
    (bottom : HasZeroBottom w) (i j : Fin 3) :
    (∫ p,stressDerivative a b p i j j*w.value i p ∂slabMeasure)+
      (∫ p,stress a b p i j*w.derivative i j p ∂slabMeasure)=0 := by
  have mode (m : Mode) :
      (∫ p,separatedDerivative a b i j m p*w.value i p ∂slabMeasure)+
        (∫ p,separated a b i j m p*w.derivative i j p ∂slabMeasure)=0 := by
    by_cases hj : j=2
    · subst j
      exact vertical_zero_bottom_top_stress (horizontal_test i 2 m) (w.weak i 2) (bottom i)
        (profile_smooth a b i 2 m).continuous (profileDerivative_continuous a b i 2 m)
        (profile_derivative a b i 2 m) (profile_top a b i 2 m)
    · have identity := horizontal_green (horizontal_test i j m)
        (horizontalDerivative_continuous i j m j) j hj (horizontal_partial i j m j hj)
        (w.weak i j) (profile a b i j m) (profile_smooth a b i j m).continuous
      simpa only [separatedDerivative,if_neg hj,separated] using identity
  have derivativeAction :
      (∫ p,stressDerivative a b p i j j*w.value i p ∂slabMeasure)=
        ∑ m,∫ p,separatedDerivative a b i j m p*w.value i p ∂slabMeasure := by
    have synthesis (p : Point) : stressDerivative a b p i j j=∑ m,separatedDerivative a b i j m p := by
      by_cases hj : j=2 <;> simp [stressDerivative,separatedDerivative,hj]
    simp_rw [synthesis,Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
      (separatedDerivative_continuous a b i j m) (w.value i))
  have stressAction :
      (∫ p,stress a b p i j*w.derivative i j p ∂slabMeasure)=
        ∑ m,∫ p,separated a b i j m p*w.derivative i j p ∂slabMeasure := by
    simp_rw [stress,Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
      (separated_continuous a b i j m) (w.derivative i j))
  rw [derivativeAction,stressAction,←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun m _ => mode m)

def auxiliaryTensorL2 (a b : Coeff) : TensorL2 :=
  tensorL2 (fun i j p => stress a b p i j) (stress_continuous a b)
def completeTensor (a b : Coeff) (p : Point) (i j : Fin 3) : ℝ := viscous a p i j+stress a b p i j
def completeTensorL2 (a b : Coeff) : TensorL2 := viscousTensor a+auxiliaryTensorL2 a b
def squaredWorkMajorant (a b : Coeff) : ℝ := FreeSurfacePairedWork.tensorSquared (completeTensorL2 a b)

theorem completeTensor_continuous (a b : Coeff) (i j : Fin 3) :
    Continuous (fun p => completeTensor a b p i j) :=
  (viscous_continuous a i j).add (stress_continuous a b i j)

theorem completeTensorL2_physical (a b : Coeff) :
    completeTensorL2 a b=tensorL2 (fun i j p => completeTensor a b p i j) (completeTensor_continuous a b) := by
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  rfl

/-- Physical ordered-entry norm. Off-diagonal entries and viscous/auxiliary
cross terms remain inside the square before integration. -/
theorem squaredWorkMajorant_physical (a b : Coeff) : squaredWorkMajorant a b=
    slabIntegral (fun p => ∑ i,∑ j,completeTensor a b p i j^2)/2 := by
  rw [squaredWorkMajorant,FreeSurfacePairedWork.tensorSquared,completeTensorL2_physical,
    ←real_inner_self_eq_norm_sq,tensorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => ∑ j,completeTensor a b p i j^2) _
    (fun i _ => continuous_integrable (continuous_finsetSum _
      (fun j _ => (completeTensor_continuous a b i j).pow 2)))]
  have row (i : Fin 3) : (∫ p,∑ j,completeTensor a b p i j^2 ∂slabMeasure)=
      ∑ j,∫ p,completeTensor a b p i j^2 ∂slabMeasure :=
    integral_finsetSum _ (fun j _ => continuous_integrable ((completeTensor_continuous a b i j).pow 2))
  simp_rw [row,pow_two]
  ring

theorem acceleration_green_component (a b : Coeff) (w : WeakField)
    (bottom : HasZeroBottom w) (i : Fin 3) :
    (∫ p,acceleration a b p i*w.value i p ∂slabMeasure)=
      ∑ j,∫ p,stress a b p i j*w.derivative i j p ∂slabMeasure := by
  have total := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => green_component a b w bottom i j)
  rw [Finset.sum_add_distrib] at total
  have divergence :
      (∑ j,∫ p,stressDerivative a b p i j j*w.value i p ∂slabMeasure)=
        -(∫ p,acceleration a b p i*w.value i p ∂slabMeasure) := by
    rw [←integral_finsetSum (f := fun j p => stressDerivative a b p i j j*w.value i p) _
      (fun j _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
        (stressDivergenceEntry_continuous a b i j) (w.value i))]
    simp_rw [←Finset.sum_mul,stress_divergence,neg_mul,integral_neg]
  rw [divergence] at total
  linarith

theorem acceleration_green (a b : Coeff) (w : WeakField) (bottom : HasZeroBottom w) :
    inner ℝ (accelerationVector a b) (weakJet w).velocity=
      inner ℝ (auxiliaryTensorL2 a b) (weakJet w).derivative := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [accelerationVector,vectorL2,auxiliaryTensorL2,tensorL2,PiLp.toLp_apply]
  simp_rw [coefficient_inner]
  exact Finset.sum_congr rfl (fun i _ => acceleration_green_component a b w bottom i)

theorem auxiliary_symmetric (a b : Coeff) (i j : Fin 3) :
    auxiliaryTensorL2 a b (i,j)=auxiliaryTensorL2 a b (j,i) := by
  apply Lp.ext
  filter_upwards [(continuous_memLp (stress_continuous a b i j)).coeFn_toLp,
    (continuous_memLp (stress_continuous a b j i)).coeFn_toLp] with p hij hji
  change slabL2 (fun z => stress a b z i j) (stress_continuous a b i j) p=stress a b p i j at hij
  change slabL2 (fun z => stress a b z j i) (stress_continuous a b j i) p=stress a b p j i at hji
  change slabL2 (fun z => stress a b z i j) (stress_continuous a b i j) p=
    slabL2 (fun z => stress a b z j i) (stress_continuous a b j i) p
  rw [hij,hji,stress_symmetric]

theorem action_representation (a b : Coeff) (w : WeakField) (compatible : w∈CompatibleWeakFields) :
    action a b w=FreeSurfacePairedWork.tensorAction (-completeTensorL2 a b) w := by
  have green := acceleration_green a b w ((intrinsic_zero_bottom_iff w).mp compatible.1)
  have symmetric := tensor_inner_strain (auxiliaryTensorL2 a b) (weakJet w).derivative (auxiliary_symmetric a b)
  unfold action FreeSurfacePairedWork.tensorAction FreeSurfacePairedWork.strainTensor completeTensorL2
  rw [green,←symmetric,inner_neg_left,inner_add_left]
  ring

theorem all_test_work_bound (a b : Coeff) (w : WeakField) (compatible : w∈CompatibleWeakFields) :
    (action a b w)^2≤squaredWorkMajorant a b*FreeSurfacePairedWork.dissipation w := by
  rw [action_representation a b w compatible]
  simpa [squaredWorkMajorant,FreeSurfacePairedWork.tensorSquared] using
    FreeSurfacePairedWork.tensor_action_bound (-completeTensorL2 a b) w

theorem pointwise_discriminator_lower (d e : ℝ) :
    3*d^4/5080≤squaredWorkMajorant (FreeSurfacePoloidalTriadDiscriminator.pure d)
      (FreeSurfacePoloidalTriadDiscriminator.pure e) :=
  FreeSurfacePoloidalTriadDiscriminator.lower_for_every_work_majorant d e _
    (fun w hw => all_test_work_bound _ _ w hw)

theorem completeTensor_top_normal (a b : Coeff) (x : ℝ×ℝ) :
    completeTensor a b (x,1) 2 2=2*a 3*Real.cos x.1 := by
  rw [completeTensor,stress_top_zero,add_zero]
  exact FreeSurfacePoloidalTriadHistory.normal_viscous_top a x.1 x.2

end
end Navier.Semantics.FreeSurfacePoloidalTriadUpper
