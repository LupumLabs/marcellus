import Navier.Semantics.FreeSurfaceSurfaceActiveStress
import Navier.Semantics.FreeSurfacePairedWork

/-! Complete loaded tensor bounds against all original compatible weak tests.
The boundary work is supplied by the actual intrinsic top trace. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveUpper
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveWork
open FreeSurfaceSurfaceActiveWeak FreeSurfaceSurfaceActiveStress
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakSlabGreen
open FreeSurfaceWeakSlabLift FreeSurfaceWeakSlabMoments
open scoped BigOperators Topology ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem horizontalDerivative_continuous (i j : Fin 3) (m : Mode) (k : Fin 3) :
    Continuous (horizontalDerivative i j m k) := by
  cases m <;> unfold horizontalDerivative
  · exact continuous_const
  · split_ifs <;> dsimp only [FreeSurfaceSurfaceActiveSpectrum.phase] <;> fun_prop

def separated (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) (m : Mode) (p : Point) : ℝ :=
  horizontal i j m p.1*profile a b z n s i j m p.2
def separatedDerivative (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (p : Point) : ℝ :=
  if j=2 then horizontal i j m p.1*profileDerivative a b i j m p.2
    else horizontalDerivative i j m j p.1*profile a b z n s i j m p.2

theorem separated_continuous (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) (m : Mode) :
    Continuous (separated a b z n s i j m) :=
  ((horizontal_test i j m).1.continuous.comp continuous_fst).mul
    ((profile_smooth a b z n s i j m).continuous.comp continuous_snd)
theorem separatedDerivative_continuous (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) : Continuous (separatedDerivative a b z n s i j m) := by
  unfold separatedDerivative
  split_ifs
  · exact ((horizontal_test i j m).1.continuous.comp continuous_fst).mul
      ((profileDerivative_continuous a b z n s i j m).comp continuous_snd)
  · exact ((horizontalDerivative_continuous i j m j).comp continuous_fst).mul
      ((profile_smooth a b z n s i j m).continuous.comp continuous_snd)
theorem separatedTop_continuous (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) : Continuous (fun x => separated a b z n s i j m (x,1)) :=
  (separated_continuous a b z n s i j m).comp (continuous_id.prodMk continuous_const)

theorem stress_continuous (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) :
    Continuous (fun p => stress a b z n s p i j) :=
  continuous_finsetSum _ (fun m _ => separated_continuous a b z n s i j m)
theorem stressDivergenceEntry_continuous (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) :
    Continuous (fun p => stressDerivative a b z n s p i j j) :=
  continuous_finsetSum _ (fun m _ => separatedDerivative_continuous a b z n s i j m)

theorem top_coefficient_inner (f : (ℝ×ℝ) → ℝ) (hf : Continuous f) (u : TopL2) :
    inner ℝ (topL2 f hf) u=∫ x,f x*u x ∂horizontalMeasure := by
  rw [real_l2_inner]
  apply integral_congr_ae
  filter_upwards [(top_continuous_memLp hf).coeFn_toLp] with x hx
  change topL2 f hf x=f x at hx
  rw [hx]
theorem continuous_top_mul_integrable (f : (ℝ×ℝ) → ℝ) (hf : Continuous f) (u : TopL2) :
    Integrable (fun x => f x*u x) horizontalMeasure := by
  apply (real_l2_mul_integrable (topL2 f hf) u).congr
  filter_upwards [(top_continuous_memLp hf).coeFn_toLp] with x hx
  change topL2 f hf x=f x at hx
  rw [hx]

theorem horizontal_partial (i j : Fin 3) (m : Mode) (k : Fin 3) (hk : k≠2) (p : Point) :
    testPartial (fun z : Point => horizontal i j m z.1) k p=horizontalDerivative i j m k p.1 := by
  fin_cases k
  · exact (horizontal_dx i j m p.1.1 p.1.2).deriv
  · exact (horizontal_dy i j m p.1.1 p.1.2).deriv
  · exact (hk rfl).elim

theorem mode_top_pairing (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (u : TopL2) :
    inner ℝ (horizontalL2 (horizontal i j m) (horizontal_test i j m).1.continuous) u*
      profile a b z n s i j m 1=
        ∫ x,separated a b z n s i j m (x,1)*u x ∂horizontalMeasure := by
  rw [horizontalL2,top_coefficient_inner,←integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [separated]; ring)

theorem green_component (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (bottom : HasZeroBottom w) (i j : Fin 3) :
    (∫ p,stressDerivative a b z n s p i j j*w.value i p ∂slabMeasure)+
      (∫ p,stress a b z n s p i j*w.derivative i j p ∂slabMeasure)=
        if j=2 then ∫ x,stress a b z n s (x,1) i j*
          topTrace (w.value i) (w.derivative i 2) x ∂horizontalMeasure else 0 := by
  have mode (m : Mode) :
      (∫ p,separatedDerivative a b z n s i j m p*w.value i p ∂slabMeasure)+
        (∫ p,separated a b z n s i j m p*w.derivative i j p ∂slabMeasure)=
          if j=2 then ∫ x,separated a b z n s i j m (x,1)*
            topTrace (w.value i) (w.derivative i 2) x ∂horizontalMeasure else 0 := by
    by_cases hj : j=2
    · subst j
      have identity := vertical_green (horizontal_test i 2 m) (w.weak i 2)
        (profile_smooth a b z n s i 2 m).continuous (profileDerivative_continuous a b z n s i 2 m)
        (profile_derivative a b z n s i 2 m)
      rw [bottom i,inner_zero_right,zero_mul,sub_zero,mode_top_pairing] at identity
      simpa [separatedDerivative,separated] using identity
    · have identity := horizontal_green (horizontal_test i j m)
        (horizontalDerivative_continuous i j m j) j hj (horizontal_partial i j m j hj)
        (w.weak i j) (profile a b z n s i j m) (profile_smooth a b z n s i j m).continuous
      simpa only [separatedDerivative,if_neg hj,separated] using identity
  have derivativeAction :
      (∫ p,stressDerivative a b z n s p i j j*w.value i p ∂slabMeasure)=
        ∑ m,∫ p,separatedDerivative a b z n s i j m p*w.value i p ∂slabMeasure := by
    change (∫ p,(∑ m,separatedDerivative a b z n s i j m p)*w.value i p ∂slabMeasure)=_
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
      (separatedDerivative_continuous a b z n s i j m) (w.value i))
  have stressAction :
      (∫ p,stress a b z n s p i j*w.derivative i j p ∂slabMeasure)=
        ∑ m,∫ p,separated a b z n s i j m p*w.derivative i j p ∂slabMeasure := by
    simp_rw [stress,Finset.sum_mul]
    exact integral_finsetSum _ (fun m _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
      (separated_continuous a b z n s i j m) (w.derivative i j))
  rw [derivativeAction,stressAction,←Finset.sum_add_distrib]
  simp_rw [mode]
  by_cases hj : j=2
  · simp only [if_pos hj]
    simp_rw [stress,Finset.sum_mul]
    exact (integral_finsetSum _ (fun m _ => continuous_top_mul_integrable _
      (separatedTop_continuous a b z n s i j m) (topTrace (w.value i) (w.derivative i 2)))).symm
  · simp only [if_neg hj,Finset.sum_const_zero]

def auxiliaryTensorL2 (a b : Coeff) (z n : Height) (s : Shear) : TensorL2 :=
  tensorL2 (fun i j p => stress a b z n s p i j) (stress_continuous a b z n s)
def completeTensor (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) : ℝ :=
  viscous a p i j+stress a b z n s p i j
def completeTensorL2 (a b : Coeff) (z n : Height) (s : Shear) : TensorL2 :=
  viscousTensor a+auxiliaryTensorL2 a b z n s
def squaredWorkMajorant (a b : Coeff) (z n : Height) (s : Shear) : ℝ :=
  FreeSurfacePairedWork.tensorSquared (completeTensorL2 a b z n s)

theorem completeTensor_continuous (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) :
    Continuous (fun p => completeTensor a b z n s p i j) :=
  (viscous_continuous a i j).add (stress_continuous a b z n s i j)
theorem completeTensorL2_physical (a b : Coeff) (z n : Height) (s : Shear) :
    completeTensorL2 a b z n s=
      tensorL2 (fun i j p => completeTensor a b z n s p i j) (completeTensor_continuous a b z n s) := by
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  rfl

/-- Every ordered entry and its viscous/auxiliary/mean cross terms remain
inside the square. This is not a bound on a selected finite test family. -/
theorem squaredWorkMajorant_physical (a b : Coeff) (z n : Height) (s : Shear) :
    squaredWorkMajorant a b z n s=
      slabIntegral (fun p => ∑ i,∑ j,completeTensor a b z n s p i j^2)/2 := by
  rw [squaredWorkMajorant,FreeSurfacePairedWork.tensorSquared,completeTensorL2_physical,
    ←real_inner_self_eq_norm_sq,tensorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => ∑ j,completeTensor a b z n s p i j^2) _
    (fun i _ => continuous_integrable (continuous_finsetSum _
      (fun j _ => (completeTensor_continuous a b z n s i j).pow 2)))]
  have row (i : Fin 3) : (∫ p,∑ j,completeTensor a b z n s p i j^2 ∂slabMeasure)=
      ∑ j,∫ p,completeTensor a b z n s p i j^2 ∂slabMeasure :=
    integral_finsetSum _ (fun j _ => continuous_integrable ((completeTensor_continuous a b z n s i j).pow 2))
  simp_rw [row,pow_two]
  ring

theorem acceleration_green_component (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (bottom : HasZeroBottom w) (i : Fin 3) :
    (∫ p,acceleration a b p i*w.value i p ∂slabMeasure)=
      (∫ x,boundaryValue z n s x i*topTrace (w.value i) (w.derivative i 2) x ∂horizontalMeasure)+
        ∑ j,∫ p,stress a b z n s p i j*w.derivative i j p ∂slabMeasure := by
  have total := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun j _ => green_component a b z n s w bottom i j)
  rw [Finset.sum_add_distrib] at total
  have divergence :
      (∑ j,∫ p,stressDerivative a b z n s p i j j*w.value i p ∂slabMeasure)=
        -(∫ p,acceleration a b p i*w.value i p ∂slabMeasure) := by
    rw [←integral_finsetSum (f := fun j p => stressDerivative a b z n s p i j j*w.value i p) _
      (fun j _ => FreeSurfaceWeakStressGreen.continuous_mul_integrable _
        (stressDivergenceEntry_continuous a b z n s i j) (w.value i))]
    simp_rw [←Finset.sum_mul,stress_divergence,neg_mul,integral_neg]
  rw [divergence] at total
  simp [Fin.sum_univ_three,stress_top,neg_mul,integral_neg] at total
  simp only [Fin.sum_univ_three]
  linarith

theorem boundary_weak_pairing (z n : Height) (s : Shear) (w : WeakField) :
    inner ℝ (boundaryVector z n s) (weakJet w).top=
      ∑ i,∫ x,boundaryValue z n s x i*topTrace (w.value i) (w.derivative i 2) x ∂horizontalMeasure := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact top_coefficient_inner _ (boundary_continuous z n s i) _

theorem acceleration_green (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (bottom : HasZeroBottom w) :
    inner ℝ (accelerationVector a b) (weakJet w).velocity=
      inner ℝ (boundaryVector z n s) (weakJet w).top+
        inner ℝ (auxiliaryTensorL2 a b z n s) (weakJet w).derivative := by
  rw [boundary_weak_pairing,PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [accelerationVector,vectorL2,auxiliaryTensorL2,tensorL2,PiLp.toLp_apply]
  simp_rw [coefficient_inner]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => acceleration_green_component a b z n s w bottom i)

theorem auxiliary_symmetric (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) :
    auxiliaryTensorL2 a b z n s (i,j)=auxiliaryTensorL2 a b z n s (j,i) := by
  apply Lp.ext
  filter_upwards [(continuous_memLp (stress_continuous a b z n s i j)).coeFn_toLp,
    (continuous_memLp (stress_continuous a b z n s j i)).coeFn_toLp] with p hij hji
  change slabL2 (fun x => stress a b z n s x i j) (stress_continuous a b z n s i j) p=stress a b z n s p i j at hij
  change slabL2 (fun x => stress a b z n s x j i) (stress_continuous a b z n s j i) p=stress a b z n s p j i at hji
  change slabL2 (fun x => stress a b z n s x i j) (stress_continuous a b z n s i j) p=
    slabL2 (fun x => stress a b z n s x j i) (stress_continuous a b z n s j i) p
  rw [hij,hji,stress_symmetric]

theorem action_representation (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    fullAction a b z n s w=FreeSurfacePairedWork.tensorAction (-completeTensorL2 a b z n s) w := by
  have green := acceleration_green a b z n s w ((intrinsic_zero_bottom_iff w).mp compatible.1)
  have symmetric := tensor_inner_strain (auxiliaryTensorL2 a b z n s) (weakJet w).derivative
    (auxiliary_symmetric a b z n s)
  unfold fullAction FreeSurfacePairedWork.tensorAction FreeSurfacePairedWork.strainTensor completeTensorL2
  rw [green,←symmetric,inner_neg_left,inner_add_left]
  ring

theorem all_test_work_bound (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    (fullAction a b z n s w)^2≤squaredWorkMajorant a b z n s*FreeSurfacePairedWork.dissipation w := by
  rw [action_representation a b z n s w compatible]
  simpa [squaredWorkMajorant,FreeSurfacePairedWork.tensorSquared] using
    FreeSurfacePairedWork.tensor_action_bound (-completeTensorL2 a b z n s) w

end
end Navier.Semantics.FreeSurfaceSurfaceActiveUpper
