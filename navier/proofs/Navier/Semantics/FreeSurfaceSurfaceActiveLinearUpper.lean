import Navier.Semantics.FreeSurfaceSurfaceActiveUpper

/-! A separate all-test tensor for the independently defined coupled linear
reference residual. Its nonlinear stress is absent by an actual zero-input
convolution identity, not by identifying the full and linear actions. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper
open Set MeasureTheory FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments
open FreeSurfaceSurfaceActiveWork FreeSurfaceSurfaceActiveConvection FreeSurfaceSurfaceActiveWeak
open FreeSurfaceSurfaceActiveUpper FreeSurfaceSurfaceActiveStress
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem velocity_zero (x y r : ℝ) (i : Fin 3) : velocity (0:Coeff) x y r i=0 := by
  rw [velocity_primary]
  fin_cases i <;> simp [primarySeries,velocityC,velocityS,embed,velocityCos,velocitySin,Fin.sum_univ_succ]
theorem convection_zero (x y r : ℝ) (i : Fin 3) : convection (0:Coeff) x y r i=0 := by
  simp [convection,velocity_zero]

theorem accelerationVector_zero (b : Coeff) : accelerationVector 0 b=velocityVector b := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [(continuous_memLp (acceleration_continuous 0 b i)).coeFn_toLp,
    (continuous_memLp (velocity_continuous b i)).coeFn_toLp] with p hp hq
  change slabL2 (fun x => acceleration 0 b x i) (acceleration_continuous 0 b i) p=acceleration 0 b p i at hp
  change slabL2 (fun x => velocity b x.1.1 x.1.2 x.2 i) (velocity_continuous b i) p=
    velocity b p.1.1 p.1.2 p.2 i at hq
  change slabL2 (fun x => acceleration 0 b x i) (acceleration_continuous 0 b i) p=
    slabL2 (fun x => velocity b x.1.1 x.1.2 x.2 i) (velocity_continuous b i) p
  rw [hp,hq]
  simp [acceleration,convection_zero]

def linearTensor (a b : Coeff) (z n : Height) (s : Shear) (p : Point) (i j : Fin 3) : ℝ :=
  viscous a p i j+stress 0 b z n s p i j
def linearTensorL2 (a b : Coeff) (z n : Height) (s : Shear) : TensorL2 :=
  viscousTensor a+FreeSurfaceSurfaceActiveUpper.auxiliaryTensorL2 0 b z n s
def squaredLinearMajorant (a b : Coeff) (z n : Height) (s : Shear) : ℝ :=
  FreeSurfacePairedWork.tensorSquared (linearTensorL2 a b z n s)

theorem linearTensor_continuous (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) :
    Continuous (fun p => linearTensor a b z n s p i j) :=
  (viscous_continuous a i j).add (stress_continuous 0 b z n s i j)
theorem linearTensorL2_physical (a b : Coeff) (z n : Height) (s : Shear) :
    linearTensorL2 a b z n s=
      tensorL2 (fun i j p => linearTensor a b z n s p i j) (linearTensor_continuous a b z n s) := by
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  rfl

theorem linear_action_representation (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    linearAction a b z n s w=FreeSurfacePairedWork.tensorAction (-linearTensorL2 a b z n s) w := by
  have green := acceleration_green 0 b z n s w ((intrinsic_zero_bottom_iff w).mp compatible.1)
  rw [accelerationVector_zero] at green
  have symmetric := tensor_inner_strain (FreeSurfaceSurfaceActiveUpper.auxiliaryTensorL2 0 b z n s)
    (weakJet w).derivative (auxiliary_symmetric 0 b z n s)
  unfold linearAction FreeSurfacePairedWork.tensorAction FreeSurfacePairedWork.strainTensor linearTensorL2
  rw [green,←symmetric,inner_neg_left,inner_add_left]
  ring

theorem all_test_reference_work_bound (a b : Coeff) (z n : Height) (s : Shear) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    (linearAction a b z n s w)^2≤squaredLinearMajorant a b z n s*FreeSurfacePairedWork.dissipation w := by
  rw [linear_action_representation a b z n s w compatible]
  simpa [squaredLinearMajorant,FreeSurfacePairedWork.tensorSquared] using
    FreeSurfacePairedWork.tensor_action_bound (-linearTensorL2 a b z n s) w

theorem squaredLinearMajorant_physical (a b : Coeff) (z n : Height) (s : Shear) :
    squaredLinearMajorant a b z n s=
      slabIntegral (fun p => ∑ i,∑ j,linearTensor a b z n s p i j^2)/2 := by
  rw [squaredLinearMajorant,FreeSurfacePairedWork.tensorSquared,linearTensorL2_physical,
    ←real_inner_self_eq_norm_sq,tensorL2_inner]
  unfold slabIntegral
  rw [integral_finsetSum (f := fun i p => ∑ j,linearTensor a b z n s p i j^2) _
    (fun i _ => continuous_integrable (continuous_finsetSum _
      (fun j _ => (linearTensor_continuous a b z n s i j).pow 2)))]
  have row (i : Fin 3) : (∫ p,∑ j,linearTensor a b z n s p i j^2 ∂slabMeasure)=
      ∑ j,∫ p,linearTensor a b z n s p i j^2 ∂slabMeasure :=
    integral_finsetSum _ (fun j _ => continuous_integrable ((linearTensor_continuous a b z n s i j).pow 2))
  simp_rw [row,pow_two]
  ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveLinearUpper
