import Navier.Semantics.FreeSurfaceWeakTimeWork

/-! Paired-work witnesses for the actual fixed triad action, at unit density,
viscosity and depth and zero prescribed traction, with the sign fixed by the action.
Pressure correction uses the independently admitted weak divergence, rather
than an assumed work identity or finite test equations. -/
namespace Navier.Semantics.FreeSurfacePairedWork
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork
open FreeSurfaceWeakIntrinsicTrace
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def tensorTrace (T : TensorL2) : SlabL2 := ∑ i, T (i,i)

def isotropic (q : SlabL2) : TensorL2 :=
  WithLp.toLp 2 (fun ij => if ij.1=ij.2 then q else 0)

def strainTensor (w : WeakField) : TensorL2 := strainL2 (weakJet w).derivative

def dissipation (w : WeakField) : ℝ :=
  2*period^(-2:ℤ)*‖strainTensor w‖^2

def tensorSquared (T : TensorL2) : ℝ := period^(-2:ℤ)/2*‖T‖^2

def tensorAction (T : TensorL2) (w : WeakField) : ℝ :=
  period^(-2:ℤ)*inner ℝ T (strainTensor w)

/-- This is minus the existing acceleration-plus-viscous physical action. -/
def action (a b : Coeff) (w : WeakField) : ℝ :=
  -physicalWork a b (weakJet w)

def signedTensor (a b : Coeff) : TensorL2 := -completeTensorL2 a b

def pressureTensor (a b : Coeff) (q : SlabL2) : TensorL2 :=
  signedTensor a b-isotropic q

theorem pressureTensor_zero (a b : Coeff) : pressureTensor a b 0=signedTensor a b := by
  simp [pressureTensor,isotropic]
  rfl

theorem signedTensor_squared (a b : Coeff) :
    tensorSquared (signedTensor a b)=FreeSurfaceTriadMoments.squaredWorkMajorant a b := by
  simp [tensorSquared,signedTensor,FreeSurfaceTriadMoments.squaredWorkMajorant]

theorem isotropic_inner (q : SlabL2) (T : TensorL2) :
    inner ℝ (isotropic q) T=inner ℝ q (tensorTrace T) := by
  simp [isotropic,tensorTrace,PiLp.inner_apply,Fintype.sum_prod_type,
    Fin.sum_univ_succ,inner_add_right]

theorem tensorTrace_strain (D : TensorL2) : tensorTrace (strainL2 D)=tensorTrace D := by
  apply Finset.sum_congr rfl
  intro i _
  change (1/2:ℝ) • (D (i,i)+D (i,i))=D (i,i)
  module

theorem tensorTrace_isotropic (q : SlabL2) : tensorTrace (isotropic q)=(3:ℝ) • q := by
  simp [tensorTrace,isotropic]
  module

theorem isotropic_symmetric (q : SlabL2) (i j : Fin 3) :
    isotropic q (i,j)=isotropic q (j,i) := by
  simp only [isotropic,PiLp.toLp_apply]
  by_cases h : i=j <;> simp [h,eq_comm]

theorem tensorSquared_nonneg (T : TensorL2) : 0≤tensorSquared T :=
  mul_nonneg (div_nonneg (zpow_nonneg period_pos.le _) (by norm_num)) (sq_nonneg _)

theorem dissipation_nonneg (w : WeakField) : 0≤dissipation w :=
  FreeSurfaceWeakTimeWork.strainEnergy_nonneg w

/-- Arbitrary L2 pressures need no separately chosen boundary trace here. -/
theorem isotropic_action_zero (q : SlabL2) (w : WeakField)
    (solenoidal : Solenoidal (weakJet w)) : tensorAction (isotropic q) w=0 := by
  unfold tensorAction strainTensor
  rw [isotropic_inner,tensorTrace_strain]
  change period^(-2:ℤ)*inner ℝ q (∑ i,(weakJet w).derivative (i,i))=0
  rw [solenoidal,inner_zero_right,mul_zero]

/-- The all-test equality follows from the actual independently proved weak
Green identity. It is not a field of a caller-supplied certificate. -/
theorem signedTensor_represents (a b : Coeff) (w : WeakField)
    (bottom : HasIntrinsicZeroBottom w) :
    tensorAction (signedTensor a b) w=action a b w := by
  rw [action,FreeSurfaceWeakIntrinsicTrace.physical_green a b w bottom]
  simp only [tensorAction,signedTensor,strainTensor,stressWork,inner_neg_left]
  ring

theorem pressureTensor_represents (a b : Coeff) (q : SlabL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    tensorAction (pressureTensor a b q) w=action a b w := by
  have pressure := isotropic_action_zero q w compatible.2
  have represented := signedTensor_represents a b w compatible.1
  change period^(-2:ℤ)*inner ℝ (signedTensor a b-isotropic q) (strainTensor w)=_
  rw [inner_sub_left,mul_sub]
  change tensorAction (signedTensor a b) w-tensorAction (isotropic q) w=_
  rw [represented,pressure,sub_zero]

theorem tensor_action_bound (T : TensorL2) (w : WeakField) :
    (tensorAction T w)^2≤tensorSquared T*dissipation w := by
  have h := norm_inner_le_norm (𝕜 := ℝ) T (strainTensor w)
  have squared := (sq_le_sq₀ (norm_nonneg (inner ℝ T (strainTensor w)))
    (mul_nonneg (norm_nonneg T) (norm_nonneg (strainTensor w)))).mpr h
  have scaled := mul_le_mul_of_nonneg_left squared (sq_nonneg (period^(-2:ℤ)))
  simp only [Real.norm_eq_abs,sq_abs,mul_pow] at scaled
  dsimp only [tensorAction,tensorSquared,dissipation]
  nlinarith only [scaled]

theorem pressure_work_bound (a b : Coeff) (q : SlabL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    (action a b w)^2≤tensorSquared (pressureTensor a b q)*dissipation w := by
  rw [←pressureTensor_represents a b q w compatible]
  exact tensor_action_bound _ _

/-- Completing the tensor square prices both witness looseness and test error. -/
theorem complementary_identity (a b : Coeff) (q : SlabL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    tensorSquared (pressureTensor a b q-(2:ℝ) • strainTensor w)=
      tensorSquared (pressureTensor a b q)-(2*action a b w-dissipation w) := by
  have represented := pressureTensor_represents a b q w compatible
  unfold tensorSquared
  rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [←represented]
  dsimp only [tensorAction,dissipation]
  ring

theorem quadratic_minorant_le_upper (a b : Coeff) (q : SlabL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    max 0 (2*action a b w-dissipation w)≤tensorSquared (pressureTensor a b q) := by
  apply max_le (tensorSquared_nonneg _)
  have nonnegative := tensorSquared_nonneg (pressureTensor a b q-(2:ℝ) • strainTensor w)
  rw [complementary_identity a b q w compatible] at nonnegative
  linarith

/-- A work-null witness correction, not recovered physical pressure or a
projection update of the candidate velocity. -/
def tracePressure (a b : Coeff) : SlabL2 := (1/3:ℝ) • tensorTrace (signedTensor a b)

theorem tracePressure_relation (a b : Coeff) :
    tensorTrace (signedTensor a b)=(3:ℝ) • tracePressure a b := by
  unfold tracePressure
  module

theorem trace_free_pressureTensor (a b : Coeff) :
    tensorTrace (pressureTensor a b (tracePressure a b))=0 := by
  simp only [tensorTrace,pressureTensor,PiLp.sub_apply,Finset.sum_sub_distrib]
  change tensorTrace (signedTensor a b)-tensorTrace (isotropic (tracePressure a b))=0
  rw [tensorTrace_isotropic,tracePressure_relation,sub_self]

theorem trace_removal_pythagoras (a b : Coeff) :
    tensorSquared (pressureTensor a b (tracePressure a b))+
      tensorSquared (isotropic (tracePressure a b))=tensorSquared (signedTensor a b) := by
  have orthogonal : inner ℝ (isotropic (tracePressure a b))
      (pressureTensor a b (tracePressure a b))=0 := by
    rw [isotropic_inner,trace_free_pressureTensor,inner_zero_right]
  have h := norm_add_sq_real (pressureTensor a b (tracePressure a b))
    (isotropic (tracePressure a b))
  rw [real_inner_comm,orthogonal] at h
  have restored : pressureTensor a b (tracePressure a b)+isotropic (tracePressure a b)=signedTensor a b :=
    sub_add_cancel _ _
  rw [restored] at h
  unfold tensorSquared
  rw [h]
  ring

theorem trace_removal_no_larger (a b : Coeff) :
    tensorSquared (pressureTensor a b (tracePressure a b))≤tensorSquared (signedTensor a b) := by
  have identity := trace_removal_pythagoras a b
  have nonnegative := tensorSquared_nonneg (isotropic (tracePressure a b))
  linarith

end
end Navier.Semantics.FreeSurfacePairedWork
