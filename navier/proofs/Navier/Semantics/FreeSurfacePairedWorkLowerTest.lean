import Navier.Semantics.FreeSurfacePairedWorkRegressions
import Navier.Semantics.FreeSurfaceWeakSmoothEmbedding

/-! A nonzero admitted lower test for the actual stationary one-mode action.
The smooth field is embedded through the existing weak-derivative theorem;
its action and dissipation are established by exact tensor/Fourier moments. -/
namespace Navier.Semantics.FreeSurfacePairedWorkLowerTest
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open FreeSurfaceWeakPeriodic FreeSurfaceWeakPhysicalWork FreeSurfaceWeakIntrinsicTrace
open FreeSurfaceWeakSmoothEmbedding FreeSurfacePairedWork FreeSurfacePairedWorkDual
open FreeSurfacePairedWorkRegressions
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def single : Coeff := ![1,0,0]

def modeScalar (c : ℝ) : ScalarC1 where
  value p := c*p.2*Real.sin p.1.1
  dx p := c*p.2*Real.cos p.1.1
  dy _ := 0
  dr p := c*Real.sin p.1.1
  continuous_value := by fun_prop
  continuous_dx := by fun_prop
  continuous_dy := continuous_const
  continuous_dr := by fun_prop
  derivative_x := fun x _ r => by simpa using (Real.hasDerivAt_sin x).const_mul (c*r)
  derivative_y := fun x y r => hasDerivAt_const y (c*r*Real.sin x)
  derivative_r := fun x _ r => by
    simpa using (((hasDerivAt_id r).const_mul c).mul_const (Real.sin x))

def modeField (c : ℝ) : C1Field where
  component i := modeScalar (if i=1 then c else 0)
  periodic_x := fun _ x _ _ => by simp [modeScalar,period,Real.sin_add_two_pi]
  periodic_y := fun _ _ _ _ => rfl
  bottom_zero := fun _ _ => by simp [modeScalar]

def lowerTest : WeakField := embedC1 (modeField (-1))

theorem lowerTest_compatible : lowerTest∈CompatibleWeakFields := by
  refine ⟨embedC1_intrinsic_zero_bottom _, ?_⟩
  rw [show lowerTest=embedC1 (modeField (-1)) from rfl,weakJet_embedC1]
  apply c1Jet_solenoidal
  intro p
  simp [C1Field.derivative,modeField,modeScalar,Fin.sum_univ_succ]

theorem signedTensor_is_test_strain :
    signedTensor single 0=(2:ℝ) • strainTensor lowerTest := by
  rw [strainTensor,show lowerTest=embedC1 (modeField (-1)) from rfl,
    weakJet_embedC1,c1_strain_tensor]
  apply (WithLp.equiv 2 (Fin 3×Fin 3 → SlabL2)).injective
  funext ij
  let f := fun p : Point => completeTensor single 0 p.1.1 p.1.2 p.2 ij.1 ij.2
  let g := fun p : Point => strain (fun i j => (modeField (-1)).derivative i j p) ij.1 ij.2
  have hf : Continuous f := completeTensor_continuous single 0 ij.1 ij.2
  have hg : Continuous g :=
    (((modeField (-1)).derivative_continuous ij.1 ij.2).add
      ((modeField (-1)).derivative_continuous ij.2 ij.1)).div_const 2
  change -slabL2 f hf=(2:ℝ) • slabL2 g hg
  rw [←neg_one_smul ℝ (slabL2 f hf),←slabL2_smul,←slabL2_smul]
  congr 1
  funext p
  dsimp only [f,g]
  rcases ij with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [single,completeTensor,velocityGradient,stress,horizontalWave,amplitude,
      nonlinear,wave,phase,Fin.sum_univ_succ,strain,C1Field.derivative,modeField,modeScalar]
  all_goals ring

theorem single_tensor_squared : tensorSquared (signedTensor single 0)=2/3 := by
  rw [signedTensor_squared,squaredWorkMajorant_eq_fibers]
  have fibers (i j : Fin 3) :
      (fun r => horizontalIntegral (fun p => completeTensor single 0 p.1 p.2 r i j^2))=
      fun r => if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then r^2/2
        else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then 1/2 else 0 := by
    funext r
    rw [tensor_horizontal_square]
    fin_cases i <;> fin_cases j <;>
      simp [tensorCos,tensorSin,single,amplitude,nonlinear,horizontalWave,wave,
        Fin.sum_univ_succ]
  simp_rw [fibers]
  simp [Fin.sum_univ_succ,integral_div,unit_power_integral]
  all_goals norm_num

theorem doubled_strain_squared (w : WeakField) :
    tensorSquared ((2:ℝ) • strainTensor w)=dissipation w := by
  simp only [tensorSquared,dissipation,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem lowerTest_energy : dissipation lowerTest=2/3 := by
  rw [←doubled_strain_squared,←signedTensor_is_test_strain,single_tensor_squared]

theorem lowerTest_action : action single 0 lowerTest=2/3 := by
  have identity := complementary_identity single 0 0 lowerTest lowerTest_compatible
  rw [pressureTensor_zero,signedTensor_is_test_strain,sub_self] at identity
  have zero : tensorSquared (0:TensorL2)=0 := by simp [tensorSquared]
  rw [zero,doubled_strain_squared,lowerTest_energy] at identity
  linarith

/-- Both endpoints concern the actual stationary action, and the admitted
nonzero lower test attains the same positive squared dual value. -/
theorem positive_paired_endpoint :
    max 0 (2*action single 0 lowerTest-dissipation lowerTest)=2/3 ∧
      dualSquared single 0=2/3 ∧ tensorSquared (pressureTensor single 0 0)=2/3 := by
  have lower := quadratic_minorant_lower single 0 lowerTest lowerTest_compatible
  have upper := dualSquared_le_upper single 0 0
  rw [lowerTest_action,lowerTest_energy] at lower
  rw [pressureTensor_zero,single_tensor_squared] at upper
  refine ⟨by rw [lowerTest_action,lowerTest_energy]; norm_num, ?_, ?_⟩
  · norm_num at lower
    exact le_antisymm upper lower
  · rw [pressureTensor_zero,single_tensor_squared]

end
end Navier.Semantics.FreeSurfacePairedWorkLowerTest
