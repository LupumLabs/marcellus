import Navier.Semantics.FreeSurfacePairedWorkTime

/-! Observable edges: zero-duration intervals, sign and half-budget adapters,
zero-energy lower tests, and an exact nonzero trace-removal reduction on the
actual two-active-amplitude triad, including its generated Fourier modes. -/
namespace Navier.Semantics.FreeSurfacePairedWorkRegressions
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen
open FreeSurfaceTriadTestClosure FreeSurfaceTriadMoments FreeSurfaceTriadPolynomial
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakTimeWork
open FreeSurfacePairedWork FreeSurfacePairedWorkDual FreeSurfacePairedWorkTime
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

theorem sign_adapter (a b : Coeff) (w : WeakField) :
    action a b w+physicalWork a b (FreeSurfaceWeakPhysicalWork.weakJet w)=0 := by
  simp [action]

theorem zero_duration_budgets (a : Coeff) (start : ℝ)
    (q : ℝ → SlabL2) (w : ℝ → WeakField) :
    upperBudget a start 0 q=0 ∧ dualBudget a start 0=0 ∧ lowerBudget a start 0 w=0 := by
  simp [upperBudget,dualBudget,lowerBudget,cellMeasure]

theorem half_budget_adapter (a : Coeff) (start duration : ℝ) (hd : 0≤duration) :
    2*upperBudget a start duration (fun _ => 0)=cellBudget a (rate a) duration := by
  rw [zero_pressure_budget a start duration hd]
  ring

theorem zero_energy_test_lower (a b : Coeff) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) (zero : dissipation w=0) :
    action a b w=0 ∧ max 0 (2*action a b w-dissipation w)=0 := by
  have bound := pressure_work_bound a b 0 w compatible
  rw [zero,mul_zero] at bound
  have vanishes : action a b w=0 := by nlinarith [sq_nonneg (action a b w)]
  exact ⟨vanishes,by simp [vanishes,zero]⟩

def interacting : Coeff := ![1,1,0]

theorem interacting_trace_pointwise (b : Coeff) (x y r : ℝ) :
    (∑ i,completeTensor interacting b x y r i i)=
      -4*primitiveThree r*(Real.cos (x+2*y)+Real.cos (x-2*y)) := by
  simp [interacting,completeTensor,velocityGradient,stress,horizontalWave,
    amplitude,nonlinear,wave,phase,Fin.sum_univ_succ]
  ring_nf

theorem horizontal_diagonals_cancel (a b : Coeff) :
    completeTensorL2 a b (0,0)+completeTensorL2 a b (1,1)=0 := by
  change slabL2 (fun p => completeTensor a b p.1.1 p.1.2 p.2 0 0)
      (completeTensor_continuous a b 0 0)+
    slabL2 (fun p => completeTensor a b p.1.1 p.1.2 p.2 1 1)
      (completeTensor_continuous a b 1 1)=0
  rw [←slabL2_add]
  have zero : (fun p : Point => completeTensor a b p.1.1 p.1.2 p.2 0 0+
      completeTensor a b p.1.1 p.1.2 p.2 1 1)=fun _ => 0 := by
    funext p
    simp [completeTensor,velocityGradient,stress,horizontalWave,amplitude,
      wave,Fin.sum_univ_succ]
    ring
  simp only [zero,slabL2]
  exact MemLp.toLp_zero _

theorem actual_trace_is_vertical (a b : Coeff) :
    tensorTrace (signedTensor a b)= -completeTensorL2 a b (2,2) := by
  have diagonal := horizontal_diagonals_cancel a b
  change ∑ i,(-completeTensorL2 a b) (i,i)=_
  simp [PiLp.neg_apply,Fin.sum_univ_succ]
  calc
    _ = -(completeTensorL2 a b (0,0)+completeTensorL2 a b (1,1))-
        completeTensorL2 a b (2,2) := by abel
    _ = _ := by rw [diagonal]; simp

theorem isotropic_norm_sq (q : SlabL2) : ‖isotropic q‖^2=3*‖q‖^2 := by
  rw [←real_inner_self_eq_norm_sq,isotropic_inner,tensorTrace_isotropic,
    inner_smul_right,real_inner_self_eq_norm_sq]

theorem trace_removal_amount (a b : Coeff) :
    tensorSquared (isotropic (tracePressure a b))=
      FreeSurfaceTriadGreen.period^(-2:ℤ)/6*‖completeTensorL2 a b (2,2)‖^2 := by
  rw [tensorSquared,isotropic_norm_sq,tracePressure,actual_trace_is_vertical,
    norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/3)]
  ring

theorem primitiveThree_square_integral :
    (∫ r in Icc (0:ℝ) 1,(primitiveThree r)^2)=13/810 := by
  have expanded : (fun r : ℝ => (primitiveThree r)^2)=fun r =>
      (1/16:ℝ)*r^0-(1/6:ℝ)*r^1+(1/9:ℝ)*r^2+
      (1/24:ℝ)*r^4-(1/18:ℝ)*r^5+(1/144:ℝ)*r^8 := by
    funext r
    unfold primitiveThree
    ring
  rw [expanded]
  rw [integral_add,integral_sub,integral_add,integral_add,integral_sub]
  all_goals try exact (show Continuous _ from by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  simp only [integral_const_mul,unit_power_integral]
  norm_num

theorem interacting_vertical_norm (b : Coeff) :
    period^(-2:ℤ)*‖completeTensorL2 interacting b (2,2)‖^2=104/405 := by
  rw [show completeTensorL2 interacting b (2,2)=
    slabL2 (fun p => completeTensor interacting b p.1.1 p.1.2 p.2 2 2)
      (completeTensor_continuous interacting b 2 2) from rfl]
  rw [slabL2_norm_sq]
  change slabIntegral (fun p => (completeTensor interacting b p.1.1 p.1.2 p.2 2 2)^2)=_
  rw [slabIntegral_fiber _ ((completeTensor_continuous interacting b 2 2).pow 2)]
  simp_rw [tensor_horizontal_square]
  have expanded : (fun r => ∑ m,(tensorCos interacting b r 2 2 m^2+
      tensorSin interacting b r 2 2 m^2)/2)=fun r => 16*(primitiveThree r)^2 := by
    funext r
    simp [tensorCos,tensorSin,interacting,wave,nonlinear,Fin.sum_univ_succ]
    ring
  rw [expanded,integral_const_mul,primitiveThree_square_integral]
  norm_num

/-- A computed positive reduction of the actual stress upper bound. The same
all-compatible-tests action is preserved, including tests with free top normal trace. -/
theorem interacting_pressure_reduction (b : Coeff) :
    tensorSquared (pressureTensor interacting b (tracePressure interacting b))=
      tensorSquared (signedTensor interacting b)-52/1215 ∧
    (∀ w : WeakField, w∈CompatibleWeakFields →
      tensorAction (pressureTensor interacting b (tracePressure interacting b)) w=action interacting b w) := by
  have amount : tensorSquared (isotropic (tracePressure interacting b))=52/1215 := by
    rw [trace_removal_amount]
    have normalized := interacting_vertical_norm b
    nlinarith only [normalized]
  have identity := trace_removal_pythagoras interacting b
  rw [amount] at identity
  exact ⟨by linarith,fun w compatible => pressureTensor_represents interacting b _ w compatible⟩

theorem interacting_pressure_strictly_better (b : Coeff) :
    tensorSquared (pressureTensor interacting b (tracePressure interacting b))<
      tensorSquared (signedTensor interacting b) := by
  rw [(interacting_pressure_reduction b).1]
  norm_num

end
end Navier.Semantics.FreeSurfacePairedWorkRegressions
