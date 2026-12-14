import Navier.Semantics.FreeSurfacePoloidalTriadUpper
import Navier.Semantics.FreeSurfaceTensorWorkDual

/-! The actual poloidal tensor history is an L2 quadratic polynomial.
The full compatible-test functional inherits uniform continuity bounds and
unconditional dual-history measurability from the reviewed tensor theorem. -/
namespace Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity
open Set MeasureTheory FreeSurfacePoloidalTriadAlgebra FreeSurfacePoloidalTriadWeak
open FreeSurfacePoloidalTriadStress FreeSurfacePoloidalTriadUpper
open FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure FreeSurfaceWeakPeriodic
open FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakTimeWork
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem viscous_affine_quadratic (a c : Coeff) (t : ℝ) (p : Point) (i j : Fin 3) :
    viscous (a+t • c) p i j=viscous a p i j+
      t*(viscous (a+c) p i j-viscous (a-c) p i j)/2+
      t^2*(viscous (a+c) p i j+viscous (a-c) p i j-2*viscous a p i j)/2 := by
  fin_cases i <;> fin_cases j <;>
    simp [viscous,velocityGradient,base,poloidalGradient,FreeSurfaceTriadAlgebra.velocityGradient,
      FreeSurfaceTriadAlgebra.amplitude,FreeSurfaceTriadAlgebra.horizontalWave,
      FreeSurfaceTriadAlgebra.wave,Fin.sum_univ_succ] <;> ring

theorem completeTensor_affine_quadratic (a b c : Coeff) (t : ℝ) (p : Point) (i j : Fin 3) :
    completeTensor (a+t • c) b p i j=completeTensor a b p i j+
      (t/2)*(completeTensor (a+c) b p i j-completeTensor (a-c) b p i j)+
      (t^2/2)*(completeTensor (a+c) b p i j+completeTensor (a-c) b p i j-2*completeTensor a b p i j) := by
  simp only [completeTensor,viscous_affine_quadratic,stress_affine_quadratic]
  ring

private theorem slabL2_of_equal (f g : Point → ℝ) (hf : Continuous f) (hg : Continuous g)
    (same : f=g) : slabL2 f hf=slabL2 g hg := by cases same; rfl
private theorem slabL2_sub (f g : Point → ℝ) (hf : Continuous f) (hg : Continuous g) :
    slabL2 (fun p => f p-g p) (hf.sub hg)=slabL2 f hf-slabL2 g hg := rfl

private theorem scalar_affine_quadratic (a b c : Coeff) (t : ℝ) (i j : Fin 3) :
    slabL2 (fun p => completeTensor (a+t • c) b p i j) (completeTensor_continuous _ _ i j)=
      slabL2 (fun p => completeTensor a b p i j) (completeTensor_continuous _ _ i j)+
      (t/2) • (slabL2 (fun p => completeTensor (a+c) b p i j) (completeTensor_continuous _ _ i j)-
        slabL2 (fun p => completeTensor (a-c) b p i j) (completeTensor_continuous _ _ i j))+
      (t^2/2) • (slabL2 (fun p => completeTensor (a+c) b p i j) (completeTensor_continuous _ _ i j)+
        slabL2 (fun p => completeTensor (a-c) b p i j) (completeTensor_continuous _ _ i j)-
        (2:ℝ) • slabL2 (fun p => completeTensor a b p i j) (completeTensor_continuous _ _ i j)) := by
  have h0 := completeTensor_continuous a b i j
  have hp := completeTensor_continuous (a+c) b i j
  have hm := completeTensor_continuous (a-c) b i j
  have continuous : Continuous (fun p => completeTensor a b p i j+
      (t/2)*(completeTensor (a+c) b p i j-completeTensor (a-c) b p i j)+
      (t^2/2)*(completeTensor (a+c) b p i j+completeTensor (a-c) b p i j-2*completeTensor a b p i j)) :=
    (h0.add (continuous_const.mul (hp.sub hm))).add
    (continuous_const.mul ((hp.add hm).sub (continuous_const.mul h0)))
  calc
    _ = slabL2 (fun p => completeTensor a b p i j+
      (t/2)*(completeTensor (a+c) b p i j-completeTensor (a-c) b p i j)+
      (t^2/2)*(completeTensor (a+c) b p i j+completeTensor (a-c) b p i j-2*completeTensor a b p i j)) continuous := by
      apply slabL2_of_equal
      exact funext (fun p => completeTensor_affine_quadratic a b c t p i j)
    _ = _ := by rfl

/-- Three fixed L2 tensor coefficients suffice; no continuity of pointwise
representatives or of arbitrary weak-field histories is assumed. -/
theorem completeTensorL2_affine_quadratic (a b c : Coeff) (t : ℝ) :
    completeTensorL2 (a+t • c) b=completeTensorL2 a b+
      (t/2) • (completeTensorL2 (a+c) b-completeTensorL2 (a-c) b)+
      (t^2/2) • (completeTensorL2 (a+c) b+completeTensorL2 (a-c) b-(2:ℝ) • completeTensorL2 a b) := by
  apply PiLp.ext
  intro ij
  simpa only [completeTensorL2_physical,tensorL2,PiLp.toLp_apply,PiLp.add_apply,
    PiLp.sub_apply,PiLp.smul_apply] using scalar_affine_quadratic a b c t ij.1 ij.2

theorem completeTensorL2_affine_continuous (a b c : Coeff) :
    Continuous (fun t : ℝ => completeTensorL2 (a+t • c) b) := by
  have same : (fun t : ℝ => completeTensorL2 (a+t • c) b)=fun t => completeTensorL2 a b+
      (t/2) • (completeTensorL2 (a+c) b-completeTensorL2 (a-c) b)+
      (t^2/2) • (completeTensorL2 (a+c) b+completeTensorL2 (a-c) b-(2:ℝ) • completeTensorL2 a b) :=
    funext (completeTensorL2_affine_quadratic a b c)
  rw [same]
  fun_prop

theorem completeTensorL2_history_continuous (a : Coeff) (start : ℝ) :
    Continuous (fun t => completeTensorL2 (coefficients a start t) (rate a)) :=
  (completeTensorL2_affine_continuous a (rate a) (rate a)).comp (continuous_id.sub continuous_const)

theorem action_difference_bound (a b c d : Coeff) (w : WeakField) (compatible : w∈CompatibleWeakFields) :
    |action a b w-action c d w|≤FreeSurfaceTensorWorkDual.dualScale*
      ‖completeTensorL2 a b-completeTensorL2 c d‖*Real.sqrt (FreeSurfacePairedWork.dissipation w) := by
  rw [action_representation a b w compatible,action_representation c d w compatible]
  have bound := FreeSurfaceTensorWorkDual.tensorAction_sub_abs_le (-completeTensorL2 a b) (-completeTensorL2 c d) w
  have same : ‖-completeTensorL2 a b-(-completeTensorL2 c d)‖=‖completeTensorL2 a b-completeTensorL2 c d‖ := by
    rw [neg_sub_neg,norm_sub_rev]
  rwa [same] at bound

/-- One bound simultaneously covers the entire original compatible test set
with dissipation at most one, including zero-dissipation fields. -/
theorem action_difference_unit (a b c d : Coeff) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) (unit : FreeSurfacePairedWork.dissipation w≤1) :
    |action a b w-action c d w|≤FreeSurfaceTensorWorkDual.dualScale*
      ‖completeTensorL2 a b-completeTensorL2 c d‖ := by
  have bound := action_difference_bound a b c d w compatible
  have root : Real.sqrt (FreeSurfacePairedWork.dissipation w)≤1 := Real.sqrt_le_one.mpr unit
  have scale := mul_le_mul_of_nonneg_left root
    (mul_nonneg FreeSurfaceTensorWorkDual.dualScale_nonneg (norm_nonneg (completeTensorL2 a b-completeTensorL2 c d)))
  simpa only [mul_one] using bound.trans scale

def actualQuotients (a b : Coeff) : Set ℝ :=
  {x | x=0 ∨ ∃ w : WeakField,w∈CompatibleWeakFields ∧ 0<FreeSurfacePairedWork.dissipation w ∧
    x=(action a b w)^2/FreeSurfacePairedWork.dissipation w}
def fullDualSquared (a b : Coeff) : ℝ := sSup (actualQuotients a b)

theorem actualQuotients_eq (a b : Coeff) :
    actualQuotients a b=FreeSurfaceTensorWorkDual.quotientValues (-completeTensorL2 a b) := by
  ext x
  constructor
  · intro member
    rcases member with zero | ⟨w,compatible,positive,same⟩
    · exact Or.inl zero
    · exact Or.inr ⟨w,compatible,positive,by simpa only [action_representation a b w compatible] using same⟩
  · intro member
    rcases member with zero | ⟨w,compatible,positive,same⟩
    · exact Or.inl zero
    · exact Or.inr ⟨w,compatible,positive,by simpa only [action_representation a b w compatible] using same⟩

theorem fullDualSquared_eq (a b : Coeff) :
    fullDualSquared a b=FreeSurfaceTensorWorkDual.dualSquared (-completeTensorL2 a b) := by
  unfold fullDualSquared FreeSurfaceTensorWorkDual.dualSquared
  rw [actualQuotients_eq]

theorem fullDualSquared_le_upper (a b : Coeff) : fullDualSquared a b≤squaredWorkMajorant a b := by
  rw [fullDualSquared_eq]
  simpa [squaredWorkMajorant,FreeSurfacePairedWork.tensorSquared] using
    FreeSurfaceTensorWorkDual.dualSquared_le_tensorSquared (-completeTensorL2 a b)

theorem fullDualSquared_discriminator_lower (d e : ℝ) :
    3*d^4/5080≤fullDualSquared (FreeSurfacePoloidalTriadDiscriminator.pure d)
      (FreeSurfacePoloidalTriadDiscriminator.pure e) := by
  apply FreeSurfacePoloidalTriadDiscriminator.lower_for_every_work_majorant
  intro w compatible
  rw [fullDualSquared_eq,action_representation _ _ w compatible]
  exact FreeSurfaceTensorWorkDual.tensorAction_sq_le_dualSquared _ w compatible

theorem fullDualSquared_history_continuous (a : Coeff) (start : ℝ) :
    Continuous (fun t => fullDualSquared (coefficients a start t) (rate a)) := by
  have continuous := FreeSurfaceTensorWorkDual.dualSquared_history_continuous _
    (completeTensorL2_history_continuous a start).neg
  simpa only [fullDualSquared_eq] using continuous

theorem fullDualNorm_history_continuous (a : Coeff) (start : ℝ) :
    Continuous (fun t => Real.sqrt (fullDualSquared (coefficients a start t) (rate a))) :=
  (fullDualSquared_history_continuous a start).sqrt

theorem fullDualSquared_history_integrable (a : Coeff) (start duration : ℝ) :
    Integrable (fun t => fullDualSquared (coefficients a start t) (rate a)) (cellMeasure start duration) :=
  (fullDualSquared_history_continuous a start).continuousOn.integrableOn_compact isCompact_Icc

theorem fullDualSquared_history_aestronglyMeasurable (a : Coeff) (start duration : ℝ) :
    AEStronglyMeasurable (fun t => fullDualSquared (coefficients a start t) (rate a)) (cellMeasure start duration) :=
  (fullDualSquared_history_integrable a start duration).aestronglyMeasurable

end
end Navier.Semantics.FreeSurfacePoloidalTriadUpperContinuity
