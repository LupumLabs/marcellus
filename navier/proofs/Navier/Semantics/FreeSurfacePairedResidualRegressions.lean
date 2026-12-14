import Navier.Semantics.FreeSurfacePairedResidual
import Navier.Semantics.FreeSurfacePairedWorkLowerTest

/-! Actual one-mode triad fixtures. An exact representer has zero residual.
An overscaled conforming test has a nonzero residual and a positive minorant;
the new bound recovers the known endpoint while the generic stress/residual
triangle expression is four times larger. This is not universal improvement
over the pre-existing exact tensor bound. Zero tests and zero energy are also
handled without divided zero-energy quotients. -/
namespace Navier.Semantics.FreeSurfacePairedResidualRegressions
open Set FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakLinear
open FreeSurfacePairedWork FreeSurfacePairedWorkDual FreeSurfacePairedWorkLowerTest
open FreeSurfacePairedResidual
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

theorem exact_representer_tensor : residualTensor single 0 lowerTest=0 := by
  rw [residualTensor,signedTensor_is_test_strain,sub_self]

theorem exact_representer_bound : ResidualBound single 0 lowerTest 0 := by
  have bound := tensor_residual_bound single 0 lowerTest
  simpa only [exact_representer_tensor,tensorSquared,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,Real.sqrt_zero] using bound

theorem exact_representer_endpoint : dualSquared single 0=2/3 := by
  rw [zero_residual_exact single 0 lowerTest lowerTest_compatible exact_representer_bound,
    minorant,lowerTest_action,lowerTest_energy]
  norm_num

def overshoot : WeakField := smulField (3/2) lowerTest

theorem overshoot_compatible : overshoot∈CompatibleWeakFields :=
  smulField_compatible (3/2) lowerTest lowerTest_compatible

theorem overshoot_action : action single 0 overshoot=1 := by
  rw [overshoot,action_smulField single 0 _ lowerTest lowerTest_compatible,lowerTest_action]
  norm_num

theorem overshoot_energy : dissipation overshoot=3/2 := by
  rw [overshoot,dissipation_smulField,lowerTest_energy]
  norm_num

theorem overshoot_minorant : minorant single 0 overshoot=1/2 := by
  rw [minorant,overshoot_action,overshoot_energy]
  norm_num

theorem overshoot_residual_tensor :
    residualTensor single 0 overshoot=(-1/2:ℝ) • signedTensor single 0 := by
  rw [residualTensor,overshoot,strain_smulField,signedTensor_is_test_strain]
  module

theorem overshoot_residual_squared : tensorSquared (residualTensor single 0 overshoot)=1/6 := by
  rw [overshoot_residual_tensor,tensorSquared_smul,single_tensor_squared]
  norm_num

theorem overshoot_bound : ResidualBound single 0 overshoot (Real.sqrt (1/6)) := by
  simpa only [overshoot_residual_squared] using tensor_residual_bound single 0 overshoot

/-- The all-test bound covers a genuinely nonzero functional. -/
theorem overshoot_nonzero_residual : residual single 0 overshoot lowerTest=-1/3 := by
  rw [←residualTensor_represents single 0 overshoot lowerTest lowerTest_compatible,
    overshoot_residual_tensor]
  have scale : tensorAction ((-1/2:ℝ) • signedTensor single 0) lowerTest=
      (-1/2:ℝ)*tensorAction (signedTensor single 0) lowerTest := by
    simp only [tensorAction,real_inner_smul_left]
    ring
  rw [scale,signedTensor_represents single 0 lowerTest lowerTest_compatible.1,lowerTest_action]
  norm_num

theorem overshoot_rejects_zero_radius : ¬ResidualBound single 0 overshoot 0 := by
  intro bound
  have estimate := bound.2 lowerTest lowerTest_compatible
  rw [overshoot_nonzero_residual] at estimate
  norm_num at estimate

theorem overshoot_paired_interval :
    1/2≤dualSquared single 0 ∧ dualSquared single 0≤2/3 := by
  have bounds := FreeSurfacePairedResidual.paired_bounds single 0 overshoot
    (Real.sqrt (1/6)) overshoot_compatible overshoot_bound
  rw [overshoot_minorant,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/6)] at bounds
  norm_num at bounds
  exact bounds

theorem overshoot_triangle_value :
    (Real.sqrt (dissipation overshoot)+Real.sqrt (1/6))^2=8/3 := by
  rw [overshoot_energy]
  have small := Real.sq_sqrt (by norm_num : (0:ℝ)≤1/6)
  have large := Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2)
  have roots : Real.sqrt (3/2)=3*Real.sqrt (1/6) := by
    nlinarith [Real.sqrt_nonneg (3/2),Real.sqrt_nonneg (1/6)]
  rw [roots]
  nlinarith

theorem overshoot_strict_triangle_improvement :
    minorant single 0 overshoot+(Real.sqrt (1/6))^2<
      (Real.sqrt (dissipation overshoot)+Real.sqrt (1/6))^2 := by
  rw [overshoot_minorant,overshoot_triangle_value,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/6)]
  norm_num

theorem overshoot_young_interval :
    1/4≤dualSquared single 0/2 ∧ dualSquared single 0/2≤1/3 := by
  have bounds := young_paired_bounds single 0 overshoot (Real.sqrt (1/6))
    overshoot_compatible overshoot_bound
  rw [overshoot_minorant,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/6)] at bounds
  norm_num at bounds
  exact bounds

theorem zero_test_interval (a b : Coeff) (δ : ℝ) (bound : ResidualBound a b zeroField δ) :
    0≤dualSquared a b ∧ dualSquared a b≤δ^2 := by
  have bounds := FreeSurfacePairedResidual.paired_bounds a b zeroField δ zeroField_compatible bound
  simpa only [minorant_zeroField,max_self,zero_add] using bounds

theorem zero_energy_interval (a b : Coeff) (v : WeakField) (δ : ℝ)
    (hv : v∈CompatibleWeakFields) (zero : dissipation v=0)
    (bound : ResidualBound a b v δ) :
    minorant a b v=0 ∧ dualSquared a b≤δ^2 := by
  have minorantZero := (zero_energy_test a b v hv zero).1
  have upper := dualSquared_le_residual a b v δ hv bound
  exact ⟨minorantZero,by simpa only [minorantZero,zero_add] using upper⟩

theorem zero_energy_argument (a b : Coeff) (v : WeakField) (δ : ℝ)
    (bound : ResidualBound a b v δ) (w : WeakField)
    (hw : w∈CompatibleWeakFields) (zero : dissipation w=0) : residual a b v w=0 :=
  residual_zero_of_dissipation_zero a b v δ bound w hw zero

end
end Navier.Semantics.FreeSurfacePairedResidualRegressions
