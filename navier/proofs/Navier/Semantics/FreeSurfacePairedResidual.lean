import Navier.Semantics.FreeSurfaceWeakLinear
import Navier.Semantics.FreeSurfacePairedWorkDual

/-! A paired residual upper bound for the actual signed triad action and its
existing all-compatible-tests quotient supremum. Scaling and translating weak
tests suffice; no Riesz representative, completeness, or density is assumed.
The residual hypothesis concerns every compatible weak field, not retained
Galerkin equations. Geometry and a finite residual checker are separate. -/
namespace Navier.Semantics.FreeSurfacePairedResidual
open Set FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfaceWeakLinear
open FreeSurfacePairedWork FreeSurfacePairedWorkDual
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

def energyPair (v w : WeakField) : ℝ :=
  2*period^(-2:ℤ)*inner ℝ (strainTensor v) (strainTensor w)

def minorant (a b : Coeff) (v : WeakField) : ℝ :=
  2*action a b v-dissipation v

def residual (a b : Coeff) (v w : WeakField) : ℝ :=
  action a b w-energyPair v w

/-- One radius controls the complete continuous residual on the original
compatible carrier, including all its free top-normal traces. -/
def ResidualBound (a b : Coeff) (v : WeakField) (δ : ℝ) : Prop :=
  0≤δ ∧ ∀ w : WeakField, w∈CompatibleWeakFields →
    |residual a b v w|≤δ*Real.sqrt (dissipation w)

theorem energyPair_self (v : WeakField) : energyPair v v=dissipation v := by
  rw [energyPair,real_inner_self_eq_norm_sq]
  rfl

theorem energyPair_symmetric (v w : WeakField) : energyPair v w=energyPair w v := by
  simp only [energyPair,real_inner_comm]

theorem energyPair_tensorAction (v w : WeakField) :
    energyPair v w=tensorAction ((2:ℝ) • strainTensor v) w := by
  simp only [energyPair,tensorAction,real_inner_smul_left]
  ring

theorem minorant_zeroField (a b : Coeff) : minorant a b zeroField=0 := by
  simp [minorant,action_zeroField,dissipation_zeroField]

theorem residual_zeroField (a b : Coeff) (w : WeakField) :
    residual a b zeroField w=action a b w := by
  simp [residual,energyPair,strain_zeroField]

theorem strain_zero_of_dissipation_zero (v : WeakField) (zero : dissipation v=0) :
    strainTensor v=0 := by
  have positive : 0<2*period^(-2:ℤ) := mul_pos (by norm_num) (zpow_pos period_pos _)
  have normSquared : ‖strainTensor v‖^2=0 := by
    exact (mul_eq_zero.mp zero).resolve_left (ne_of_gt positive)
  have normZero : ‖strainTensor v‖=0 := by nlinarith [norm_nonneg (strainTensor v)]
  exact norm_eq_zero.mp normZero

theorem zero_energy_test (a b : Coeff) (v : WeakField)
    (compatible : v∈CompatibleWeakFields) (zero : dissipation v=0) :
    minorant a b v=0 ∧ ∀ w, residual a b v w=action a b w := by
  have bound := pressure_work_bound a b 0 v compatible
  rw [zero,mul_zero] at bound
  have zeroAction : action a b v=0 := by nlinarith [sq_nonneg (action a b v)]
  refine ⟨by simp [minorant,zeroAction,zero], ?_⟩
  intro w
  simp [residual,energyPair,strain_zero_of_dissipation_zero v zero]

/-- Translating the actual quadratic work by an admitted test gives the
residual minorant exactly, with every strain cross term retained. -/
theorem translated_minorant (a b : Coeff) (v w : WeakField)
    (hv : v∈CompatibleWeakFields) (hw : w∈CompatibleWeakFields) :
    minorant a b w=minorant a b v+
      2*residual a b v (subField w v)-dissipation (subField w v) := by
  simp only [minorant,residual,energyPair,dissipation,
    action_subField a b w v hw hv,strain_subField,inner_sub_right,
    norm_sub_sq_real,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (strainTensor w) (strainTensor v)]
  ring

theorem residual_minorant_le (a b : Coeff) (v : WeakField) (δ : ℝ)
    (bound : ResidualBound a b v δ) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    2*residual a b v w-dissipation w≤δ^2 := by
  have residualLe := (le_abs_self (residual a b v w)).trans (bound.2 w compatible)
  have square := Real.sq_sqrt (dissipation_nonneg w)
  nlinarith [sq_nonneg (δ-Real.sqrt (dissipation w))]

theorem residual_zero_of_dissipation_zero (a b : Coeff) (v : WeakField) (δ : ℝ)
    (bound : ResidualBound a b v δ) (w : WeakField)
    (hw : w∈CompatibleWeakFields) (zero : dissipation w=0) :
    residual a b v w=0 := by
  have estimate : |residual a b v w|≤0 := by
    simpa only [zero,Real.sqrt_zero,mul_zero] using bound.2 w hw
  nlinarith [le_abs_self (residual a b v w),neg_le_abs (residual a b v w)]

theorem quadratic_upper (a b : Coeff) (v : WeakField) (δ : ℝ)
    (hv : v∈CompatibleWeakFields) (bound : ResidualBound a b v δ)
    (w : WeakField) (hw : w∈CompatibleWeakFields) :
    minorant a b w≤minorant a b v+δ^2 := by
  rw [translated_minorant a b v w hv hw]
  have estimate := residual_minorant_le a b v δ bound (subField w v)
    (subField_compatible w v hw hv)
  linarith

theorem scaled_minorant_eq_quotient (a b : Coeff) (w : WeakField)
    (hw : w∈CompatibleWeakFields) (positive : 0<dissipation w) :
    minorant a b (smulField (action a b w/dissipation w) w)=
      (action a b w)^2/dissipation w := by
  rw [minorant,action_smulField a b _ w hw,dissipation_smulField]
  field_simp [ne_of_gt positive]
  ring

theorem dualSquared_le_residual (a b : Coeff) (v : WeakField) (δ : ℝ)
    (hv : v∈CompatibleWeakFields) (bound : ResidualBound a b v δ) :
    dualSquared a b≤minorant a b v+δ^2 := by
  have nonnegative : 0≤minorant a b v+δ^2 := by
    have zero := quadratic_upper a b v δ hv bound zeroField zeroField_compatible
    rwa [minorant_zeroField] at zero
  apply csSup_le (quotientValues_nonempty a b)
  intro x member
  rcases member with zero | ⟨w,compatible,positive,same⟩
  · simpa only [zero] using nonnegative
  · rw [same,←scaled_minorant_eq_quotient a b w compatible positive]
    exact quadratic_upper a b v δ hv bound _
      (smulField_compatible _ w compatible)

theorem paired_bounds (a b : Coeff) (v : WeakField) (δ : ℝ)
    (hv : v∈CompatibleWeakFields) (bound : ResidualBound a b v δ) :
    max 0 (minorant a b v)≤dualSquared a b ∧
      dualSquared a b≤minorant a b v+δ^2 :=
  ⟨quadratic_minorant_lower a b v hv,dualSquared_le_residual a b v δ hv bound⟩

theorem zero_residual_exact (a b : Coeff) (v : WeakField)
    (hv : v∈CompatibleWeakFields) (bound : ResidualBound a b v 0) :
    dualSquared a b=minorant a b v := by
  have upper := dualSquared_le_residual a b v 0 hv bound
  have lower := (le_max_right 0 (minorant a b v)).trans (paired_bounds a b v 0 hv bound).1
  have upper' : dualSquared a b≤minorant a b v := by simpa using upper
  exact le_antisymm upper' lower

/-- The existing target is a raw squared dual quantity. Its Young charge has
the same factor one half as the existing paired-work time interface. -/
theorem young_paired_bounds (a b : Coeff) (v : WeakField) (δ : ℝ)
    (hv : v∈CompatibleWeakFields) (bound : ResidualBound a b v δ) :
    max 0 (minorant a b v)/2≤dualSquared a b/2 ∧
      dualSquared a b/2≤(minorant a b v+δ^2)/2 := by
  have bounds := paired_bounds a b v δ hv bound
  constructor <;> linarith [bounds.1,bounds.2]

def residualTensor (a b : Coeff) (v : WeakField) : TensorL2 :=
  signedTensor a b-(2:ℝ) • strainTensor v

theorem tensorSquared_smul (c : ℝ) (T : TensorL2) :
    tensorSquared (c • T)=c^2*tensorSquared T := by
  simp only [tensorSquared,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem residualTensor_represents (a b : Coeff) (v w : WeakField)
    (hw : w∈CompatibleWeakFields) :
    tensorAction (residualTensor a b v) w=residual a b v w := by
  simp only [residualTensor,tensorAction,inner_sub_left,mul_sub]
  change tensorAction (signedTensor a b) w-
    tensorAction ((2:ℝ) • strainTensor v) w=_
  rw [signedTensor_represents a b w hw.1,←energyPair_tensorAction]
  rfl

/-- A convenient baseline radius, not a claim of residual optimality. A
separate all-test flux estimate can provide a strictly sharper radius. -/
theorem tensor_residual_bound (a b : Coeff) (v : WeakField) :
    ResidualBound a b v (Real.sqrt (tensorSquared (residualTensor a b v))) := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  intro w hw
  rw [←residualTensor_represents a b v w hw]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  simpa only [sq_abs,mul_pow,
    Real.sq_sqrt (tensorSquared_nonneg (residualTensor a b v)),
    Real.sq_sqrt (dissipation_nonneg w)] using tensor_action_bound (residualTensor a b v) w

end
end Navier.Semantics.FreeSurfacePairedResidual
