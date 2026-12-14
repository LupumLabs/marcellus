import Navier.Semantics.FreeSurfacePairedWorkTime

/-! The entire compatible weak-test work functional for an arbitrary L2 tensor.
The carrier is exactly the existing compatible fields, including their free
upper traces. Its quotient supremum needs neither attainment nor a selected,
countable or dense test family. The square root is Lipschitz in the tensor.
This gives measurable and integrable squared dual histories from continuous
L2 tensor histories; no time measurability of arbitrary weak fields is inferred.
-/
namespace Navier.Semantics.FreeSurfaceTensorWorkDual
open Set MeasureTheory FreeSurfaceTriadAlgebra FreeSurfaceTriadGreen FreeSurfaceTriadTestClosure
open FreeSurfaceWeakPeriodic FreeSurfaceWeakIntrinsicTrace FreeSurfacePairedWork
open FreeSurfaceWeakTimeWork
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
noncomputable section

/-- Exact normalization of the tensor-to-dissipation dual bound. -/
def dualScale : ℝ := Real.sqrt (period^(-2:ℤ)/2)

theorem normalization_nonneg : 0≤period^(-2:ℤ)/2 :=
  div_nonneg (zpow_nonneg period_pos.le _) (by norm_num)

theorem dualScale_nonneg : 0≤dualScale := Real.sqrt_nonneg _

theorem dualScale_sq : dualScale^2=period^(-2:ℤ)/2 :=
  Real.sq_sqrt normalization_nonneg

theorem tensorSquared_eq (T : TensorL2) :
    tensorSquared T=(dualScale*‖T‖)^2 := by
  rw [mul_pow,dualScale_sq]
  rfl

theorem tensorAction_sub (T U : TensorL2) (w : WeakField) :
    tensorAction (T-U) w=tensorAction T w-tensorAction U w := by
  simp only [tensorAction,inner_sub_left,mul_sub]

theorem tensorAction_zero_of_dissipation_zero (T : TensorL2) (w : WeakField)
    (zeroEnergy : dissipation w=0) : tensorAction T w=0 := by
  have bound := tensor_action_bound T w
  rw [zeroEnergy,mul_zero] at bound
  nlinarith [sq_nonneg (tensorAction T w)]

/-- Uniform in every weak field; no boundary or divergence admission is needed
for the tensor Cauchy--Schwarz estimate itself. -/
theorem tensorAction_abs_le (T : TensorL2) (w : WeakField) :
    |tensorAction T w|≤dualScale*‖T‖*Real.sqrt (dissipation w) := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg
    (mul_nonneg dualScale_nonneg (norm_nonneg T)) (Real.sqrt_nonneg _))).mp
  calc
    |tensorAction T w|^2=(tensorAction T w)^2 := sq_abs _
    _ ≤ tensorSquared T*dissipation w := tensor_action_bound T w
    _ = (dualScale*‖T‖*Real.sqrt (dissipation w))^2 := by
      rw [mul_pow,Real.sq_sqrt (dissipation_nonneg w),←tensorSquared_eq]

/-- A bound on the difference of the complete work functionals, with one
constant valid simultaneously on the entire original compatible carrier. -/
theorem tensorAction_sub_abs_le (T U : TensorL2) (w : WeakField) :
    |tensorAction T w-tensorAction U w|≤
      dualScale*‖T-U‖*Real.sqrt (dissipation w) := by
  rw [←tensorAction_sub]
  exact tensorAction_abs_le _ _

/-- Full positive-dissipation work quotients, with zero inserted so the set
remains nonempty even if no admitted test has positive dissipation. -/
def quotientValues (T : TensorL2) : Set ℝ :=
  {x | x=0 ∨ ∃ w : WeakField, w∈CompatibleWeakFields ∧ 0<dissipation w ∧
    x=(tensorAction T w)^2/dissipation w}

def dualSquared (T : TensorL2) : ℝ := sSup (quotientValues T)

def dualNorm (T : TensorL2) : ℝ := Real.sqrt (dualSquared T)

theorem quotientValues_nonempty (T : TensorL2) : (quotientValues T).Nonempty :=
  ⟨0,Or.inl rfl⟩

theorem quotient_le_tensorSquared (T : TensorL2) {x : ℝ}
    (member : x∈quotientValues T) : x≤tensorSquared T := by
  rcases member with zero | ⟨w,_compatible,positive,same⟩
  · rw [zero]
    exact tensorSquared_nonneg _
  · rw [same]
    exact (div_le_iff₀ positive).mpr (tensor_action_bound T w)

theorem quotientValues_bddAbove (T : TensorL2) : BddAbove (quotientValues T) :=
  ⟨tensorSquared T,fun _ member => quotient_le_tensorSquared T member⟩

theorem dualSquared_nonneg (T : TensorL2) : 0≤dualSquared T :=
  le_csSup (quotientValues_bddAbove T) (Or.inl rfl)

theorem dualSquared_le_tensorSquared (T : TensorL2) :
    dualSquared T≤tensorSquared T :=
  csSup_le (quotientValues_nonempty T) (fun _ member => quotient_le_tensorSquared T member)

theorem admitted_quotient_le (T : TensorL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) (positive : 0<dissipation w) :
    (tensorAction T w)^2/dissipation w≤dualSquared T :=
  le_csSup (quotientValues_bddAbove T) (Or.inr ⟨w,compatible,positive,rfl⟩)

theorem dualNorm_nonneg (T : TensorL2) : 0≤dualNorm T := Real.sqrt_nonneg _

theorem dualNorm_sq (T : TensorL2) : (dualNorm T)^2=dualSquared T :=
  Real.sq_sqrt (dualSquared_nonneg T)

/-- Includes zero dissipation without using a divided quotient there. -/
theorem tensorAction_sq_le_dualSquared (T : TensorL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    (tensorAction T w)^2≤dualSquared T*dissipation w := by
  by_cases positive : 0<dissipation w
  · exact (div_le_iff₀ positive).mp (admitted_quotient_le T w compatible positive)
  · have zeroEnergy : dissipation w=0 :=
      le_antisymm (le_of_not_gt positive) (dissipation_nonneg w)
    rw [tensorAction_zero_of_dissipation_zero T w zeroEnergy,zeroEnergy]
    simp

theorem tensorAction_abs_le_dualNorm (T : TensorL2) (w : WeakField)
    (compatible : w∈CompatibleWeakFields) :
    |tensorAction T w|≤dualNorm T*Real.sqrt (dissipation w) := by
  apply (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (dualNorm_nonneg T) (Real.sqrt_nonneg _))).mp
  simpa only [sq_abs,mul_pow,dualNorm_sq,Real.sq_sqrt (dissipation_nonneg w)] using
    tensorAction_sq_le_dualSquared T w compatible

/-- Least nonnegative bound for the entire compatible work functional. -/
theorem dualNorm_le_of_action_bound (T : TensorL2) (C : ℝ) (nonnegative : 0≤C)
    (bound : ∀ w : WeakField, w∈CompatibleWeakFields →
      |tensorAction T w|≤C*Real.sqrt (dissipation w)) : dualNorm T≤C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨nonnegative,csSup_le (quotientValues_nonempty T) ?_⟩
  intro x member
  rcases member with zero | ⟨w,compatible,positive,same⟩
  · rw [zero]
    exact sq_nonneg C
  · rw [same]
    apply (div_le_iff₀ positive).mpr
    have squared := (sq_le_sq₀ (abs_nonneg (tensorAction T w))
      (mul_nonneg nonnegative (Real.sqrt_nonneg (dissipation w)))).mpr (bound w compatible)
    simpa only [sq_abs,mul_pow,Real.sq_sqrt (dissipation_nonneg w)] using squared

theorem dualNorm_le_tensorNorm (T : TensorL2) : dualNorm T≤dualScale*‖T‖ :=
  dualNorm_le_of_action_bound T _ (mul_nonneg dualScale_nonneg (norm_nonneg T))
    (fun w _ => tensorAction_abs_le T w)

theorem dualNorm_le_add (T U : TensorL2) :
    dualNorm T≤dualNorm U+dualScale*‖T-U‖ := by
  apply dualNorm_le_of_action_bound T _
    (add_nonneg (dualNorm_nonneg U) (mul_nonneg dualScale_nonneg (norm_nonneg _)))
  intro w compatible
  calc
    |tensorAction T w|=|tensorAction U w+tensorAction (T-U) w| := by
      rw [tensorAction_sub]
      congr 1
      ring
    _ ≤ |tensorAction U w|+|tensorAction (T-U) w| := abs_add_le _ _
    _ ≤ dualNorm U*Real.sqrt (dissipation w)+
        dualScale*‖T-U‖*Real.sqrt (dissipation w) :=
      add_le_add (tensorAction_abs_le_dualNorm U w compatible) (tensorAction_abs_le (T-U) w)
    _ = (dualNorm U+dualScale*‖T-U‖)*Real.sqrt (dissipation w) := by ring

theorem dualNorm_abs_sub_le (T U : TensorL2) :
    |dualNorm T-dualNorm U|≤dualScale*‖T-U‖ := by
  apply abs_sub_le_iff.mpr
  have forward := dualNorm_le_add T U
  have backward := dualNorm_le_add U T
  rw [norm_sub_rev U T] at backward
  constructor <;> linarith

/-- The exact Lipschitz constant is sqrt(period^-2/2). -/
theorem dualNorm_lipschitz : LipschitzWith ⟨dualScale,dualScale_nonneg⟩ dualNorm := by
  apply LipschitzWith.of_dist_le_mul
  intro T U
  change dist (dualNorm T) (dualNorm U)≤dualScale*dist T U
  simpa only [dist_eq_norm,Real.norm_eq_abs] using dualNorm_abs_sub_le T U

theorem dualNorm_continuous : Continuous dualNorm := dualNorm_lipschitz.continuous

theorem dualSquared_continuous : Continuous dualSquared := by
  simpa only [dualNorm_sq] using dualNorm_continuous.pow 2

theorem dualSquared_history_continuous (C : ℝ → TensorL2) (continuous : Continuous C) :
    Continuous (fun t => dualSquared (C t)) := dualSquared_continuous.comp continuous

theorem dualSquared_history_measurable (C : ℝ → TensorL2) (continuous : Continuous C) :
    Measurable (fun t => dualSquared (C t)) :=
  (dualSquared_history_continuous C continuous).measurable

/-- Only continuity on the actual compact interval is needed. Empty and
zero-length intervals are included, with no positive-duration assumption. -/
theorem dualSquared_history_integrable (C : ℝ → TensorL2) (start duration : ℝ)
    (continuous : ContinuousOn C (Icc start (start+duration))) :
    Integrable (fun t => dualSquared (C t)) (cellMeasure start duration) :=
  (dualSquared_continuous.comp_continuousOn continuous).integrableOn_compact isCompact_Icc

theorem dualSquared_history_aestronglyMeasurable (C : ℝ → TensorL2) (start duration : ℝ)
    (continuous : ContinuousOn C (Icc start (start+duration))) :
    AEStronglyMeasurable (fun t => dualSquared (C t)) (cellMeasure start duration) :=
  (dualSquared_history_integrable C start duration continuous).aestronglyMeasurable

/-- Exact bridge to the original full compatible-test quotient set. -/
theorem signedTensor_quotientValues (a b : Coeff) :
    quotientValues (signedTensor a b)=FreeSurfacePairedWorkDual.quotientValues a b := by
  ext x
  constructor
  · intro member
    rcases member with zero | ⟨w,compatible,positive,same⟩
    · exact Or.inl zero
    · exact Or.inr ⟨w,compatible,positive,by
        simpa only [signedTensor_represents a b w compatible.1] using same⟩
  · intro member
    rcases member with zero | ⟨w,compatible,positive,same⟩
    · exact Or.inl zero
    · exact Or.inr ⟨w,compatible,positive,by
        simpa only [signedTensor_represents a b w compatible.1] using same⟩

theorem signedTensor_dualSquared (a b : Coeff) :
    dualSquared (signedTensor a b)=FreeSurfacePairedWorkDual.dualSquared a b := by
  unfold dualSquared FreeSurfacePairedWorkDual.dualSquared
  rw [signedTensor_quotientValues]

/-- Discharges the old dual-history measurability premise from continuity of
its actual signed tensor history. Work measurability for moving weak fields
remains its separate premise. -/
theorem original_dualIntegrand_aestronglyMeasurable (a : Coeff) (start duration : ℝ)
    (continuous : ContinuousOn
      (fun t => signedTensor (FreeSurfaceTriadAlgebra.coefficients a start t)
        (FreeSurfaceTriadAlgebra.rate a)) (Icc start (start+duration))) :
    AEStronglyMeasurable (FreeSurfacePairedWorkTime.dualIntegrand a start)
      (cellMeasure start duration) := by
  change AEStronglyMeasurable
    (fun t => FreeSurfacePairedWorkDual.dualSquared (coefficients a start t) (rate a))
    (cellMeasure start duration)
  have result := dualSquared_history_aestronglyMeasurable _ start duration continuous
  simpa only [signedTensor_dualSquared] using result

end
end Navier.Semantics.FreeSurfaceTensorWorkDual
