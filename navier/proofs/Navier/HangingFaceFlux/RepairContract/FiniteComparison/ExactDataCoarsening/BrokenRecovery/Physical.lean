import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery.PhysicalData
import Navier.HangingFaceFlux.RepairContract.TargetGap

/-! Physical broken recovery on the four-child square.

The coefficient subspace can impose degree limits, a common parent divergence,
and whole traces on selected sides. It must satisfy the full internal normal
matches. The reconstruction uses the physical L² norm on its image.
-/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery.Physical

open PhysicalData
open TargetGap (Field conformingGradients)

noncomputable section

variable (S : Submodule ℝ Pieces)

/-- The image of the admitted coefficient space in physical L². -/
abbrev admittedSpace : Submodule ℝ Field := S.map physicalField

/-- The coefficient field is uniquely determined by its physical L² representative. -/
def fieldEquiv : S ≃ₗ[ℝ] admittedSpace S :=
  Submodule.equivMapOfInjective physicalField physicalField_injective S

@[simp] theorem coe_fieldEquiv (p : S) :
    (fieldEquiv S p : Field) = physicalField (p : Pieces) := rfl

/-- Complete retained data evaluated on the coefficients of the physical field. -/
def fieldData : admittedSpace S →ₗ[ℝ] Data :=
  retainedData.comp (S.subtype.comp (fieldEquiv S).symm.toLinearMap)

@[simp] theorem fieldData_fieldEquiv (p : S) :
    fieldData S (fieldEquiv S p) = retainedData (p : Pieces) := by
  change retainedData ((fieldEquiv S).symm (fieldEquiv S p) : Pieces) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The child Green identities cancel the internal faces against their matching neighbors.
The complete zero outer normal removes every boundary contribution. -/
theorem zeroData_le_gradient_orthogonal (hS : S ≤ conforming) :
    zeroData (fieldData S) ≤ conformingGradientsᗮ := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, rfl⟩ := (fieldEquiv S).surjective w
  have hp := LinearMap.mem_ker.mp hw
  rw [fieldData_fieldEquiv] at hp
  rw [Submodule.subtype_apply, coe_fieldEquiv, Submodule.mem_orthogonal]
  rintro _ ⟨u, hu, rfl⟩
  simpa [TargetGap.boundaryWork, physicalField, PolynomialCauchy.fluxField] using
    TargetGap.frozen_green (frozen_of_data_zero (hS p.property) hp) u hu

theorem zeroData_le_closedGradients_orthogonal (hS : S ≤ conforming) :
    zeroData (fieldData S) ≤ conformingGradients.topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  exact zeroData_le_gradient_orthogonal S hS

variable [FiniteDimensional ℝ S]

/-- Recover the minimum-energy polynomial coefficients within the original admitted space. -/
def recover : S →ₗ[ℝ] S :=
  (fieldEquiv S).symm.toLinearMap.comp ((retainedInclusion (fieldData S)).comp
    ((reconstruct (fieldData S)).comp (fieldEquiv S).toLinearMap))

theorem fieldEquiv_recover (p : S) :
    fieldEquiv S (recover S p) =
      retainedInclusion (fieldData S) (reconstruct (fieldData S) (fieldEquiv S p)) :=
  (fieldEquiv S).apply_symm_apply _

theorem physicalField_recover (p : S) :
    physicalField (recover S p : Pieces) =
      (reconstruct (fieldData S) (fieldEquiv S p) : Field) :=
  congrArg Subtype.val (fieldEquiv_recover S p)

/-- Recovery preserves each divergence polynomial and every complete signed boundary-half trace. -/
@[simp] theorem recover_data (p : S) :
    retainedData (recover S p : Pieces) = retainedData (p : Pieces) := by
  rw [← fieldData_fieldEquiv S (recover S p), fieldEquiv_recover, reconstruct_data,
    fieldData_fieldEquiv]

/-- The physical change is bounded by the distance to the energy closure of the
globally C¹ gradients. -/
theorem recover_le_gradientDistance (hS : S ≤ conforming) (p : S) :
    ‖physicalField (p : Pieces) - physicalField (recover S p : Pieces)‖ ≤
      Metric.infDist (physicalField (p : Pieces)) (conformingGradients.topologicalClosure : Set Field) := by
  simpa only [coe_fieldEquiv, ← physicalField_recover] using
    reconstruct_le_infDist (fieldData S) (zeroData_le_closedGradients_orthogonal S hS) (fieldEquiv S p)

/-- A target in the closed conforming-gradient space is orthogonal to the
eliminated modes, so the squared physical error splits exactly. -/
theorem recover_error_sq_of_target_mem_closedGradients (hS : S ≤ conforming) (p : S)
    {q : Field} (hq : q ∈ conformingGradients.topologicalClosure) :
    ‖q - physicalField (p : Pieces)‖ ^ 2 = ‖q - physicalField (recover S p : Pieces)‖ ^ 2 +
      ‖physicalField (p : Pieces) - physicalField (recover S p : Pieces)‖ ^ 2 := by
  have hq' := Submodule.orthogonal_le (zeroData_le_closedGradients_orthogonal S hS)
    (conformingGradients.topologicalClosure.le_orthogonal_orthogonal hq)
  simpa only [coe_fieldEquiv, ← physicalField_recover] using
    reconstruct_error_sq_of_target_orthogonal (fieldData S) (fieldEquiv S p) hq'

section CentralMode

open Polynomial
open scoped Polynomial.Bivariate
open PolynomialCauchy (scalarEval derivativeX coeff_derivativeX)

private def halfSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The rotated central tensor hat has RT₀ components on the four children. -/
def centralMode : Pieces := fun c =>
  let sx := halfSign c.1
  let sy := halfSign c.2
  (C (C sy + C (2 * sx * sy) * X), CC (-sx) - CC (2 * sx * sy) * X)

theorem centralMode_conforming : centralMode ∈ conforming := by
  constructor
  · intro j y
    simp [centralMode, scalarEval, evalEval_C]
  · intro i x
    simp [centralMode, scalarEval]

private theorem derivativeX_C (p : ℝ[X]) : derivativeX (C p) = C (derivative p) := by
  apply Polynomial.ext
  intro n
  rw [coeff_derivativeX]
  by_cases hn : n = 0 <;> simp [coeff_C, hn]

theorem centralMode_data_zero : retainedData centralMode = 0 := by
  apply Prod.ext
  · funext c
    let sx := halfSign c.1
    let sy := halfSign c.2
    change derivativeX (C (C sy + C (2 * sx * sy) * X)) +
      derivative (CC (-sx) - CC (2 * sx * sy) * X) = 0
    rw [derivativeX_C]
    simp only [derivative_add, derivative_sub, derivative_C, derivative_C_mul_X, zero_add,
      zero_sub, add_neg_cancel]
  · funext side i t
    change signedTrace centralMode side i t = 0
    cases side <;> fin_cases i <;>
      norm_num [signedTrace, centralMode, halfSign, scalarEval, evalEval_C]

theorem centralMode_ne_zero : centralMode ≠ 0 := by
  intro h
  have e := congrArg (fun p : Pieces => scalarEval (p (0,0)).1 ⟨1/2,1/2⟩) h
  norm_num [centralMode, halfSign, scalarEval, evalEval_C] at e

/-- A nonzero physical RT₀ target with zero data exposes the discarded component. -/
theorem centralMode_recovery_counterexample (hmem : centralMode ∈ S) :
    (targetRecovery (fieldData S) 0 (physicalField centralMode) : Field) = physicalField centralMode ∧
      0 < ‖physicalField centralMode - physicalField (recover S 0 : Pieces)‖ := by
  let p : S := ⟨centralMode, hmem⟩
  have hne : fieldEquiv S p ≠ 0 := by
    intro h
    have hp : p = 0 := (fieldEquiv S).injective (by simpa only [map_zero] using h)
    exact centralMode_ne_zero (congrArg Subtype.val hp)
  have hz : fieldData S (fieldEquiv S p) = 0 :=
    (fieldData_fieldEquiv S p).trans centralMode_data_zero
  obtain ⟨recovered, error_pos⟩ :=
    zeroData_recovery_counterexample (fieldData S) (fieldEquiv S p) hz hne
  refine ⟨congrArg Subtype.val recovered, ?_⟩
  simpa only [coe_fieldEquiv, map_zero, Submodule.coe_zero, sub_zero] using error_pos

end CentralMode

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening.BrokenRecovery.Physical
