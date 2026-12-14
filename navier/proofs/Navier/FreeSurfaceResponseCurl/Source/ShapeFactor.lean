import Navier.FreeSurfaceResponseCurl.Source.SharedArithmetic
import Navier.FreeSurfaceResponseCurl.Captured
import Navier.FreeSurfaceResponseResidualSource.PhysicalBasis
import Navier.FreeSurfaceResponseSource.Basis

/-! The integer shape factors represent the existing rational shape coefficients. -/

open Aeneas Aeneas.Std Result WP NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Sector shape)
open Navier.FreeSurfaceResponseSource.Basis
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts (bind_success)
open free_surface.response.vorticity
open SharedArithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def shapeSector (transverse : Bool) : Sector :=
  if transverse then .transverse else .poloidal

private theorem degree_call : kernel.DEGREE = ok 9#usize := by
  rw [kernel.DEGREE, free_surface.response.MAX_VERTICAL]
  obtain ⟨value, called, exactValue⟩ := spec_imp_exists
    (Usize.add_spec (x := 8#usize) (y := 1#usize) (by scalar_tac))
  have equal : value = 9#usize := UScalar.eq_imp _ _ (by scalar_tac)
  simpa only [equal] using called

theorem powers_call : kernel.POWERS = ok 10#usize := by
  rw [kernel.POWERS, degree_call, bind_tc_ok]
  obtain ⟨value, called, exactValue⟩ := spec_imp_exists
    (Usize.add_spec (x := 9#usize) (y := 1#usize) (by scalar_tac))
  have equal : value = 10#usize := UScalar.eq_imp _ _ (by scalar_tac)
  simpa only [equal] using called

private theorem denominator_const : kernel.SHAPE_DENOMINATOR = 2520#u64 := by
  with_unfolding_all rfl

private abbrev Descriptor := free_surface.response.basis.RationalCoefficient
private abbrev Capacity := free_surface.response.residual.arithmetic.Capacity

private def descriptorFactor (lookup : Result (Option Descriptor)) :
    Result (core.result.Result I64 Capacity) := do
  let optional ← lookup
  let result ← core.option.Option.ok_or optional ()
  let branch ← core.result.Result.Insts.CoreOpsTry.branch result
  match branch with
  | core.ops.control_flow.ControlFlow.Continue descriptor =>
    let denominator ← lift (core.convert.num.FromU64U16.from descriptor.denominator)
    if denominator = 0#u64 then ok (.Err ())
    else
      let remainder ← kernel.SHAPE_DENOMINATOR % denominator
      if remainder != 0#u64 then ok (.Err ())
      else
        let quotient ← kernel.SHAPE_DENOMINATOR / denominator
        let signed ← lift (UScalar.hcast .I64 quotient)
        let product ← lift (I64.checked_mul descriptor.numerator signed)
        core.option.Option.ok_or product ()
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual I64
      (core.convert.FromSame Capacity) residual

private theorem descriptor_factor_successful (lookup : Result (Option Descriptor)) (output : I64)
    (actual : descriptorFactor lookup = ok (.Ok output)) :
    ∃ descriptor, lookup = ok (some descriptor) ∧
      (output.val : ℝ) / 2520 = (rationalValue descriptor : ℝ) := by
  unfold descriptorFactor at actual
  obtain ⟨returned, lookupCall, actual⟩ := bind_success lookup _ _ actual
  cases returned with
  | none =>
    simp [core.option.Option.ok_or, NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | some descriptor =>
    simp only [core.option.Option.ok_or, NavierVerticalEnstrophySource.core.option.Option.ok_or,
      NavierFreeSurfaceResponseSurfaceObservationSource.core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, lift, bind_tc_ok, denominator_const] at actual
    let denominator := core.convert.num.FromU64U16.from descriptor.denominator
    by_cases zero : denominator = 0#u64
    · simp [zero, denominator] at actual
    rw [if_neg zero] at actual
    have nonzero : denominator.val ≠ 0 := by scalar_tac
    obtain ⟨remainder, remainderCall, remainderValue⟩ := spec_imp_exists
      (UScalar.rem_spec 2520#u64 nonzero)
    rw [remainderCall, bind_tc_ok] at actual
    by_cases divides : remainder = 0#u64
    · simp only [divides, bne_self_eq_false, Bool.false_eq_true, if_false] at actual
      obtain ⟨quotient, quotientCall, quotientValue⟩ := UScalar.div_spec 2520#u64 nonzero
      rw [quotientCall, bind_tc_ok] at actual
      let signed := UScalar.hcast .I64 quotient
      have small : quotient.val ≤ 2520 := by
        rw [quotientValue]
        exact Nat.div_le_self _ _
      have castValue : signed.val = (quotient.val : ℤ) := by
        simpa only [signed, lift, spec_ok] using (UScalar.hcast_inBounds_spec .I64 quotient (by scalar_tac))
      have checked : I64.checked_mul descriptor.numerator (UScalar.hcast .I64 quotient) = some output := by
        cases equality : I64.checked_mul descriptor.numerator (UScalar.hcast .I64 quotient) <;> simp_all
      change core.num.checked_mul_IScalar descriptor.numerator signed = some output at checked
      have productValue := I64.checked_mul_bv_spec descriptor.numerator signed
      rw [checked] at productValue
      have modZero : 2520 % denominator.val = 0 := by
        change remainder.val = 2520 % denominator.val at remainderValue
        rw [divides] at remainderValue
        exact remainderValue.symm
      have exactDivision : quotient.val * denominator.val = 2520 := by
        have identity := Nat.div_add_mod 2520 denominator.val
        rw [modZero, add_zero] at identity
        rw [quotientValue]
        exact (Nat.mul_comm _ _).trans identity
      have denominatorValue : denominator.val = descriptor.denominator.val :=
        core.convert.num.FromU64U16.from_val_eq _
      have nonzeroReal : (descriptor.denominator.val : ℝ) ≠ 0 := by exact_mod_cast denominatorValue ▸ nonzero
      have quotientReal : (quotient.val : ℝ) * (descriptor.denominator.val : ℝ) = 2520 := by
        rw [← denominatorValue]
        exact_mod_cast exactDivision
      refine ⟨descriptor, lookupCall, ?_⟩
      unfold rationalValue
      push_cast
      have outputValue : (output.val : ℝ) = (descriptor.numerator.val : ℝ) * (quotient.val : ℝ) := by
        exact_mod_cast productValue.2.2.1.trans (congrArg (descriptor.numerator.val * ·) castValue)
      rw [outputValue]
      field_simp [nonzeroReal]
      rw [mul_assoc, quotientReal]
    · have tested : (remainder != 0#u64) = true := by simp [divides]
      simp [tested] at actual

private theorem max_vertical :
    free_surface.response.MAX_VERTICAL = NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL := by
  rw [free_surface.response.MAX_VERTICAL, NavierFreeSurfaceResponseSource.free_surface.response.MAX_VERTICAL]

private theorem table_same :
    free_surface.response.basis.LEGENDRE = NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE := by
  rw [free_surface.response.basis.LEGENDRE, NavierFreeSurfaceResponseSource.free_surface.response.basis.LEGENDRE]

private theorem poloidal_same (index power : Usize) :
    free_surface.response.basis.poloidal_coefficient index power =
      NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient index power := by
  unfold free_surface.response.basis.poloidal_coefficient NavierFreeSurfaceResponseSource.free_surface.response.basis.poloidal_coefficient
  rw [max_vertical, table_same]

private theorem transverse_same (index power : Usize) :
    free_surface.response.basis.transverse_coefficient index power =
      NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient index power := by
  unfold free_surface.response.basis.transverse_coefficient NavierFreeSurfaceResponseSource.free_surface.response.basis.transverse_coefficient
  rw [max_vertical, table_same]

theorem shape_factor_successful (index power : Usize) (inside : index.val < 8)
    (transverse : Bool) (output : I64)
    (actual : kernel.shape_factor index power transverse = ok (.Ok output)) :
    (output.val : ℝ) / 2520 = (shape (shapeSector transverse) ⟨index.val, inside⟩).coeff power.val := by
  cases transverse
  · change descriptorFactor (free_surface.response.basis.poloidal_coefficient index power) = _ at actual
    obtain ⟨descriptor, called, value⟩ := descriptor_factor_successful _ _ actual
    rw [poloidal_same] at called
    obtain ⟨shapeIndex, sameIndex, _, _, meaning⟩ := poloidal_successful index power descriptor called
    have indexEq : shapeIndex = ⟨index.val, inside⟩ := Fin.ext sameIndex
    subst shapeIndex
    rw [value, meaning]
    simp [shapeSector, shape, realPolynomial, Polynomial.coeff_map]
  · unfold kernel.shape_factor at actual
    simp only [↓reduceIte, degree_call, bind_tc_ok] at actual
    by_cases last : power = 9#usize
    · rw [if_pos last] at actual
      cases actual
      have nine : power.val = 9 := by scalar_tac
      have outside := Navier.FreeSurfaceResponseResidualSource.PhysicalBasis.zeta_support
        ⟨index.val, inside⟩ (power.val + 1) (by omega)
      simp [shapeSector, shape, realPolynomial, Polynomial.derivative_map, Polynomial.coeff_map,
        Polynomial.coeff_derivative, outside]
    · rw [if_neg last] at actual
      change descriptorFactor (free_surface.response.basis.transverse_coefficient index power) = _ at actual
      obtain ⟨descriptor, called, value⟩ := descriptor_factor_successful _ _ actual
      rw [transverse_same] at called
      obtain ⟨shapeIndex, sameIndex, _, _, meaning⟩ := transverse_successful index power descriptor called
      have indexEq : shapeIndex = ⟨index.val, inside⟩ := Fin.ext sameIndex
      subst shapeIndex
      rw [value, meaning]
      simp [shapeSector, shape, realPolynomial, Polynomial.derivative_map, Polynomial.coeff_map]

end
end Navier.FreeSurfaceResponseCurl.Source
