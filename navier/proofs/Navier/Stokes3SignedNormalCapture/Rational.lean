import Navier.Stokes3SignedNormalCapture.Funs
import Navier.Stokes3NormalJudgmentCapture.Meaning
import Navier.FreeSurfaceResponseResidualSource.ClockWordTransport
import Navier.PeriodicPatchTractionSource.SharedArithmetic
import Mathlib.Tactic.FinCases

/-! Exact successful Horner evaluation on the original three signed words. -/

namespace Navier.Stokes3SignedNormalCapture

open Aeneas Aeneas.Std Result
open NavierStokes3SignedNormalCapture (Calls)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.arithmetic (CertificateRational)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.stress.patch.initial_pressure.rational (ExactRational3)
open NavierStokes3SignedNormalCapture.cartesian.stokes3.certificate.reference.residual (archived_amplitude)
open NavierStokes3NormalJudgmentCapture.Meaning (ValidRational value)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt read_call)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

noncomputable section

/-- Exact interpretation of the original signed numerator and denominator. -/
def exactValue (word : ExactRational3) : ℚ := (word.n.val : ℚ) / (word.d.val : ℚ)

abbrev Coefficients := Array ExactRational3 3#usize

def coefficientAt (words : Coefficients) (slot : Fin 3) : ExactRational3 :=
  readAt words ⟨slot.val, slot.isLt⟩

def polynomial (coefficient : Coefficients) (duration : ℚ) : ℚ :=
  (exactValue (coefficientAt coefficient 2) * duration + exactValue (coefficientAt coefficient 1)) *
    duration + exactValue (coefficientAt coefficient 0)

def AdmittedCoefficients (words : Coefficients) : Prop :=
  ∀ slot : Fin 3, 0 < (coefficientAt words slot).d.val

/-- Only successful wide rational leaves are used. The exact conversion
requires an admitted positive denominator and the fallible operators retain
their native capacity refusals. -/
structure RationalLaws [Calls] : Prop where
  exact (word : ExactRational3) (out : CertificateRational) :
    0 < word.d.val → CertificateRational.exact word = ok out →
      ValidRational out ∧ value out = exactValue word
  add (left right out : CertificateRational) :
    ValidRational left → ValidRational right → CertificateRational.add left right = ok (.Ok out) →
      ValidRational out ∧ value out = value left + value right
  multiply (left right out : CertificateRational) :
    ValidRational left → ValidRational right → CertificateRational.multiply left right = ok (.Ok out) →
      ValidRational out ∧ value out = value left * value right

private theorem branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result T E) =
      ok (.Continue x) := rfl

/-- The proved expression follows the emitted conversion and four successful
calls on exactly the original slots. -/
theorem archived_amplitude_successful [Calls] (laws : RationalLaws)
    (coefficient : Coefficients) (duration out : CertificateRational)
    (admitted : AdmittedCoefficients coefficient) (elapsed : ValidRational duration)
    (actual : archived_amplitude coefficient duration = ok (.Ok out)) :
    ValidRational out ∧ value out = polynomial coefficient (value duration) := by
  unfold archived_amplitude at actual
  have readConstant : Array.index_usize coefficient 0#usize = ok (coefficientAt coefficient 0) :=
    read_call coefficient 0#usize (by decide)
  have readLinear : Array.index_usize coefficient 1#usize = ok (coefficientAt coefficient 1) :=
    read_call coefficient 1#usize (by decide)
  have readQuadratic : Array.index_usize coefficient 2#usize = ok (coefficientAt coefficient 2) :=
    read_call coefficient 2#usize (by decide)
  simp only [readConstant, readLinear, readQuadratic, bind_tc_ok] at actual
  obtain ⟨constant, constantCall, tail⟩ :=
    bind_success (CertificateRational.exact (coefficientAt coefficient 0)) _ _ actual
  obtain ⟨linear, linearCall, tail⟩ :=
    bind_success (CertificateRational.exact (coefficientAt coefficient 1)) _ _ tail
  obtain ⟨quadratic, quadraticCall, tail⟩ :=
    bind_success (CertificateRational.exact (coefficientAt coefficient 2)) _ _ tail
  obtain ⟨constantValid, constantValue⟩ := laws.exact _ _ (admitted 0) constantCall
  obtain ⟨linearValid, linearValue⟩ := laws.exact _ _ (admitted 1) linearCall
  obtain ⟨quadraticValid, quadraticValue⟩ := laws.exact _ _ (admitted 2) quadraticCall
  obtain ⟨status, firstCall, tail⟩ :=
    bind_success (CertificateRational.multiply quadratic duration) _ _ tail
  cases status with
  | Err reason => cases tail
  | Ok first =>
    simp only [branch_ok, bind_tc_ok] at tail
    obtain ⟨firstValid, firstValue⟩ := laws.multiply _ _ _ quadraticValid elapsed firstCall
    obtain ⟨status, secondCall, tail⟩ :=
      bind_success (CertificateRational.add first linear) _ _ tail
    cases status with
    | Err reason => cases tail
    | Ok second =>
      simp only [branch_ok, bind_tc_ok] at tail
      obtain ⟨secondValid, secondValue⟩ := laws.add _ _ _ firstValid linearValid secondCall
      obtain ⟨status, thirdCall, tail⟩ :=
        bind_success (CertificateRational.multiply second duration) _ _ tail
      cases status with
      | Err reason => cases tail
      | Ok third =>
        simp only [branch_ok, bind_tc_ok] at tail
        obtain ⟨thirdValid, thirdValue⟩ := laws.multiply _ _ _ secondValid elapsed thirdCall
        obtain ⟨status, lastCall, tail⟩ :=
          bind_success (CertificateRational.add third constant) _ _ tail
        cases status with
        | Err reason => cases tail
        | Ok last =>
          simp only [branch_ok, bind_tc_ok] at tail
          have same : last = out := core.result.Result.Ok.inj (Result.ok.inj tail)
          subst last
          obtain ⟨valid, meaning⟩ := laws.add _ _ _ thirdValid constantValid lastCall
          refine ⟨valid, ?_⟩
          rw [meaning, thirdValue, secondValue, firstValue, quadraticValue, linearValue, constantValue]
          rfl

def secondDuration : ExactRational3 := ⟨1#i128, 32#i128⟩

/-- The native archive caller packs the original second local duration. Its
terminal calendar time is outside this scalar leaf. -/
theorem archived_second_amplitude [Calls] (laws : RationalLaws)
    (coefficient : Coefficients) (duration out : CertificateRational)
    (admitted : AdmittedCoefficients coefficient)
    (packed : CertificateRational.exact secondDuration = ok duration)
    (actual : archived_amplitude coefficient duration = ok (.Ok out)) :
    ValidRational out ∧ value out = polynomial coefficient (1 / 32) := by
  obtain ⟨valid, h⟩ := laws.exact _ duration (by decide) packed
  have exactDuration : exactValue secondDuration = 1 / 32 := by
    with_unfolding_all rfl
  simpa only [h, exactDuration] using archived_amplitude_successful laws coefficient duration out admitted valid actual

/-- X component of the archive's original first positive raw mode (0,0,1). -/
def archive001X : Coefficients := Array.make 3#usize [
  ⟨108084203478754639#i128, 5404319552844595200#i128⟩,
  ⟨(-2528498171)#i128, 105553116266496#i128⟩,
  ⟨(-374915101579)#i128, 1055531162664960#i128⟩]

/-- This named mode distinguishes the retained quadratic from a truncated
linear calculation with the same first two words. -/
theorem archive001_x_result [Calls] (laws : RationalLaws)
    (duration out : CertificateRational)
    (packed : CertificateRational.exact secondDuration = ok duration)
    (actual : archived_amplitude archive001X duration = ok (.Ok out)) :
    value out = 4503261804423881 / 225179981368524800 ∧
      value out ≠ exactValue (coefficientAt archive001X 0) + (1 / 32) * exactValue (coefficientAt archive001X 1) := by
  have admitted : AdmittedCoefficients archive001X := by
    intro i
    fin_cases i <;> decide +kernel
  have named := (archived_second_amplitude laws archive001X duration out admitted packed actual).2
  rw [named]
  constructor <;> decide +kernel

end
end Navier.Stokes3SignedNormalCapture

/-- info: 'Navier.Stokes3SignedNormalCapture.archived_amplitude_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.archived_amplitude_successful

/-- info: 'Navier.Stokes3SignedNormalCapture.archived_second_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.archived_second_amplitude

/-- info: 'Navier.Stokes3SignedNormalCapture.archive001_x_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3SignedNormalCapture.archive001_x_result
