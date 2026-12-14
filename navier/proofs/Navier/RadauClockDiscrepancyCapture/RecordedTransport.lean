import Navier.RadauClockDiscrepancyCapture.Arithmetic
import Navier.FreeSurfaceResponseResidualSource.ClockAssembly

/-! The free-surface recorded-clock lane uses the same arithmetic for its
original defect words. Its separate ordering test stays in its own caller. -/

namespace Navier.RadauClockDiscrepancyCapture

open Aeneas Aeneas.Std
open Navier.FreeSurfaceResponseResidualSource
open ClockAssembly (Receipt defectTerms multiplier stageWord)
open ClockTripleTransport (mapCore toError toRow toTerm toTerms)
open ClockWordTransport (mapResult mapSlice)
open NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.clock
  (ONE_BINARY64 THREE_BINARY64)

set_option autoImplicit false

noncomputable section

def recordedDivisor (receipt : Receipt) (stage : Fin 2) : U64 :=
  match receipt.method with
  | .BackwardEuler => 1#u64
  | .RadauIIA => if stage.val = 0 then 3#u64 else 1#u64

theorem recorded_defect_terms (receipt : Receipt) (stage : Fin 2) :
    toTerms (defectTerms receipt stage) =
      (differenceTerms (stageWord receipt stage) receipt.start.bits receipt.duration.bits
        (recordedDivisor receipt stage)).to_slice := by
  have distinct : (3#u64 : U64) ≠ 1#u64 := by decide
  fin_cases stage <;> cases method : receipt.method <;>
    simp [defectTerms, recordedDivisor, multiplier, method, toTerms, toTerm, mapSlice,
      differenceTerms, factorWord, Navier.SourceProofs.Arithmetic.MomentumAssembly.tripleTerm,
      Navier.SourceProofs.Arithmetic.MomentumAssembly.one_bits, ONE_BINARY64, THREE_BINARY64,
      Std.Array.to_slice, Std.Array.make, distinct]

/-- Transport the complete raw evaluation with its original signed term
slots through the existing checked free-surface arithmetic provider. -/
theorem recorded_defect_evaluate (receipt : Receipt) (stage : Fin 2) :
    mapResult (mapCore toRow toError)
      (NavierFreeSurfaceResponseResidualSource.reference.triple.evaluate (defectTerms receipt stage)) =
        NavierArithmeticSource.reference.triple.evaluate
          (differenceTerms (stageWord receipt stage) receipt.start.bits receipt.duration.bits
            (recordedDivisor receipt stage)).to_slice := by
  rw [ClockTripleAssembly.evaluate_call, recorded_defect_terms]

end
end Navier.RadauClockDiscrepancyCapture

/-- info: 'Navier.RadauClockDiscrepancyCapture.recorded_defect_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RadauClockDiscrepancyCapture.recorded_defect_evaluate
