import Navier.CompleteWorkSource.Funs
import Navier.CompleteWork.ModeLeaves

/-! Structural refinement of the actual source's four branch cases. Register
values remain variables here, so arithmetic encodings never enter this proof. -/
namespace Navier.CompleteWorkWitness.SourceControl
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

abbrev Polynomial := free_surface.complete_work.TensorPolynomial
abbrev Signed := free_surface.complete_work.arithmetic.Signed
abbrev Reply := core.result.Result Unit free_surface.complete_work.Refusal

def writeOne (out : Polynomial) (a b : Signed) (mode i j time depth : Std.Usize) :
    Result (Reply×Polynomial) := do
  let (reply,updated) ← free_surface.complete_work.paired_witness.test_entry out a b mode i j time depth
  let control ← core.result.Result.Insts.CoreOpsTry.branch reply
  match control with
  | .Continue _ => ok (.Ok (),updated)
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame free_surface.complete_work.Refusal) residual
    ok (error,updated)

def writeTwo (out : Polynomial) (a b : Signed) (mode i j time : Std.Usize) :
    Result (Reply×Polynomial) := do
  let (reply,updated) ← free_surface.complete_work.paired_witness.test_entry out a b mode i j time 0#usize
  let control ← core.result.Result.Insts.CoreOpsTry.branch reply
  match control with
  | .Continue _ => writeOne updated a b mode i j time 2#usize
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame free_surface.complete_work.Refusal) residual
    ok (error,updated)

theorem time_control (out : Polynomial) (test : free_surface.complete_work.paired_witness.LowerTestQ48)
    (mode time : Std.Usize) (i j : Fin 3) :
    free_surface.complete_work.paired_witness.test_time out test mode
      (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j) time=
      (do
        let sector ← Array.index_usize test.modes mode
        let a ← free_surface.complete_work.paired_witness.test_coefficient sector.transverse time
        let b ← free_surface.complete_work.paired_witness.test_coefficient sector.poloidal time
        if (i=2 ∨ j=2) ∧ ¬(i=2 ∧ j=2) then
          writeTwo out a b mode (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j) time
        else writeOne out a b mode (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j) time 1#usize) := by
  fin_cases i <;> fin_cases j <;> rfl

end Navier.CompleteWorkWitness.SourceControl
