import Navier.ReleaseCallerSource.Types
import Navier.Source.FunsExternal
import Kripke.Funs

/-! Native deposition and measured acceptance retain explicit failure and divergence. -/

namespace NavierReleaseCallerSource

open Aeneas Aeneas.Std Result

class Operations [NavierSource.PublicTypes] where
  deposit : periodic.PeriodicTransport → Slice F64 → hybrid.Particle → Result (alloc.vec.Vec F64)
  check : periodic.PeriodicTransport → F64 → hybrid.MassTolerance → hybrid.State →
    hybrid.Occurrence → Result (core.result.Result hybrid.Acceptance hybrid.HybridError)

def nativeSelectionError : minerva.metis.petri.execution.PetriSelectionError →
    _root_.minerva.metis.petri.execution.PetriSelectionError
  | .Action => .Action
  | .Disabled => .Disabled
  | .Budget => .Budget
  | .Overflow cell => .Overflow cell

def selectionError : _root_.minerva.metis.petri.execution.PetriSelectionError →
    minerva.metis.petri.execution.PetriSelectionError
  | .Action => .Action
  | .Disabled => .Disabled
  | .Budget => .Budget
  | .Overflow cell => .Overflow cell

def nativeSelection {X : Type} :
    core.result.Result (_root_.minerva.metis.petri.execution.PetriFiring X)
      minerva.metis.petri.execution.PetriSelectionError →
    core.result.Result (_root_.minerva.metis.petri.execution.PetriFiring X)
      _root_.minerva.metis.petri.execution.PetriSelectionError
  | .Ok firing => .Ok firing
  | .Err error => .Err (nativeSelectionError error)

def minerva.metis.petri.execution.PetriExecution.prepare {X : Type}
    (owner : _root_.minerva.metis.petri.execution.PetriExecution X) (action : Usize) := do
  let (result, back) ← _root_.minerva.metis.petri.execution.PetriExecution.prepare owner action
  let result : core.result.Result (_root_.minerva.metis.petri.execution.PetriFiring X)
      minerva.metis.petri.execution.PetriSelectionError := match result with
    | .Ok firing => .Ok firing
    | .Err error => .Err (selectionError error)
  ok (result, fun returned => back (nativeSelection returned))

abbrev minerva.metis.petri.execution.PetriFiring.apply {X E T : Type} :=
  _root_.minerva.metis.petri.execution.PetriFiring.apply (X := X) (E := E) (T3 := T)

variable [NavierSource.PublicTypes] [operations : Operations]

def hybrid.release.deposit := operations.deposit

def hybrid.Simulation.check_state := operations.check

abbrev core.f64.F64.to_bits := NavierSource.core.f64.F64.to_bits

end NavierReleaseCallerSource
