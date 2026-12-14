import Navier.Evolution.Execution
import Navier.Release.Gate
import Navier.Endpoint.Cost

/-! Gate widths survive every ordinary owner transition and bounded sequence return. -/

namespace Navier.SourceProofs.Evolution

open Aeneas Aeneas.Std Result NavierSource
open NavierEvolutionSource.hybrid.evolution
open Navier.ReleasePreparation (Aligned)

variable [PublicTypes] [PublicOperations] [NavierReleaseCallerSource.Operations]

theorem apply_aligned (source target : Owner) (request : Request) (decision : Decision)
    (actual : Owner.apply source request = ok (decision, target))
    (aligned : Aligned source.simulation.gate) : Aligned target.simulation.gate := by
  cases request with
  | Delay horizon limit =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.horizon.Horizon.value, bind_tc_ok,
      NavierEvolutionSource.hybrid.Simulation.advance_until_audited] at actual
    cases called : NavierEndpointCallerSource.hybrid.Simulation.advance_until_audited
        source.simulation horizon limit source.rhs source.endpoint <;>
      simp! only [called, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i called_value
    rcases called_value with ⟨result, simulation, rhs, endpoint⟩
    cases result with
    | Ok receipt =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      have gate := (EndpointCost.committed_success _ _ _ _ _ _ _ _ _ called).2.2.1
      simpa only [gate] using aligned
    | Err error =>
      simp! only [Result.ok.injEq, Prod.mk.injEq] at actual
      obtain ⟨rfl, rfl⟩ := actual
      have gate := (EndpointCost.committed_refusal _ _ _ _ _ _ _ _ _ called).2.1
      simpa only [gate] using aligned
  | Release =>
    unfold Owner.apply at actual
    simp! only [NavierEvolutionSource.hybrid.audit.Simulation.release_audited] at actual
    cases called : NavierReleaseCallerSource.hybrid.audit.Simulation.release_audited source.simulation source.release <;>
      simp! only [called, bind_tc_ok, bind_tc_fail, bind_tc_div, reduceCtorEq] at actual
    rename_i called_value
    rcases called_value with ⟨result, simulation, release⟩
    have preserved := ReleaseGate.committed_preserves source.simulation simulation aligned _ _ result called
    cases result <;> simp! only [Result.ok.injEq, Prod.mk.injEq] at actual <;>
      obtain ⟨rfl, rfl⟩ := actual <;> exact preserved

theorem path_aligned {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before after : Cursor C} {word : List Receipt}
    (path : (system cancel source).Path word before after) (aligned : Aligned before.1.simulation.gate) :
    Aligned after.1.simulation.gate := by
  induction path with
  | nil => exact aligned
  | cons step rest ih =>
    obtain ⟨committed⟩ := body_returned cancel source _ _ step.1
    exact ih (apply_aligned _ _ _ _ committed.called aligned)

theorem Run.aligned {cancel : core.ops.function.FnMut C Unit Bool} {source : alloc.vec.Vec Request}
    {before : Cursor C} {returned : Returned} (history : Run cancel source before returned)
    (aligned : Aligned before.1.simulation.gate) : Aligned returned.1.simulation.gate := by
  induction history with
  | stopped actual =>
    obtain ⟨stop⟩ := body_returned cancel source _ _ actual
    cases stop with
    | idle termination ordinary => exact aligned
    | refused request error target credit indexed called charged =>
      exact apply_aligned _ _ _ _ called aligned
  | continued actual rest ih =>
    obtain ⟨step⟩ := body_returned cancel source _ _ actual
    exact ih (apply_aligned _ _ _ _ step.called aligned)

theorem execute_aligned [ProgramOperations]
    {cancel : core.ops.function.FnMut C Unit Bool} {sequence : Sequence} {source : Owner} {cancelled : C}
    (aligned : Aligned source.simulation.gate) (returned : Dispatch)
    (actual : Sequence.execute cancel sequence source cancelled = ok returned) :
    Aligned returned.owner.simulation.gate := by
  rcases execute_returned returned actual with ⟨error, _, same⟩ | ⟨_, value, ⟨history⟩, same⟩
  · rw [same]
    exact aligned
  · rw [same]
    exact history.aligned aligned

end Navier.SourceProofs.Evolution

/-- info: 'Navier.SourceProofs.Evolution.apply_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.apply_aligned

/-- info: 'Navier.SourceProofs.Evolution.path_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.path_aligned

/-- info: 'Navier.SourceProofs.Evolution.Run.aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.Run.aligned

/-- info: 'Navier.SourceProofs.Evolution.execute_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Evolution.execute_aligned
