import Navier.Verification.GuardedRunExecution.LoopSupport
import Navier.Verification.GuardedRunSlabInputs

/-! A sufficient finite-batch admission contract. It asks about only the active
suffix that initial fuel could reach. An early Ready/refusal may bypass some of
these positions; the direct done-step loop theorem needs no tail admission. -/
namespace Navier.Verification.GuardedRunExecution

open Aeneas Aeneas.Std Result
open NavierEpisodeProducerSource
open hybrid hybrid.program hybrid.reference_episode hybrid.reference_episode.guarded
open hybrid.reference_episode.guarded.run
open reference.operations reference.transport.periodic.audit.polygon
open Navier.SourceProofs.Arithmetic
open Navier.Verification.GuardedRunReplacementTotality (SlabsValid)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A position is admitted only while it is in range and initial retained fuel
could reach its charge. No premise is imposed after certain fuel exhaustion. -/
def FuelReachableInputs (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (origin : Frame) : Prop :=
  ∀ index slabs, origin.instruction.val ≤ index.val → index.val < count.val →
    index.val - origin.instruction.val < origin.fuel.remaining.val →
    Array.index_usize instructions index = ok (.ReplaceAnalysis slabs) → SlabsValid slabs

theorem fuel_reachable_inputs_ended (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (origin : Frame) (ended : count.val ≤ origin.instruction.val) :
    FuelReachableInputs instructions count origin := by
  intro index slabs lower active credit selected
  omega

theorem fuel_reachable_inputs_zero (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (origin : Frame) (empty : origin.fuel.remaining = 0#usize) :
    FuelReachableInputs instructions count origin := by
  intro index slabs lower active credit selected
  have zero : origin.fuel.remaining.val = 0 := by rw [empty]; rfl
  omega

theorem reached_inputs_of_fuel_reachable (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (origin frame : Frame)
    (inputs : FuelReachableInputs instructions count origin)
    (lower : origin.instruction.val ≤ frame.instruction.val)
    (retained : frame.fuel.remaining.val + (frame.instruction.val - origin.instruction.val) =
      origin.fuel.remaining.val) :
    ReachedReplacementInputs instructions count frame := by
  intro slabs after active charged selected
  have debit := Navier.Verification.GuardedRun.charge_accounting frame.fuel after true charged
  simp only [↓reduceIte] at debit
  exact inputs frame.instruction slabs lower active (by omega) selected

/-- A stronger whole-active-array contract also suffices, but is not required. -/
theorem fuel_reachable_inputs_of_all_active (instructions : Array GuardedRunInstruction 256#usize)
    (count : Std.Usize) (origin : Frame)
    (admitted : ∀ index slabs, index.val < count.val →
      Array.index_usize instructions index = ok (.ReplaceAnalysis slabs) → SlabsValid slabs) :
    FuelReachableInputs instructions count origin := by
  intro index slabs lower active credit selected
  exact admitted index slabs active selected

/-- These are exactly the actual-constructor premises of the existing source
slab admission theorem; the constructor itself does not validate its inputs. -/
def ConstructedSlabs (slabs : Slice PolygonSlab) : Prop :=
  ∀ index (inside : index < slabs.val.length),
    ∃ duration endpoint,
      NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonSlab.new
        duration endpoint = ok (slabs.val[index]'inside) ∧
      Duration.Valid duration ∧ PeriodicReference.ValidValues endpoint.val

theorem fuel_reachable_inputs_of_actual_constructors
    (instructions : Array GuardedRunInstruction 256#usize) (count : Std.Usize) (origin : Frame)
    (constructed : ∀ index slabs, origin.instruction.val ≤ index.val → index.val < count.val →
      index.val - origin.instruction.val < origin.fuel.remaining.val →
      Array.index_usize instructions index = ok (.ReplaceAnalysis slabs) → ConstructedSlabs slabs) :
    FuelReachableInputs instructions count origin := by
  intro index slabs lower active credit selected
  exact Navier.Verification.GuardedRunSlabInputs.slice_valid_of_actual_constructors slabs
    (constructed index slabs lower active credit selected)

end Navier.Verification.GuardedRunExecution
