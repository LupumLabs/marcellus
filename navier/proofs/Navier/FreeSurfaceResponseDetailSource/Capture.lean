import Navier.FreeSurfaceResponseDetailSource.WordPartition
import Navier.FreeSurfaceResponseDetailSource.Commit
import Navier.FreeSurfaceResponseSource.Capture

/-! Original receipt words and independent cumulative sector masks. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseDetailSource

namespace Navier.FreeSurfaceResponseDetailSource.Capture

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response
open ArrayFacts WordPartition
namespace Original
export Navier.FreeSurfaceResponseSource.Capture
  (finiteWord captured receipt_call phaseBits loadBits arrayAt read_array descriptor)
end Original

/-- The unmodified captured equation has the accepted original-word meaning. -/
theorem original_capture (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    words.Receipt.capture receipt (Original.finiteWord mode (by decide))
      (Original.finiteWord phase (by decide)) 0#usize words.Equation.Kinematic =
      ok (some (Original.captured receipt mode phase 0#usize words.Equation.Kinematic)) := by
  have same : words.Receipt.capture receipt (Original.finiteWord mode (by decide))
      (Original.finiteWord phase (by decide)) 0#usize words.Equation.Kinematic =
      NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture receipt
        (Original.finiteWord mode (by decide)) (Original.finiteWord phase (by decide))
        0#usize words.Equation.Kinematic := by
    unfold words.Receipt.capture
      NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture
    delta MODES WAVES NavierFreeSurfaceResponseSource.free_surface.response.MODES
      NavierFreeSurfaceResponseSource.free_surface.response.WAVES
    rfl
  rw [same]
  apply Original.receipt_call
  · cases receipt.method <;> decide
  · trivial

def admitted (transfer : detail.DetailTransfer) : Prop :=
  transfer.previous.operator.order.poloidal.val ≤ 8 ∧
  transfer.previous.operator.order.transverse.val ≤ 8 ∧
  transfer.source_surviving.poloidal.val ≤ 8 ∧ transfer.source_surviving.transverse.val ≤ 8 ∧
  transfer.source_operator.order.poloidal.val ≤ 8 ∧ transfer.source_operator.order.transverse.val ≤ 8 ∧
  transfer.target.order.poloidal.val ≤ 8 ∧ transfer.target.order.transverse.val ≤ 8

def endpointMode (transfer : detail.DetailTransfer) (mode : Fin 3) : ModeCoefficients :=
  entry (Commit.endpoint transfer.previous) mode

private theorem captured_stage_count (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    (Original.captured receipt mode phase 0#usize words.Equation.Kinematic).temporal.stages =
      Commit.stageWord receipt.method := by
  cases method : receipt.method <;>
    simp only [Original.captured, Original.descriptor, method,
      NavierFreeSurfaceResponseSource.free_surface.response.words.Method.descriptor,
      eval_global, Commit.stageWord]
  all_goals rw [method]

private theorem captured_poloidal_endpoint (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    Array.index_usize (Original.captured receipt mode phase 0#usize words.Equation.Kinematic).stage_poloidal
      (Commit.endpointWord receipt.method) =
      ok (Original.phaseBits (entry (Commit.endpoint receipt) mode).poloidal phase) := by
  cases method : receipt.method <;>
    simp only [Original.captured, method, Commit.endpointWord,
      Commit.endpoint, Commit.endpointIndex]
  all_goals rfl

private theorem captured_transverse_endpoint (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    Array.index_usize (Original.captured receipt mode phase 0#usize words.Equation.Kinematic).stage_transverse
      (Commit.endpointWord receipt.method) =
      ok (Original.phaseBits (entry (Commit.endpoint receipt) mode).transverse phase) := by
  cases method : receipt.method <;>
    simp only [Original.captured, method, Commit.endpointWord,
      Commit.endpoint, Commit.endpointIndex]
  all_goals rfl

private theorem captured_height_endpoint (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    Array.index_usize (Original.captured receipt mode phase 0#usize words.Equation.Kinematic).stage_height
      (Commit.endpointWord receipt.method) =
      ok (entry (entry (Commit.endpoint receipt) mode).height phase).bits := by
  cases method : receipt.method <;>
    simp only [Original.captured, method, Commit.endpointWord,
      Commit.endpoint, Commit.endpointIndex]
  all_goals rfl

private theorem captured_order_poloidal (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    Array.index_usize (Original.captured receipt mode phase 0#usize words.Equation.Kinematic).order 0#usize =
      ok receipt.operator.order.poloidal := by
  rw [entry_call _ _ (by decide)]
  rfl

private theorem captured_order_transverse (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    Array.index_usize (Original.captured receipt mode phase 0#usize words.Equation.Kinematic).order 1#usize =
      ok receipt.operator.order.transverse := by
  rw [entry_call _ _ (by decide)]
  rfl

def sourcePoloidal (transfer : detail.DetailTransfer) (mode : Fin 3) (phase : Fin 2) : Words :=
  retained (Original.phaseBits (endpointMode transfer mode).poloidal phase)
    transfer.previous.operator.order.poloidal transfer.source_surviving.poloidal

def sourceTransverse (transfer : detail.DetailTransfer) (mode : Fin 3) (phase : Fin 2) : Words :=
  retained (Original.phaseBits (endpointMode transfer mode).transverse phase)
    transfer.previous.operator.order.transverse transfer.source_surviving.transverse

def packet (transfer : detail.DetailTransfer) (mode : Fin 3) (phase : Fin 2) : detail.DetailTransferWords where
  previous := Original.captured transfer.previous mode phase 0#usize words.Equation.Kinematic
  target_order := Array.make 2#usize [transfer.target.order.poloidal, transfer.target.order.transverse]
  source_order := Array.make 2#usize [transfer.source_operator.order.poloidal, transfer.source_operator.order.transverse]
  source_surviving := Array.make 2#usize [transfer.source_surviving.poloidal, transfer.source_surviving.transverse]
  target_surviving := Array.make 2#usize [transfer.target_surviving.poloidal, transfer.target_surviving.transverse]
  endpoint_time := transfer.time.bits
  steps := transfer.steps
  retained_poloidal := retained (sourcePoloidal transfer mode phase)
    transfer.source_operator.order.poloidal transfer.target.order.poloidal
  discarded_poloidal := discarded (sourcePoloidal transfer mode phase)
    transfer.source_operator.order.poloidal transfer.target.order.poloidal
  retained_transverse := retained (sourceTransverse transfer mode phase)
    transfer.source_operator.order.transverse transfer.target.order.transverse
  discarded_transverse := discarded (sourceTransverse transfer mode phase)
    transfer.source_operator.order.transverse transfer.target.order.transverse
  retained_height := (entry (endpointMode transfer mode).height phase).bits

theorem capture_call (transfer : detail.DetailTransfer) (mode : Fin 3) (phase : Fin 2)
    (counts : admitted transfer) :
    detail.DetailTransfer.capture transfer (Original.finiteWord mode (by decide))
      (Original.finiteWord phase (by decide)) = ok (some (packet transfer mode phase)) := by
  rcases counts with ⟨oldP, oldT, survivingP, survivingT, sourceP, sourceT, targetP, targetT⟩
  unfold detail.DetailTransfer.capture
  rw [original_capture, bind_tc_ok]
  dsimp only
  rw [captured_stage_count, Commit.endpoint_sub, bind_tc_ok,
    captured_poloidal_endpoint, bind_tc_ok, captured_order_poloidal, bind_tc_ok,
    WordPartition.split_call _ _ _ oldP survivingP, bind_tc_ok]
  dsimp only
  rw [
    captured_transverse_endpoint, bind_tc_ok, captured_order_transverse, bind_tc_ok,
    WordPartition.split_call _ _ _ oldT survivingT, bind_tc_ok]
  dsimp only
  rw [WordPartition.split_call _ _ _ sourceP targetP, bind_tc_ok]
  dsimp only
  rw [WordPartition.split_call _ _ _ sourceT targetT, bind_tc_ok]
  dsimp only
  simp only [core.f64.F64.to_bits, bind_tc_ok, captured_height_endpoint]
  rfl

theorem original_history (transfer : detail.DetailTransfer) (mode : Fin 3) (phase : Fin 2) :
    (packet transfer mode phase).previous.start = transfer.previous.start.bits ∧
      (packet transfer mode phase).previous.duration = transfer.previous.duration.bits ∧
      (packet transfer mode phase).previous.«parameters» = transfer.previous.operator.«parameters».bits ∧
      (packet transfer mode phase).previous.original_load =
        Array.make 2#usize [Original.loadBits (Original.arrayAt transfer.previous.start_load mode),
          Original.loadBits (Original.arrayAt transfer.previous.end_load mode)] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem copied_clock_steps_height (transfer : detail.DetailTransfer) (mode : Fin 3) (phase : Fin 2) :
    (packet transfer mode phase).endpoint_time = transfer.time.bits ∧
      (packet transfer mode phase).steps = transfer.steps ∧
      (packet transfer mode phase).retained_height =
        (entry (endpointMode transfer mode).height phase).bits := ⟨rfl, rfl, rfl⟩

end Navier.FreeSurfaceResponseDetailSource.Capture
