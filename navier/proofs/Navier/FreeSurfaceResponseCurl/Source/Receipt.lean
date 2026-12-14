import Navier.FreeSurfaceResponseCurl.Captured
import Navier.FreeSurfaceResponseCurl.Source.Funs

/-! The vorticity capture retains both original coordinate words and all six
rows, including the source and stage vertices of both active sectors. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSource
open Navier.FreeSurfaceResponseVerticalEnstrophy (Rows capturedRows receipt_capture)
open free_surface.response.catalogue_observation free_surface.response.vorticity

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def packet (receipt : Receipt) (depth : VorticityDepth) (time : CellLocalTime) : VorticityWords where
  rows := Array.make 3#usize [
    Array.make 2#usize [capturedRows receipt 0 0, capturedRows receipt 0 1],
    Array.make 2#usize [capturedRows receipt 1 0, capturedRows receipt 1 1],
    Array.make 2#usize [capturedRows receipt 2 0, capturedRows receipt 2 1]]
  depth := depth
  time := time

def rows (words : VorticityWords) : Rows :=
  fun mode phase => entry (entry words.rows mode) phase

theorem packet_rows (receipt : Receipt) (depth : VorticityDepth) (time : CellLocalTime) :
    rows (packet receipt depth time) = capturedRows receipt := by
  funext mode phase
  fin_cases mode <;> fin_cases phase <;> rfl

theorem receipt_call (receipt : Receipt) (mode phase stage : Usize)
    (equation : free_surface.response.words.Equation) :
    free_surface.response.words.Receipt.capture receipt mode phase stage equation =
      NavierFreeSurfaceResponseSource.free_surface.response.words.Receipt.capture
        receipt mode phase stage equation := by
  with_unfolding_all rfl

private theorem capture_call (receipt : Receipt) (mode : Fin 3) (phase : Fin 2) :
    capture receipt (Capture.finiteWord mode (by decide)) (Capture.finiteWord phase (by decide)) =
      ok (.Ok (capturedRows receipt mode phase)) := by
  simp only [capture, receipt_call, receipt_capture, bind_tc_ok]

theorem capture_words_eq (receipt : Receipt) (depth : VorticityDepth) (time : CellLocalTime) :
    capture_words receipt depth time = ok (.Ok (packet receipt depth time)) := by
  have c00 := capture_call receipt 0 0
  have c01 := capture_call receipt 0 1
  have c10 := capture_call receipt 1 0
  have c11 := capture_call receipt 1 1
  have c20 := capture_call receipt 2 0
  have c21 := capture_call receipt 2 1
  change capture receipt 0#usize 0#usize = _ at c00
  change capture receipt 0#usize 1#usize = _ at c01
  change capture receipt 1#usize 0#usize = _ at c10
  change capture receipt 1#usize 1#usize = _ at c11
  change capture receipt 2#usize 0#usize = _ at c20
  change capture receipt 2#usize 1#usize = _ at c21
  simp only [capture_words, c00, c01, c10, c11, c20, c21, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem capture_words_original (receipt : Receipt) (depth : VorticityDepth) (time : CellLocalTime)
    (returned : VorticityWords) (actual : capture_words receipt depth time = ok (.Ok returned)) :
    returned.depth = depth ∧ returned.time = time ∧ ∀ mode phase,
      free_surface.response.words.Receipt.capture receipt (Capture.finiteWord mode (by decide))
        (Capture.finiteWord phase (by decide)) 0#usize .Kinematic =
      ok (some (rows returned mode phase)) := by
  rw [capture_words_eq] at actual
  cases actual
  refine ⟨rfl, rfl, fun mode phase => ?_⟩
  rw [packet_rows, receipt_call]
  exact receipt_capture receipt mode phase

end Navier.FreeSurfaceResponseCurl.Source
