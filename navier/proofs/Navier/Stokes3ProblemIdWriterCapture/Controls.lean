import Navier.Stokes3ProblemIdWriterCapture.Freeze

namespace Navier.Stokes3ProblemIdWriterCapture

open Aeneas Aeneas.Std Result
open NavierStokes3ProblemIdWriterCapture.cartesian.stokes3.certificate (checked_problem_freeze)
open NavierStokes3ProblemIdWriterCapture.cartesian.stokes3.certificate.identity (Encoder ProblemId)
open Navier.Stokes3ProblemIdCapture (idValues)

set_option autoImplicit false
set_option maxRecDepth 8192

private def dirty : Encoder 1024#usize := ⟨Array.repeat 1024#usize 173#u8, 1#usize⟩

/-- Even if the encoder's unused tail is nonzero, the frozen buffer contains
only the written prefix followed by fresh zeros. -/
theorem freeze_dirty_tail : ∃ id, checked_problem_freeze dirty = ok id ∧ id.len = 1#usize ∧
    id.bytes.val = [173#u8] ++ List.replicate 1023 0#u8 ∧ idValues id = [173] := by
  obtain ⟨id, actual, kept, bytes⟩ := new_returns dirty (by decide)
  have retained : encoderPrefix dirty = [173#u8] := by decide +kernel
  have pad : (1024#usize).val - dirty.len.val = 1023 := by decide
  refine ⟨id, actual, kept, ?_, ?_⟩
  · simpa only [retained, pad] using bytes
  · unfold idValues
    rw [frozen_prefix dirty actual, retained]
    rfl

private def oversized : Encoder 1024#usize := ⟨Array.repeat 1024#usize 0#u8, 1025#usize⟩

theorem freeze_over_capacity_rejected : checked_problem_freeze oversized = fail .panic :=
  new_rejects_invalid_length oversized (by decide)

end Navier.Stokes3ProblemIdWriterCapture

/-- info: 'Navier.Stokes3ProblemIdWriterCapture.freeze_dirty_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ProblemIdWriterCapture.freeze_dirty_tail
