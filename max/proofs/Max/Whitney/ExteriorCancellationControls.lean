import Max.Generated.ExteriorCancellationSource

/-! Exact verdicts on the captured admission and cancellation entry points. -/

namespace Max.ExteriorCancellationControls

open Aeneas Aeneas.Std Result
open MaxExteriorCancellationSource.exterior_cancellation

set_option autoImplicit false

private def one {α : Type} (a : α) : Slice α :=
  ⟨[a], by simp only [Usize.max]; scalar_tac⟩

private def two {α : Type} (a b : α) : Slice α :=
  ⟨[a, b], by simp only [Usize.max]; scalar_tac⟩

private def three {α : Type} (a b c : α) : Slice α :=
  ⟨[a, b, c], by simp only [Usize.max]; scalar_tac⟩

private def entries (singular : Bool) : Slice ExteriorStencilTerm :=
  if singular then one ⟨0#usize, 8#i32⟩
  else three ⟨0#usize, 8#i32⟩ ⟨1#usize, (-1)#i32⟩ ⟨1#usize, 1#i32⟩

private def run (singular retainSeam : Bool) (factor : Slice ExteriorFactorTerm) :
    Result (core.result.Result Unit ExteriorCancellationError) := do
  let rows : Slice ExteriorDefectRow :=
    if singular then two ⟨.Vertex 0#usize, 1#usize⟩ ⟨.Seam 0#usize 1#usize, 1#usize⟩
    else two ⟨.Vertex 0#usize, 2#usize⟩ ⟨.Seam 0#usize 1#usize, 3#usize⟩
  let admitted ← ExteriorCancellationModel.new 2#usize 8#u32 (two true retainSeam) rows
    (entries singular) (one ⟨0#usize, 4#i32⟩)
  match admitted with
  | .Err _ => .fail .panic
  | .Ok model => model.verify_cancellation ⟨2#u32, factor⟩

private def verdict (result : Result (core.result.Result Unit ExteriorCancellationError)) :
    String :=
  match result with
  | .ok (.Ok ()) => "accepted"
  | .ok (.Err .IdentityMismatch) => "identity mismatch"
  | .ok (.Err (.OutsideRegion _)) => "outside region"
  | _ => "unexpected"

private def localFactor : Slice ExteriorFactorTerm := one ⟨0#usize, 1#i32⟩
private def fullFactor : Slice ExteriorFactorTerm := two ⟨0#usize, 1#i32⟩ ⟨1#usize, 1#i32⟩

/-- info: ("accepted", "identity mismatch", "outside region", "accepted") -/
#guard_msgs in
#eval (verdict (run true false localFactor), verdict (run false false localFactor),
  verdict (run false false fullFactor), verdict (run false true fullFactor))

end Max.ExteriorCancellationControls
