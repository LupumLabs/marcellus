import Max.Geometry.RotationPolygonWordsBase

/-! Exact execution controls for the captured rotation and reset checker. -/

namespace Max.RotationPolygonControls

open Aeneas Aeneas.Std
open MaxRotationPolygonSource.rotation_polygon

set_option autoImplicit false

private def three {α : Type} (a b c : α) : Slice α :=
  ⟨[a, b, c], by simp only [Usize.max]; scalar_tac⟩

private def word (n : U32) : words.PolygonWord :=
  ⟨Std.Array.make 10#usize (n :: List.replicate 9 0#u32)⟩

private def integer (n : U32) (negative : Bool := false) : PolygonInteger :=
  ⟨negative, word n⟩

private def vertex (x y : PolygonInteger) (denominator : U32) : PolygonVertex :=
  ⟨x, y, word denominator⟩

private def row (denominator a b c : U32) : PolygonRotationRow :=
  ⟨word denominator, 3#u8, Std.Array.make 3#usize
    [⟨0#usize, integer a⟩, ⟨1#usize, integer b⟩, ⟨2#usize, integer c⟩]⟩

private def triangle : PolygonWitness where
  precision := 1#u8
  vertices := three
    (vertex (integer 1#u32) (integer 0#u32) 4#u32)
    (vertex (integer 33#u32 true) (integer 56#u32) 260#u32)
    (vertex (integer 33#u32 true) (integer 56#u32 true) 260#u32)
  rotation := three
    (row 28#u32 15#u32 0#u32 13#u32)
    (row 28#u32 13#u32 15#u32 0#u32)
    (row 140#u32 1#u32 65#u32 74#u32)

private def triangleLimits : PolygonLimits := ⟨1#u8, 3#usize, 1#u8, 1#u8⟩

private def triangleRegistration : PolygonRegistration where
  precision := 1#u8
  rotation := ⟨Std.Array.make 9#usize
    [3#i64, (-4)#i64, 0#i64, 4#i64, 3#i64, 0#i64, 0#i64, 0#i64, 10#i64], 10#u64⟩
  reset := ⟨Std.Array.make 9#usize
    [0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 0#i64, 1#i64, 0#i64, 4#i64], 4#u64⟩
  metric := ⟨Std.Array.make 9#usize
    [1#i64, 0#i64, 0#i64, 0#i64, 1#i64, 0#i64, 0#i64, 0#i64, 1#i64], 1#u64⟩

private def triangleAccepted : Bool :=
  match RotationResetPolygon.register triangleRegistration triangleLimits with
  | .ok (.Ok checker) =>
    match checker.verify triangle with
    | .ok (.Ok ()) => true
    | _ => false
  | _ => false

private def wrongMetricRejected : Bool :=
  let metric : PolygonMatrix := ⟨Std.Array.make 9#usize
    [1#i64, 0#i64, 0#i64, 0#i64, 1#i64, 0#i64, 0#i64, 0#i64, 2#i64], 1#u64⟩
  match RotationResetPolygon.register { triangleRegistration with metric } triangleLimits with
  | .ok (.Err .Metric) => true
  | _ => false

#guard triangleAccepted
#guard wrongMetricRejected

private def compiledGrid (grid : Slice (I64 × I64)) (denominator : U64) (limits : PolygonLimits) :
    Result (core.result.Result compiler.CompiledPolygonWitness compiler.PolygonCompileError) := do
  let registration ← RotationResetPolygon.register triangleRegistration limits
  match registration with
  | .Ok checker =>
    let directory ← compiler.encode_grid grid denominator
    compiler.compile_on_hull checker grid directory (three 2#usize 0#usize 1#usize)
  | .Err _ => .fail .panic

private def compiledTriangleUsesSharedDenominators : Bool :=
  match compiledGrid (three (65#i64, 0#i64) ((-33)#i64, 56#i64) ((-33)#i64, (-56)#i64))
      260#u64 triangleLimits with
  | .ok (.Ok out) =>
    (out.rotation.val.map fun row => (row.term_count.val, RotationPolygonWords.wordValue row.denominator)) ==
      [(2, 980), (2, 980), (3, 109760)]
  | _ => false

private def lateOutsideHullRejected : Bool :=
  match compiledGrid (three ((-1)#i64, 1#i64) ((-1)#i64, (-1)#i64) (4#i64, 0#i64))
      16#u64 triangleLimits with
  | .ok (.Err (.OutsideHull i)) => i.val == 2
  | _ => false

#guard compiledTriangleUsesSharedDenominators
#guard lateOutsideHullRejected

end Max.RotationPolygonControls
