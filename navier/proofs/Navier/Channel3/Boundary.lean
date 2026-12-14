import Navier.Channel3.FaceTable

/-! Separate lower/upper source wall queries, including coincident walls in
ny=1 tangential and ny=2 normal rows. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Channel3

def isNormal : Axis3 → Bool
  | .Y => true | _ => false

theorem equality_y (axis : Axis3) : Axis3.Insts.CoreCmpPartialEqAxis3.eq axis .Y = ok (isNormal axis) := by
  cases axis <;> exact SourceBridge.equality_contact _ _

def rowCount (grid : ChannelLayout3) (axis : Axis3) : Nat :=
  if isNormal axis then ny grid - 1 else ny grid

/-- Exactly the row-count subexpression of the emitted neighbor/wall bodies. -/
def rowCall (grid : ChannelLayout3) (axis : Axis3) : Result Usize := do
  let normal ← Axis3.Insts.CoreCmpPartialEqAxis3.eq axis .Y
  if normal then do
    let count ← Std.Array.index_usize grid.shape 1#usize
    count - 1#usize
  else Std.Array.index_usize grid.shape 1#usize

theorem row_call_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (axis : Axis3) :
    ∃ rows : Usize, rowCall grid axis = ok rows ∧ rows.val = rowCount grid axis := by
  obtain ⟨rows, call, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := component grid.shape 1) (y := 1#usize)
      (by change (1 : Nat) ≤ ny grid; exact admitted.ny_min))
  cases axis with
  | X => exact ⟨component grid.shape 1, by simp only [rowCall, equality_y, isNormal,
      bind_tc_ok, Bool.false_eq_true, ↓reduceIte, read_component grid.shape 1#usize (by simp), UScalar.ofNatCore_val_eq], rfl⟩
  | Y => exact ⟨rows, by simp only [rowCall, equality_y, isNormal, bind_tc_ok,
      ↓reduceIte, read_component grid.shape 1#usize (by simp), UScalar.ofNatCore_val_eq, call],
      by simpa only [rowCount, isNormal, ↓reduceIte, ny, UScalar.ofNatCore_val_eq] using value.1⟩
  | Z => exact ⟨component grid.shape 1, by simp only [rowCall, equality_y, isNormal,
      bind_tc_ok, Bool.false_eq_true, ↓reduceIte, read_component grid.shape 1#usize (by simp), UScalar.ofNatCore_val_eq], rfl⟩

def wallFormula (grid : ChannelLayout3) (decoded : ChannelFace3) (lower : Bool) : Option WallCoefficient3 :=
  if (if lower then decoded.tail.val / nx grid % ny grid = 0
      else decoded.tail.val / nx grid % ny grid + 1 = rowCount grid decoded.axis) then
    some (if isNormal decoded.axis then .One else .Two)
  else none

/-- Every queried wall result equals the exact row/coefficient formula; lower
and upper are independent inputs, not a merged 'at either boundary' flag. -/
theorem wall_spec (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : FaceTable.Faces grid) (lower : Bool) :
    ChannelLayout3.wall grid (FaceTable.wordOfFin grid.faces face) lower =
      ok (wallFormula grid (FaceTable.decoded grid admitted face) lower) := by
  let decoded := FaceTable.decoded grid admitted face
  have face_call := FaceTable.decoded_source grid admitted face
  obtain ⟨c, coord_call, _, cy, _, range⟩ := coordinates_spec grid admitted decoded.tail
    (FaceTable.decoded_bounds grid admitted face).tail_bound
  obtain ⟨rows, rows_call, rv⟩ := row_call_spec grid admitted decoded.axis
  obtain ⟨next, inc_call, nv⟩ := successor_spec (component c 1) (component grid.shape 1) range.2.1
  have rows_expanded : (if isNormal decoded.axis then do
      let count ← Std.Array.index_usize grid.shape 1#usize
      count - 1#usize
    else Std.Array.index_usize grid.shape 1#usize) = ok rows := by
    simpa only [rowCall, equality_y, bind_tc_ok] using rows_call
  change ChannelLayout3.wall grid (FaceTable.wordOfFin grid.faces face) lower = ok (wallFormula grid decoded lower)
  dsimp only [decoded] at coord_call cy range rows_call rv inc_call nv rows_expanded ⊢
  simp only [ChannelLayout3.wall, face_call, coord_call, bind_tc_ok,
    read_component c 1#usize (by simp), equality_y, rows_expanded,
    UScalar.ofNatCore_val_eq]
  cases lower <;> simp only [wallFormula, Bool.false_eq_true, ↓reduceIte,
    inc_call, bind_tc_ok, UScalar.eq_equiv, UScalar.ofNatCore_val_eq, nv, cy, rv]
  all_goals split_ifs <;> rfl

/-- A missing face is refused before any wall-row arithmetic. -/
theorem wall_out_of_range (grid : ChannelLayout3) (face : Usize) (lower : Bool)
    (outside : grid.faces.val ≤ face.val) : ChannelLayout3.wall grid face lower = ok none := by
  simp only [ChannelLayout3.wall, face_out_of_range grid face outside, bind_tc_ok]

end Navier.Channel3
