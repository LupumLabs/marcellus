import Navier.Channel3.NeighborInverse

/-! Direct contacts with the emitted centered-boundary body. The compact layout
and discriminator are the same source types as the admitted channel codec. -/

open Aeneas Aeneas.Std Result WP
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (CenteredBoundary3 ChannelSide3)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredSelectors

abbrev source := NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary

def side (forward : Bool) : ChannelSide3 := if forward then .Upper else .Lower

def wallResult (component : Axis3) (face : Usize) (forward : Bool) : CenteredBoundary3 :=
  if isNormal component then .NormalCut (side forward) face
  else .ClosedTangentialWall (side forward)

/-- The source's standard trait-default inequality is negation of its actual
derived equality; the pinned library supplies its transparent body. -/
theorem inequality_y (axis : Axis3) :
    core.cmp.PartialEq.ne.trait_default Axis3.Insts.CoreCmpPartialEqAxis3 axis .Y =
      ok (!isNormal axis) := by
  cases axis <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Axis3.Insts.CoreCmpPartialEqAxis3.eq,
    Axis3.read_discriminant, isNormal]

theorem source_out_of_range (grid : ChannelLayout3) (face : Usize) (direction : Axis3)
    (forward : Bool) (outside : grid.faces.val ≤ face.val) :
    source grid face direction forward = ok none := by
  simp only [source, NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary,
    face_out_of_range grid face outside, bind_tc_ok]

/-- This follows the actual successful source branch, including its two
separate face-index calls. No default advector slot is introduced. -/
theorem interior_source (grid : ChannelLayout3) (face neighbor : Usize) (direction : Axis3)
    (forward : Bool) (decoded origin : ChannelFace3) (advectorMinus advectorPlus : Usize)
    (decoded_call : ChannelLayout3.face grid face = ok (some decoded))
    (neighbor_call : ChannelLayout3.component_neighbor grid face direction forward = ok (some neighbor))
    (origin_call : ChannelLayout3.face grid (if forward then face else neighbor) = ok (some origin))
    (minus_call : ChannelLayout3.face_index grid origin.tail direction = ok (some advectorMinus))
    (plus_call : ChannelLayout3.face_index grid origin.head direction = ok (some advectorPlus)) :
    source grid face direction forward = ok (some (.Interior
      (if forward then face else neighbor) (if forward then neighbor else face) advectorMinus advectorPlus)) := by
  cases forward with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at origin_call ⊢
    simp only [source, NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary,
      decoded_call, neighbor_call, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      origin_call, ChannelFace3.impl.tail, ChannelFace3.impl.head, minus_call, plus_call]
  | true =>
    have same : decoded = origin := Option.some.inj (Result.ok.inj
      (decoded_call.symm.trans (by simpa only [↓reduceIte] using origin_call)))
    subst origin
    simp only [source, NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary,
      decoded_call, neighbor_call, bind_tc_ok, ↓reduceIte,
      ChannelFace3.impl.tail, ChannelFace3.impl.head, minus_call, plus_call]

/-- Both source wall branches retain their side tag. The hypotheses are the
actual decoder/coordinate/missing-neighbor contacts and their proved range. -/
theorem terminal_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (decoded : ChannelFace3) (before : Triple) (forward : Bool)
    (decoded_call : ChannelLayout3.face grid face = ok (some decoded))
    (coordinates_call : ChannelLayout3.coordinates grid decoded.tail = ok (some before))
    (range : NeighborGeometry.ComponentRange grid decoded.axis before)
    (missing : NeighborGeometry.Missing grid decoded.axis .Y forward before)
    (neighbor_call : ChannelLayout3.component_neighbor grid face .Y forward = ok none) :
    source grid face .Y forward = ok (some (wallResult decoded.axis face forward)) := by
  obtain ⟨rows, rows_call, rows_value⟩ := row_call_spec grid admitted decoded.axis
  have coordinates_range := NeighborGeometry.coordinates_range grid decoded.axis before range
  obtain ⟨next, next_call, next_value⟩ := successor_spec
    (component before 1) (component grid.shape 1) coordinates_range.2.1
  have expanded : (if isNormal decoded.axis then do
      let count ← Std.Array.index_usize grid.shape 1#usize
      count - 1#usize
    else Std.Array.index_usize grid.shape 1#usize) = ok rows := by
    simpa only [rowCall, equality_y, bind_tc_ok] using rows_call
  have self_inequality : core.cmp.PartialEq.ne.trait_default
      Axis3.Insts.CoreCmpPartialEqAxis3 .Y .Y = ok false := by
    simpa only [isNormal, Bool.not_true] using inequality_y .Y
  simp only [source, NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary,
    decoded_call, neighbor_call, bind_tc_ok, self_inequality,
    Bool.false_eq_true, ↓reduceIte, ChannelFace3.impl.tail, coordinates_call,
    read_component before 1#usize (by simp), UScalar.ofNatCore_val_eq,
    ChannelFace3.impl.axis, equality_y, ChannelLayout3.impl.shape, expanded]
  cases forward with
  | false =>
    have zero : component before 1 = 0#usize := by
      apply UScalar.eq_of_val_eq
      simpa only [NeighborGeometry.Missing, isNormal, Bool.false_eq_true,
        ↓reduceIte, true_and, UScalar.ofNatCore_val_eq] using missing
    simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      wallResult, side, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  | true =>
    have same : next = rows := by
      apply UScalar.eq_of_val_eq
      have boundary : (component before 1).val + 1 = rowCount grid decoded.axis := by
        simpa only [NeighborGeometry.Missing, isNormal, ↓reduceIte, true_and] using missing
      omega
    simp only [next_call, bind_tc_ok, same, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, wallResult, side, ↓reduceIte]
    split <;> rfl

/-- The head Y row is read from the already-proved actual incidence table. -/
theorem head_row_of_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (inside : face.val < grid.faces.val)
    (decoded_call : ChannelLayout3.face grid face = ok (some record)) :
    record.head.val / nx grid % ny grid = record.tail.val / nx grid % ny grid +
      (if isNormal record.axis then 1 else 0) := by
  let slot : FaceTable.Faces grid := ⟨face.val, inside⟩
  have word : FaceTable.wordOfFin grid.faces slot = face := by
    apply UScalar.eq_of_val_eq
    simp only [FaceTable.wordOfFin_val, slot]
  have selected := FaceTable.decoded_eq_of_source grid admitted slot record
    (by simpa only [word] using decoded_call)
  have row := FaceTable.head_row grid admitted slot
  simp only [FaceTable.head, FaceTable.tail, FaceTable.axis, selected] at row
  cases component_value : record.axis <;> simpa only [component_value, isNormal,
    Bool.false_eq_true, ↓reduceIte, add_zero] using row

end Navier.Channel3.CenteredSelectors
