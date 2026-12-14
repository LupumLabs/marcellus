import Navier.Channel3.CenteredIncidence

/-! Computable coordinate denotation of the actual typed selector. This view
is proved from source calls; it does not evaluate a host-width-specific Usize
implementation or supply selector results as fixture premises. -/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (ChannelSide3)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredCoordinates

open FaceTable NeighborGeometry CenteredSelectors CenteredIncidence

def pack (grid : ChannelLayout3) (component : Axis3) (point : Point) : Nat :=
  match component with
  | .X => encodePoint grid point
  | .Y => grid.cells.val + point.x + nx grid * (point.y + (ny grid - 1) * point.z)
  | .Z => grid.cells.val + grid.normal_faces.val + encodePoint grid point

theorem pack_at_face (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) :
    pack grid (axis grid admitted face) (pointAt grid (tail grid admitted face).val) = face.val := by
  have indexed := face_index_of_face grid admitted (wordOfFin grid.faces face)
    (by simpa only [wordOfFin_val] using face.isLt) (decoded grid admitted face) (decoded_source grid admitted face)
  have bounds := decoded_bounds grid admitted face
  cases component : axis grid admitted face with
  | X =>
    have called := face_index_x grid admitted (decoded grid admitted face).tail bounds.tail_bound
    rw [show (decoded grid admitted face).axis = .X from component, called] at indexed
    have same := congrArg UScalar.val (Option.some.inj (Result.ok.inj indexed))
    simpa only [pack, component, encode_pointAt, wordOfFin_val, tail] using same
  | Y =>
    obtain ⟨word, called, value, _, _⟩ := face_index_y_interior grid admitted
      (decoded grid admitted face).tail bounds.tail_bound (by have := bounds.normal_row component; omega)
    rw [show (decoded grid admitted face).axis = .Y from component, called] at indexed
    have same := congrArg UScalar.val (Option.some.inj (Result.ok.inj indexed))
    simp only [pack, pointAt, tail]
    rw [← value]
    simpa only [wordOfFin_val] using same
  | Z =>
    obtain ⟨word, called, value, _⟩ := face_index_z grid admitted (decoded grid admitted face).tail bounds.tail_bound
    rw [show (decoded grid admitted face).axis = .Z from component, called] at indexed
    have same := congrArg UScalar.val (Option.some.inj (Result.ok.inj indexed))
    simp only [pack, encode_pointAt, tail]
    rw [← value]
    simpa only [wordOfFin_val] using same

def retreat (grid : ChannelLayout3) (direction : Axis3) (point : Point) : Point :=
  match direction with
  | .X => ⟨periodicDigit (nx grid) point.x false, point.y, point.z⟩
  | .Y => ⟨point.x, point.y - 1, point.z⟩
  | .Z => ⟨point.x, point.y, periodicDigit (nz grid) point.z false⟩

theorem retreat_advance (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (direction : Axis3) (point : Point) (bounds : PointBounds grid point) :
    retreat grid direction (advance grid direction point) = point := by
  cases direction with
  | X => exact Point.ext (by simpa only [Bool.not_true, retreat, advance] using
      (periodic_digit_reverse (nx grid) point.x (by have := admitted.nx_min; omega) bounds.1 true)) rfl rfl
  | Y => exact Point.ext rfl (Nat.add_sub_cancel point.y 1) rfl
  | Z => exact Point.ext rfl rfl (by simpa only [Bool.not_true, retreat, advance] using
      (periodic_digit_reverse (nz grid) point.z (by have := admitted.nz_min; omega) bounds.2.2 true))

def sideCode : ChannelSide3 → Bool
  | .Lower => false
  | .Upper => true

theorem sideCode_injective : Function.Injective sideCode := by
  intro first second same
  cases first <;> cases second <;> cases same <;> rfl

theorem side_code (forward : Bool) : sideCode (side forward) = forward := by cases forward <;> rfl

inductive Datum where
  | interior : Nat → Nat → Nat → Nat → Datum
  | normalCut : Bool → Nat → Datum
  | closedWall : Bool → Datum
  deriving DecidableEq

def datum (grid : ChannelLayout3) : Boundary grid → Datum
  | .interior minus plus first second => .interior minus.val plus.val first.val second.val
  | .normalCut tag face => .normalCut (sideCode tag) face.val
  | .closedWall tag => .closedWall (sideCode tag)

theorem datum_injective (grid : ChannelLayout3) : Function.Injective (datum grid) := by
  intro first second same
  cases first with
  | interior a b c d =>
    cases second with
    | interior e f g h =>
      obtain ⟨a', b', c', d'⟩ := Datum.interior.inj same
      cases Fin.ext a'; cases Fin.ext b'; cases Fin.ext c'; cases Fin.ext d'; rfl
    | normalCut tag face => cases same
    | closedWall tag => cases same
  | normalCut tag face =>
    cases second with
    | interior a b c d => cases same
    | normalCut other target =>
      obtain ⟨tags, faces⟩ := Datum.normalCut.inj same
      cases sideCode_injective tags; cases Fin.ext faces; rfl
    | closedWall other => cases same
  | closedWall tag =>
    cases second with
    | interior a b c d => cases same
    | normalCut other target => cases same
    | closedWall other => cases sideCode_injective (Datum.closedWall.inj same); rfl

def terminal (grid : ChannelLayout3) (component direction : Axis3) (forward : Bool) (point : Point) : Prop :=
  isNormal direction = true ∧ if forward then point.y + 1 = rowCount grid component else point.y = 0

instance terminalDecidable (grid : ChannelLayout3) (component direction : Axis3) (forward : Bool) (point : Point) :
    Decidable (terminal grid component direction forward point) := inferInstanceAs (Decidable (_ ∧ _))

def description (grid : ChannelLayout3) (face : Nat) (direction : Axis3) (forward : Bool) : Datum :=
  let component := componentAt grid face
  let point := pointAt grid (tailAt grid face)
  if terminal grid component direction forward point then
    if isNormal component then .normalCut forward face else .closedWall forward
  else
    let minus := if forward then point else retreat grid direction point
    let plus := if forward then advance grid direction point else point
    .interior (pack grid component minus) (pack grid component plus)
      (pack grid direction minus) (pack grid direction (advance grid component minus))

theorem interior_not_terminal (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    ¬terminal grid (axis grid admitted face) direction forward (pointAt grid (tail grid admitted face).val) := by
  have meaning := selected_interior_meaning grid admitted face minus plus first second direction forward chosen
  obtain ⟨record, before, result, decoded_call, bounds, coordinates, _, called, result_meaning⟩ :=
    neighbor_spec grid admitted (wordOfFin grid.faces face) direction forward (by simpa only [wordOfFin_val] using face.isLt)
  have same_record := decoded_eq_of_source grid admitted face record decoded_call
  have same_result : result = some (if forward then wordOfFin grid.faces plus else wordOfFin grid.faces minus) :=
    Result.ok.inj (called.symm.trans meaning.input_neighbor)
  have present : ¬Missing grid record.axis direction forward before := by
    rw [same_result] at result_meaning
    exact result_meaning.1
  have row := (coordinates_digits grid admitted record.tail bounds.tail_bound before coordinates).2.1
  rw [← same_record] at row present
  simpa only [terminal, pointAt, Missing, row, tail, axis] using present

theorem interior_points (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    pointAt grid (tail grid admitted minus).val =
      (if forward then pointAt grid (tail grid admitted face).val else retreat grid direction (pointAt grid (tail grid admitted face).val)) ∧
    pointAt grid (tail grid admitted plus).val =
      (if forward then advance grid direction (pointAt grid (tail grid admitted face).val) else pointAt grid (tail grid admitted face).val) := by
  have meaning := selected_interior_meaning grid admitted face minus plus first second direction forward chosen
  have position := selected_position grid admitted face minus plus first second direction forward chosen
  have advanced := neighbor_tail_point grid admitted (wordOfFin grid.faces minus) (wordOfFin grid.faces plus)
    direction (decoded grid admitted minus) (decoded grid admitted plus)
    (by simpa only [wordOfFin_val] using minus.isLt) (by simpa only [wordOfFin_val] using plus.isLt)
    (decoded_source grid admitted minus) (decoded_source grid admitted plus) meaning.positive_neighbor
  cases forward with
  | true =>
    simp only [↓reduceIte] at position ⊢
    rw [position]
    exact ⟨rfl, advanced⟩
  | false =>
    have bounds := point_bounds grid admitted (decoded grid admitted minus).tail (decoded_bounds grid admitted minus).tail_bound
    have reversed := congrArg (retreat grid direction) advanced
    rw [retreat_advance grid admitted direction _ bounds] at reversed
    simp only [Bool.false_eq_true, ↓reduceIte] at position ⊢
    rw [position]
    exact ⟨reversed.symm, rfl⟩

/-- Total integer denotation of the actual source result, including both
separately tagged cuts. This is the finite-regression evaluation boundary. -/
theorem selected_description (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) :
    datum grid (selected grid admitted face direction forward) = description grid face.val direction forward := by
  have blocks := block_description grid admitted face
  unfold description
  rw [← blocks.1, ← blocks.2]
  cases chosen : selected grid admitted face direction forward with
  | interior minus plus first second =>
    rw [if_neg (interior_not_terminal grid admitted face minus plus first second direction forward chosen)]
    have points := interior_points grid admitted face minus plus first second direction forward chosen
    have components := selected_components grid admitted face minus plus first second direction forward chosen
    have tails := selected_advector_tails grid admitted face minus plus first second direction forward chosen
    have a := pack_at_face grid admitted minus
    have b := pack_at_face grid admitted plus
    have c := pack_at_face grid admitted first
    have d := pack_at_face grid admitted second
    rw [components.1, points.1] at a
    rw [components.2.1, points.2] at b
    rw [components.2.2.1, tails.1, points.1] at c
    rw [components.2.2.2, tails.2, finite_head_point, components.1, points.1] at d
    dsimp only [datum]
    rw [a, b, c, d]
  | normalCut tag stored =>
    obtain ⟨tags, same, direction_y, component_y, ending⟩ := selected_cut_meaning grid admitted face stored direction forward tag chosen
    have term : terminal grid (axis grid admitted face) direction forward (pointAt grid (tail grid admitted face).val) := by
      exact ⟨by rw [direction_y]; rfl, ending⟩
    rw [if_pos term]
    simp only [component_y, isNormal, ↓reduceIte, datum, tags, side_code, same]
  | closedWall tag =>
    obtain ⟨tags, direction_y, component_not_y, ending⟩ := selected_wall_meaning grid admitted face direction forward tag chosen
    have term : terminal grid (axis grid admitted face) direction forward (pointAt grid (tail grid admitted face).val) :=
      ⟨by rw [direction_y]; rfl, ending⟩
    have not_normal : isNormal (axis grid admitted face) = false := by
      cases component : axis grid admitted face <;> simp_all [isNormal]
    rw [if_pos term]
    simp only [not_normal, Bool.false_eq_true, ↓reduceIte, datum, tags, side_code]

end Navier.Channel3.CenteredCoordinates
