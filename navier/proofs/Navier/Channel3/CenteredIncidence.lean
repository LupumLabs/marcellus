import Navier.Channel3.CenteredBoundary

/-! Concrete three-coordinate geometry of the actual primal incidence. It is
a proof view of admitted source cells, not a second channel layout. -/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredIncidence

open FaceTable NeighborGeometry CenteredSelectors

@[ext] structure Point where
  x : Nat
  y : Nat
  z : Nat

def pointAt (grid : ChannelLayout3) (cell : Nat) : Point :=
  ⟨cell % nx grid, cell / nx grid % ny grid, cell / nx grid / ny grid⟩

def encodePoint (grid : ChannelLayout3) (point : Point) : Nat :=
  point.x + nx grid * (point.y + ny grid * point.z)

def PointBounds (grid : ChannelLayout3) (point : Point) : Prop :=
  point.x < nx grid ∧ point.y < ny grid ∧ point.z < nz grid

def advance (grid : ChannelLayout3) (direction : Axis3) (point : Point) : Point :=
  match direction with
  | .X => ⟨periodicDigit (nx grid) point.x true, point.y, point.z⟩
  | .Y => ⟨point.x, point.y + 1, point.z⟩
  | .Z => ⟨point.x, point.y, periodicDigit (nz grid) point.z true⟩

theorem encode_pointAt (grid : ChannelLayout3) (cell : Nat) : encodePoint grid (pointAt grid cell) = cell := by
  simp only [encodePoint, pointAt, Nat.mod_add_div]

theorem pointAt_injective (grid : ChannelLayout3) : Function.Injective (pointAt grid) := by
  intro first second same
  have encoded := congrArg (encodePoint grid) same
  simpa only [encode_pointAt] using encoded

theorem pointAt_encode (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (point : Point) (bounds : PointBounds grid point) :
    pointAt grid (encodePoint grid point) = point := by
  have digits := encode_decode (nx grid) (ny grid) point.x point.y point.z
    (by have := admitted.nx_min; omega) (by have := admitted.ny_min; omega) bounds.1 bounds.2.1
  exact Point.ext digits.1 digits.2.1 digits.2.2

theorem point_bounds (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Usize) (inside : cell.val < grid.cells.val) : PointBounds grid (pointAt grid cell.val) := by
  obtain ⟨coordinates, _, cx, cy, cz, range⟩ := coordinates_spec grid admitted cell inside
  exact ⟨by simpa only [pointAt, ← cx] using range.1,
    by simpa only [pointAt, ← cy] using range.2.1,
    by simpa only [pointAt, ← cz] using range.2.2⟩

theorem advance_commute (grid : ChannelLayout3) (first second : Axis3) (point : Point) :
    advance grid first (advance grid second point) = advance grid second (advance grid first point) := by
  cases first <;> cases second <;> rfl

theorem periodic_injective (count first second : Nat) (positive : 0 < count)
    (first_bound : first < count) (second_bound : second < count)
    (same : periodicDigit count first true = periodicDigit count second true) : first = second := by
  have reversed := congrArg (fun current => periodicDigit count current false) same
  have a := periodic_digit_reverse count first positive first_bound true
  have b := periodic_digit_reverse count second positive second_bound true
  have first_reverse : periodicDigit count (periodicDigit count first true) false = first := by
    simpa only [Bool.not_true] using a
  have second_reverse : periodicDigit count (periodicDigit count second true) false = second := by
    simpa only [Bool.not_true] using b
  exact first_reverse.symm.trans (reversed.trans second_reverse)

theorem advance_injective (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (direction : Axis3) (first second : Point) (first_bound : PointBounds grid first)
    (second_bound : PointBounds grid second) (same : advance grid direction first = advance grid direction second) :
    first = second := by
  have x := congrArg Point.x same
  have y := congrArg Point.y same
  have z := congrArg Point.z same
  cases direction with
  | X => exact Point.ext (periodic_injective _ _ _ (by have := admitted.nx_min; omega)
      first_bound.1 second_bound.1 x) y z
  | Y => exact Point.ext x (Nat.add_right_cancel y) z
  | Z => exact Point.ext x y (periodic_injective _ _ _ (by have := admitted.nz_min; omega)
      first_bound.2.2 second_bound.2.2 z)

theorem head_encoded (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (inside : face.val < grid.faces.val)
    (called : ChannelLayout3.face grid face = ok (some record)) :
    record.head.val = encodePoint grid (advance grid record.axis (pointAt grid record.tail.val)) := by
  by_cases x : face.val < grid.cells.val
  · obtain ⟨other, decoded, component_value, tail_value, _, head_value, _⟩ := face_x_spec grid admitted face x
    have same : other = record := Option.some.inj (Result.ok.inj (decoded.symm.trans called))
    subst other
    simpa only [component_value, tail_value, encodePoint, advance, pointAt, periodicDigit, ↓reduceIte] using head_value
  · by_cases y : face.val < grid.cells.val + grid.normal_faces.val
    · obtain ⟨other, decoded, component_value, head_value, _, _⟩ := face_y_spec grid admitted face (by omega) y
      have same : other = record := Option.some.inj (Result.ok.inj (decoded.symm.trans called))
      subst other
      rw [component_value, head_value]
      calc
        record.tail.val + nx grid = encodePoint grid (pointAt grid record.tail.val) + nx grid := by rw [encode_pointAt]
        _ = _ := by simp only [encodePoint, advance]; ring
    · obtain ⟨other, decoded, component_value, _, _, head_value, _⟩ := face_z_spec grid admitted face inside (by omega)
      have same : other = record := Option.some.inj (Result.ok.inj (decoded.symm.trans called))
      subst other
      simpa only [component_value, encodePoint, advance, pointAt, periodicDigit, ↓reduceIte] using head_value

theorem head_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (inside : face.val < grid.faces.val)
    (called : ChannelLayout3.face grid face = ok (some record)) :
    pointAt grid record.head.val = advance grid record.axis (pointAt grid record.tail.val) := by
  obtain ⟨other, decoded, bounds⟩ := face_spec grid admitted face inside
  have same : other = record := Option.some.inj (Result.ok.inj (decoded.symm.trans called))
  subst other
  have tail_bounds := point_bounds grid admitted record.tail bounds.tail_bound
  have step_bounds : PointBounds grid (advance grid record.axis (pointAt grid record.tail.val)) := by
    cases component_value : record.axis with
    | X => exact ⟨periodic_digit_bound _ _ (by have := admitted.nx_min; omega) tail_bounds.1 true,
        tail_bounds.2⟩
    | Y => exact ⟨tail_bounds.1, by have := bounds.normal_row component_value; change record.tail.val / nx grid % ny grid + 1 < ny grid; omega,
        tail_bounds.2.2⟩
    | Z => exact ⟨tail_bounds.1, tail_bounds.2.1,
        periodic_digit_bound _ _ (by have := admitted.nz_min; omega) tail_bounds.2.2 true⟩
  rw [head_encoded grid admitted face record inside called]
  exact pointAt_encode grid admitted _ step_bounds

def pointOf (coordinates : Triple) : Point :=
  ⟨(component coordinates 0).val, (component coordinates 1).val, (component coordinates 2).val⟩

theorem coordinates_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Usize) (inside : cell.val < grid.cells.val) (coordinates : Triple)
    (called : ChannelLayout3.coordinates grid cell = ok (some coordinates)) :
    pointOf coordinates = pointAt grid cell.val := by
  obtain ⟨x, y, z⟩ := coordinates_digits grid admitted cell inside coordinates called
  exact Point.ext x y z

theorem changed_point (grid : ChannelLayout3) (direction : Axis3) (before after : Triple)
    (changed : Changed grid direction true before after) :
    pointOf after = advance grid direction (pointOf before) := by
  have x := changed 0 (by decide)
  have y := changed 1 (by decide)
  have z := changed 2 (by decide)
  cases direction <;> apply Point.ext <;>
    simp_all [pointOf, advance, position, SourceBridge.position, digit, isNormal]
  all_goals rfl

theorem bounds_of_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Usize) (record : ChannelFace3) (inside : face.val < grid.faces.val)
    (called : ChannelLayout3.face grid face = ok (some record)) : FaceBounds grid record := by
  obtain ⟨other, decoded, bounds⟩ := face_spec grid admitted face inside
  have same : other = record := Option.some.inj (Result.ok.inj (decoded.symm.trans called))
  simpa only [same] using bounds

/-- The positive same-component query advances the decoded tail in exactly its
requested source direction. Its component's Y range is already checked. -/
theorem neighbor_tail_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face next : Usize) (direction : Axis3) (origin target : ChannelFace3)
    (inside : face.val < grid.faces.val) (next_inside : next.val < grid.faces.val)
    (origin_call : ChannelLayout3.face grid face = ok (some origin))
    (target_call : ChannelLayout3.face grid next = ok (some target))
    (called : ChannelLayout3.component_neighbor grid face direction true = ok (some next)) :
    pointAt grid target.tail.val = advance grid direction (pointAt grid origin.tail.val) := by
  obtain ⟨first, before, result, first_call, first_bounds, before_call, _, call, meaning⟩ :=
    neighbor_spec grid admitted face direction true inside
  have same_result : result = some next := Result.ok.inj (call.symm.trans called)
  simp only [NeighborGeometry.Meaning, same_result] at meaning
  obtain ⟨last, after, last_call, after_call, _, _, changed, _⟩ := meaning.2
  have same_first : first = origin := Option.some.inj (Result.ok.inj (first_call.symm.trans origin_call))
  have same_last : last = target := Option.some.inj (Result.ok.inj (last_call.symm.trans target_call))
  subst first
  subst last
  have target_bounds := bounds_of_source grid admitted next target next_inside target_call
  have before_point := coordinates_point grid admitted origin.tail first_bounds.tail_bound before before_call
  have after_point := coordinates_point grid admitted target.tail target_bounds.tail_bound after after_call
  rw [← before_point, ← after_point]
  exact changed_point grid direction before after changed

theorem finite_head_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) : pointAt grid (head grid admitted face).val =
      advance grid (axis grid admitted face) (pointAt grid (tail grid admitted face).val) :=
  head_point grid admitted (wordOfFin grid.faces face) (decoded grid admitted face)
    (by simpa only [wordOfFin_val] using face.isLt) (decoded_source grid admitted face)

theorem finite_head_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) : (head grid admitted face).val / nx grid % ny grid =
      (tail grid admitted face).val / nx grid % ny grid + (if isNormal (axis grid admitted face) then 1 else 0) :=
  head_row_of_source grid admitted (wordOfFin grid.faces face) (decoded grid admitted face)
    (by simpa only [wordOfFin_val] using face.isLt) (decoded_source grid admitted face)

theorem tail_injective_component (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (first second : Faces grid) (components : axis grid admitted first = axis grid admitted second)
    (tails : tail grid admitted first = tail grid admitted second) : first = second := by
  have first_call := face_index_of_face grid admitted (wordOfFin grid.faces first)
    (by simpa only [wordOfFin_val] using first.isLt) (decoded grid admitted first) (decoded_source grid admitted first)
  have second_call := face_index_of_face grid admitted (wordOfFin grid.faces second)
    (by simpa only [wordOfFin_val] using second.isLt) (decoded grid admitted second) (decoded_source grid admitted second)
  have tail_words : (decoded grid admitted first).tail = (decoded grid admitted second).tail := by
    apply UScalar.eq_of_val_eq
    exact congrArg (fun cell : Cells grid => cell.val) tails
  rw [tail_words, show (decoded grid admitted first).axis = (decoded grid admitted second).axis from components] at first_call
  exact word_injective grid (Option.some.inj (Result.ok.inj (first_call.symm.trans second_call)))

theorem head_injective_component (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (first second : Faces grid) (components : axis grid admitted first = axis grid admitted second)
    (heads : head grid admitted first = head grid admitted second) : first = second := by
  have first_point := finite_head_point grid admitted first
  have second_point := finite_head_point grid admitted second
  have same_step : advance grid (axis grid admitted first) (pointAt grid (tail grid admitted first).val) =
      advance grid (axis grid admitted first) (pointAt grid (tail grid admitted second).val) := by
    rw [← first_point, heads, components]
    exact second_point
  have first_bound := point_bounds grid admitted (decoded grid admitted first).tail (decoded_bounds grid admitted first).tail_bound
  have second_bound := point_bounds grid admitted (decoded grid admitted second).tail (decoded_bounds grid admitted second).tail_bound
  have same_tail := pointAt_injective grid (advance_injective grid admitted _ _ _ first_bound second_bound same_step)
  exact tail_injective_component grid admitted first second components (Fin.ext same_tail)

theorem selected_advector_tails (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    tail grid admitted first = tail grid admitted minus ∧ tail grid admitted second = head grid admitted minus := by
  obtain ⟨origin, origin_call, _, contacts⟩ :=
    (selected_interior_meaning grid admitted face minus plus first second direction forward chosen).contacts
  have same_origin := decoded_eq_of_source grid admitted minus origin origin_call
  have a := contacts.minus_tail (decoded grid admitted first) (decoded_source grid admitted first)
  have b := contacts.plus_tail (decoded grid admitted second) (decoded_source grid admitted second)
  rw [← same_origin] at a b
  exact ⟨Fin.ext (congrArg UScalar.val a), Fin.ext (congrArg UScalar.val b)⟩

/-- The source's advector faces close the actual primal square. The second
endpoint uses the proved commutation of the concrete coordinate updates. -/
theorem selected_advector_heads (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    head grid admitted first = tail grid admitted plus ∧ head grid admitted second = head grid admitted plus := by
  have meaning := selected_interior_meaning grid admitted face minus plus first second direction forward chosen
  have components := selected_components grid admitted face minus plus first second direction forward chosen
  have tails := selected_advector_tails grid admitted face minus plus first second direction forward chosen
  have advanced := neighbor_tail_point grid admitted (wordOfFin grid.faces minus) (wordOfFin grid.faces plus)
    direction (decoded grid admitted minus) (decoded grid admitted plus)
    (by simpa only [wordOfFin_val] using minus.isLt) (by simpa only [wordOfFin_val] using plus.isLt)
    (decoded_source grid admitted minus) (decoded_source grid admitted plus) meaning.positive_neighbor
  have same_component : axis grid admitted minus = axis grid admitted plus := components.1.trans components.2.1.symm
  constructor
  · apply Fin.ext
    apply pointAt_injective grid
    calc
      _ = advance grid direction (pointAt grid (tail grid admitted minus).val) := by
        simpa only [components.2.2.1, tails.1] using finite_head_point grid admitted first
      _ = _ := advanced.symm
  · apply Fin.ext
    apply pointAt_injective grid
    calc
      _ = advance grid direction (pointAt grid (head grid admitted minus).val) := by
        simpa only [components.2.2.2, tails.2] using finite_head_point grid admitted second
      _ = advance grid direction (advance grid (axis grid admitted minus) (pointAt grid (tail grid admitted minus).val)) := by
        rw [finite_head_point]
      _ = advance grid (axis grid admitted minus) (advance grid direction (pointAt grid (tail grid admitted minus).val)) :=
        advance_commute grid direction _ _
      _ = advance grid (axis grid admitted plus) (pointAt grid (tail grid admitted plus).val) := by
        rw [same_component]
        exact congrArg (advance grid (axis grid admitted plus)) advanced.symm
      _ = _ := (finite_head_point grid admitted plus).symm

end Navier.Channel3.CenteredIncidence
