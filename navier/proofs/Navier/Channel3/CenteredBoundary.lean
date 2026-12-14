import Navier.Channel3.CenteredSelectors

/-! Finite stored-face carriers selected from successful actual source calls.
Every index is bounded before conversion; there are no default or ghost slots. -/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open NavierGrid3Source.cartesian.channel3.advection_layout (CenteredBoundary3 ChannelSide3)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.CenteredSelectors

open FaceTable NeighborGeometry
noncomputable section

inductive Boundary (grid : ChannelLayout3) where
  | interior : Faces grid → Faces grid → Faces grid → Faces grid → Boundary grid
  | normalCut : ChannelSide3 → Faces grid → Boundary grid
  | closedWall : ChannelSide3 → Boundary grid

def erase (grid : ChannelLayout3) : Boundary grid → CenteredBoundary3
  | .interior minus plus first second => .Interior (wordOfFin grid.faces minus)
      (wordOfFin grid.faces plus) (wordOfFin grid.faces first) (wordOfFin grid.faces second)
  | .normalCut tag face => .NormalCut tag (wordOfFin grid.faces face)
  | .closedWall tag => .ClosedTangentialWall tag

theorem word_injective (grid : ChannelLayout3) : Function.Injective (wordOfFin grid.faces) := by
  intro first second same
  apply Fin.ext
  have values := congrArg UScalar.val same
  simpa only [wordOfFin_val] using values

theorem erase_injective (grid : ChannelLayout3) : Function.Injective (erase grid) := by
  intro first second same
  cases first with
  | interior a b c d =>
    cases second with
    | interior e f g h =>
      obtain ⟨ea, eb, ec, ed⟩ := CenteredBoundary3.Interior.inj same
      have ae := word_injective grid ea
      have bf := word_injective grid eb
      have cg := word_injective grid ec
      have dh := word_injective grid ed
      cases ae; cases bf; cases cg; cases dh; rfl
    | normalCut tag face => cases same
    | closedWall tag => cases same
  | normalCut tag face =>
    cases second with
    | interior a b c d => cases same
    | normalCut other target =>
      obtain ⟨tags, faces⟩ := CenteredBoundary3.NormalCut.inj same
      have identical := word_injective grid faces
      cases tags; cases identical; rfl
    | closedWall other => cases same
  | closedWall tag =>
    cases second with
    | interior a b c d => cases same
    | normalCut other target => cases same
    | closedWall other =>
      have tags := CenteredBoundary3.ClosedTangentialWall.inj same
      cases tags; rfl

theorem finite_exists (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) :
    ∃ result : Boundary grid,
      source grid (wordOfFin grid.faces face) direction forward = ok (some (erase grid result)) ∧
      Meaning grid (wordOfFin grid.faces face) (decoded grid admitted face) direction forward (erase grid result) := by
  obtain ⟨result, called, meaning⟩ := source_total_with_record grid admitted (wordOfFin grid.faces face)
    (decoded grid admitted face) direction forward (by simpa only [wordOfFin_val] using face.isLt)
    (decoded_source grid admitted face)
  cases result with
  | Interior minus plus first second =>
    obtain ⟨origin, _, _, contacts⟩ := meaning.contacts
    let m : Faces grid := ⟨minus.val, meaning.minus_bound⟩
    let p : Faces grid := ⟨plus.val, meaning.plus_bound⟩
    let a : Faces grid := ⟨first.val, contacts.minus_bound⟩
    let b : Faces grid := ⟨second.val, contacts.plus_bound⟩
    have exact_words : erase grid (.interior m p a b) = .Interior minus plus first second := rfl
    exact ⟨.interior m p a b, by simpa only [exact_words] using called,
      by simpa only [exact_words] using meaning⟩
  | NormalCut tag stored =>
    have stored_same : stored = wordOfFin grid.faces face := meaning.2.1
    subst stored
    exact ⟨.normalCut tag face, called, meaning⟩
  | ClosedTangentialWall tag => exact ⟨.closedWall tag, called, meaning⟩

def selected (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) : Boundary grid :=
  Classical.choose (finite_exists grid admitted face direction forward)

theorem selected_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) :
    source grid (wordOfFin grid.faces face) direction forward =
      ok (some (erase grid (selected grid admitted face direction forward))) :=
  (Classical.choose_spec (finite_exists grid admitted face direction forward)).1

theorem selected_meaning (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) :
    Meaning grid (wordOfFin grid.faces face) (decoded grid admitted face) direction forward
      (erase grid (selected grid admitted face direction forward)) :=
  (Classical.choose_spec (finite_exists grid admitted face direction forward)).2

theorem selected_eq_of_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) (result : Boundary grid)
    (called : source grid (wordOfFin grid.faces face) direction forward = ok (some (erase grid result))) :
    selected grid admitted face direction forward = result := by
  apply erase_injective grid
  exact Option.some.inj (Result.ok.inj ((selected_source grid admitted face direction forward).symm.trans called))

theorem selected_interior_meaning (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    InteriorMeaning grid (wordOfFin grid.faces face) (axis grid admitted face) direction forward
      (wordOfFin grid.faces minus) (wordOfFin grid.faces plus)
      (wordOfFin grid.faces first) (wordOfFin grid.faces second) := by
  simpa only [chosen, erase, Meaning, axis] using selected_meaning grid admitted face direction forward

theorem selected_position (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    face = if forward then minus else plus := by
  have position := (selected_interior_meaning grid admitted face minus plus first second direction forward chosen).face_position
  apply word_injective grid
  cases forward <;> simpa only [Bool.false_eq_true, ↓reduceIte] using position

theorem selected_opposites (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    selected grid admitted minus direction true = .interior minus plus first second ∧
      selected grid admitted plus direction false = .interior minus plus first second := by
  have called := selected_source grid admitted face direction forward
  rw [chosen] at called
  obtain ⟨positive, negative⟩ := opposite_query grid admitted (wordOfFin grid.faces face)
    (wordOfFin grid.faces minus) (wordOfFin grid.faces plus) (wordOfFin grid.faces first)
    (wordOfFin grid.faces second) direction forward (by simpa only [wordOfFin_val] using face.isLt) called
  exact ⟨selected_eq_of_source grid admitted minus direction true _ positive,
    selected_eq_of_source grid admitted plus direction false _ negative⟩

theorem selected_components (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face minus plus first second : Faces grid) (direction : Axis3) (forward : Bool)
    (chosen : selected grid admitted face direction forward = .interior minus plus first second) :
    axis grid admitted minus = axis grid admitted face ∧ axis grid admitted plus = axis grid admitted face ∧
      axis grid admitted first = direction ∧ axis grid admitted second = direction := by
  have meaning := selected_interior_meaning grid admitted face minus plus first second direction forward chosen
  obtain ⟨origin, origin_call, origin_component, contacts⟩ := meaning.contacts
  obtain ⟨last, last_call, last_component⟩ := meaning.plus_component
  obtain ⟨a, a_call, a_component⟩ := contacts.minus_component
  obtain ⟨b, b_call, b_component⟩ := contacts.plus_component
  have m := decoded_eq_of_source grid admitted minus origin origin_call
  have p := decoded_eq_of_source grid admitted plus last last_call
  have first_same := decoded_eq_of_source grid admitted first a a_call
  have second_same := decoded_eq_of_source grid admitted second b b_call
  exact ⟨by simpa only [axis, m] using origin_component,
    by simpa only [axis, p] using last_component,
    by simpa only [axis, first_same] using a_component,
    by simpa only [axis, second_same] using b_component⟩

theorem selected_cut_meaning (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face stored : Faces grid) (direction : Axis3) (forward : Bool) (tag : ChannelSide3)
    (chosen : selected grid admitted face direction forward = .normalCut tag stored) :
    tag = side forward ∧ stored = face ∧ direction = .Y ∧ axis grid admitted face = .Y ∧
      atEnd grid (decoded grid admitted face) forward := by
  have meaning := selected_meaning grid admitted face direction forward
  simp only [chosen, erase, Meaning] at meaning
  exact ⟨meaning.1, word_injective grid meaning.2.1, meaning.2.2⟩

theorem selected_wall_meaning (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (direction : Axis3) (forward : Bool) (tag : ChannelSide3)
    (chosen : selected grid admitted face direction forward = .closedWall tag) :
    tag = side forward ∧ direction = .Y ∧ axis grid admitted face ≠ .Y ∧
      atEnd grid (decoded grid admitted face) forward := by
  simpa only [chosen, erase, Meaning, axis] using selected_meaning grid admitted face direction forward

/-- A successful actual neighbor yields an interior record with no optional
advector: their stored bounds were established before either conversion. -/
theorem selected_of_neighbor (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face next : Faces grid) (direction : Axis3) (forward : Bool)
    (called : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction forward =
      ok (some (wordOfFin grid.faces next))) :
    ∃ first second : Faces grid, selected grid admitted face direction forward =
      .interior (if forward then face else next) (if forward then next else face) first second := by
  let minus := if forward then face else next
  let plus := if forward then next else face
  have positive : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces minus) direction true =
      ok (some (wordOfFin grid.faces plus)) := by
    cases forward with
    | false =>
      simpa only [minus, plus, Bool.false_eq_true, ↓reduceIte, Bool.not_false] using
        neighbor_reverse grid admitted (wordOfFin grid.faces face) (wordOfFin grid.faces next)
          direction false (by simpa only [wordOfFin_val] using face.isLt) called
    | true => exact called
  obtain ⟨origin, first, second, origin_call, contacts⟩ := advector_contacts grid admitted
    (wordOfFin grid.faces minus) (wordOfFin grid.faces plus) direction
    (by simpa only [wordOfFin_val] using minus.isLt) positive
  let a : Faces grid := ⟨first.val, contacts.minus_bound⟩
  let b : Faces grid := ⟨second.val, contacts.plus_bound⟩
  have origin_input : ChannelLayout3.face grid
      (if forward then wordOfFin grid.faces face else wordOfFin grid.faces next) = ok (some origin) := by
    cases forward <;> simpa only [minus, Bool.false_eq_true, ↓reduceIte] using origin_call
  have output := interior_source grid (wordOfFin grid.faces face) (wordOfFin grid.faces next)
    direction forward (decoded grid admitted face) origin first second
    (decoded_source grid admitted face) called origin_input contacts.minus_call contacts.plus_call
  have converted : erase grid (.interior minus plus a b) = .Interior
      (if forward then wordOfFin grid.faces face else wordOfFin grid.faces next)
      (if forward then wordOfFin grid.faces next else wordOfFin grid.faces face) first second := by
    cases forward <;> rfl
  have desired : source grid (wordOfFin grid.faces face) direction forward =
      ok (some (erase grid (.interior minus plus a b))) := by
    rw [converted]
    exact output
  exact ⟨a, b, selected_eq_of_source grid admitted face direction forward _ desired⟩

theorem selected_of_end (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (face : Faces grid) (forward : Bool) (ending : atEnd grid (decoded grid admitted face) forward) :
    selected grid admitted face .Y forward =
      if isNormal (axis grid admitted face) then .normalCut (side forward) face
      else .closedWall (side forward) := by
  let record := decoded grid admitted face
  have record_call := decoded_source grid admitted face
  have bounds := decoded_bounds grid admitted face
  obtain ⟨before, coordinates_call, _, cy, _, _⟩ := coordinates_spec grid admitted record.tail bounds.tail_bound
  have range := NeighborGeometry.decoded_range grid admitted record before bounds coordinates_call
  have missing : Missing grid record.axis .Y forward before := by
    cases forward <;> simpa only [atEnd, Missing, isNormal, Bool.false_eq_true, ↓reduceIte,
      true_and, cy, record] using ending
  have absent := (missing_iff grid admitted (wordOfFin grid.faces face) record before .Y forward
    record_call coordinates_call range).mpr missing
  have output := terminal_source grid admitted (wordOfFin grid.faces face) record before forward
    record_call coordinates_call range missing absent
  have converted : erase grid
      (if isNormal (axis grid admitted face) then .normalCut (side forward) face else .closedWall (side forward)) =
      wallResult record.axis (wordOfFin grid.faces face) forward := by
    change erase grid (if isNormal record.axis then .normalCut (side forward) face else .closedWall (side forward)) = _
    cases normal : isNormal record.axis <;> simp only [erase, wallResult, normal,
      Bool.false_eq_true, ↓reduceIte]
  exact selected_eq_of_source grid admitted face .Y forward _ (by rw [converted]; exact output)

end
end Navier.Channel3.CenteredSelectors
