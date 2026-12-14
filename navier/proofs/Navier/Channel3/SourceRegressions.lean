import Navier.Channel3.Viscosity

/-! Actual constructor/decoder/wall fixtures, including the smallest admitted Y
counts. Every source equation below follows from the emitted body contracts. -/

open Aeneas Aeneas.Std Result WP Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Navier.Channel3.SourceRegressions

open FaceTable
noncomputable section

def thinOne : ChannelLayout3 := ⟨triple 3#usize 1#usize 5#usize, 15#usize, 0#usize, 30#usize⟩
def thinTwo : ChannelLayout3 := ⟨triple 3#usize 2#usize 5#usize, 30#usize, 15#usize, 75#usize⟩

theorem thin_one_admitted : AdmittedIntegerLayout thinOne := by
  apply admitted_of_counts
  all_goals norm_num [thinOne, triple, nx, ny, nz, component, Std.Array.make]

theorem thin_two_admitted : AdmittedIntegerLayout thinTwo := by
  apply admitted_of_counts
  all_goals norm_num [thinTwo, triple, nx, ny, nz, component, Std.Array.make]

private theorem shape_noncubic : ShapeAdmitted noncubicLayout.shape := by
  constructor
  all_goals norm_num [noncubicLayout, component, Std.Array.make]
  scalar_tac

private theorem shape_thin_one : ShapeAdmitted thinOne.shape := by
  constructor
  all_goals norm_num [thinOne, triple, component, Std.Array.make]
  scalar_tac

private theorem shape_thin_two : ShapeAdmitted thinTwo.shape := by
  constructor
  all_goals norm_num [thinTwo, triple, component, Std.Array.make]
  scalar_tac

theorem noncubic_constructor : ChannelLayout3.new noncubicLayout.shape = ok (some noncubicLayout) :=
  layout_constructed noncubicLayout noncubic_layout_admitted shape_noncubic

theorem thin_constructors : ChannelLayout3.new thinOne.shape = ok (some thinOne) ∧
    ChannelLayout3.new thinTwo.shape = ok (some thinTwo) :=
  ⟨layout_constructed thinOne thin_one_admitted shape_thin_one,
   layout_constructed thinTwo thin_two_admitted shape_thin_two⟩

theorem zero_y_refusal : ChannelLayout3.new (triple 3#usize 0#usize 5#usize) = ok none := by
  apply layout_new_refuses
  intro shape
  have := shape.y_min
  norm_num [triple, component, Std.Array.make] at this

private theorem record_ext (first second : ChannelFace3)
    (axis : first.axis = second.axis) (tail : first.tail.val = second.tail.val)
    (head : first.head.val = second.head.val) : first = second := by
  have tails := UScalar.eq_of_val_eq tail
  have heads := UScalar.eq_of_val_eq head
  cases first; cases second
  simp_all only

/-- X and Z seams wrap their own axis, while the last interior Y edge stops. -/
theorem noncubic_face_seams :
    ChannelLayout3.face noncubicLayout 59#usize = ok (some ⟨.X, 59#usize, 57#usize⟩) ∧
    ChannelLayout3.face noncubicLayout 104#usize = ok (some ⟨.Y, 56#usize, 59#usize⟩) ∧
    ChannelLayout3.face noncubicLayout 164#usize = ok (some ⟨.Z, 59#usize, 11#usize⟩) := by
  constructor
  · obtain ⟨record, call, axis, tail, _, head, _⟩ := face_x_spec noncubicLayout noncubic_layout_admitted 59#usize (by decide)
    have same := record_ext record ⟨.X, 59#usize, 57#usize⟩ axis (congrArg UScalar.val tail)
      (by simpa [noncubicLayout, nx, ny, component, Std.Array.make] using head)
    simpa only [same] using call
  · constructor
    · obtain ⟨record, call, axis, head, tail, _⟩ := face_y_spec noncubicLayout noncubic_layout_admitted 104#usize (by decide) (by decide)
      have tail_value : record.tail.val = 56 := by simpa [noncubicLayout, nx, ny, component, Std.Array.make] using tail
      have head_value : record.head.val = 59 := by simpa [tail_value, noncubicLayout, nx, component, Std.Array.make] using head
      have same := record_ext record ⟨.Y, 56#usize, 59#usize⟩ axis tail_value head_value
      simpa only [same] using call
    · obtain ⟨record, call, axis, tail, _, head, _⟩ := face_z_spec noncubicLayout noncubic_layout_admitted 164#usize (by decide) (by decide)
      have tail_value : record.tail.val = 59 := by simpa [noncubicLayout] using tail
      have head_value : record.head.val = 11 := by simpa [tail_value, noncubicLayout, nx, ny, nz, component, Std.Array.make] using head
      have same := record_ext record ⟨.Z, 59#usize, 11#usize⟩ axis tail_value head_value
      simpa only [same] using call

theorem last_cell_face_indices :
    ChannelLayout3.face_index noncubicLayout 59#usize .X = ok (some 59#usize) ∧
    ChannelLayout3.face_index noncubicLayout 59#usize .Y = ok none ∧
    ChannelLayout3.face_index noncubicLayout 59#usize .Z = ok (some 164#usize) := by
  refine ⟨face_index_x _ noncubic_layout_admitted _ (by decide),
    face_index_y_upper _ noncubic_layout_admitted _ (by decide) (by norm_num [noncubicLayout, nx, ny, component, Std.Array.make]), ?_⟩
  obtain ⟨face, call, value, _⟩ := face_index_z noncubicLayout noncubic_layout_admitted 59#usize (by decide)
  have same : face = 164#usize := UScalar.eq_of_val_eq (by simpa [noncubicLayout] using value)
  simpa only [same] using call

/-- The empty normal block is excluded for every source-backed finite slot. -/
theorem thin_one_no_normal (face : Faces thinOne) : axis thinOne thin_one_admitted face ≠ .Y := by
  rw [(block_description thinOne thin_one_admitted face).1]
  simp only [componentAt, thinOne, UScalar.ofNatCore_val_eq, add_zero]
  split <;> intro impossible <;> cases impossible

theorem thin_one_no_y_face (tail : Cells thinOne) :
    ChannelLayout3.face_index thinOne (wordOfFin thinOne.cells tail) .Y = ok none := by
  apply face_index_y_upper thinOne thin_one_admitted
  · simpa only [wordOfFin_val] using tail.isLt
  · simp [thinOne, nx, ny, component, Std.Array.make]
    omega

private theorem thin_one_x_zero : ChannelLayout3.face thinOne 0#usize = ok (some ⟨.X, 0#usize, 1#usize⟩) := by
  obtain ⟨record, call, axis, tail, _, head, _⟩ := face_x_spec thinOne thin_one_admitted 0#usize (by decide)
  have same := record_ext record ⟨.X, 0#usize, 1#usize⟩ axis (congrArg UScalar.val tail)
    (by simpa [thinOne, nx, ny, component, Std.Array.make] using head)
  simpa only [same] using call

private theorem thin_two_normal_zero : ChannelLayout3.face thinTwo 30#usize = ok (some ⟨.Y, 0#usize, 3#usize⟩) := by
  obtain ⟨record, call, axis, head, tail, _⟩ := face_y_spec thinTwo thin_two_admitted 30#usize (by decide) (by decide)
  have tv : record.tail.val = 0 := by simpa [thinTwo, nx, ny, component, Std.Array.make] using tail
  have hv : record.head.val = 3 := by simpa [tv, thinTwo, nx, component, Std.Array.make] using head
  have same := record_ext record ⟨.Y, 0#usize, 3#usize⟩ axis tv hv
  simpa only [same] using call

private def oneFace : Faces thinOne := ⟨0, by decide⟩
private def twoFace : Faces thinTwo := ⟨30, by decide⟩

private theorem word_zero : wordOfFin thinOne.faces oneFace = 0#usize :=
  UScalar.eq_of_val_eq (by simp only [wordOfFin_val, UScalar.ofNatCore_val_eq, oneFace])
private theorem word_thirty : wordOfFin thinTwo.faces twoFace = 30#usize :=
  UScalar.eq_of_val_eq (by simp only [wordOfFin_val, UScalar.ofNatCore_val_eq]; rfl)

/-- Ny=1 has two Two sinks on one tangential sample; Ny=2 has two One
sinks on its sole normal row. Neither pair can be collapsed into one query. -/
theorem coincident_walls (lower : Bool) :
    ChannelLayout3.wall thinOne 0#usize lower = ok (some .Two) ∧
    ChannelLayout3.wall thinTwo 30#usize lower = ok (some .One) := by
  have one := wall_spec thinOne thin_one_admitted oneFace lower
  have two := wall_spec thinTwo thin_two_admitted twoFace lower
  rw [word_zero] at one
  rw [word_thirty] at two
  have first := decoded_eq_of_source thinOne thin_one_admitted oneFace ⟨.X, 0#usize, 1#usize⟩
    (by simpa only [word_zero] using thin_one_x_zero)
  have second := decoded_eq_of_source thinTwo thin_two_admitted twoFace ⟨.Y, 0#usize, 3#usize⟩
    (by simpa only [word_thirty] using thin_two_normal_zero)
  unfold wallFormula at one two
  rw [first] at one
  rw [second] at two
  cases lower <;> simpa [thinOne, thinTwo, rowCount, isNormal, nx, ny, component, Std.Array.make] using And.intro one two

/-- All nine component/direction contacts retain the actual source vector;
this is a source-call safety check, not an assumed neighbor result. -/
theorem all_nine_neighbor_contacts (component direction : Fin 3) :
    ∃ result : Option Usize,
      ChannelLayout3.component_neighbor noncubicLayout
        (match component.val with | 0 => 16#usize | 1 => 73#usize | _ => 121#usize)
        (SourceBridge.axisOf direction) true = ok result ∧
      ∀ word, result = some word → word.val < 165 := by
  obtain ⟨result, call, bound⟩ := component_neighbor_total noncubicLayout noncubic_layout_admitted
    (match component.val with | 0 => 16#usize | 1 => 73#usize | _ => 121#usize) (SourceBridge.axisOf direction) true
  exact ⟨result, call, fun word same => by simpa [noncubicLayout] using (bound word same).1⟩

private theorem coordinates_at (x y z cell : Usize)
    (inside : CoordinatesInRange noncubicLayout (triple x y z))
    (value : cell.val = encode noncubicLayout (triple x y z)) :
    ChannelLayout3.coordinates noncubicLayout cell = ok (some (triple x y z)) := by
  obtain ⟨returned, _, decoded, exact_value, _⟩ := cell_index_coordinates_roundtrip
    noncubicLayout noncubic_layout_admitted (triple x y z) inside
  have same : returned = cell := UScalar.eq_of_val_eq (exact_value.trans value.symm)
  simpa only [same] using decoded

private theorem coords_sixteen : ChannelLayout3.coordinates noncubicLayout 16#usize = ok (some (triple 1#usize 1#usize 1#usize)) := by
  apply coordinates_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, triple, component, Std.Array.make]

private theorem coords_seventeen : ChannelLayout3.coordinates noncubicLayout 17#usize = ok (some (triple 2#usize 1#usize 1#usize)) := by
  apply coordinates_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, triple, component, Std.Array.make]

private theorem coords_nineteen : ChannelLayout3.coordinates noncubicLayout 19#usize = ok (some (triple 1#usize 2#usize 1#usize)) := by
  apply coordinates_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, triple, component, Std.Array.make]

private theorem coords_twenty_eight : ChannelLayout3.coordinates noncubicLayout 28#usize = ok (some (triple 1#usize 1#usize 2#usize)) := by
  apply coordinates_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, triple, component, Std.Array.make]

private theorem add_one_one : (1#usize + 1#usize : Result Usize) = ok 2#usize := by
  obtain ⟨word, call, value⟩ := spec_imp_exists (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : word = 2#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa only [same] using call

private theorem sub_four_one : (4#usize - 1#usize : Result Usize) = ok 3#usize := by
  obtain ⟨word, call, value⟩ := spec_imp_exists (Usize.sub_spec (x := 4#usize) (y := 1#usize) (by scalar_tac))
  have same : word = 3#usize := UScalar.eq_of_val_eq (by simpa using value.1)
  simpa only [same] using call

private theorem update_first : Std.Array.update (triple 1#usize 1#usize 1#usize) 0#usize 2#usize = ok (triple 2#usize 1#usize 1#usize) := by
  obtain ⟨after, call, same⟩ := spec_imp_exists (Std.Array.update_spec (triple 1#usize 1#usize 1#usize) 0#usize 2#usize (by simp))
  have expected : after = triple 2#usize 1#usize 1#usize := by
    rw [same]
    apply Subtype.ext
    simp [Std.Array.set_val_eq, triple, Std.Array.make]
  simpa only [expected] using call

private theorem update_second : Std.Array.update (triple 1#usize 1#usize 1#usize) 1#usize 2#usize = ok (triple 1#usize 2#usize 1#usize) := by
  obtain ⟨after, call, same⟩ := spec_imp_exists (Std.Array.update_spec (triple 1#usize 1#usize 1#usize) 1#usize 2#usize (by simp))
  have expected : after = triple 1#usize 2#usize 1#usize := by
    rw [same]
    apply Subtype.ext
    simp [Std.Array.set_val_eq, triple, Std.Array.make]
  simpa only [expected] using call

private theorem update_third : Std.Array.update (triple 1#usize 1#usize 1#usize) 2#usize 2#usize = ok (triple 1#usize 1#usize 2#usize) := by
  obtain ⟨after, call, same⟩ := spec_imp_exists (Std.Array.update_spec (triple 1#usize 1#usize 1#usize) 2#usize 2#usize (by simp))
  have expected : after = triple 1#usize 1#usize 2#usize := by
    rw [same]
    apply Subtype.ext
    simp [Std.Array.set_val_eq, triple, Std.Array.make]
  simpa only [expected] using call

private theorem interior_face_decoders :
    ChannelLayout3.face noncubicLayout 16#usize = ok (some ⟨.X, 16#usize, 17#usize⟩) ∧
    ChannelLayout3.face noncubicLayout 73#usize = ok (some ⟨.Y, 16#usize, 19#usize⟩) ∧
    ChannelLayout3.face noncubicLayout 121#usize = ok (some ⟨.Z, 16#usize, 28#usize⟩) := by
  constructor
  · obtain ⟨record, call, axis, tail, _, head, _⟩ := face_x_spec noncubicLayout noncubic_layout_admitted 16#usize (by decide)
    have same := record_ext record ⟨.X, 16#usize, 17#usize⟩ axis (congrArg UScalar.val tail)
      (by simpa [noncubicLayout, nx, ny, component, Std.Array.make] using head)
    simpa only [same] using call
  · constructor
    · obtain ⟨record, call, axis, head, tail, _⟩ := face_y_spec noncubicLayout noncubic_layout_admitted 73#usize (by decide) (by decide)
      have tv : record.tail.val = 16 := by simpa [noncubicLayout, nx, ny, component, Std.Array.make] using tail
      have hv : record.head.val = 19 := by simpa [tv, noncubicLayout, nx, component, Std.Array.make] using head
      have same := record_ext record ⟨.Y, 16#usize, 19#usize⟩ axis tv hv
      simpa only [same] using call
    · obtain ⟨record, call, axis, tail, _, head, _⟩ := face_z_spec noncubicLayout noncubic_layout_admitted 121#usize (by decide) (by decide)
      have tv : record.tail.val = 16 := by simpa [noncubicLayout] using tail
      have hv : record.head.val = 28 := by simpa [tv, noncubicLayout, nx, ny, nz, component, Std.Array.make] using head
      have same := record_ext record ⟨.Z, 16#usize, 28#usize⟩ axis tv hv
      simpa only [same] using call

private theorem index_at (tail face : Usize) (axis : Axis3) (inside : tail.val < 60)
    (value : face.val = match axis with
      | .X => tail.val
      | .Y => 60 + tail.val % 3 + 3 * (tail.val / 3 % 4 + 3 * (tail.val / 3 / 4))
      | .Z => 105 + tail.val)
    (row : tail.val / 3 % 4 + 1 < 4) :
    ChannelLayout3.face_index noncubicLayout tail axis = ok (some face) := by
  cases axis with
  | X =>
    have same : face = tail := UScalar.eq_of_val_eq value
    simpa only [same] using face_index_x noncubicLayout noncubic_layout_admitted tail inside
  | Y =>
    obtain ⟨word, call, exact_value, _, _⟩ := face_index_y_interior noncubicLayout noncubic_layout_admitted tail inside
      (by simpa [noncubicLayout, nx, ny, component, Std.Array.make] using row)
    have same : word = face := UScalar.eq_of_val_eq (by
      simpa [noncubicLayout, nx, ny, component, Std.Array.make, value] using exact_value)
    simpa only [same] using call
  | Z =>
    obtain ⟨word, call, exact_value, _⟩ := face_index_z noncubicLayout noncubic_layout_admitted tail inside
    have same : word = face := UScalar.eq_of_val_eq (by simpa [noncubicLayout, value, Nat.add_assoc] using exact_value)
    simpa only [same] using call

private theorem cell_at (x y z tail : Usize) (range : CoordinatesInRange noncubicLayout (triple x y z))
    (value : tail.val = encode noncubicLayout (triple x y z)) :
    ChannelLayout3.cell_index noncubicLayout (triple x y z) = ok (some tail) := by
  obtain ⟨word, call, exact_value, _⟩ := cell_index_spec noncubicLayout noncubic_layout_admitted _ range
  have same : word = tail := UScalar.eq_of_val_eq (exact_value.trans value.symm)
  simpa only [same] using call

private theorem axis_x : SourceBridge.axisOf (0 : Fin 3) = Axis3.X := rfl
private theorem axis_y : SourceBridge.axisOf (1 : Fin 3) = Axis3.Y := rfl
private theorem axis_z : SourceBridge.axisOf (2 : Fin 3) = Axis3.Z := rfl
private theorem shape_x : component noncubicLayout.shape 0 = 3#usize := rfl
private theorem shape_y : component noncubicLayout.shape 1 = 4#usize := rfl
private theorem shape_z : component noncubicLayout.shape 2 = 5#usize := rfl

private theorem index_after (component direction : Fin 3) :
    ChannelLayout3.face_index noncubicLayout
      (match direction.val with | 0 => 17#usize | 1 => 19#usize | _ => 28#usize)
      (SourceBridge.axisOf component) = ok (some
        (match component.val, direction.val with
          | 0, 0 => 17#usize | 0, 1 => 19#usize | 0, _ => 28#usize
          | 1, 0 => 74#usize | 1, 1 => 76#usize | 1, _ => 82#usize
          | _, 0 => 122#usize | _, 1 => 124#usize | _, _ => 133#usize)) := by
  fin_cases component <;> fin_cases direction
  all_goals apply index_at <;> norm_num [SourceBridge.axisOf_number]

/-- All nine independent component/direction calls return their concrete
noncubic slots, using actual source face, cell, update and index calls. -/
theorem all_nine_source_neighbors (component direction : Fin 3) :
    ChannelLayout3.component_neighbor noncubicLayout
      (match component.val with | 0 => 16#usize | 1 => 73#usize | _ => 121#usize)
      (SourceBridge.axisOf direction) true = ok (some
        (match component.val, direction.val with
          | 0, 0 => 17#usize | 0, 1 => 19#usize | 0, _ => 28#usize
          | 1, 0 => 74#usize | 1, 1 => 76#usize | 1, _ => 82#usize
          | _, 0 => 122#usize | _, 1 => 124#usize | _, _ => 133#usize)) := by
  have c17 : ChannelLayout3.cell_index noncubicLayout (triple 2#usize 1#usize 1#usize) = ok (some 17#usize) := by
    apply cell_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, Navier.Channel3.component, Std.Array.make]
  have c19 : ChannelLayout3.cell_index noncubicLayout (triple 1#usize 2#usize 1#usize) = ok (some 19#usize) := by
    apply cell_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, Navier.Channel3.component, Std.Array.make]
  have c28 : ChannelLayout3.cell_index noncubicLayout (triple 1#usize 1#usize 2#usize) = ok (some 28#usize) := by
    apply cell_at <;> norm_num [CoordinatesInRange, encode, noncubicLayout, nx, ny, nz, Navier.Channel3.component, Std.Array.make]
  have finish := index_after component direction
  fin_cases component <;> fin_cases direction
  all_goals
    dsimp only at finish ⊢
    simp only [ChannelLayout3.component_neighbor, interior_face_decoders.1,
      interior_face_decoders.2.1, interior_face_decoders.2.2, coords_sixteen,
      SourceBridge.axisOf_number, Axis3.index,
      SourceBridge.equality_contact, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      read_component (triple 1#usize 1#usize 1#usize) 0#usize (by simp),
      read_component (triple 1#usize 1#usize 1#usize) 1#usize (by simp),
      read_component (triple 1#usize 1#usize 1#usize) 2#usize (by simp),
      read_component noncubicLayout.shape 0#usize (by simp),
      read_component noncubicLayout.shape 1#usize (by simp),
      read_component noncubicLayout.shape 2#usize (by simp),
      UScalar.ofNatCore_val_eq, component_triple_x, component_triple_y, component_triple_z,
      shape_x, shape_y, shape_z, sub_four_one, add_one_one,
      UScalar.eq_equiv, Nat.reduceEqDiff, update_first, update_second, update_third,
      c17, c19, c28]
    exact finish

end
end Navier.Channel3.SourceRegressions
