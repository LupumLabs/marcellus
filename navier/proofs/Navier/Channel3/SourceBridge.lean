import Navier.Grid3Source.Funs

/-! The channel and periodic source images share the actual emitted `Axis3`.
The channel layout is distinct and does not inherit periodic Y admission. -/

namespace Navier.Channel3.SourceBridge

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout

set_option autoImplicit false

abbrev Axis := Axis3

def position : Axis → Fin 3
  | .X => 0 | .Y => 1 | .Z => 2

def axisOf (i : Fin 3) : Axis :=
  Fin.cases .X (Fin.cases .Y (fun _ => .Z)) i

theorem axisOf_number (i : Fin 3) : axisOf i =
    match i.val with | 0 => .X | 1 => .Y | _ => .Z := by
  fin_cases i <;> rfl

theorem axis_position (axis : Axis) : axisOf (position axis) = axis := by
  cases axis <;> rfl

theorem position_axis (i : Fin 3) : position (axisOf i) = i := by
  fin_cases i <;> rfl

/-- The finite axis position is the actual emitted Rust index. -/
theorem index_contact (axis : Axis) :
    Axis3.index axis = ok (Usize.ofNatCore (position axis).val
      (by have := (position axis).isLt; scalar_tac)) := by
  cases axis <;> rfl

theorem equality_contact (first second : Axis) :
    Axis3.Insts.CoreCmpPartialEqAxis3.eq first second =
      ok (match first, second with
        | .X, .X | .Y, .Y | .Z, .Z => true
        | _, _ => false) := by
  cases first <;> cases second <;> simp [Axis3.Insts.CoreCmpPartialEqAxis3.eq, Axis3.read_discriminant]

theorem layout_getters (grid : ChannelLayout3) :
    ChannelLayout3.impl.shape grid = ok grid.shape ∧
    ChannelLayout3.impl.cells grid = ok grid.cells ∧
    ChannelLayout3.impl.normal_faces grid = ok grid.normal_faces ∧
    ChannelLayout3.face_count grid = ok grid.faces := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem face_getters (face : ChannelFace3) :
    ChannelFace3.impl.axis face = ok face.axis ∧
    ChannelFace3.impl.tail face = ok face.tail ∧
    ChannelFace3.impl.head face = ok face.head := by
  exact ⟨rfl, rfl, rfl⟩

end Navier.Channel3.SourceBridge
