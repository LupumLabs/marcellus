import Navier.Channel3AccuracySource.Funs
import Navier.Grid3Source.Funs

/-! Explicit correspondence between the two emitted channel source images.
No generated declaration is replaced or identified by an unchecked alias. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.SourceGeometry

namespace A
export NavierChannel3AccuracySource.cartesian.grid3 (Axis3)
export NavierChannel3AccuracySource.cartesian.channel3.layout (ChannelLayout3 ChannelFace3 WallCoefficient3)
export NavierChannel3AccuracySource.cartesian.channel3.advection_layout (ChannelSide3 CenteredBoundary3)
end A

namespace C
export NavierGrid3Source.cartesian.grid3 (Axis3)
export NavierGrid3Source.cartesian.channel3.layout (ChannelLayout3 ChannelFace3 WallCoefficient3)
export NavierGrid3Source.cartesian.channel3.advection_layout (ChannelSide3 CenteredBoundary3)
end C

def axis : A.Axis3 → C.Axis3 | .X => .X | .Y => .Y | .Z => .Z
def axisBack : C.Axis3 → A.Axis3 | .X => .X | .Y => .Y | .Z => .Z
def side : A.ChannelSide3 → C.ChannelSide3 | .Lower => .Lower | .Upper => .Upper
def sideBack : C.ChannelSide3 → A.ChannelSide3 | .Lower => .Lower | .Upper => .Upper
def wall : A.WallCoefficient3 → C.WallCoefficient3 | .One => .One | .Two => .Two
def wallBack : C.WallCoefficient3 → A.WallCoefficient3 | .One => .One | .Two => .Two

@[simp] def layout (g : A.ChannelLayout3) : C.ChannelLayout3 :=
  ⟨g.shape, g.cells, g.normal_faces, g.faces⟩
def layoutBack (g : C.ChannelLayout3) : A.ChannelLayout3 :=
  ⟨g.shape, g.cells, g.normal_faces, g.faces⟩
@[simp] def face (f : A.ChannelFace3) : C.ChannelFace3 := ⟨axis f.axis, f.tail, f.head⟩
@[simp] def faceBack (f : C.ChannelFace3) : A.ChannelFace3 := ⟨axisBack f.axis, f.tail, f.head⟩
@[simp] def boundary : A.CenteredBoundary3 → C.CenteredBoundary3
  | .Interior a b c d => .Interior a b c d
  | .NormalCut s f => .NormalCut (side s) f
  | .ClosedTangentialWall s => .ClosedTangentialWall (side s)
def boundaryBack : C.CenteredBoundary3 → A.CenteredBoundary3
  | .Interior a b c d => .Interior a b c d
  | .NormalCut s f => .NormalCut (sideBack s) f
  | .ClosedTangentialWall s => .ClosedTangentialWall (sideBack s)

@[simp] theorem axis_x : axis .X = .X := rfl
@[simp] theorem axis_y : axis .Y = .Y := rfl
@[simp] theorem axis_z : axis .Z = .Z := rfl
@[simp] theorem side_lower : side .Lower = .Lower := rfl
@[simp] theorem side_upper : side .Upper = .Upper := rfl
@[simp] theorem wall_one : wall .One = .One := rfl
@[simp] theorem wall_two : wall .Two = .Two := rfl

@[simp] theorem axis_back (x : A.Axis3) : axisBack (axis x) = x := by cases x <;> rfl
@[simp] theorem axis_forward (x : C.Axis3) : axis (axisBack x) = x := by cases x <;> rfl
@[simp] theorem side_back (x : A.ChannelSide3) : sideBack (side x) = x := by cases x <;> rfl
@[simp] theorem side_forward (x : C.ChannelSide3) : side (sideBack x) = x := by cases x <;> rfl
@[simp] theorem wall_back (x : A.WallCoefficient3) : wallBack (wall x) = x := by cases x <;> rfl
@[simp] theorem wall_forward (x : C.WallCoefficient3) : wall (wallBack x) = x := by cases x <;> rfl
@[simp] theorem layout_back (x : A.ChannelLayout3) : layoutBack (layout x) = x := rfl
@[simp] theorem layout_forward (x : C.ChannelLayout3) : layout (layoutBack x) = x := rfl
@[simp] theorem face_back (x : A.ChannelFace3) : faceBack (face x) = x := by
  rcases x with ⟨a, t, h⟩
  cases a <;> rfl
@[simp] theorem face_forward (x : C.ChannelFace3) : face (faceBack x) = x := by
  rcases x with ⟨a, t, h⟩
  cases a <;> rfl
@[simp] theorem boundary_back (x : A.CenteredBoundary3) : boundaryBack (boundary x) = x := by
  cases x with
  | Interior => rfl
  | NormalCut s _ => cases s <;> rfl
  | ClosedTangentialWall s => cases s <;> rfl
@[simp] theorem boundary_forward (x : C.CenteredBoundary3) : boundary (boundaryBack x) = x := by
  cases x with
  | Interior => rfl
  | NormalCut s _ => cases s <;> rfl
  | ClosedTangentialWall s => cases s <;> rfl

def axisEquiv : A.Axis3 ≃ C.Axis3 := ⟨axis, axisBack, axis_back, axis_forward⟩
def layoutEquiv : A.ChannelLayout3 ≃ C.ChannelLayout3 := ⟨layout, layoutBack, layout_back, layout_forward⟩
def faceEquiv : A.ChannelFace3 ≃ C.ChannelFace3 := ⟨face, faceBack, face_back, face_forward⟩
def sideEquiv : A.ChannelSide3 ≃ C.ChannelSide3 := ⟨side, sideBack, side_back, side_forward⟩
def wallEquiv : A.WallCoefficient3 ≃ C.WallCoefficient3 := ⟨wall, wallBack, wall_back, wall_forward⟩
def boundaryEquiv : A.CenteredBoundary3 ≃ C.CenteredBoundary3 := ⟨boundary, boundaryBack, boundary_back, boundary_forward⟩

def mapResult {α β : Type} (f : α → β) (r : Result α) : Result β := do
  let value ← r
  ok (f value)

@[simp] theorem mapResult_ok {α β : Type} (f : α → β) (x : α) : mapResult f (ok x) = ok (f x) := rfl
@[simp] theorem mapResult_bind {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    mapResult f (r >>= k) = r >>= fun x => mapResult f (k x) := by cases r <;> rfl
@[simp] theorem bind_mapResult {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    (mapResult f r >>= k) = r >>= fun x => k (f x) := by cases r <;> rfl
@[simp] theorem mapResult_ite {α β : Type} (f : α → β) (p : Prop) [Decidable p] (x y : Result α) :
    mapResult f (if p then x else y) = if p then mapResult f x else mapResult f y := by split <;> rfl
@[simp] theorem mapResult_option {α β γ : Type} (f : β → γ) (o : Option α) (x : Result β) (k : α → Result β) :
    mapResult f (match o with | none => x | some v => k v) =
      match o with | none => mapResult f x | some v => mapResult f (k v) := by cases o <;> rfl
@[simp] theorem option_map_match {α β γ : Type} (f : α → β) (o : Option α) (x : γ) (k : β → γ) :
    (match Option.map f o with | none => x | some v => k v) =
      match o with | none => x | some v => k (f v) := by cases o <;> rfl

theorem mapResult_inverse {α β : Type} (f : α → β) (back : β → α)
    (inverse : ∀ x, back (f x) = x) (r : Result α) :
    mapResult back (mapResult f r) = r := by
  cases r <;> simp [mapResult, inverse]

@[simp] theorem axis_index (x : A.Axis3) :
    NavierChannel3AccuracySource.cartesian.grid3.Axis3.index x =
      NavierGrid3Source.cartesian.grid3.Axis3.index (axis x) := by cases x <;> rfl

@[simp] theorem axis_equality (x y : A.Axis3) :
    NavierChannel3AccuracySource.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq x y =
      NavierGrid3Source.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3.eq (axis x) (axis y) := by
  cases x <;> cases y <;> rfl

@[simp] theorem axis_inequality (x y : A.Axis3) :
    core.cmp.PartialEq.ne.trait_default
      NavierChannel3AccuracySource.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3 x y =
    core.cmp.PartialEq.ne.trait_default
      NavierGrid3Source.cartesian.grid3.Axis3.Insts.CoreCmpPartialEqAxis3 (axis x) (axis y) := by
  cases x <;> cases y <;> rfl

@[simp] theorem coordinates_call (g : A.ChannelLayout3) (cell : Usize) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.coordinates g cell =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.coordinates (layout g) cell := rfl

@[simp] theorem cell_index_call (g : A.ChannelLayout3) (p : Array Usize 3#usize) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.cell_index g p =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.cell_index (layout g) p := rfl

theorem face_call (g : A.ChannelLayout3) (i : Usize) :
    mapResult (Option.map face)
      (NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face g i) =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i := by
  unfold NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face
    NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face
  repeat' first
    | simp
    | (intro)
    | (split)

@[simp] theorem face_call_back (g : A.ChannelLayout3) (i : Usize) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face g i =
      mapResult (Option.map faceBack)
        (NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i) := by
  have inverse : ∀ o : Option A.ChannelFace3, (Option.map faceBack) (Option.map face o) = o := by
    intro o
    cases o <;> simp only [Option.map_none, Option.map_some, face_back]
  rw [← face_call]
  exact (mapResult_inverse _ _ inverse _).symm

@[simp] theorem face_index_call (g : A.ChannelLayout3) (tail : Usize) (a : A.Axis3) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_index g tail a =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index (layout g) tail (axis a) := by
  cases a <;>
    unfold NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_index
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_index
  all_goals repeat' first | simp | (intro) | (split)

theorem face_bind_call {α : Type} (g : A.ChannelLayout3) (i : Usize)
    (missing : Result α) (use : A.ChannelFace3 → Result α) :
    (do
      let decoded ← NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face g i
      match decoded with | none => missing | some f => use f) =
    (do
      let decoded ← NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i
      match decoded with | none => missing | some f => use (faceBack f)) := by
  rw [face_call_back]
  cases h : NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i with
  | ok o => cases o <;> rfl
  | fail _ => rfl
  | div => rfl

@[simp] theorem component_neighbor_call (g : A.ChannelLayout3) (i : Usize) (a : A.Axis3) (forward : Bool) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.component_neighbor g i a forward =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor (layout g) i (axis a) forward := by
  unfold NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.component_neighbor
    NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor
  simp only [face_call_back, bind_mapResult]
  cases called : NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i with
  | fail _ => rfl
  | div => rfl
  | ok value =>
    cases value
    all_goals repeat' first | rfl | (constructor) | simp_all | (intro) | (split)

theorem layout_getters (g : A.ChannelLayout3) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.impl.shape g =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.shape (layout g) ∧
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.face_count g =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face_count (layout g) := ⟨rfl, rfl⟩

@[simp] theorem shape_call (g : A.ChannelLayout3) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.impl.shape g =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.shape (layout g) := rfl

theorem face_getters (f : A.ChannelFace3) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.tail f =
      NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.tail (face f) ∧
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.head f =
      NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.head (face f) ∧
    mapResult axis (NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.axis f) =
      NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.axis (face f) := ⟨rfl, rfl, rfl⟩

attribute [local simp]
  NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.tail
  NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.head
  NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelFace3.impl.axis
  NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.tail
  NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.head
  NavierGrid3Source.cartesian.channel3.layout.ChannelFace3.impl.axis
  NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.impl.shape

@[simp] theorem wall_call (g : A.ChannelLayout3) (i : Usize) (lower : Bool) :
    mapResult (Option.map wall)
      (NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.wall g i lower) =
      NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall (layout g) i lower := by
  unfold NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.wall
    NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall
  simp only [face_call_back, mapResult_bind, bind_mapResult]
  cases called : NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i with
  | fail _ => rfl
  | div => rfl
  | ok value =>
    cases value
    all_goals repeat' first | rfl | (constructor) | simp_all | (intro) | (split)

theorem centered_boundary_call (g : A.ChannelLayout3) (i : Usize) (a : A.Axis3) (forward : Bool) :
    mapResult (Option.map boundary)
      (NavierChannel3AccuracySource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary g i a forward) =
      NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary (layout g) i (axis a) forward := by
  unfold NavierChannel3AccuracySource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary
    NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary
  simp only [face_call_back, mapResult_bind, bind_mapResult]
  cases called : NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.face (layout g) i with
  | fail _ => rfl
  | div => rfl
  | ok value =>
    cases value
    all_goals repeat' first | rfl | (constructor) | simp_all | (intro) | (split)
    all_goals subst_vars
    all_goals repeat' first | rfl | (constructor) | simp_all | (intro) | (split)

theorem centered_boundary_call_back (g : A.ChannelLayout3) (i : Usize) (a : A.Axis3) (forward : Bool) :
    NavierChannel3AccuracySource.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary g i a forward =
      mapResult (Option.map boundaryBack)
        (NavierGrid3Source.cartesian.channel3.advection_layout.ChannelLayout3.centered_boundary (layout g) i (axis a) forward) := by
  have inverse : ∀ o : Option A.CenteredBoundary3, (Option.map boundaryBack) (Option.map boundary o) = o := by
    intro o
    cases o <;> simp only [Option.map_none, Option.map_some, boundary_back]
  rw [← centered_boundary_call]
  exact (mapResult_inverse _ _ inverse _).symm

theorem wall_call_back (g : A.ChannelLayout3) (i : Usize) (lower : Bool) :
    NavierChannel3AccuracySource.cartesian.channel3.layout.ChannelLayout3.wall g i lower =
      mapResult (Option.map wallBack)
        (NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.wall (layout g) i lower) := by
  have inverse : ∀ o : Option A.WallCoefficient3, (Option.map wallBack) (Option.map wall o) = o := by
    intro o
    cases o <;> simp only [Option.map_none, Option.map_some, wall_back]
  rw [← wall_call]
  exact (mapResult_inverse _ _ inverse _).symm

end Navier.Channel3.Certificate.SourceGeometry
