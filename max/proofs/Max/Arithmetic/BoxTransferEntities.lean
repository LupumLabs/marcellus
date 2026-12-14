import Max.Arithmetic.BoxTransferAssembly
import Mathlib.Data.List.Nodup

/-! Counts and ordering of the native tensor-box faces and edges. -/

namespace Max.BoxTransferEntities

open Aeneas Aeneas.Std Result WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.RegisteredBoxTransfer
open Max.BoxTransferGeometry (lowerKnot)
open Max.BoxTransferAssembly (PairBounds)

set_option autoImplicit false

/-- The supported knot counts of the three grid coordinates. -/
def ValidSizes (knots : Array Usize 3#usize) : Prop :=
  ∀ d : Dimension, 2 ≤ (slot knots d).val ∧ (slot knots d).val ≤ 64

/-- Face normals and transverse edge directions use knot counts. The other
directions use the number of intervals between adjacent knots. -/
def extent (knots : Array Usize 3#usize) (face : Bool) (direction : circuit.Axis)
    (d : Dimension) : Nat :=
  let n := (slot knots d).val
  if d = axis direction then
    if face then n else n - 1
  else
    if face then n - 1 else n

private theorem extent_bounds (knots : Array Usize 3#usize) (face : Bool)
    (direction : circuit.Axis) (d : Dimension) (valid : ValidSizes knots) :
    0 < extent knots face direction d ∧ extent knots face direction d ≤ 64 := by
  obtain ⟨low, high⟩ := valid d
  simp only [extent]
  split <;> split <;> exact ⟨by omega, by omega⟩

/-- A registered entity is identified by its orientation and lower indices. -/
structure EntityIndex where
  axis : circuit.Axis
  x : Nat
  y : Nat
  z : Nat

def EntityIndex.coordinate (entity : EntityIndex) (d : Dimension) : Nat :=
  ![entity.x, entity.y, entity.z] d

def entityIndex (entity : BoxIndex) : EntityIndex :=
  ⟨entity.axis, lowerKnot entity 0, lowerKnot entity 1, lowerKnot entity 2⟩

theorem entityIndex_coordinate (entity : BoxIndex) (d : Dimension) :
    (entityIndex entity).coordinate d = lowerKnot entity d := by
  fin_cases d <;> rfl

/-- Within one orientation x changes slowest and z changes fastest. -/
def axisBoxes (direction : circuit.Axis) (nx ny nz : Nat) : List EntityIndex :=
  (List.range nx).flatMap fun x =>
    (List.range ny).flatMap fun y =>
      (List.range nz).map fun z => ⟨direction, x, y, z⟩

/-- The native order is X, Y, Z, each with increasing x, y, and z indices. -/
def boxOrder (knots : Array Usize 3#usize) (face : Bool) : List EntityIndex :=
  let boxes (direction : circuit.Axis) :=
    axisBoxes direction (extent knots face direction 0) (extent knots face direction 1)
      (extent knots face direction 2)
  boxes .X ++ boxes .Y ++ boxes .Z

private def axisBoxCount (knots : Array Usize 3#usize) (face : Bool)
    (direction : circuit.Axis) : Nat :=
  extent knots face direction 0 * extent knots face direction 1 * extent knots face direction 2

def boxCount (knots : Array Usize 3#usize) (face : Bool) : Nat :=
  axisBoxCount knots face .X + axisBoxCount knots face .Y + axisBoxCount knots face .Z

theorem axisBoxes_length (direction : circuit.Axis) (nx ny nz : Nat) :
    (axisBoxes direction nx ny nz).length = nx * ny * nz := by
  simp [axisBoxes, List.length_flatMap, Nat.mul_assoc]

theorem boxOrder_length (knots : Array Usize 3#usize) (face : Bool) :
    (boxOrder knots face).length = boxCount knots face := by
  simp [boxOrder, boxCount, axisBoxCount, axisBoxes_length, Nat.add_assoc]

theorem boxCount_positive (knots : Array Usize 3#usize) (face : Bool) (valid : ValidSizes knots) :
    0 < boxCount knots face := by
  have positive : 0 < axisBoxCount knots face .X :=
    Nat.mul_pos (Nat.mul_pos (extent_bounds knots face .X 0 valid).1
      (extent_bounds knots face .X 1 valid).1) (extent_bounds knots face .X 2 valid).1
  unfold boxCount
  omega

private theorem axisBoxCount_le (knots : Array Usize 3#usize) (face : Bool)
    (direction : circuit.Axis) (valid : ValidSizes knots) :
    axisBoxCount knots face direction ≤ 64 * 64 * 64 :=
  Nat.mul_le_mul (Nat.mul_le_mul (extent_bounds knots face direction 0 valid).2
    (extent_bounds knots face direction 1 valid).2) (extent_bounds knots face direction 2 valid).2

theorem boxCount_le (knots : Array Usize 3#usize) (face : Bool) (valid : ValidSizes knots) :
    boxCount knots face ≤ 3 * 64 ^ 3 := by
  have x := axisBoxCount_le knots face .X valid
  have y := axisBoxCount_le knots face .Y valid
  have z := axisBoxCount_le knots face .Z valid
  unfold boxCount
  omega

theorem mem_axisBoxes (direction : circuit.Axis) (nx ny nz : Nat) (entity : EntityIndex) :
    entity ∈ axisBoxes direction nx ny nz ↔
      entity.axis = direction ∧ entity.x < nx ∧ entity.y < ny ∧ entity.z < nz := by
  simp only [axisBoxes, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨x, xBound, y, yBound, z, zBound, rfl⟩
    exact ⟨rfl, xBound, yBound, zBound⟩
  · obtain ⟨a, x, y, z⟩ := entity
    rintro ⟨rfl, xBound, yBound, zBound⟩
    exact ⟨x, xBound, y, yBound, z, zBound, rfl⟩

/-- Membership verifies the three coordinate extents of the entity's own axis. -/
theorem mem_boxOrder (knots : Array Usize 3#usize) (face : Bool) (entity : EntityIndex) :
    entity ∈ boxOrder knots face ↔
      ∀ d : Dimension, entity.coordinate d < extent knots face entity.axis d := by
  have range_iff :
      (∀ d : Dimension, entity.coordinate d < extent knots face entity.axis d) ↔
        entity.x < extent knots face entity.axis 0 ∧
        entity.y < extent knots face entity.axis 1 ∧
        entity.z < extent knots face entity.axis 2 := by
    constructor
    · intro bound
      exact ⟨bound 0, bound 1, bound 2⟩
    · rintro ⟨x, y, z⟩ d
      fin_cases d <;> first | exact x | exact y | exact z
  rw [range_iff]
  rcases entity with ⟨direction, x, y, z⟩
  cases direction <;> simp [boxOrder, mem_axisBoxes]

theorem axisBoxes_nodup (direction : circuit.Axis) (nx ny nz : Nat) :
    (axisBoxes direction nx ny nz).Nodup := by
  unfold axisBoxes
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro x _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro y _
      exact List.nodup_range.map (fun _ _ h => congrArg EntityIndex.z h)
    · apply List.nodup_range.imp
      intro y y' distinct entity left right
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp left
      obtain ⟨z', _, eq⟩ := List.mem_map.mp right
      exact distinct (congrArg EntityIndex.y eq).symm
  · apply List.nodup_range.imp
    intro x x' distinct entity left right
    obtain ⟨_, _, leftRow⟩ := List.mem_flatMap.mp left
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp leftRow
    obtain ⟨_, _, rightRow⟩ := List.mem_flatMap.mp right
    obtain ⟨_, _, eq⟩ := List.mem_map.mp rightRow
    exact distinct (congrArg EntityIndex.x eq).symm

private theorem axisBoxes_disjoint {a b : circuit.Axis} (distinct : a ≠ b) (nx ny nz mx my mz : Nat) :
    List.Disjoint (axisBoxes a nx ny nz) (axisBoxes b mx my mz) := by
  intro entity left right
  have l : entity.axis = a := ((mem_axisBoxes a nx ny nz entity).mp left).1
  have r : entity.axis = b := ((mem_axisBoxes b mx my mz entity).mp right).1
  exact distinct (l.symm.trans r)

theorem boxOrder_nodup (knots : Array Usize 3#usize) (face : Bool) :
    (boxOrder knots face).Nodup := by
  simp only [boxOrder, List.nodup_append', axisBoxes_nodup, true_and]
  refine ⟨axisBoxes_disjoint (by simp) .., ?_⟩
  intro entity inXY inZ
  rcases List.mem_append.mp inXY with inX | inY
  · exact axisBoxes_disjoint (by simp : circuit.Axis.X ≠ .Z) _ _ _ _ _ _ inX inZ
  · exact axisBoxes_disjoint (by simp : circuit.Axis.Y ≠ .Z) _ _ _ _ _ _ inY inZ

theorem registration_nodup (boxes : List BoxIndex)
    (knots : Array Usize 3#usize) (face : Bool)
    (order : boxes.map entityIndex = boxOrder knots face) :
    boxes.Nodup := by
  apply List.Nodup.of_map entityIndex
  rw [order]
  exact boxOrder_nodup knots face


/-- A box read from its native registration has the corresponding canonical index. -/
theorem entityIndex_atBox (boxes : Slice BoxIndex) (knots : Array Usize 3#usize) (face : Bool)
    (order : boxes.val.map entityIndex = boxOrder knots face) (i : Nat) (bound : i < boxes.length) :
    some (entityIndex (atBox boxes i)) = (boxOrder knots face)[i]? := by
  simp only [← order, atBox, List.getElem?_map, List.getElem?_eq_getElem bound,
    Option.getD_some, Option.map_some]

/-- Bounds on each native coordinate in its entity's own direction. -/
def InBounds (knots : Array Usize 3#usize) (face : Bool) (entity : BoxIndex) : Prop :=
  ∀ d : Dimension, lowerKnot entity d < extent knots face entity.axis d

theorem in_bounds (boxes : List BoxIndex) (knots : Array Usize 3#usize) (face : Bool)
    (order : boxes.map entityIndex = boxOrder knots face) (entity : BoxIndex) (member : entity ∈ boxes) :
    InBounds knots face entity := by
  have registered : entityIndex entity ∈ boxOrder knots face := by
    rw [← order]
    exact List.mem_map_of_mem member
  intro d
  have bound := (mem_boxOrder knots face (entityIndex entity)).mp registered d
  rw [entityIndex_coordinate] at bound
  exact bound

/-- Equal orientations match the native coordinate domains used by the overlap tables. -/
theorem pair_bounds (conductor field : Dimension → Slice U16)
    (conductorSizes fieldSizes : Array Usize 3#usize)
    (conductorLength : ∀ d, (slot conductorSizes d).val = (conductor d).length)
    (fieldLength : ∀ d, (slot fieldSizes d).val = (field d).length)
    (face edge : BoxIndex) (faceBounds : InBounds conductorSizes true face)
    (edgeBounds : InBounds fieldSizes false edge) (aligned : axis face.axis = axis edge.axis) :
    PairBounds conductor field face edge := by
  intro d
  have c := faceBounds d
  have f := edgeBounds d
  by_cases normal : d = axis face.axis
  · have edgeNormal : d = axis edge.axis := normal.trans aligned
    simp only [extent, if_pos normal, if_pos edgeNormal, if_true, Bool.false_eq_true, if_false,
      conductorLength, fieldLength] at c f
    exact if_pos normal ▸ ⟨c, by omega⟩
  · have edgeTransverse : d ≠ axis edge.axis := fun h => normal (h.trans aligned.symm)
    simp only [extent, if_neg normal, if_neg edgeTransverse, if_true, Bool.false_eq_true, if_false,
      conductorLength, fieldLength] at c f
    exact if_neg normal ▸ ⟨by omega, f⟩

theorem array_read {α : Type} (values : Array α 3#usize) (d : Dimension) (i : Usize)
    (index : i.val = d.val) : Array.index_usize values i = ok (slot values d) := by
  have bound : i.val < values.val.length := by simp [index]
  obtain ⟨out, run, value⟩ := spec_imp_exists (Array.index_usize_spec values i bound)
  refine run.trans (congrArg ok ?_)
  simpa [slot, index] using value

private theorem extent_word (knots : Array Usize 3#usize) (a i : Usize) (face : Bool)
    (direction : circuit.Axis) (d : Dimension)
    (aVal : a.val = (axis direction).val) (iVal : i.val = d.val) (valid : ValidSizes knots) :
    ∃ out : Usize, (if (a = i) != face then slot knots d - 1#usize else ok (slot knots d)) =
      ok out ∧ out.val = extent knots face direction d := by
  have canSubtract : (1#usize : Usize).val ≤ (slot knots d).val :=
    Nat.le_trans (by decide : 1 ≤ 2) (valid d).1
  obtain ⟨predWord, predRun, predVal, _⟩ := spec_imp_exists (Usize.sub_spec canSubtract)
  have sameAxis : a = i ↔ d = axis direction := by
    rw [UScalar.eq_equiv, aVal, iVal, Fin.ext_iff]
    exact eq_comm
  by_cases aligned : d = axis direction
  · have same : a = i := sameAxis.mpr aligned
    cases face
    · exact ⟨predWord, by simpa [same] using predRun, by simpa [extent, aligned] using predVal⟩
    · exact ⟨slot knots d, by simp [same], by simp [extent, aligned]⟩
  · have different : a ≠ i := fun h => aligned (sameAxis.mp h)
    cases face
    · exact ⟨slot knots d, by simp [different], by simp [extent, aligned]⟩
    · exact ⟨predWord, by simpa [different] using predRun, by simpa [extent, aligned] using predVal⟩

/-- The three native extent coordinates are the knot or interval counts
selected by the entity orientation and kind. -/
theorem entity_shape_execution (knots : Array Usize 3#usize) (a : Usize) (face : Bool)
    (direction : circuit.Axis) (aVal : a.val = (axis direction).val) (valid : ValidSizes knots) :
    ∃ shape : Array Usize 3#usize, entity_shape knots a face = ok shape ∧
      ∀ d : Dimension, (slot shape d).val = extent knots face direction d := by
  obtain ⟨x, xRun, xVal⟩ := extent_word knots a 0#usize face direction 0 aVal rfl valid
  obtain ⟨y, yRun, yVal⟩ := extent_word knots a 1#usize face direction 1 aVal rfl valid
  obtain ⟨z, zRun, zVal⟩ := extent_word knots a 2#usize face direction 2 aVal rfl valid
  refine ⟨Array.make 3#usize [x, y, z], ?_, ?_⟩
  · simp only [entity_shape, array_read knots 0 0#usize rfl, array_read knots 1 1#usize rfl,
      array_read knots 2 2#usize rfl, bind_tc_ok, xRun, yRun]
    by_cases adjust : (a = 2#usize) != face
    · simp only [if_pos adjust] at zRun ⊢
      simp only [zRun, bind_tc_ok]
    · simp only [if_neg adjust] at zRun ⊢
      cases zRun
      rfl
  · intro d
    fin_cases d <;> first | exact xVal | exact yVal | exact zVal

private theorem count_fits {count : Nat} (small : count ≤ 3 * 64 ^ 3) : count ≤ Usize.max := by
  rcases Usize.bounds_eq with bound | bound
  · rw [bound, U32.max_eq]
    exact small.trans (by decide)
  · rw [bound, U64.max_eq]
    exact small.trans (by decide)

private theorem shape_count_execution (knots : Array Usize 3#usize) (a : Usize) (face : Bool)
    (direction : circuit.Axis) (aVal : a.val = (axis direction).val) (valid : ValidSizes knots) :
    ∃ count : Usize, shape_count knots a face = ok count ∧
      count.val = axisBoxCount knots face direction := by
  obtain ⟨shape, shapeRun, values⟩ := entity_shape_execution knots a face direction aVal valid
  have bound (d : Dimension) : (slot shape d).val ≤ 64 := by
    rw [values d]
    exact (extent_bounds knots face direction d valid).2
  have xyBound : (slot shape 0).val * (slot shape 1).val ≤ 64 * 64 :=
    Nat.mul_le_mul (bound 0) (bound 1)
  obtain ⟨xy, xyRun, xyVal⟩ := spec_imp_exists (Usize.mul_spec (count_fits (xyBound.trans (by decide))))
  have xyzBound : xy.val * (slot shape 2).val ≤ 64 * 64 * 64 := by
    rw [xyVal]
    exact Nat.mul_le_mul xyBound (bound 2)
  obtain ⟨xyz, xyzRun, xyzVal⟩ := spec_imp_exists (Usize.mul_spec (count_fits (xyzBound.trans (by decide))))
  refine ⟨xyz, ?_, ?_⟩
  · simp only [shape_count, shapeRun, array_read shape 0 0#usize rfl, array_read shape 1 1#usize rfl,
      array_read shape 2 2#usize rfl, bind_tc_ok, xyRun, xyzRun]
  · rw [xyzVal, xyVal, values 0, values 1, values 2, axisBoxCount]

/-- All intermediate products and sums of the three orientation counts fit
on both supported word widths. The native result is the list cardinality. -/
theorem entity_count_execution (knots : Array Usize 3#usize) (face : Bool) (valid : ValidSizes knots) :
    ∃ count : Usize, entity_count knots face = ok count ∧ count.val = boxCount knots face := by
  obtain ⟨x, xRun, xVal⟩ := shape_count_execution knots 0#usize face .X rfl valid
  obtain ⟨y, yRun, yVal⟩ := shape_count_execution knots 1#usize face .Y rfl valid
  obtain ⟨z, zRun, zVal⟩ := shape_count_execution knots 2#usize face .Z rfl valid
  have xyBound : x.val + y.val ≤ 3 * 64 ^ 3 := by
    rw [xVal, yVal]
    exact (Nat.le_add_right _ (axisBoxCount knots face .Z)).trans (boxCount_le knots face valid)
  obtain ⟨xy, xyRun, xyVal⟩ := spec_imp_exists (Usize.add_spec (count_fits xyBound))
  have totalBound : xy.val + z.val ≤ 3 * 64 ^ 3 := by
    rw [xyVal, xVal, yVal, zVal]
    exact boxCount_le knots face valid
  obtain ⟨count, countRun, countVal⟩ := spec_imp_exists (Usize.add_spec (count_fits totalBound))
  refine ⟨count, ?_, ?_⟩
  · simp only [entity_count, xRun, yRun, zRun, xyRun, countRun, bind_tc_ok]
  · rw [countVal, xyVal, xVal, yVal, zVal, boxCount]

end Max.BoxTransferEntities

/-- info: 'Max.BoxTransferEntities.entity_count_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferEntities.entity_count_execution

/-- info: 'Max.BoxTransferEntities.boxOrder_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferEntities.boxOrder_nodup
