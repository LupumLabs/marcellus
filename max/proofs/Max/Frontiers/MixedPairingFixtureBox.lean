import Max.Frontiers.MixedPairingAction

/-! The exact registered coefficients of the native unit-box fixture. -/

namespace Max.MixedPairingFixtureBox

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.BoxTransferAssembly
open Max.BoxTransferEntities Max.BoxTransferGeometry Max.BoxTransferWidth Max.RegisteredBoxTransfer
open Max.MixedPairingAction

set_option autoImplicit false

private theorem unitGrid_fits : 2 ≤ Usize.max := by
  rcases Usize.bounds_eq with bound | bound
  · rw [bound, U32.max_eq]
    decide
  · rw [bound, U64.max_eq]
    decide

private def unitGrid : Slice U16 := ⟨[0#u16, 1#u16], unitGrid_fits⟩

/-- Both sides have knots 0 and 1 on each Cartesian axis. -/
def unitAxis : AxisInput := ⟨unitGrid, unitGrid⟩

/-- Each reservation performed by the native constructor succeeds. -/
def unitAllocation : ConstructorAllocations := ⟨fun _ => (true, true), true, true⟩

private theorem unitGrid_valid : ValidGrid unitGrid := by
  refine ⟨by decide, ?_⟩
  intro i bound
  change i + 1 < 2 at bound
  have index : i = 0 := by omega
  subst i
  decide

private theorem unitAxis_admitted : Admitted unitAxis :=
  ⟨unitGrid_valid, unitGrid_valid, rfl, rfl⟩

private theorem unitGrid_width : widthLCM unitGrid = 1 := by decide

private theorem unitTables {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self)
    (d : Dimension) : AxisAssembled (slot self.measures d) unitGrid unitGrid 1#u64 1#u64 := by
  obtain ⟨conductor, field, widths, assembled⟩ := Construction.assembled construction d
  have sameAxis : axisInput unitAxis unitAxis unitAxis d = unitAxis := by fin_cases d <;> rfl
  rw [sameAxis] at widths assembled
  have conductorExact : conductor = 1#u64 := UScalar.eq_of_val_eq (widths.conductorLCM.trans unitGrid_width)
  have fieldExact : field = 1#u64 := UScalar.eq_of_val_eq (widths.fieldLCM.trans unitGrid_width)
  simpa only [unitAxis, conductorExact, fieldExact] using assembled

private theorem unitFace_count {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self) :
    self.faces.length = 6 :=
  construction.face_count.trans (by decide)

private theorem unitEdge_count {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self) :
    self.edges.length = 12 :=
  construction.edge_count.trans (by decide)

private theorem unitDenominator {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self) :
    self.denominator.val = 8 :=
  (Construction.denominator construction).trans (by decide)

private theorem unitPair_bounds {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self)
    (face : BoxIndex) (faceMember : face ∈ self.faces.val) (edge : BoxIndex) (edgeMember : edge ∈ self.edges.val)
    (aligned : axis face.axis = axis edge.axis) : PairBounds (fun _ => unitGrid) (fun _ => unitGrid) face edge :=
  pair_bounds (fun _ => unitGrid) (fun _ => unitGrid) (conductorSizes unitAxis unitAxis unitAxis)
    (fieldSizes unitAxis unitAxis unitAxis) (by intro d; fin_cases d <;> rfl) (by intro d; fin_cases d <;> rfl)
    face edge (in_bounds _ _ true (Construction.facesOrdered construction) face faceMember)
    (in_bounds _ _ false (Construction.edgesOrdered construction) edge edgeMember) aligned

private theorem unitHat_average (hat interval : Nat) (hatBound : hat < 2) (intervalBound : interval + 1 < 2) :
    (overlapAt [0, 1] [0, 1] hat interval).average = (1 : ℝ) / 2 := by
  have first : interval = 0 := by omega
  subst interval
  have hatCases : hat = 0 ∨ hat = 1 := by omega
  rcases hatCases with rfl | rfl
  · change hatAverage 0 0 1 0 1 = _
    have constant : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have line : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    norm_num [hatAverage, wingAverage, intervalIntegral.integral_sub constant line, integral_one]
  · change hatAverage 0 1 1 0 1 = _
    norm_num [hatAverage, wingAverage]

private theorem unitOverlap_average {face edge : BoxIndex}
    (coordinates : PairBounds (fun _ => unitGrid) (fun _ => unitGrid) face edge) (d : Dimension) :
    (overlapGeometry (gridKnots (fun _ => unitGrid)) (gridKnots (fun _ => unitGrid)) face edge d).average =
      (1 : ℝ) / 2 := by
  have bounds := coordinates d
  unfold overlapGeometry
  split
  · rename_i normal
    rw [if_pos normal] at bounds
    exact unitHat_average _ _ bounds.1 bounds.2
  · rename_i transverse
    rw [if_neg transverse] at bounds
    exact unitHat_average _ _ bounds.2 bounds.1

private theorem unitFactor {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self)
    (face : BoxIndex) (faceMember : face ∈ self.faces.val) (edge : BoxIndex) (edgeMember : edge ∈ self.edges.val)
    (aligned : axis face.axis = axis edge.axis) (d : Dimension) : factor self.measures face edge d = 1 := by
  have coordinates := unitPair_bounds construction face faceMember edge edgeMember
  have registered := registered_pair_from_tables self.measures (fun _ => unitGrid) (fun _ => unitGrid)
    (fun _ => 1#u64) (fun _ => 1#u64) face edge coordinates (unitTables construction) (fun _ => by decide)
  have average := (stored_average _ _ _ ((registered aligned).2 d)).2
  change (factor self.measures face edge d : ℝ) / (2 : Nat) = _ at average
  rw [unitOverlap_average (coordinates aligned) d] at average
  norm_num at average
  exact average

private def orientation (entity : EntityIndex) : Nat := (axis entity.axis).val

private theorem unitFace_orientation (i : Fin 6) :
    ((boxOrder (conductorSizes unitAxis unitAxis unitAxis) true)[i.val]?).map orientation =
      some (i.val / 2) := by
  fin_cases i <;> rfl

private theorem unitEdge_orientation (j : Fin 12) :
    ((boxOrder (fieldSizes unitAxis unitAxis unitAxis) false)[j.val]?).map orientation =
      some (j.val / 4) := by
  fin_cases j <;> rfl

private theorem box_orientation (boxes : Slice BoxIndex) (sizes : Array Usize 3#usize) (face : Bool)
    (order : boxes.val.map entityIndex = boxOrder sizes face) (i direction : Nat) (bound : i < boxes.length)
    (fixture : ((boxOrder sizes face)[i]?).map orientation = some direction) :
    (axis (atBox boxes i).axis).val = direction :=
  Option.some.inj ((congrArg (Option.map orientation) (entityIndex_atBox boxes sizes face order i bound)).trans fixture)

private theorem atBox_member (boxes : Slice BoxIndex) (index : Nat) (bound : index < boxes.length) :
    atBox boxes index ∈ boxes.val := by
  rw [atBox, List.getElem?_eq_getElem bound, Option.getD_some]
  exact List.getElem_mem _

/-- The numerator is one precisely for a face and an edge in the same orientation block. -/
def unitNumerator (i j : Nat) : Nat := if i / 2 = j / 4 then 1 else 0

/-- The numerator read from the registered ordered result agrees with the
entry specified independently by the face and edge ordinals. -/
theorem unitStoredNumerator {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self)
    (i : Fin self.faces.length) (j : Fin self.edges.length) :
    numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) i.val)
      (atBox (alloc.vec.Vec.deref self.edges) j.val) = unitNumerator i.val j.val := by
  let faces := alloc.vec.Vec.deref self.faces
  let edges := alloc.vec.Vec.deref self.edges
  let face := atBox faces i.val
  let edge := atBox edges j.val
  have rowAxis : (axis face.axis).val = i.val / 2 :=
    box_orientation faces _ true (Construction.facesOrdered construction) i.val _ i.isLt
      (unitFace_orientation ⟨i.val, unitFace_count construction ▸ i.isLt⟩)
  have columnAxis : (axis edge.axis).val = j.val / 4 :=
    box_orientation edges _ false (Construction.edgesOrdered construction) j.val _ j.isLt
      (unitEdge_orientation ⟨j.val, unitEdge_count construction ▸ j.isLt⟩)
  have aligned : axis face.axis = axis edge.axis ↔ i.val / 2 = j.val / 4 := by
    rw [← Fin.val_inj, rowAxis, columnAxis]
  change numerator self.measures face edge = _
  by_cases same : axis face.axis = axis edge.axis
  · have factors := unitFactor construction face (atBox_member faces i.val i.isLt)
      edge (atBox_member edges j.val j.isLt) same
    simp only [numerator, if_pos same, factors, Nat.mul_one, unitNumerator, if_pos (aligned.mp same)]
  · simp only [numerator, if_neg same, unitNumerator, if_neg (mt aligned.mpr same)]

private theorem unitReal_baseline {self : BoxTransfer} (construction : Construction unitAxis unitAxis unitAxis self)
    (i : Fin self.faces.length) (j : Fin self.edges.length) :
    realBaseline self i j = (unitNumerator i.val j.val : ℝ) / 8 := by
  change (((numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) i.val)
    (atBox (alloc.vec.Vec.deref self.edges) j.val) : ℚ) / self.denominator.val : ℚ) : ℝ) = _
  rw [unitStoredNumerator construction i j, unitDenominator construction]
  push_cast
  rfl

/-- The actual native constructor succeeds on the unit grids and returns
six faces, twelve edges, and the independently specified exact coefficients. -/
theorem unitBox :
    ∃ self, BoxTransfer.new unitAllocation (conductorAxes unitAxis unitAxis unitAxis)
      (fieldAxes unitAxis unitAxis unitAxis) = ok (.Ok self) ∧
      self.faces.length = 6 ∧ self.edges.length = 12 ∧ self.denominator.val = 8 ∧
      ∀ (i : Fin self.faces.length) (j : Fin self.edges.length),
        realBaseline self i j = (unitNumerator i.val j.val : ℝ) / 8 := by
  have denominatorFits : unitAxis.scale * unitAxis.scale * unitAxis.scale ≤ U64.max := by
    rw [U64.max_eq]
    decide
  obtain ⟨self, ran, construction⟩ := new_execution_available unitAllocation unitAxis unitAxis unitAxis
    unitAxis_admitted unitAxis_admitted unitAxis_admitted denominatorFits (by decide) ⟨fun _ => rfl, rfl, rfl⟩
  exact ⟨self, ran, unitFace_count construction, unitEdge_count construction,
    unitDenominator construction, unitReal_baseline construction⟩

end Max.MixedPairingFixtureBox

/-- info: 'Max.MixedPairingFixtureBox.unitStoredNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingFixtureBox.unitStoredNumerator

/-- info: 'Max.MixedPairingFixtureBox.unitBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.MixedPairingFixtureBox.unitBox
