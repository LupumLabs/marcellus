import Max.Arithmetic.BoxTransferActions
import Max.Arithmetic.BoxTransferMatchingGeometry

/-! Physical coefficients and actions on the originally admitted box grids. -/

namespace Max.BoxTransferPhysical

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer
open Max.BoxTransferAssembly Max.BoxTransferConstructor Max.BoxTransferEntities
open Max.BoxTransferGeometry Max.BoxTransferMatchingGeometry Max.RegisteredBoxTransfer
open scoped BigOperators

set_option autoImplicit false

private abbrev conductor (x y z : AxisInput) (d : Dimension) : Slice U16 :=
  (axisInput x y z d).conductor

private abbrev field (x y z : AxisInput) (d : Dimension) : Slice U16 :=
  (axisInput x y z d).field

/-- The physical volume pairing with the original conductor and field knots. -/
noncomputable def physicalCoefficient (x y z : AxisInput) (face edge : BoxIndex) : ℝ :=
  volumeCoefficient (gridKnots (conductor x y z)) (gridKnots (field x y z)) face edge

/-- The native orders and normalized table entries describe the original grids. -/
structure PhysicalRegistration (x y z : AxisInput) (self : BoxTransfer) : Prop where
  facesOrdered : self.faces.val.map entityIndex = boxOrder (conductorSizes x y z) true
  edgesOrdered : self.edges.val.map entityIndex = boxOrder (fieldSizes x y z) false
  denominatorPositive : 0 < self.denominator.val
  entry : ∀ (face : BoxIndex) (_ : face ∈ self.faces.val) (edge : BoxIndex) (_ : edge ∈ self.edges.val),
    (numerator self.measures face edge : ℝ) / (self.denominator.val : ℝ) =
      physicalCoefficient x y z face edge

private theorem orders_pair_bounds (x y z : AxisInput) {self : BoxTransfer}
    (faces : self.faces.val.map entityIndex = boxOrder (conductorSizes x y z) true)
    (edges : self.edges.val.map entityIndex = boxOrder (fieldSizes x y z) false)
    (face : BoxIndex) (faceMember : face ∈ self.faces.val)
    (edge : BoxIndex) (edgeMember : edge ∈ self.edges.val) :
    axis face.axis = axis edge.axis → PairBounds (conductor x y z) (field x y z) face edge := by
  have conductorLength (d : Dimension) :
      (slot (conductorSizes x y z) d).val = (conductor x y z d).length := by
    fin_cases d <;> rfl
  have fieldLength (d : Dimension) :
      (slot (fieldSizes x y z) d).val = (field x y z d).length := by
    fin_cases d <;> rfl
  exact pair_bounds _ _ _ _ conductorLength fieldLength face edge
    (in_bounds _ _ _ faces face faceMember) (in_bounds _ _ _ edges edge edgeMember)

private theorem member_weight {self : BoxTransfer}
    (registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges))
    (face : BoxIndex) (faceMember : face ∈ self.faces.val)
    (edge : BoxIndex) (edgeMember : edge ∈ self.edges.val) :
    ∃ n : U64, weight self.measures face edge = ok n ∧ n.val = numerator self.measures face edge :=
  weight_execution self.measures face edge (registered.indexed face faceMember edge edgeMember)
    (registered.pairFits face faceMember edge edgeMember)
    (registered.allFit face faceMember edge edgeMember)

private theorem physical_of_construction {x y z : AxisInput} {self : BoxTransfer}
    (built : Construction x y z self) : PhysicalRegistration x y z self := by
  classical
  have report := Construction.assembled built
  unfold AxisAssembledAtLCM at report
  choose cWidth fWidth widths tables using report
  let scales (d : Dimension) := axisScale (cWidth d).val (fWidth d).val
  have scaleExact (d : Dimension) : scales d = (axisInput x y z d).scale :=
    congrArg₂ axisScale (widths d).conductorLCM (widths d).fieldLCM
  have denominator : tensorScale scales = self.denominator.val := by
    rw [tensorScale, scaleExact 0, scaleExact 1, scaleExact 2]
    change x.scale * y.scale * z.scale = self.denominator.val
    exact (Construction.denominator built).symm
  have positive (d : Dimension) : 0 < scales d :=
    Nat.mul_pos (Nat.mul_pos (by decide) (widths d).conductorScale.positive)
      (widths d).fieldScale.positive
  have fits : tensorScale scales ≤ U64.max := by
    rw [denominator]
    scalar_tac
  have faces := Construction.facesOrdered built
  have edges := Construction.edgesOrdered built
  refine ⟨faces, edges, ?_, ?_⟩
  · rw [← denominator]
    exact Nat.mul_pos (Nat.mul_pos (positive 0) (positive 1)) (positive 2)
  · intro face faceMember edge edgeMember
    have pair := registered_pair_from_tables self.measures (conductor x y z) (field x y z)
      cWidth fWidth face edge
      (orders_pair_bounds x y z faces edges face faceMember edge edgeMember)
      tables (fun d => (widths d).fieldScale.size.1)
    obtain ⟨n, ran, exactVolume⟩ := weight_volume self.measures (gridKnots (conductor x y z))
      (gridKnots (field x y z)) scales face edge pair positive fits
    have registered := Constructed.registered (Construction.toConstructed built)
    obtain ⟨m, weightRun, value⟩ := member_weight registered face faceMember edge edgeMember
    have same : n = m := Result.ok.inj (ran.symm.trans weightRun)
    simpa only [same, value, denominator, physicalCoefficient] using exactVolume

private theorem physical_of_matching {x y z : AxisInput} {self : BoxTransfer}
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) (matching : Matching x y z)
    (built : Construction (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) self) :
    PhysicalRegistration x y z self := by
  have canonical := physical_of_construction built
  obtain ⟨cSizes, fSizes⟩ := canonical_sizes x y z hx hy hz matching
  have faces : self.faces.val.map entityIndex = boxOrder (conductorSizes x y z) true := by
    simpa only [cSizes] using PhysicalRegistration.facesOrdered canonical
  have edges : self.edges.val.map entityIndex = boxOrder (fieldSizes x y z) false := by
    simpa only [fSizes] using PhysicalRegistration.edgesOrdered canonical
  have originalField : field x y z = conductor x y z := by
    obtain ⟨xm, ym, zm⟩ := matching
    funext d
    fin_cases d <;> first | exact xm.symm | exact ym.symm | exact zm.symm
  have canonicalField : field (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) =
      conductor (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) := by
    funext d
    fin_cases d <;> rfl
  have originalValid (d : Dimension) : ValidGrid (conductor x y z d) := by
    fin_cases d <;> first | exact hx.conductor | exact hy.conductor | exact hz.conductor
  have canonicalValid (d : Dimension) :
      ValidGrid (conductor (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) d) := by
    fin_cases d <;> first | exact (canonical_admitted x hx).conductor |
      exact (canonical_admitted y hy).conductor | exact (canonical_admitted z hz).conductor
  have lengths (d : Dimension) : (conductor x y z d).length =
      (conductor (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) d).length := by
    have length (a : AxisInput) (h : Admitted a) : a.conductor.length = (canonicalAxis a).conductor.length :=
      (unit_length (Slice.len a.conductor) h.conductor.size.2).symm
    fin_cases d <;> first | exact length x hx | exact length y hy | exact length z hz
  refine ⟨faces, edges, PhysicalRegistration.denominatorPositive canonical, ?_⟩
  intro face faceMember edge edgeMember
  have bounds : axis face.axis = axis edge.axis → PairBounds (conductor x y z) (conductor x y z) face edge := by
    simpa only [originalField] using orders_pair_bounds x y z faces edges face faceMember edge edgeMember
  have same : physicalCoefficient x y z face edge =
      physicalCoefficient (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) face edge := by
    unfold physicalCoefficient
    rw [originalField, canonicalField]
    exact matching_volume_eq _ _ originalValid canonicalValid lengths face edge bounds
  exact (PhysicalRegistration.entry canonical face faceMember edge edgeMember).trans same.symm

/-- Either constructor branch returns the original grid orders and physical entries. -/
theorem physical_registration_of_new (allocation : ConstructorAllocations) (x y z : AxisInput)
    (self : BoxTransfer)
    (built : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    PhysicalRegistration x y z self := by
  rcases construction_cases allocation x y z self built with ⟨_, raw⟩ | ⟨_, matching, canonical, _⟩
  · exact physical_of_construction raw
  · obtain ⟨hx, hy, hz, _, _⟩ := new_conditions allocation x y z self built
    exact physical_of_matching hx hy hz matching canonical

private theorem atBox_mem (boxes : Slice BoxIndex) (index : Nat) (bound : index < boxes.length) :
    atBox boxes index ∈ boxes.val := by
  simpa only [atBox, List.getElem?_eq_getElem bound, Option.getD_some] using
    (List.getElem_mem (l := boxes.val) (n := index) bound)

private theorem get_atBox (boxes : Slice BoxIndex) (index : Usize) (bound : index.val < boxes.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice BoxIndex) boxes index =
      ok (some (atBox boxes index.val)) := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, atBox, List.getElem?_eq_getElem bound]

/-- At a registered row and column, the public numerator represents the
physical volume coefficient on the original grids. -/
theorem coefficient_numerator_of_new (allocation : ConstructorAllocations) (x y z : AxisInput)
    (self : BoxTransfer)
    (built : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self))
    (row column : Usize) (rowBound : row.val < self.faces.length) (columnBound : column.val < self.edges.length) :
    ∃ n : U64, BoxTransfer.coefficient_numerator self row column = ok (some n) ∧
      (n.val : ℝ) / (self.denominator.val : ℝ) = physicalCoefficient x y z
        (atBox (alloc.vec.Vec.deref self.faces) row.val) (atBox (alloc.vec.Vec.deref self.edges) column.val) := by
  obtain ⟨registered, _, _⟩ := new_success allocation x y z self built
  have physical := physical_registration_of_new allocation x y z self built
  have faceMember := atBox_mem (alloc.vec.Vec.deref self.faces) row.val rowBound
  have edgeMember := atBox_mem (alloc.vec.Vec.deref self.edges) column.val columnBound
  obtain ⟨n, ran, value⟩ := member_weight registered _ faceMember _ edgeMember
  refine ⟨n, ?_, ?_⟩
  · have readFace := get_atBox (alloc.vec.Vec.deref self.faces) row rowBound
    have readEdge := get_atBox (alloc.vec.Vec.deref self.edges) column columnBound
    simp only [BoxTransfer.coefficient_numerator, readFace, readEdge,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok, ran]
  · rw [value]
    exact PhysicalRegistration.entry physical _ faceMember _ edgeMember

/-- A reserved voltage output contains the original physical row contractions
after division by the returned coefficient denominator. -/
def PhysicalVoltageRows (x y z : AxisInput) (self : BoxTransfer) (input : Slice I32) : Prop :=
  ∃ out, BoxTransfer.voltage true self input = ok (.Ok out) ∧ out.length = self.faces.length ∧
    ∀ row : Nat, ∀ bound : row < out.val.length,
      (out.val[row].val : ℝ) / (self.denominator.val : ℝ) = ∑ column : Fin input.length,
        physicalCoefficient x y z (atBox (alloc.vec.Vec.deref self.faces) row)
          (atBox (alloc.vec.Vec.deref self.edges) column.val) * (input.val[column.val].val : ℝ)

/-- A reserved weak-load output contains the original physical transpose
contractions after division by the returned coefficient denominator. -/
def PhysicalWeakLoadColumns (x y z : AxisInput) (self : BoxTransfer) (input : Slice I32) : Prop :=
  ∃ out, BoxTransfer.weak_load true self input = ok (.Ok out) ∧ out.length = self.edges.length ∧
    ∀ column : Nat, ∀ bound : column < out.val.length,
      (out.val[column].val : ℝ) / (self.denominator.val : ℝ) = ∑ row : Fin input.length,
        physicalCoefficient x y z (atBox (alloc.vec.Vec.deref self.faces) row.val)
          (atBox (alloc.vec.Vec.deref self.edges) column) * (input.val[row.val].val : ℝ)

private theorem physical_contraction {x y z : AxisInput} {self : BoxTransfer}
    (physical : PhysicalRegistration x y z self) (input : Slice I32)
    (faceAt edgeAt : Fin input.length → BoxIndex)
    (faces : ∀ i, faceAt i ∈ self.faces.val) (edges : ∀ i, edgeAt i ∈ self.edges.val)
    (word : Int) (value : word = ∑ i : Fin input.length,
      (numerator self.measures (faceAt i) (edgeAt i) : Int) * input.val[i.val].val) :
    (word : ℝ) / (self.denominator.val : ℝ) = ∑ i : Fin input.length,
      physicalCoefficient x y z (faceAt i) (edgeAt i) * (input.val[i.val].val : ℝ) := by
  rw [value]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_div_right_comm, PhysicalRegistration.entry physical _ (faces i) _ (edges i)]

/-- With valid input shapes and output reservations, the native voltage and
weak-load methods apply the original physical matrix and its transpose. -/
theorem physical_actions_of_new (allocation : ConstructorAllocations) (x y z : AxisInput)
    (self : BoxTransfer)
    (built : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    (∀ input : Slice I32, input.length = self.edges.length → PhysicalVoltageRows x y z self input) ∧
    (∀ input : Slice I32, input.length = self.faces.length → PhysicalWeakLoadColumns x y z self input) := by
  have physical := physical_registration_of_new allocation x y z self built
  obtain ⟨voltage, weakLoad⟩ := Max.BoxTransferActions.actions_of_new allocation x y z self built
  constructor
  · intro input shape
    obtain ⟨out, ran, length, checked⟩ := voltage input shape
    refine ⟨out, ran, length, ?_⟩
    intro row bound
    have rowBound : row < self.faces.length := by rw [← length]; exact bound
    exact physical_contraction physical input
      (fun _ => atBox (alloc.vec.Vec.deref self.faces) row)
      (fun column => atBox (alloc.vec.Vec.deref self.edges) column.val)
      (fun _ => atBox_mem _ _ rowBound)
      (fun column => atBox_mem _ _ (by
        change column.val < self.edges.length
        rw [← shape]
        exact column.isLt)) _ (checked row bound)
  · intro input shape
    obtain ⟨out, ran, length, checked⟩ := weakLoad input shape
    refine ⟨out, ran, length, ?_⟩
    intro column bound
    have columnBound : column < self.edges.length := by rw [← length]; exact bound
    exact physical_contraction physical input
      (fun row => atBox (alloc.vec.Vec.deref self.faces) row.val)
      (fun _ => atBox (alloc.vec.Vec.deref self.edges) column)
      (fun row => atBox_mem _ _ (by
        change row.val < self.faces.length
        rw [← shape]
        exact row.isLt))
      (fun _ => atBox_mem _ _ columnBound) _ (checked column bound)

end Max.BoxTransferPhysical

/-- info: 'Max.BoxTransferPhysical.physical_registration_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferPhysical.physical_registration_of_new

/-- info: 'Max.BoxTransferPhysical.coefficient_numerator_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferPhysical.coefficient_numerator_of_new

/-- info: 'Max.BoxTransferPhysical.physical_actions_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferPhysical.physical_actions_of_new
