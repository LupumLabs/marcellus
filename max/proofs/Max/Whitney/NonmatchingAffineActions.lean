import Max.Arithmetic.BoxTransferActions

/-! Exact native actions for the independently meshed affine unit box. -/

namespace Max.NonmatchingAffineActions

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferConstructor Max.BoxTransferAdmission
open Max.BoxTransferAssembly Max.BoxTransferEntities Max.BoxTransferGeometry Max.BoxTransferWidth
open Max.RegisteredBoxTransfer Max.BoxTransferActions
open scoped BigOperators

set_option autoImplicit false

private theorem smallSlice : ∀ n : Nat, n ≤ 75 → n ≤ Usize.max := by
  intro n small
  rcases Usize.bounds_eq with bound | bound
  · rw [bound, U32.max_eq]
    omega
  · rw [bound, U64.max_eq]
    omega

def conductorGrid : Slice U16 := ⟨[0#u16, 2#u16, 4#u16], smallSlice 3 (by decide)⟩
def fieldX : Slice U16 := ⟨[0#u16, 1#u16, 4#u16], smallSlice 3 (by decide)⟩
def fieldY : Slice U16 := ⟨[0#u16, 3#u16, 4#u16], smallSlice 3 (by decide)⟩
def fieldZ : Slice U16 := ⟨[0#u16, 1#u16, 3#u16, 4#u16], smallSlice 4 (by decide)⟩

def xAxis : AxisInput := ⟨conductorGrid, fieldX⟩
def yAxis : AxisInput := ⟨conductorGrid, fieldY⟩
def zAxis : AxisInput := ⟨conductorGrid, fieldZ⟩

def allocation : ConstructorAllocations := ⟨fun _ => (true, true), true, true⟩

private def fieldGrid (d : Dimension) : Slice U16 := (axisInput xAxis yAxis zAxis d).field
private def cSizes := conductorSizes xAxis yAxis zAxis
private def fSizes := fieldSizes xAxis yAxis zAxis

def faceOrder : List EntityIndex := boxOrder cSizes true
def edgeOrder : List EntityIndex := boxOrder fSizes false

theorem faceOrder_length : faceOrder.length = 36 := by decide
theorem edgeOrder_length : edgeOrder.length = 75 := by decide

def faceAt (i : Fin 36) : EntityIndex := faceOrder[i.val]'(faceOrder_length.symm ▸ i.isLt)
def edgeAt (i : Fin 75) : EntityIndex := edgeOrder[i.val]'(edgeOrder_length.symm ▸ i.isLt)

def sign (positive : Bool) : Int := if positive then 1 else -1

/-- Four times the component of `(1+y-z, z-x, x-y-1)` at the given tick coordinates. -/
private def fieldComponent (a : circuit.Axis) (x y z : Int) : Int :=
  match a with
  | .X => 4 + y - z
  | .Y => z - x
  | .Z => x - y - 4

/-- Exact edge circulation in counts of sixteen per volt. -/
def fieldCount (edge : EntityIndex) : Int :=
  let d := axis edge.axis
  let k := edge.coordinate d
  let width := tick (fieldGrid d) (k + 1) - tick (fieldGrid d) k
  (width : Int) * fieldComponent edge.axis (tick fieldX edge.x) (tick fieldY edge.y) (tick fieldZ edge.z)

/-- Four times the field at the center of the conducting face. The field in
the normal direction is independent of the normal coordinate. -/
private def faceField (face : EntityIndex) : Int :=
  fieldComponent face.axis (2 * (face.x : Int) + 1) (2 * (face.y : Int) + 1) (2 * (face.z : Int) + 1)

private def faceGradient (face : EntityIndex) : Int :=
  match face.axis with
  | .X => 9
  | .Y => -9
  | .Z => 0

/-- Exact conducting-face motional voltage in counts of sixteen per volt. -/
def voltageCount (face : EntityIndex) : Int :=
  (if face.coordinate (axis face.axis) = 1 then 2 else 1) * faceField face

/-- Unit conductivity and quarter-square-metre face areas give eight counts
per amp for the steady flux of `F - s * (9,-9,0)`. -/
def currentCount (positive : Bool) (face : EntityIndex) : Int :=
  (faceField face - 4 * sign positive * faceGradient face) / 2

private def countWord (count : Int) : I32 := ⟨BitVec.ofInt 32 count⟩

def fieldInput : Slice I32 := ⟨edgeOrder.map (countWord ∘ fieldCount), by
  rw [List.length_map, edgeOrder_length]
  exact smallSlice 75 (by decide)⟩

def currentInput (positive : Bool) : Slice I32 := ⟨faceOrder.map (countWord ∘ currentCount positive), by
  rw [List.length_map, faceOrder_length]
  exact smallSlice 36 (by decide)⟩

private theorem conductor_valid : ValidGrid conductorGrid := by
  refine ⟨by decide, ?_⟩
  intro i h
  change i + 1 < 3 at h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals decide

private theorem field_valid (d : Dimension) : ValidGrid (fieldGrid d) := by
  fin_cases d <;> refine ⟨by decide, ?_⟩ <;> intro i h
  · change i + 1 < 3 at h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide
  · change i + 1 < 3 at h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals decide
  · change i + 1 < 4 at h
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals decide

private theorem axis_admitted (d : Dimension) : Admitted (axisInput xAxis yAxis zAxis d) := by
  refine ⟨?_, field_valid d, ?_⟩
  · fin_cases d <;> exact conductor_valid
  · fin_cases d <;> constructor <;> rfl

abbrev Built (self : BoxTransfer) : Prop :=
  BoxTransfer.new allocation (conductorAxes xAxis yAxis zAxis) (fieldAxes xAxis yAxis zAxis) = ok (.Ok self)

/-- The public constructor succeeds at the actual nonmatching grids, with
both registrations and the common exact coefficient denominator. -/
theorem affine_constructor : ∃ self : BoxTransfer, Built self ∧ Construction xAxis yAxis zAxis self := by
  apply new_execution_available allocation xAxis yAxis zAxis
  · exact axis_admitted 0
  · exact axis_admitted 1
  · exact axis_admitted 2
  · rw [U64.max_eq]
    decide
  · decide
  · exact ⟨fun _ => rfl, rfl, rfl⟩

private theorem face_count {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self) :
    self.faces.length = 36 := built.face_count.trans (by decide)

private theorem edge_count {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self) :
    self.edges.length = 75 := built.edge_count.trans (by decide)

private theorem affine_denominator {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self) :
    self.denominator.val = 1152 := (Construction.denominator built).trans (by decide)

private def fieldMultiple (d : Dimension) : U64 := ![3#u64, 3#u64, 2#u64] d

private theorem assembled {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self) (d : Dimension) :
    AxisAssembled (slot self.measures d) conductorGrid (fieldGrid d) 2#u64 (fieldMultiple d) := by
  obtain ⟨c, f, widths, tables⟩ := Construction.assembled built d
  have cExact : c = 2#u64 := UScalar.eq_of_val_eq (widths.conductorLCM.trans (by fin_cases d <;> decide))
  have fExact : f = fieldMultiple d := UScalar.eq_of_val_eq (widths.fieldLCM.trans (by fin_cases d <;> decide))
  have cGrid : (axisInput xAxis yAxis zAxis d).conductor = conductorGrid := by fin_cases d <;> rfl
  simpa only [cExact, fExact, cGrid, fieldGrid] using tables

private def geometry (d : Dimension) (normal : Bool) (c f : Nat) : OverlapGeometry :=
  if normal then
    overlapAt (gridKnots (fun _ => conductorGrid) d) (gridKnots fieldGrid d) c f
  else
    overlapAt (gridKnots fieldGrid d) (gridKnots (fun _ => conductorGrid) d) f c

private def hatMultiple (d : Dimension) (normal : Bool) : Nat :=
  if normal then 2 else (fieldMultiple d).val

private def intervalMultiple (d : Dimension) (normal : Bool) : Nat :=
  if normal then (fieldMultiple d).val else 2

private def WingChecks (g : OverlapGeometry) (hm im : Nat) : Prop :=
  g.low < g.high ∧ 0 < hm ∧ 0 < im ∧
    (g.left < g.peak → g.peak - g.left ∣ hm) ∧
    (g.peak < g.right → g.right - g.peak ∣ hm) ∧
    g.high - g.low ∣ im ∧ axisScale hm im ≤ 18446744073709551615

private instance (g : OverlapGeometry) (hm im : Nat) : Decidable (WingChecks g hm im) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem axis_geometry_checks (d : Dimension) (normal : Bool) (c : Fin 3) (f : Fin 4) :
    (if normal then f.val + 1 < (fieldGrid d).length
      else c.val + 1 < 3 ∧ f.val < (fieldGrid d).length) →
    WingChecks (geometry d normal c.val f.val) (hatMultiple d normal) (intervalMultiple d normal) := by
  revert d normal c f
  decide

private def wingCount (a b low high : Nat) (rising : Bool) (hm im : Nat) : Nat :=
  let x := max a low
  let y := min b high
  let endpoints := if rising then (x - a) + (y - a) else (b - x) + (b - y)
  (y - x) * endpoints * (hm / (b - a)) * (im / (high - low))

private def hatCount (g : OverlapGeometry) (hm im : Nat) : Nat :=
  wingCount g.left g.peak g.low g.high true hm im +
    wingCount g.peak g.right g.low g.high false hm im

private theorem stored_count (g : OverlapGeometry) (hm im val : Nat)
    (stored : StoredAverage g (axisScale hm im) val) (checked : WingChecks g hm im) :
    val = hatCount g hm im := by
  obtain ⟨width, hatPos, intervalPos, leftDiv, rightDiv, intervalDiv, fit⟩ := checked
  rw [← U64.max_eq] at fit
  have first : WingScale g.left g.peak g.low g.high hm im :=
    ⟨width, hatPos, intervalPos, leftDiv, intervalDiv, fit⟩
  have second : WingScale g.peak g.right g.low g.high hm im :=
    ⟨width, hatPos, intervalPos, rightDiv, intervalDiv, fit⟩
  have left : (wingCount g.left g.peak g.low g.high true hm im : ℝ) / axisScale hm im =
      wingAverage g.left g.peak g.low g.high true := wing_volume _ _ _ _ _ _ _ first
  have right : (wingCount g.peak g.right g.low g.high false hm im : ℝ) / axisScale hm im =
      wingAverage g.peak g.right g.low g.high false := wing_volume _ _ _ _ _ _ _ second
  have value := (stored_average g _ _ stored).2
  rw [OverlapGeometry.average, hatAverage, ← left, ← right, ← add_div, ← Nat.cast_add] at value
  have nonzero : (axisScale hm im : ℝ) ≠ 0 := by
    exact_mod_cast (show axisScale hm im ≠ 0 from Nat.ne_of_gt (by unfold axisScale; positivity))
  exact_mod_cast (div_left_inj' nonzero).mp value

private def factorAt (d : Dimension) (normal : Bool) (c f : Nat) : Nat :=
  hatCount (geometry d normal c f) (hatMultiple d normal) (intervalMultiple d normal)

private def modelNumerator (face edge : EntityIndex) : Nat :=
  if axis face.axis = axis edge.axis then
    let factor (d : Dimension) :=
      factorAt d (decide (d = axis face.axis)) (face.coordinate d) (edge.coordinate d)
    factor 0 * factor 1 * factor 2
  else 0

private theorem atBox_member (boxes : Slice BoxIndex) (k : Nat) (bound : k < boxes.length) :
    atBox boxes k ∈ boxes.val := by
  rw [atBox, List.getElem?_eq_getElem bound, Option.getD_some]
  exact List.getElem_mem _

private theorem stored_numerator {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self)
    (face edge : BoxIndex) (fm : face ∈ self.faces.val) (em : edge ∈ self.edges.val) :
    numerator self.measures face edge = modelNumerator (entityIndex face) (entityIndex edge) := by
  by_cases aligned : axis face.axis = axis edge.axis
  · have bounds := pair_bounds (fun _ => conductorGrid) fieldGrid cSizes fSizes
      (by intro d; fin_cases d <;> rfl) (by intro d; fin_cases d <;> rfl)
      face edge (in_bounds _ _ true (Construction.facesOrdered built) face fm)
      (in_bounds _ _ false (Construction.edgesOrdered built) edge em)
    have registered := registered_pair_from_tables self.measures (fun _ => conductorGrid) fieldGrid
      (fun _ => 2#u64) fieldMultiple face edge bounds (assembled built)
      (by intro d; fin_cases d <;> decide)
    have factorExact (d : Dimension) : factor self.measures face edge d =
        factorAt d (decide (d = axis face.axis)) (lowerKnot face d) (lowerKnot edge d) := by
      let normal := decide (d = axis face.axis)
      let c := lowerKnot face d
      let f := lowerKnot edge d
      have stored := ((registered aligned).2 d)
      have checked := bounds aligned d
      have width : (fieldGrid d).length ≤ 4 := by fin_cases d <;> decide
      have geom : overlapGeometry (gridKnots (fun _ => conductorGrid)) (gridKnots fieldGrid) face edge d =
          geometry d normal c f := by
        simp [overlapGeometry, geometry, normal, c, f]
      have scale : axisScale (2#u64 : U64).val (fieldMultiple d).val =
          axisScale (hatMultiple d normal) (intervalMultiple d normal) := by
        cases normal
        · change 2 * 2 * (fieldMultiple d).val = 2 * (fieldMultiple d).val * 2
          ac_rfl
        · rfl
      change StoredAverage _ (axisScale (2#u64 : U64).val (fieldMultiple d).val) _ at stored
      rw [geom, scale] at stored
      have bounded : if normal then c < 3 ∧ f + 1 < (fieldGrid d).length
          else c + 1 < 3 ∧ f < (fieldGrid d).length := by
        by_cases h : d = axis face.axis <;> simpa [PairBounds, normal, h, c, f, conductorGrid] using checked
      have cBound : c < 3 := by split at bounded <;> omega
      have fBound : f < 4 := by split at bounded <;> omega
      have valid : WingChecks (geometry d normal c f) (hatMultiple d normal) (intervalMultiple d normal) := by
        refine axis_geometry_checks d normal ⟨c, cBound⟩ ⟨f, fBound⟩ ?_
        by_cases h : normal = true
        · rw [if_pos h] at bounded ⊢
          exact bounded.2
        · rw [if_neg h] at bounded ⊢
          exact bounded
      exact stored_count _ _ _ _ stored valid
    have same : axis (entityIndex face).axis = axis (entityIndex edge).axis := aligned
    simp only [numerator, if_pos aligned, modelNumerator, if_pos same, entityIndex_coordinate, factorExact]
    rfl
  · simp [numerator, modelNumerator, entityIndex, aligned]

private def voltageNumerator (face : EntityIndex) : Int :=
  (edgeOrder.map fun edge => (modelNumerator face edge : Int) * fieldCount edge).sum

private def loadNumerator (positive : Bool) (edge : EntityIndex) : Int :=
  (faceOrder.map fun face => (modelNumerator face edge : Int) * currentCount positive face).sum

/-- A half-integer midpoint in tick units samples exactly one affine wing.
The scaled hat omits the normal coordinate from the weak-load column. -/
private def scaledMidpointHat (d : Dimension) (k tickIndex : Nat) : Nat :=
  let g := geometry d false (tickIndex / 2) k
  let midpoint := 2 * tickIndex + 1
  let m := (fieldMultiple d).val
  if 2 * g.left ≤ midpoint ∧ midpoint < 2 * g.peak then
    (midpoint - 2 * g.left) * (m / (g.peak - g.left))
  else if 2 * g.peak ≤ midpoint ∧ midpoint < 2 * g.right then
    (2 * g.right - midpoint) * (m / (g.right - g.peak))
  else 0

private def midpointFactor (d : Dimension) (c f : Nat) : Nat :=
  scaledMidpointHat d f (2 * c) + scaledMidpointHat d f (2 * c + 1)

/-- Independently integrate the transverse edge hats over the two
one-tick pieces of each conducting interval. Constancy of the current
in the normal coordinate leaves one full edge-width integral. -/
def loadReferenceNumerator (positive : Bool) (edge : EntityIndex) : Int :=
  (faceOrder.map fun face =>
    if axis face.axis = axis edge.axis ∧ face.coordinate (axis face.axis) = 0 then
      let factor (d : Dimension) :=
        if d = axis face.axis then axisScale 2 (fieldMultiple d).val
        else midpointFactor d (face.coordinate d) (edge.coordinate d)
      ((factor 0 * factor 1 * factor 2 : Nat) : Int) * currentCount positive face
    else 0).sum

/-- The field input contains the exact physical edge counts without word wrapping. -/
theorem field_input_counts : fieldInput.val.map IScalar.val = edgeOrder.map fieldCount := by decide

/-- Both steady-current inputs fit in the signed input words. -/
theorem current_input_counts (positive : Bool) :
    (currentInput positive).val.map IScalar.val = faceOrder.map (currentCount positive) := by
  cases positive <;> decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem exact_voltage_rows :
    faceOrder.map voltageNumerator = faceOrder.map (fun face => 1152 * voltageCount face) := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem exact_load_columns (positive : Bool) :
    edgeOrder.map (loadNumerator positive) = edgeOrder.map (loadReferenceNumerator positive) := by
  cases positive <;> decide +kernel

private theorem ordered_numerator {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self)
    (i j : Nat) (hi : i < faceOrder.length) (hj : j < edgeOrder.length) :
    numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) i)
        (atBox (alloc.vec.Vec.deref self.edges) j) = modelNumerator faceOrder[i] edgeOrder[j] := by
  let faces := alloc.vec.Vec.deref self.faces
  let edges := alloc.vec.Vec.deref self.edges
  have hf : i < faces.length := by
    change i < self.faces.length
    simpa only [face_count built, faceOrder_length] using hi
  have he : j < edges.length := by
    change j < self.edges.length
    simpa only [edge_count built, edgeOrder_length] using hj
  have faceOrd : some (entityIndex (atBox faces i)) = faceOrder[i]? :=
    entityIndex_atBox faces cSizes true (Construction.facesOrdered built) i hf
  have edgeOrd : some (entityIndex (atBox edges j)) = edgeOrder[j]? :=
    entityIndex_atBox edges fSizes false (Construction.edgesOrdered built) j he
  rw [List.getElem?_eq_getElem hi] at faceOrd
  rw [List.getElem?_eq_getElem hj] at edgeOrd
  rw [stored_numerator built _ _ (atBox_member faces i hf) (atBox_member edges j he),
    Option.some.inj faceOrd, Option.some.inj edgeOrd]

private theorem input_field_length : fieldInput.length = edgeOrder.length := List.length_map ..

private theorem input_current_length (positive : Bool) : (currentInput positive).length = faceOrder.length :=
  List.length_map ..

private theorem sum_indexed (xs : List EntityIndex) (f : EntityIndex → Int) {n : Nat}
    (shape : n = xs.length) : ∑ i : Fin n, f (xs[i.val]'(shape ▸ i.isLt)) = (xs.map f).sum := by
  subst n
  rw [← List.sum_ofFn]
  have mapped := congrArg (List.map f) (List.ofFn_getElem (xs := xs))
  rw [List.map_ofFn] at mapped
  exact congrArg List.sum mapped

private theorem word_at (input : Slice I32) (xs : List EntityIndex) (counts : EntityIndex → Int)
    (words : input.val.map IScalar.val = xs.map counts) (k : Nat) (h : k < input.length)
    (hx : k < xs.length) : input.val[k].val = counts xs[k] := by
  have bound : k < (input.val.map IScalar.val).length := by simpa only [List.length_map] using h
  simpa only [List.getElem_map] using List.getElem_of_eq words bound

private theorem checked_voltage {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self)
    (out : alloc.vec.Vec I128) (shape : out.length = self.faces.length)
    (report : ∀ row : Nat, ∀ bound : row < out.val.length,
      out.val[row].val = ∑ column : Fin fieldInput.length,
        (numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) row)
          (atBox (alloc.vec.Vec.deref self.edges) column.val) : Int) * fieldInput.val[column.val].val) :
    out.val.map IScalar.val = faceOrder.map (fun face => 1152 * voltageCount face) := by
  rw [← exact_voltage_rows]
  apply List.ext_getElem
  · simpa only [List.length_map, face_count built, faceOrder_length] using shape
  · intro i hi ho
    have hb : i < out.val.length := by simpa only [List.length_map] using hi
    have hf : i < faceOrder.length := by simpa only [List.length_map] using ho
    rw [List.getElem_map, List.getElem_map, report i hb, voltageNumerator, ← sum_indexed _ _ input_field_length]
    apply Finset.sum_congr rfl
    intro j _
    have he : j.val < edgeOrder.length := input_field_length ▸ j.isLt
    rw [ordered_numerator built i j.val hf he, word_at fieldInput edgeOrder fieldCount field_input_counts _ j.isLt he]

private theorem checked_load (positive : Bool) {self : BoxTransfer} (built : Construction xAxis yAxis zAxis self)
    (out : alloc.vec.Vec I128) (shape : out.length = self.edges.length)
    (report : ∀ column : Nat, ∀ bound : column < out.val.length,
      out.val[column].val = ∑ row : Fin (currentInput positive).length,
        (numerator self.measures (atBox (alloc.vec.Vec.deref self.faces) row.val)
          (atBox (alloc.vec.Vec.deref self.edges) column) : Int) * (currentInput positive).val[row.val].val) :
    out.val.map IScalar.val = edgeOrder.map (loadReferenceNumerator positive) := by
  rw [← exact_load_columns]
  apply List.ext_getElem
  · simpa only [List.length_map, edge_count built, edgeOrder_length] using shape
  · intro j hj ho
    have hb : j < out.val.length := by simpa only [List.length_map] using hj
    have he : j < edgeOrder.length := by simpa only [List.length_map] using ho
    rw [List.getElem_map, List.getElem_map, report j hb, loadNumerator,
      ← sum_indexed _ _ (input_current_length positive)]
    apply Finset.sum_congr rfl
    intro i _
    have hf : i.val < faceOrder.length := input_current_length positive ▸ i.isLt
    rw [ordered_numerator built i.val j hf he,
      word_at (currentInput positive) faceOrder (currentCount positive) (current_input_counts positive) _ i.isLt hf]

/-- Decode the native face contractions into volts and take the signed
mechanical work against the input fluxes decoded into amps. -/
def signedVoltageWork (positive : Bool) (self : BoxTransfer) (voltage : alloc.vec.Vec I128) : ℚ :=
  -(List.zipWith
    (fun (i v : Int) => ((i : ℚ) / 8) * ((v : ℚ) / ((self.denominator.val : ℚ) * 16)))
    ((currentInput positive).val.map IScalar.val) (voltage.val.map IScalar.val)).sum

/-- Decode the native transposed contractions in amp units and take the
same signed work against the physical edge circulations. -/
def signedLoadWork (self : BoxTransfer) (load : alloc.vec.Vec I128) : ℚ :=
  -(List.zipWith
    (fun (l e : Int) => ((l : ℚ) / ((self.denominator.val : ℚ) * 8)) * ((e : ℚ) / 16))
    (load.val.map IScalar.val) (fieldInput.val.map IScalar.val)).sum

private theorem decoded_pairing (left right : List Int) (a b : ℚ) :
    (List.zipWith (fun (i v : Int) => ((i : ℚ) / a) * ((v : ℚ) / b)) left right).sum =
      ((List.zipWith Int.mul left right).sum : ℚ) / (a * b) := by
  induction left generalizing right with
  | nil => simp
  | cons i is ih =>
    cases right with
    | nil => simp
    | cons v vs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [ih vs, Int.cast_add, add_div]
      change (i : ℚ) / a * ((v : ℚ) / b) + _ = (((i * v : Int) : ℚ) / (a * b)) + _
      rw [Int.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem exact_voltage_work (positive : Bool) :
    (List.zipWith Int.mul (faceOrder.map (currentCount positive))
      (faceOrder.map (fun face => 1152 * voltageCount face))).sum = 1152 * 16 * (19 - 72 * sign positive) := by
  cases positive <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem exact_load_work (positive : Bool) :
    (List.zipWith Int.mul (edgeOrder.map (loadReferenceNumerator positive))
      (edgeOrder.map fieldCount)).sum = 1152 * 16 * (19 - 72 * sign positive) := by
  cases positive <;> decide +kernel

structure NativeActions (positive : Bool) where
  self : BoxTransfer
  voltage : alloc.vec.Vec I128
  load : alloc.vec.Vec I128
  built : Built self
  facesOrdered : self.faces.val.map entityIndex = faceOrder
  edgesOrdered : self.edges.val.map entityIndex = edgeOrder
  faceCount : self.faces.length = 36
  edgeCount : self.edges.length = 75
  denominator : self.denominator.val = 1152
  voltageRun : BoxTransfer.voltage true self fieldInput = ok (.Ok voltage)
  loadRun : BoxTransfer.weak_load true self (currentInput positive) = ok (.Ok load)
  voltageCounts : voltage.val.map IScalar.val = faceOrder.map (fun face => 1152 * voltageCount face)
  loadCounts : load.val.map IScalar.val = edgeOrder.map (loadReferenceNumerator positive)
  voltageWork : signedVoltageWork positive self voltage = 9 * (sign positive : ℚ) - 19 / 8
  loadWork : signedLoadWork self load = 9 * (sign positive : ℚ) - 19 / 8

/-- On the two independently meshed grids the registered native voltage
and transpose actions realize every physical face and edge readout,
and return the same exact signed work at both port orientations. -/
theorem affine_native_actions (positive : Bool) : Nonempty (NativeActions positive) := by
  obtain ⟨self, built, construction⟩ := affine_constructor
  have fieldShape : fieldInput.length = self.edges.length :=
    input_field_length.trans (edgeOrder_length.trans (edge_count construction).symm)
  have currentShape : (currentInput positive).length = self.faces.length :=
    (input_current_length positive).trans (faceOrder_length.trans (face_count construction).symm)
  obtain ⟨runVoltage, runLoad⟩ := actions_of_new allocation xAxis yAxis zAxis self built
  obtain ⟨voltage, voltageRun, voltageShape, voltageReport⟩ := runVoltage fieldInput fieldShape
  obtain ⟨load, loadRun, loadShape, loadReport⟩ := runLoad (currentInput positive) currentShape
  have voltageCounts := checked_voltage construction voltage voltageShape voltageReport
  have loadCounts := checked_load positive construction load loadShape loadReport
  have denominator := affine_denominator construction
  refine ⟨⟨self, voltage, load, built, Construction.facesOrdered construction,
    Construction.edgesOrdered construction, face_count construction, edge_count construction,
    denominator, voltageRun, loadRun, voltageCounts, loadCounts, ?_, ?_⟩⟩
  · rw [signedVoltageWork, current_input_counts, voltageCounts, decoded_pairing, exact_voltage_work, denominator]
    cases positive <;> norm_num [sign]
  · rw [signedLoadWork, field_input_counts, loadCounts, decoded_pairing, exact_load_work, denominator]
    cases positive <;> norm_num [sign]

end Max.NonmatchingAffineActions

/-- info: 'Max.NonmatchingAffineActions.affine_native_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NonmatchingAffineActions.affine_native_actions
