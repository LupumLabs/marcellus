import Max.Arithmetic.BoxTransferGeometry

/-! The table population and public forwarding of the registered box transfer. -/

namespace Max.BoxTransferAssembly

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer
open Max.BoxTransferGeometry

set_option autoImplicit false

theorem index_read {α : Type} (values : Slice α) (i : Usize) (bound : i.val < values.length) :
    values.index_usize i = ok values.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem bound]

theorem successor (i : Usize) {length : Nat} (bound : i.val < length) (size : length ≤ Usize.max) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have fits : i.val + (1#usize : Usize).val ≤ Usize.max := by
    change i.val + 1 ≤ Usize.max
    omega
  exact spec_imp_exists (Usize.add_spec fits)

/-- Knot coordinate shared by admission and table assembly. -/
def tick (grid : Slice U16) (i : Nat) : Nat :=
  (grid.val[i]?.getD 0#u16).val

theorem tick_get (grid : Slice U16) (i : Usize) (bound : i.val < grid.length) :
    grid.val[i.val].val = tick grid i.val := by
  simp [tick, List.getElem?_eq_getElem bound]

private theorem promoted_tick (grid : Slice U16) (i : Usize) (bound : i.val < grid.length) :
    (core.convert.num.FromU64U16.from grid.val[i.val]).val = tick grid i.val := by
  change (UScalar.cast .U64 grid.val[i.val]).val = _
  rw [U16.cast_U64_val_eq, tick_get grid i bound]

/-- A grid has the supported length and strictly increasing adjacent ticks. -/
structure ValidGrid (grid : Slice U16) : Prop where
  size : 2 ≤ grid.length ∧ grid.length ≤ 64
  ordered : ∀ i, i + 1 < grid.length → tick grid i < tick grid (i + 1)

/-- The table scale is a positive common multiple of the admitted widths. -/
structure GridScale (grid : Slice U16) (multiple : U64) : Prop extends ValidGrid grid where
  positive : 0 < multiple.val
  divides : ∀ i, i + 1 < grid.length → tick grid (i + 1) - tick grid i ∣ multiple.val

private theorem knot_hat_execution (grid : Slice U16) (i : Usize) (bound : i.val < grid.length) :
    ∃ hat : Std.Array U64 3#usize, knot_hat grid i = ok hat ∧
      hat.val[0].val = tick grid (i.val - 1) ∧
      hat.val[1].val = tick grid i.val ∧
      hat.val[2].val = tick grid (min (i.val + 1) (grid.length - 1)) := by
  obtain ⟨next, nextRun, nextVal⟩ := successor i bound grid.length_ineq
  have left : ∃ pos : Usize, (if i = 0#usize then ok i else i - 1#usize) = ok pos ∧
      pos.val = i.val - 1 := by
    by_cases isZero : i = 0#usize
    · exact ⟨i, if_pos isZero, by rw [isZero]; rfl⟩
    · have positive : (1#usize : Usize).val ≤ i.val := by
        change 1 ≤ i.val
        have nonzero : i.val ≠ 0 := fun h => isZero (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨p, ran, value, _⟩ := spec_imp_exists (Usize.sub_spec positive)
      exact ⟨p, by rwa [if_neg isZero], value⟩
  obtain ⟨l, leftRun, leftVal⟩ := left
  let r := if next.val < grid.length then next else i
  have rightRun : (if next < Slice.len grid then ok next else ok i) = ok r := by
    by_cases inRange : next.val < grid.length
    · simp [UScalar.lt_equiv, inRange, r]
    · simp [UScalar.lt_equiv, inRange, r]
  have rightVal : r.val = min (i.val + 1) (grid.length - 1) := by
    by_cases inRange : next.val < grid.length
    · simp only [r, if_pos inRange, nextVal]
      exact (min_eq_left (by omega)).symm
    · simp only [r, if_neg inRange]
      omega
  have leftBound : l.val < grid.length := by omega
  have rightBound : r.val < grid.length := by omega
  let hat := Array.make 3#usize [
    core.convert.num.FromU64U16.from grid.val[l.val],
    core.convert.num.FromU64U16.from grid.val[i.val],
    core.convert.num.FromU64U16.from grid.val[r.val]]
  refine ⟨hat, ?_, ?_, ?_, ?_⟩
  · simp only [knot_hat, leftRun, nextRun, rightRun, index_read grid l leftBound,
      index_read grid i bound, index_read grid r rightBound, lift, bind_tc_ok, hat]
  · rw [← leftVal]
    exact promoted_tick grid l leftBound
  · exact promoted_tick grid i bound
  · rw [← rightVal]
    exact promoted_tick grid r rightBound

private theorem previous_divides {knots : Slice U16} {multiple : U64}
    (grid : GridScale knots multiple) {i : Nat} (bound : i < knots.length)
    (positive : tick knots (i - 1) < tick knots i) :
    tick knots i - tick knots (i - 1) ∣ multiple.val := by
  have pred : i - 1 + 1 = i := by
    by_cases isZero : i = 0
    · simp [isZero] at positive
    · omega
  simpa only [pred] using grid.divides (i - 1) (pred ▸ bound)

private theorem next_divides {knots : Slice U16} {multiple : U64}
    (grid : GridScale knots multiple) {i : Nat} (bound : i < knots.length)
    (positive : tick knots i < tick knots (min (i + 1) (knots.length - 1))) :
    tick knots (min (i + 1) (knots.length - 1)) - tick knots i ∣ multiple.val := by
  have ahead : i + 1 < knots.length := by
    by_contra! last
    have clamp : min (i + 1) (knots.length - 1) = i := by omega
    simp [clamp] at positive
  simpa only [min_eq_left (by omega : i + 1 ≤ knots.length - 1)] using grid.divides i ahead

private def tableWidth (knots intervals : Slice U16) (hatMajor : Bool) : Nat :=
  if hatMajor then intervals.length - 1 else knots.length

private def hatIndex (knots intervals : Slice U16) (hatMajor : Bool) (k : Nat) : Nat :=
  if hatMajor then k / tableWidth knots intervals hatMajor else k % tableWidth knots intervals hatMajor

private def intervalIndex (knots intervals : Slice U16) (hatMajor : Bool) (k : Nat) : Nat :=
  if hatMajor then k % tableWidth knots intervals hatMajor else k / tableWidth knots intervals hatMajor

private def slotGeometry (knots intervals : Slice U16) (hat interval : Nat) : OverlapGeometry :=
  ⟨tick knots (hat - 1), tick knots hat, tick knots (min (hat + 1) (knots.length - 1)),
    tick intervals interval, tick intervals (interval + 1)⟩

private def TableSlot (knots intervals : Slice U16) (hatMajor : Bool) (scale k : Nat) (value : U64) : Prop :=
  StoredAverage
    (slotGeometry knots intervals (hatIndex knots intervals hatMajor k) (intervalIndex knots intervals hatMajor k))
    scale value.val

private theorem slot_bounds (knots intervals : Slice U16) (hatMajor : Bool)
    (knotsSize : 2 ≤ knots.length) (intervalsSize : 2 ≤ intervals.length)
    (k : Nat) (bound : k < knots.length * (intervals.length - 1)) :
    0 < tableWidth knots intervals hatMajor ∧
      hatIndex knots intervals hatMajor k < knots.length ∧
      intervalIndex knots intervals hatMajor k + 1 < intervals.length := by
  cases hatMajor
  · have pos : 0 < knots.length := by omega
    refine ⟨pos, Nat.mod_lt _ pos, ?_⟩
    have divBound : k / knots.length < intervals.length - 1 := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rwa [Nat.mul_comm]
    change k / knots.length + 1 < intervals.length
    omega
  · have pos : 0 < intervals.length - 1 := by omega
    refine ⟨pos, (Nat.div_lt_iff_lt_mul pos).mpr bound, ?_⟩
    have modBound := Nat.mod_lt k pos
    change k % (intervals.length - 1) + 1 < intervals.length
    omega

private theorem fill_step (values : Slice U64) (knots intervals : Slice U16)
    (hatMultiple intervalMultiple : U64) (hatMajor : Bool) (stride offset : Usize)
    (knotsScale : GridScale knots hatMultiple) (intervalsScale : GridScale intervals intervalMultiple)
    (denominator : axisScale hatMultiple.val intervalMultiple.val ≤ U64.max)
    (strideVal : stride.val = tableWidth knots intervals hatMajor)
    (length : values.length = knots.length * (intervals.length - 1))
    (index : offset.val < values.length) :
    ∃ result : U64, ∃ next : Usize,
      fill_axis_loop.body knots intervals hatMultiple intervalMultiple hatMajor stride values offset =
        ok (cont (values.set offset result, next)) ∧
      TableSlot knots intervals hatMajor (axisScale hatMultiple.val intervalMultiple.val) offset.val result ∧
      next.val = offset.val + 1 := by
  have ⟨stridePositive, hatBound, intBound⟩ :=
    slot_bounds knots intervals hatMajor knotsScale.size.1 intervalsScale.size.1 offset.val (length ▸ index)
  have nonzero : stride.val ≠ 0 := by rw [strideVal]; exact stridePositive.ne'
  obtain ⟨major, divRun, majorVal⟩ := UScalar.div_spec offset nonzero
  obtain ⟨minor, modRun, minorVal⟩ := spec_imp_exists (UScalar.rem_spec offset nonzero)
  let h := if hatMajor then major else minor
  let i := if hatMajor then minor else major
  have selection : (if hatMajor then ok (major, minor) else ok (minor, major)) = ok (h, i) := by
    cases hatMajor <;> rfl
  have chosenHat : h.val = hatIndex knots intervals hatMajor offset.val := by
    cases hatMajor <;> simp [h, hatIndex, majorVal, minorVal, strideVal]
  have chosenInt : i.val = intervalIndex knots intervals hatMajor offset.val := by
    cases hatMajor <;> simp [i, intervalIndex, majorVal, minorVal, strideVal]
  have hRange : h.val < knots.length := chosenHat ▸ hatBound
  have iRange : i.val + 1 < intervals.length := chosenInt ▸ intBound
  have lowRange : i.val < intervals.length := by omega
  obtain ⟨upper, upperRun, upperVal⟩ := successor i lowRange intervals.length_ineq
  have upperRange : upper.val < intervals.length := upperVal ▸ iRange
  let low := core.convert.num.FromU64U16.from intervals.val[i.val]
  let high := core.convert.num.FromU64U16.from intervals.val[upper.val]
  have lowVal : low.val = tick intervals i.val := promoted_tick intervals i lowRange
  have highVal : high.val = tick intervals (i.val + 1) := by
    rw [← upperVal]
    exact promoted_tick intervals upper upperRange
  obtain ⟨hat, hatRun, aVal, peakVal, bVal⟩ := knot_hat_execution knots h hRange
  have minimum : low.val < high.val := by rw [lowVal, highVal]; exact intervalsScale.ordered i.val iRange
  have intervalDivides : high.val - low.val ∣ intervalMultiple.val := by
    rw [lowVal, highVal]
    exact intervalsScale.divides i.val iRange
  have left : WingScale hat.val[0].val hat.val[1].val low.val high.val hatMultiple.val intervalMultiple.val := by
    refine ⟨minimum, knotsScale.positive, intervalsScale.positive, ?_, intervalDivides, denominator⟩
    rw [aVal, peakVal]
    exact previous_divides knotsScale hRange
  have right : WingScale hat.val[1].val hat.val[2].val low.val high.val hatMultiple.val intervalMultiple.val := by
    refine ⟨minimum, knotsScale.positive, intervalsScale.positive, ?_, intervalDivides, denominator⟩
    rw [peakVal, bVal]
    exact next_divides knotsScale hRange
  obtain ⟨result, ran, _, _⟩ := average_hat_volume hat low high hatMultiple intervalMultiple left right
  obtain ⟨updated, updateRun, updateVal⟩ := spec_imp_exists (Slice.update_spec values offset result index)
  obtain ⟨next, nextRun, nextVal⟩ := successor offset index values.length_ineq
  refine ⟨result, next, ?_, ?_, nextVal⟩
  · simp only [fill_axis_loop.body, UScalar.lt_equiv, Slice.len_val, index, if_true, divRun, modRun,
      bind_tc_ok, selection]
    change (do
      let lo ← intervals.index_usize i
      let j ← i + 1#usize
      let hi ← intervals.index_usize j
      let a ← knot_hat knots h
      let value ← average_hat a (core.convert.num.FromU64U16.from lo)
        (core.convert.num.FromU64U16.from hi) hatMultiple intervalMultiple
      let changed ← values.update offset value
      let k ← offset + 1#usize
      ok (cont (changed, k))) = _
    simp only [low, high] at ran
    simp only [index_read intervals i lowRange, upperRun, index_read intervals upper upperRange,
      bind_tc_ok, hatRun, ran, updateRun, updateVal, nextRun]
  · refine ⟨hat, low, high, hatMultiple, intervalMultiple, result, ?_, rfl, left, right, ran, rfl⟩
    simp only [slotGeometry, ← chosenHat, ← chosenInt, aVal, peakVal, bVal, lowVal, highVal]

/-- A completed table records every hat average in the layout chosen by
the native caller. This includes empty-overlap zeros and boundary hats. -/
def TableComplete (values : Slice U64) (knots intervals : Slice U16) (hatMajor : Bool) (scale : Nat) : Prop :=
  values.length = knots.length * (intervals.length - 1) ∧
    ∀ offset : Nat, ∀ bound : offset < values.length,
      TableSlot knots intervals hatMajor scale offset values.val[offset]

private theorem fill_loop (values : Slice U64) (knots intervals : Slice U16)
    (hatMultiple intervalMultiple : U64) (hatMajor : Bool) (stride offset : Usize)
    (knotsScale : GridScale knots hatMultiple) (intervalsScale : GridScale intervals intervalMultiple)
    (denominator : axisScale hatMultiple.val intervalMultiple.val ≤ U64.max)
    (strideVal : stride.val = tableWidth knots intervals hatMajor)
    (length : values.length = knots.length * (intervals.length - 1))
    (filled : ∀ k : Nat, ∀ bound : k < values.length, k < offset.val →
      TableSlot knots intervals hatMajor (axisScale hatMultiple.val intervalMultiple.val) k values.val[k]) :
    ∃ out : Slice U64, fill_axis_loop values knots intervals hatMultiple intervalMultiple hatMajor stride offset =
      ok out ∧ TableComplete out knots intervals hatMajor (axisScale hatMultiple.val intervalMultiple.val) := by
  by_cases inRange : offset.val < values.length
  · obtain ⟨result, next, step, good, nextVal⟩ := fill_step values knots intervals hatMultiple intervalMultiple
      hatMajor stride offset knotsScale intervalsScale denominator strideVal length inRange
    let changed := values.set offset result
    have sameLength : changed.length = values.length := by simp [changed, Slice.set, Slice.setAtNat]
    have changedSlots (k : Nat) (bound : k < changed.length) (earlier : k < next.val) :
        TableSlot knots intervals hatMajor (axisScale hatMultiple.val intervalMultiple.val) k changed.val[k] := by
      have oldBound : k < values.length := sameLength ▸ bound
      have pos : k ≤ offset.val := by rw [nextVal] at earlier; omega
      by_cases last : k = offset.val
      · subst k
        simpa [changed, Slice.set, Slice.setAtNat, List.getElem_set] using good
      · have old := filled k oldBound (lt_of_le_of_ne pos last)
        simpa [changed, Slice.set, Slice.setAtNat, List.getElem_set, last, Ne.symm last] using old
    obtain ⟨out, ran, table⟩ := fill_loop changed knots intervals hatMultiple intervalMultiple hatMajor
      stride next knotsScale intervalsScale denominator strideVal (sameLength.trans length) changedSlots
    refine ⟨out, ?_, table⟩
    change loop _ (values, offset) = _
    rw [loop.eq_1]
    dsimp only
    rw [step]
    exact ran
  · refine ⟨values, ?_, length, ?_⟩
    · change loop _ (values, offset) = _
      rw [loop.eq_1]
      simp [fill_axis_loop.body, UScalar.lt_equiv, inRange]
    · intro k bound
      exact filled k bound (by omega)
termination_by values.length - offset.val
decreasing_by
  rw [nextVal]
  have same : (values.set offset result).length = values.length := sameLength
  rw [same]
  omega

/-- Every slot of the actual Rust table filler is the indicated volume
average. The two layouts share the same checked native loop. -/
theorem fill_axis_execution (values : Slice U64) (knots intervals : Slice U16)
    (hatMultiple intervalMultiple : U64) (hatMajor : Bool)
    (knotsScale : GridScale knots hatMultiple) (intervalsScale : GridScale intervals intervalMultiple)
    (denominator : axisScale hatMultiple.val intervalMultiple.val ≤ U64.max)
    (length : values.length = knots.length * (intervals.length - 1)) :
    ∃ out : Slice U64, fill_axis values knots intervals hatMultiple intervalMultiple hatMajor = ok out ∧
      TableComplete out knots intervals hatMajor (axisScale hatMultiple.val intervalMultiple.val) := by
  have stride : ∃ n : Usize,
      (if hatMajor then Slice.len intervals - 1#usize else ok (Slice.len knots)) = ok n ∧
      n.val = tableWidth knots intervals hatMajor := by
    cases hatMajor
    · exact ⟨Slice.len knots, rfl, rfl⟩
    · have enough : (1#usize : Usize).val ≤ (Slice.len intervals).val := by
        change 1 ≤ intervals.length
        have := intervalsScale.size.1
        omega
      obtain ⟨n, ran, value, _⟩ := spec_imp_exists (Usize.sub_spec enough)
      exact ⟨n, ran, value⟩
  obtain ⟨stride, strideRun, width⟩ := stride
  obtain ⟨out, ran, table⟩ := fill_loop values knots intervals hatMultiple intervalMultiple hatMajor
    stride 0#usize knotsScale intervalsScale denominator width length (by intro k _ impossible; cases impossible)
  exact ⟨out, by simp [fill_axis, strideRun, ran], table⟩

/-- The native axis tables record the normal and the transverse averages in
opposite layouts, at the same scale. -/
def AxisAssembled (table : AxisMeasures) (conductor field : Slice U16)
    (cMultiple fMultiple : U64) : Prop :=
  table.field_knots.val = field.length ∧
  TableComplete (alloc.vec.Vec.deref table.normal) conductor field true (axisScale cMultiple.val fMultiple.val) ∧
  TableComplete (alloc.vec.Vec.deref table.transverse) field conductor false (axisScale cMultiple.val fMultiple.val)

private theorem minimum_ks (grid : Slice U16) (size : 2 ≤ grid.length) :
    ∃ count : Usize, Slice.len grid - 1#usize = ok count ∧ count.val = grid.length - 1 := by
  have enough : (1#usize : Usize).val ≤ (Slice.len grid).val := by
    change 1 ≤ grid.length
    omega
  obtain ⟨count, ran, value, _⟩ := spec_imp_exists (Usize.sub_spec enough)
  exact ⟨count, ran, value⟩

private theorem portable_capacity (n : Nat) (bound : n ≤ 2 ^ 18) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with eq | eq
  · rw [eq, U32.max_eq]
    exact bound.trans (by decide)
  · rw [eq, U64.max_eq]
    exact bound.trans (by decide)

private theorem buffer_size {α : Type} (n : Usize) (x : α) :
    (alloc.vec.Vec.deref (buffer n x)).length = n.val := by
  simp [buffer, Slice.length, alloc.vec.Vec.deref, alloc.slice.Slice.into_vec]

open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

/-- An accepted native axis assembly populates every registered slot from
its actual input knots and per-grid width multiples. Allocation failure
returns the native allocation refusal before a table can be returned. -/
theorem measures_execution (allocation : Bool × Bool) (conductor field : Slice U16)
    (cMultiple fMultiple : U64) (cs : GridScale conductor cMultiple) (fs : GridScale field fMultiple)
    (denominator : axisScale cMultiple.val fMultiple.val ≤ U64.max) :
    ∃ result, measures allocation conductor field cMultiple fMultiple = ok result ∧
      (match result with
        | .Ok table => AxisAssembled table conductor field cMultiple fMultiple
        | .Err error => error = .Allocation ∧ allocation ≠ (true, true)) := by
  obtain ⟨cCells, cSub, cVal⟩ := minimum_ks conductor cs.size.1
  obtain ⟨fCells, fSub, fVal⟩ := minimum_ks field fs.size.1
  have normalFits : (Slice.len conductor).val * fCells.val ≤ Usize.max := by
    apply portable_capacity
    rw [Slice.len_val, fVal]
    exact (Nat.mul_le_mul cs.size.2 ((Nat.sub_le ..).trans fs.size.2)).trans (by decide)
  have transverseFits : cCells.val * (Slice.len field).val ≤ Usize.max := by
    apply portable_capacity
    rw [Slice.len_val, cVal]
    exact (Nat.mul_le_mul ((Nat.sub_le ..).trans cs.size.2) fs.size.2).trans (by decide)
  obtain ⟨lengthN, normalMul, sizeN⟩ := spec_imp_exists (Usize.mul_spec normalFits)
  obtain ⟨lengthT, transverseMul, sizeT⟩ := spec_imp_exists (Usize.mul_spec transverseFits)
  obtain ⟨availableN, availableT⟩ := allocation
  cases availableN
  · exact ⟨.Err .Allocation,
      by simp [measures, fSub, normalMul, zeroed, branch, from_residual], by simp⟩
  cases availableT
  · exact ⟨.Err .Allocation,
      by simp [measures, fSub, normalMul, cSub, transverseMul, zeroed, branch, from_residual], by simp⟩
  let normal := alloc.vec.Vec.deref (buffer lengthN (0#u64))
  let transverse := alloc.vec.Vec.deref (buffer lengthT (0#u64))
  have sizeNormal : normal.length = conductor.length * (field.length - 1) := by
    rw [show normal.length = lengthN.val from buffer_size _ _, sizeN, Slice.len_val, fVal]
  have sizeTransverse : transverse.length = field.length * (conductor.length - 1) := by
    rw [show transverse.length = lengthT.val from buffer_size _ _, sizeT, Slice.len_val, cVal, Nat.mul_comm]
  have exchange : axisScale fMultiple.val cMultiple.val = axisScale cMultiple.val fMultiple.val := by
    simp [axisScale, Nat.mul_right_comm]
  obtain ⟨n, nr, nt⟩ :=
    fill_axis_execution normal conductor field cMultiple fMultiple true cs fs denominator sizeNormal
  obtain ⟨t, tr, tt⟩ :=
    fill_axis_execution transverse field conductor fMultiple cMultiple false fs cs
      (exchange ▸ denominator) sizeTransverse
  let table : AxisMeasures := ⟨Slice.len field, alloc.slice.Slice.into_vec n, alloc.slice.Slice.into_vec t⟩
  refine ⟨.Ok table, ?_, ?_⟩
  · simp only [measures, fSub, cSub, normalMul, transverseMul, bind_tc_ok, zeroed, if_true, branch, lift, alloc.vec.Vec.deref_mut]
    change (do
      let n ← fill_axis normal conductor field cMultiple fMultiple true
      let t ← fill_axis transverse field conductor fMultiple cMultiple false
      ok (core.result.Result.Ok (AxisMeasures.mk (Slice.len field) (alloc.slice.Slice.into_vec n)
        (alloc.slice.Slice.into_vec t)))) = _
    simp only [nr, tr, bind_tc_ok, table]
  · exact ⟨rfl, nt, exchange ▸ tt⟩

open Max.RegisteredBoxTransfer

/-- Grid coordinates in the pure volume model. -/
def gridKnots (grid : Dimension → Slice U16) : GridKnots := fun d => (grid d).val.map UScalar.val

private theorem tick_model (grid : Slice U16) (i : Nat) :
    ((grid.val.map UScalar.val)[i]?).getD 0 = tick grid i := by
  rw [List.getElem?_map]
  cases eq : grid.val[i]? <;> simp [tick, eq]

private theorem slot_geometry_model (knots intervals : Slice U16) (hat interval : Nat) :
    overlapAt (knots.val.map UScalar.val) (intervals.val.map UScalar.val) hat interval =
      slotGeometry knots intervals hat interval := by
  simp only [overlapAt, slotGeometry, List.length_map, tick_model, Slice.length]

/-- The physical index domains for a face and an edge in their registered grids. -/
def PairBounds (conductor field : Dimension → Slice U16) (face edge : BoxIndex) : Prop :=
  ∀ d : Dimension, if d = axis face.axis then
    lowerKnot face d < (conductor d).length ∧ lowerKnot edge d + 1 < (field d).length
  else
    lowerKnot face d + 1 < (conductor d).length ∧ lowerKnot edge d < (field d).length

private theorem linear_bound (row col n stride : Nat) (rowBound : row < n) (colBound : col < stride) :
    row * stride + col < n * stride := by
  calc
    row * stride + col < row * stride + stride := Nat.add_lt_add_left colBound _
    _ = (row + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * stride := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt rowBound)

private theorem major_index (row col stride : Nat) (bound : col < stride) :
    (row * stride + col) / stride = row := by
  have positive := Nat.zero_lt_of_lt bound
  rw [Nat.mul_comm row stride, Nat.mul_add_div positive, Nat.div_eq_of_lt bound, add_zero]

private theorem minor_index (row col stride : Nat) (bound : col < stride) :
    (row * stride + col) % stride = col := Nat.mul_add_mod_of_lt bound

/-- Geometry no longer needs an independent premise about the contents of
an accepted table. Its successful native population establishes the slot
values using the actual grid inputs. -/
theorem registered_pair_from_tables (measures : Tables)
    (conductor field : Dimension → Slice U16) (cMultiples fMultiples : Dimension → U64)
    (face edge : BoxIndex)
    (coordinates : axis face.axis = axis edge.axis → PairBounds conductor field face edge)
    (tables : ∀ d, AxisAssembled (slot measures d) (conductor d) (field d) (cMultiples d) (fMultiples d))
    (fieldSize : ∀ d, 2 ≤ (field d).length) :
    RegisteredPair measures (gridKnots conductor) (gridKnots field)
      (fun d => axisScale (cMultiples d).val (fMultiples d).val) face edge := by
  intro alignedAxes
  have pair (d : Dimension) :
      let table := slot measures d
      let normal := decide (d = axis face.axis)
      let c := lowerKnot face d
      let f := lowerKnot edge d
      (2 ≤ table.field_knots.val ∧ f < stride table normal ∧
        c * stride table normal + f < (entries table normal).val.length) ∧
      StoredAverage (overlapGeometry (gridKnots conductor) (gridKnots field) face edge d)
        (axisScale (cMultiples d).val (fMultiples d).val) (factor measures face edge d) := by
    let table := slot measures d
    let c := lowerKnot face d
    let f := lowerKnot edge d
    obtain ⟨fieldKnots, normal, transverse⟩ := tables d
    have count : 2 ≤ table.field_knots.val := by rw [fieldKnots]; exact fieldSize d
    have knotsCount : table.field_knots.val = (field d).length := fieldKnots
    by_cases aligned : d = axis face.axis
    · have slots := coordinates alignedAxes d
      rw [if_pos aligned] at slots
      obtain ⟨cBound, fBound⟩ : c < (conductor d).length ∧ f + 1 < (field d).length := slots
      have fSlot : f < (field d).length - 1 := by omega
      have index := linear_bound c f _ _ cBound fSlot
      rw [← normal.1] at index
      have boolNormal : decide (d = axis face.axis) = true := decide_eq_true aligned
      simp only [boolNormal, stride, entries, if_true]
      refine ⟨⟨count, ?_, ?_⟩, ?_⟩
      · change f < table.field_knots.val - 1
        rwa [knotsCount]
      · change c * (table.field_knots.val - 1) + f < table.normal.val.length
        rw [knotsCount]
        exact index
      · have inside : c * ((field d).length - 1) + f < table.normal.val.length := index
        have stored := normal.2 (c * ((field d).length - 1) + f) index
        change TableSlot (conductor d) (field d) true _ _ table.normal.val[c * ((field d).length - 1) + f] at stored
        have expected : factor measures face edge d = table.normal.val[c * ((field d).length - 1) + f].val := by
          change entryValue table (decide (d = axis face.axis)) c f = _
          simp only [boolNormal, entryValue, entries, stride, if_true, knotsCount]
          rw [List.getElem?_eq_getElem inside]
          rfl
        rw [expected, overlapGeometry, if_pos aligned]
        simp only [gridKnots, slot_geometry_model]
        change StoredAverage (slotGeometry (conductor d) (field d) c f) _ _
        simpa only [TableSlot, hatIndex, intervalIndex, tableWidth, if_true, major_index c f _ fSlot,
          minor_index c f _ fSlot] using stored
    · have slots := coordinates alignedAxes d
      rw [if_neg aligned] at slots
      obtain ⟨cBound, fBound⟩ : c + 1 < (conductor d).length ∧ f < (field d).length := slots
      have cSlot : c < (conductor d).length - 1 := by omega
      have index := linear_bound c f _ _ cSlot fBound
      rw [Nat.mul_comm ((conductor d).length - 1), ← transverse.1] at index
      have boolNormal : decide (d = axis face.axis) = false := decide_eq_false aligned
      simp only [boolNormal, stride, entries, Bool.false_eq_true, if_false]
      refine ⟨⟨count, ?_, ?_⟩, ?_⟩
      · change f < table.field_knots.val
        rwa [knotsCount]
      · change c * table.field_knots.val + f < table.transverse.val.length
        rw [knotsCount]
        exact index
      · have inside : c * (field d).length + f < table.transverse.val.length := index
        have stored := transverse.2 (c * (field d).length + f) index
        change TableSlot (field d) (conductor d) false _ _ table.transverse.val[c * (field d).length + f] at stored
        have expected : factor measures face edge d = table.transverse.val[c * (field d).length + f].val := by
          change entryValue table (decide (d = axis face.axis)) c f = _
          simp only [boolNormal, entryValue, entries, stride, Bool.false_eq_true, if_false, knotsCount]
          rw [List.getElem?_eq_getElem inside]
          rfl
        rw [expected, overlapGeometry, if_neg aligned]
        simp only [gridKnots, slot_geometry_model]
        change StoredAverage (slotGeometry (field d) (conductor d) f c) _ _
        simpa only [TableSlot, hatIndex, intervalIndex, tableWidth, Bool.false_eq_true, if_false,
          major_index c f _ fBound, minor_index c f _ fBound] using stored
  exact ⟨fun d => (pair d).1, fun d => (pair d).2⟩

/-- Native assembled tables and the registered row/column index domains
establish the conditions for both contractions without a table-value premise. -/
theorem registered_from_assembled
    (measures : Tables) (conductor field : Dimension → Slice U16)
    (cMultiples fMultiples : Dimension → U64) (faces edges : Slice BoxIndex)
    (tables : ∀ d, AxisAssembled (slot measures d) (conductor d) (field d) (cMultiples d) (fMultiples d))
    (fieldSize : ∀ d, 2 ≤ (field d).length)
    (positive : ∀ d, 0 < axisScale (cMultiples d).val (fMultiples d).val)
    (denominator : tensorScale (fun d => axisScale (cMultiples d).val (fMultiples d).val) ≤ U64.max)
    (coordinates : ∀ face ∈ faces.val, ∀ edge ∈ edges.val,
      axis face.axis = axis edge.axis → PairBounds conductor field face edge) :
    Registered measures faces edges :=
  register_volume measures (gridKnots conductor) (gridKnots field)
    (fun d => axisScale (cMultiples d).val (fMultiples d).val) faces edges positive denominator
    (fun face fmem edge emem =>
      registered_pair_from_tables measures conductor field cMultiples fMultiples face edge
        (coordinates face fmem edge emem) tables fieldSize)

end Max.BoxTransferAssembly
