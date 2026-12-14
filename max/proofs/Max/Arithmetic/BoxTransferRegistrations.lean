import Max.Arithmetic.BoxTransferEntities

/-! Native Cartesian registration in the canonical axis and knot order. -/

namespace Max.BoxTransferRegistrations

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferEntities
open Max.BoxTransferAssembly (successor)
open Max.RegisteredBoxTransfer (axis slot)

set_option autoImplicit false

private def rangeFrom (first stop : Nat) : List Nat :=
  List.range' first (stop - first)

private theorem rangeFrom_step {first stop : Nat} (active : first < stop) :
    rangeFrom first stop = first :: rangeFrom (first + 1) stop := by
  have more : stop - first = (stop - (first + 1)) + 1 := by omega
  simp only [rangeFrom, more, List.range'_succ]

private theorem rangeFrom_end {first stop : Nat} (ended : ¬ first < stop) :
    rangeFrom first stop = [] := by
  simp [rangeFrom, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt ended)]

private def rowFrom (a : circuit.Axis) (x y nz first : Nat) : List EntityIndex :=
  (rangeFrom first nz).map fun z => ⟨a, x, y, z⟩

private def planeFrom (a : circuit.Axis) (x ny nz first : Nat) : List EntityIndex :=
  (rangeFrom first ny).flatMap fun y => rowFrom a x y nz 0

private def blockFrom (a : circuit.Axis) (nx ny nz first : Nat) : List EntityIndex :=
  (rangeFrom first nx).flatMap fun x => planeFrom a x ny nz 0

private theorem blockFrom_start (a : circuit.Axis) (nx ny nz : Nat) :
    blockFrom a nx ny nz 0 = axisBoxes a nx ny nz := by
  simp [blockFrom, planeFrom, rowFrom, rangeFrom, axisBoxes, List.range_eq_range']

private abbrev Entries := alloc.vec.Vec BoxIndex

private def Appended (before after : Entries) (suffix : List EntityIndex) : Prop :=
  after.val.map entityIndex = before.val.map entityIndex ++ suffix

private theorem Appended.length {before after : Entries} {suffix : List EntityIndex}
    (appended : Appended before after suffix) : after.length = before.length + suffix.length := by
  simpa only [List.length_map, List.length_append] using congrArg List.length appended

private theorem Appended.trans {before middle after : Entries} {firstPart lastPart : List EntityIndex}
    (first : Appended before middle firstPart) (second : Appended middle after lastPart) :
    Appended before after (firstPart ++ lastPart) := by
  unfold Appended at *
  rw [second, first, List.append_assoc]

private theorem prefix_room {before : Entries} {first rest : List EntityIndex} {capacity : Usize}
    (room : before.length + (first ++ rest).length ≤ capacity.val) :
    before.length + first.length ≤ capacity.val := by
  rw [List.length_append] at room
  omega

private theorem suffix_room {before after : Entries} {first rest : List EntityIndex} {capacity : Usize}
    (room : before.length + (first ++ rest).length ≤ capacity.val)
    (appended : Appended before after first) : after.length + rest.length ≤ capacity.val := by
  rw [appended.length, Nat.add_assoc]
  simpa only [List.length_append] using room

private theorem word_bound (word : Usize) : word.val ≤ Usize.max := by scalar_tac

private theorem row_execution (entries : Entries) (a : circuit.Axis) (nz x y z capacity : Usize)
    (room : entries.length + (rowFrom a x.val y.val nz.val z.val).length ≤ capacity.val) :
    ∃ out : Entries, append_registrations_loop0_loop0_loop0 entries a nz x y z = ok out ∧
      Appended entries out (rowFrom a x.val y.val nz.val z.val) := by
  by_cases active : z.val < nz.val
  · obtain ⟨next, stepRun, stepVal⟩ := successor z active (word_bound nz)
    let item : BoxIndex := ⟨a, Array.make 3#usize [x, y, z]⟩
    have itemIndex : entityIndex item = ⟨a, x.val, y.val, z.val⟩ := rfl
    have split : rowFrom a x.val y.val nz.val z.val =
        [entityIndex item] ++ rowFrom a x.val y.val nz.val next.val := by
      simp [rowFrom, rangeFrom_step active, stepVal, itemIndex]
    rw [split] at room
    have oneRoom : entries.length + 1 ≤ capacity.val := prefix_room room
    have canPush : entries.val.length < Usize.max := by
      have bound := word_bound capacity
      change entries.length < Usize.max
      omega
    obtain ⟨pushed, pushRun, pushVal⟩ := spec_imp_exists (alloc.vec.Vec.push_spec entries item canPush)
    have pushedItem : Appended entries pushed [entityIndex item] := by
      simp [Appended, pushVal]
    obtain ⟨out, ran, appended⟩ :=
      row_execution pushed a nz x y next capacity (suffix_room room pushedItem)
    have pushedNative :
        entries.push (⟨a, Array.make 3#usize [x, y, z]⟩ : BoxIndex) = ok pushed := pushRun
    have step : append_registrations_loop0_loop0_loop0.body a nz x y entries z =
        ok (cont (pushed, next)) := by
      simp [append_registrations_loop0_loop0_loop0.body, active, pushedNative, stepRun]
    refine ⟨out, ?_, ?_⟩
    · change loop _ (entries, z) = _
      rw [loop.eq_1]
      dsimp only
      rw [step]
      exact ran
    · rw [split]
      exact Appended.trans pushedItem appended
  · refine ⟨entries, ?_, ?_⟩
    · change loop _ (entries, z) = _
      rw [loop.eq_1]
      simp [append_registrations_loop0_loop0_loop0.body, active]
    · simp [Appended, rowFrom, rangeFrom_end active]
termination_by nz.val - z.val
decreasing_by omega

private theorem plane_execution (entries : Entries) (a : circuit.Axis) (ny nz x y capacity : Usize)
    (room : entries.length + (planeFrom a x.val ny.val nz.val y.val).length ≤ capacity.val) :
    ∃ out : Entries, append_registrations_loop0_loop0 entries a ny nz x y = ok out ∧
      Appended entries out (planeFrom a x.val ny.val nz.val y.val) := by
  by_cases active : y.val < ny.val
  · obtain ⟨next, stepRun, stepVal⟩ := successor y active (word_bound ny)
    have split : planeFrom a x.val ny.val nz.val y.val =
        rowFrom a x.val y.val nz.val 0 ++ planeFrom a x.val ny.val nz.val next.val := by
      simp [planeFrom, rangeFrom_step active, stepVal]
    rw [split] at room
    obtain ⟨row, rowRun, rowItems⟩ :=
      row_execution entries a nz x y 0#usize capacity (prefix_room room)
    obtain ⟨out, ran, appended⟩ :=
      plane_execution row a ny nz x next capacity (suffix_room room rowItems)
    have step : append_registrations_loop0_loop0.body a ny nz x entries y =
        ok (cont (row, next)) := by
      simp [append_registrations_loop0_loop0.body, active, rowRun, stepRun]
    refine ⟨out, ?_, ?_⟩
    · change loop _ (entries, y) = _
      rw [loop.eq_1]
      dsimp only
      rw [step]
      exact ran
    · rw [split]
      exact Appended.trans rowItems appended
  · refine ⟨entries, ?_, ?_⟩
    · change loop _ (entries, y) = _
      rw [loop.eq_1]
      simp [append_registrations_loop0_loop0.body, active]
    · simp [Appended, planeFrom, rangeFrom_end active]
termination_by ny.val - y.val
decreasing_by omega

private theorem block_execution (entries : Entries) (a : circuit.Axis) (nx ny nz x capacity : Usize)
    (room : entries.length + (blockFrom a nx.val ny.val nz.val x.val).length ≤ capacity.val) :
    ∃ out : Entries, append_registrations_loop0 entries a nx ny nz x = ok out ∧
      Appended entries out (blockFrom a nx.val ny.val nz.val x.val) := by
  by_cases active : x.val < nx.val
  · obtain ⟨next, stepRun, stepVal⟩ := successor x active (word_bound nx)
    have split : blockFrom a nx.val ny.val nz.val x.val =
        planeFrom a x.val ny.val nz.val 0 ++ blockFrom a nx.val ny.val nz.val next.val := by
      simp [blockFrom, rangeFrom_step active, stepVal]
    rw [split] at room
    obtain ⟨plane, planeRun, planeItems⟩ :=
      plane_execution entries a ny nz x 0#usize capacity (prefix_room room)
    obtain ⟨out, ran, appended⟩ :=
      block_execution plane a nx ny nz next capacity (suffix_room room planeItems)
    have step : append_registrations_loop0.body a nx ny nz entries x =
        ok (cont (plane, next)) := by
      simp [append_registrations_loop0.body, active, planeRun, stepRun]
    refine ⟨out, ?_, ?_⟩
    · change loop _ (entries, x) = _
      rw [loop.eq_1]
      dsimp only
      rw [step]
      exact ran
    · rw [split]
      exact Appended.trans planeItems appended
  · refine ⟨entries, ?_, ?_⟩
    · change loop _ (entries, x) = _
      rw [loop.eq_1]
      simp [append_registrations_loop0.body, active]
    · simp [Appended, blockFrom, rangeFrom_end active]
termination_by nx.val - x.val
decreasing_by omega

private def axisBlock (knots : Array Usize 3#usize) (face : Bool) (a : circuit.Axis) :
    List EntityIndex :=
  axisBoxes a (extent knots face a 0) (extent knots face a 1) (extent knots face a 2)

private theorem axis_execution (entries : Entries) (knots : Array Usize 3#usize) (face : Bool)
    (a : circuit.Axis) (capacity : Usize) (valid : ValidSizes knots)
    (room : entries.length + (axisBlock knots face a).length ≤ capacity.val) :
    ∃ out : Entries, append_registrations entries knots a face = ok out ∧
      Appended entries out (axisBlock knots face a) := by
  have direction : ∃ number : Usize, axis_number a = ok number ∧ number.val = (axis a).val := by
    cases a <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨number, numberRun, numberVal⟩ := direction
  obtain ⟨shape, shapeRun, shapeVal⟩ := entity_shape_execution knots number face a numberVal valid
  have block : blockFrom a (slot shape 0).val (slot shape 1).val (slot shape 2).val 0 =
      axisBlock knots face a := by
    rw [blockFrom_start, shapeVal 0, shapeVal 1, shapeVal 2]
    rfl
  obtain ⟨out, ran, appended⟩ := block_execution entries a
    (slot shape 0) (slot shape 1) (slot shape 2) 0#usize capacity (by
      change entries.length +
        (blockFrom a (slot shape 0).val (slot shape 1).val (slot shape 2).val 0).length ≤ capacity.val
      rwa [block])
  refine ⟨out, ?_, ?_⟩
  · simp [append_registrations, numberRun, shapeRun, array_read shape 0 0#usize rfl,
      array_read shape 1 1#usize rfl, array_read shape 2 2#usize rfl, ran]
  · change Appended entries out (blockFrom a (slot shape 0).val (slot shape 1).val (slot shape 2).val 0)
      at appended
    rwa [block] at appended

/-- After successful reservation, all native pushes fit within the checked
count. The stored order is X, Y, Z, then lexicographic knot order in each
axis block. -/
theorem registrations_execution (knots : Array Usize 3#usize) (face : Bool) (count : Usize)
    (valid : ValidSizes knots) (countExact : count.val = boxCount knots face) :
    ∃ entries : alloc.vec.Vec BoxIndex, registrations true knots face count = ok (.Ok entries) ∧
      entries.val.map entityIndex = boxOrder knots face ∧ entries.length = count.val := by
  let empty := alloc.vec.Vec.new BoxIndex
  have ordered : axisBlock knots face .X ++ (axisBlock knots face .Y ++ axisBlock knots face .Z) =
      boxOrder knots face := by simp [axisBlock, boxOrder, List.append_assoc]
  have room : empty.length +
      (axisBlock knots face .X ++ (axisBlock knots face .Y ++ axisBlock knots face .Z)).length ≤
        count.val := by
    rw [ordered, boxOrder_length, ← countExact]
    simp [empty]
  obtain ⟨xs, xRun, xItems⟩ := axis_execution empty knots face .X count valid (prefix_room room)
  have yzRoom := suffix_room room xItems
  obtain ⟨ys, yRun, yItems⟩ := axis_execution xs knots face .Y count valid (prefix_room yzRoom)
  obtain ⟨out, zRun, zItems⟩ := axis_execution ys knots face .Z count valid (suffix_room yzRoom yItems)
  have canonical : out.val.map entityIndex = boxOrder knots face := by
    simpa only [Appended, ordered, show empty.val.map entityIndex = [] from rfl, List.nil_append]
      using Appended.trans xItems (Appended.trans yItems zItems)
  refine ⟨out, ?_, canonical, ?_⟩
  · have xNative : append_registrations (alloc.vec.Vec.new BoxIndex) knots .X face = ok xs := xRun
    simp [registrations, MaxAccumulatorSource.reserveExact, xNative, yRun, zRun]
  · simpa only [List.length_map, boxOrder_length, ← countExact] using congrArg List.length canonical

/-- A failed reservation returns the native allocation error before any
entity is pushed. -/
theorem registrations_allocation (knots : Array Usize 3#usize) (face : Bool) (count : Usize) :
    registrations false knots face count = ok (.Err .Allocation) := by
  simp [registrations, MaxAccumulatorSource.reserveExact]

end Max.BoxTransferRegistrations

/-- info: 'Max.BoxTransferRegistrations.registrations_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferRegistrations.registrations_execution

/-- info: 'Max.BoxTransferRegistrations.registrations_allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferRegistrations.registrations_allocation
