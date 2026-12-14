import Navier.Channel3.Certificate.SourceTemporal
import Navier.Channel3.Certificate.SourceGeometry
import Navier.Channel3.Certificate.SourceRows
import Navier.Channel3.Certificate.SourceAssembly

/-! Successful observations and ordinary refusals of the actual shared owner.
This source root has no backward owner output or installation authority. -/

open Aeneas Aeneas.Std Result
open NavierChannel3AccuracySource
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.SourceHost

open cartesian.channel3
open cartesian.channel3.transport
open WP

namespace Geometry
export NavierGrid3Source.cartesian.grid3 (Axis3)
export NavierGrid3Source.cartesian.channel3.layout (ChannelLayout3)
end Geometry

abbrev call := accuracy.PreparedChannelTransport3.accuracy_row

def method (p : PreparedChannelTransport3) : ChannelMethod3 :=
  match p.receipt.forcing with
  | .BackwardEuler _ => .BackwardEuler
  | .RadauIIA _ _ => .RadauIIA

theorem method_call (p : PreparedChannelTransport3) :
    ChannelForcing3.method p.receipt.forcing = ok (method p) := by
  cases h : p.receipt.forcing <;> simp [ChannelForcing3.method, method, h]

theorem invalid_stage (p : PreparedChannelTransport3) (stage face : Usize)
    (outside : stage ≥ (SourceTemporal.descriptor (method p)).stages) :
    call p stage face = ok none := by
  simp only [call, accuracy.PreparedChannelTransport3.accuracy_row, method_call,
    SourceTemporal.descriptor_call, cartesian.channel3.layout.ChannelLayout3.face_count,
    cartesian.channel3.temporal.Temporal3.impl.stages, bind_tc_ok, if_pos outside]

theorem invalid_face (p : PreparedChannelTransport3) (stage face : Usize)
    (outside : face ≥ p.state.current.pair.velocity.operator.layout.faces) :
    call p stage face = ok none := by
  simp only [call, accuracy.PreparedChannelTransport3.accuracy_row, method_call,
    SourceTemporal.descriptor_call, cartesian.channel3.layout.ChannelLayout3.face_count,
    cartesian.channel3.temporal.Temporal3.impl.stages, bind_tc_ok]
  split <;> simp_all

attribute [local simp] core.option.Option.as_ref
  core.option.Option.Insts.CoreOpsTry_traitTry.branch
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual

theorem missing_intermediate (p : PreparedChannelTransport3) (stage face : Usize)
    (firstForce secondForce : ChannelAcceleration3)
    (forcing : p.receipt.forcing = .RadauIIA firstForce secondForce)
    (missing : p.receipt.intermediate = none) : call p stage face = ok none := by
  simp only [call, accuracy.PreparedChannelTransport3.accuracy_row, method_call,
    SourceTemporal.descriptor_call, cartesian.channel3.layout.ChannelLayout3.face_count,
    cartesian.channel3.temporal.Temporal3.impl.stages, bind_tc_ok]
  simp_all

structure Selection where
  first : ChannelPair3
  second : ChannelPair3
  selected : ChannelPair3
  force : ChannelAcceleration3

/-- Transparent projections of this preparation, with no row or certificate input. -/
def selection (p : PreparedChannelTransport3) (stage : Usize) : Option Selection :=
  match p.receipt.forcing with
  | .BackwardEuler force =>
    some ⟨p.candidate.pair, p.candidate.pair, p.candidate.pair, force⟩
  | .RadauIIA firstForce secondForce => p.receipt.intermediate.map fun first =>
    ⟨first, p.candidate.pair, if stage = 0#usize then first else p.candidate.pair,
      if stage = 0#usize then firstForce else secondForce⟩

def capture (p : PreparedChannelTransport3) (s : Selection) (face : Usize) :=
  accuracy.rows.RowWords3.capture p.state.current.pair.velocity.operator.layout
    (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values)
    (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values)
    (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values)
    p.state.current.pair.velocity.operator.inverse
    p.state.current.pair.velocity.operator.rates p.receipt.timestep face

def finish (p : PreparedChannelTransport3) (stage face : Usize) (s : Selection)
    (words : accuracy.rows.RowWords3) : Result (Option accuracy.AccuracyRow3) := do
  let recorded ← Array.index_usize p.receipt.times.stages stage
  let terms ← accuracy.rows.RowWords3.terms words (SourceTemporal.descriptor (method p)) stage
  ok (some {
    stage, face, temporal := SourceTemporal.descriptor (method p),
    timestep := p.receipt.timestep.bits, source_time := p.state.current.pair.time.bits,
    stage_time := s.selected.time.bits, recorded_source_time := p.receipt.times.source.bits,
    recorded_stage_time := recorded.bits, volume := p.state.current.pair.velocity.operator.volume.bits,
    terms })

/-- A proof-side decomposition; `call_selection` relates the actual emitted root. -/
def observation (p : PreparedChannelTransport3) (stage face : Usize) : Result (Option accuracy.AccuracyRow3) := do
  if stage ≥ (SourceTemporal.descriptor (method p)).stages then ok none
  else if face ≥ p.state.current.pair.velocity.operator.layout.faces then ok none
  else match selection p stage with
    | none => ok none
    | some s => do
      let words ← capture p s face
      match words with | none => ok none | some words => finish p stage face s words

attribute [local simp] NavierChannel3AccuracySource.core.f64.F64.to_bits

theorem call_selection (p : PreparedChannelTransport3) (stage face : Usize) :
    call p stage face = observation p stage face := by
  simp only [call, accuracy.PreparedChannelTransport3.accuracy_row, method_call,
    SourceTemporal.descriptor_call, cartesian.channel3.layout.ChannelLayout3.face_count,
    cartesian.channel3.temporal.Temporal3.impl.stages, bind_tc_ok, observation]
  cases forcing : p.receipt.forcing
  all_goals simp only [forcing, selection]
  all_goals repeat' first | rfl | (constructor) | simp_all [capture, finish] | (intro) | (split)

private theorem bind_success {α β : Type} (input : Result α) (next : α → Result β) (returned : β)
    (actual : (input >>= next) = ok returned) :
    ∃ value, input = ok value ∧ next value = ok returned := by
  cases input <;> simp_all

/-- Every word producer and the complete returned record belong to this exact
preparation. No row, field interpretation or residual equation is assumed. -/
def Captured (p : PreparedChannelTransport3) (stage face : Usize) (row : accuracy.AccuracyRow3) : Prop :=
  stage.val < (SourceTemporal.descriptor (method p)).stages.val ∧
  face.val < p.state.current.pair.velocity.operator.layout.faces.val ∧
  ∃ s words recorded terms,
    selection p stage = some s ∧
    capture p s face = ok (some words) ∧
    Array.index_usize p.receipt.times.stages stage = ok recorded ∧
    accuracy.rows.RowWords3.terms words (SourceTemporal.descriptor (method p)) stage = ok terms ∧
    row = {
      stage, face, temporal := SourceTemporal.descriptor (method p),
      timestep := p.receipt.timestep.bits, source_time := p.state.current.pair.time.bits,
      stage_time := s.selected.time.bits, recorded_source_time := p.receipt.times.source.bits,
      recorded_stage_time := recorded.bits, volume := p.state.current.pair.velocity.operator.volume.bits,
      terms }

theorem successful_trace (p : PreparedChannelTransport3) (stage face : Usize) (row : accuracy.AccuracyRow3)
    (actual : call p stage face = ok (some row)) : Captured p stage face row := by
  rw [call_selection] at actual
  unfold observation at actual
  split at actual
  · cases actual
  · rename_i activeStage
    split at actual
    · cases actual
    · rename_i activeFace
      cases chosen : selection p stage with
      | none => simp only [chosen] at actual; cases actual
      | some s =>
        simp only [chosen] at actual
        obtain ⟨possible, captured, rest⟩ := bind_success _ _ _ actual
        cases possible with
        | none => cases rest
        | some words =>
          change finish p stage face s words = ok (some row) at rest
          unfold finish at rest
          obtain ⟨recorded, recordedCall, rest⟩ := bind_success _ _ _ rest
          obtain ⟨terms, termsCall, rest⟩ := bind_success _ _ _ rest
          have same := (Option.some.inj (Result.ok.inj rest)).symm
          refine ⟨?_, ?_, s, words, recorded, terms, chosen, captured, recordedCall, termsCall, same⟩
          · change ¬(SourceTemporal.descriptor (method p)).stages.val ≤ stage.val at activeStage
            omega
          · change ¬p.state.current.pair.velocity.operator.layout.faces.val ≤ face.val at activeFace
            omega

theorem successful_metadata (p : PreparedChannelTransport3) (stage face : Usize) (row : accuracy.AccuracyRow3)
    (actual : call p stage face = ok (some row)) :
    row.stage = stage ∧ row.face = face ∧ row.temporal = SourceTemporal.descriptor (method p) ∧
    row.timestep = p.receipt.timestep.bits ∧ row.source_time = p.state.current.pair.time.bits ∧
    row.recorded_source_time = p.receipt.times.source.bits ∧
    row.volume = p.state.current.pair.velocity.operator.volume.bits := by
  obtain ⟨_, _, s, words, recorded, terms, _, _, _, _, same⟩ := successful_trace p stage face row actual
  subst row
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem successful_selected_time (p : PreparedChannelTransport3) (stage face : Usize) (row : accuracy.AccuracyRow3)
    (actual : call p stage face = ok (some row)) :
    ∃ s, selection p stage = some s ∧ row.stage_time = s.selected.time.bits := by
  obtain ⟨_, _, s, words, recorded, terms, chosen, _, _, _, same⟩ := successful_trace p stage face row actual
  exact ⟨s, chosen, by rw [same]⟩

theorem successful_recorded_time (p : PreparedChannelTransport3) (stage face : Usize) (row : accuracy.AccuracyRow3)
    (actual : call p stage face = ok (some row)) :
    ∃ recorded, Array.index_usize p.receipt.times.stages stage = ok recorded ∧
      row.recorded_stage_time = recorded.bits := by
  obtain ⟨_, _, s, words, recorded, terms, _, _, recordedCall, _, same⟩ := successful_trace p stage face row actual
  exact ⟨recorded, recordedCall, by rw [same]⟩

def sliceAt (values : Slice F64) (index : Nat) (inside : index < values.val.length) : F64 :=
  values.val[index]'inside

theorem slice_read (values : Slice F64) (index : Usize) (inside : index.val < values.val.length) :
    Slice.index_usize values index = ok (sliceAt values index.val inside) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Slice.index_usize_spec values index inside)
  simpa only [same, sliceAt] using called

def faceValue (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.faces.val) (f : FaceTable.Faces grid) : F64 :=
  sliceAt values f.val (by rw [shape]; exact f.isLt)

def faceQ (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.faces.val) : FaceTable.Faces grid → ℚ :=
  fun f => SourceRows.wordQ (faceValue grid values shape f).bits

theorem face_read (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.faces.val) (f : FaceTable.Faces grid) :
    Slice.index_usize values (FaceTable.wordOfFin grid.faces f) = ok (faceValue grid values shape f) := by
  have inside : (FaceTable.wordOfFin grid.faces f).val < values.val.length := by
    rw [FaceTable.wordOfFin_val, shape]
    exact f.isLt
  simpa only [faceValue, FaceTable.wordOfFin_val] using slice_read values _ inside

def fluxWords (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.faces.val) : CenteredSelectors.Boundary grid → accuracy.rows.FluxWords3
  | .interior minus plus first second => .Interior (Array.make 4#usize
      [(faceValue grid values shape first).bits, (faceValue grid values shape second).bits,
        (faceValue grid values shape minus).bits, (faceValue grid values shape plus).bits])
  | .normalCut _ f => .Cut (faceValue grid values shape f).bits
  | .closedWall _ => .Closed

theorem flux_capture (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (values : Slice F64) (shape : values.val.length = (SourceGeometry.layout g).faces.val)
    (f : FaceTable.Faces (SourceGeometry.layout g)) (direction : Geometry.Axis3) (forward : Bool) :
    accuracy.rows.RowWords3.impl.flux g values (FaceTable.wordOfFin (SourceGeometry.layout g).faces f)
      (SourceGeometry.axisBack direction) forward =
      ok (some (fluxWords (SourceGeometry.layout g) values shape
        (CenteredSelectors.selected (SourceGeometry.layout g) admitted f direction forward))) := by
  unfold accuracy.rows.RowWords3.impl.flux
  rw [SourceGeometry.centered_boundary_call_back, SourceGeometry.axis_forward]
  have selectedCall := CenteredSelectors.selected_source (SourceGeometry.layout g) admitted f direction forward
  dsimp only [CenteredSelectors.source] at selectedCall
  rw [selectedCall]
  simp only [SourceGeometry.mapResult_ok, Option.map_some]
  cases chosen : CenteredSelectors.selected (SourceGeometry.layout g) admitted f direction forward with
  | interior minus plus first second =>
    simp only [CenteredSelectors.erase, SourceGeometry.boundaryBack, fluxWords,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    rw [face_read (SourceGeometry.layout g) values shape first,
      face_read (SourceGeometry.layout g) values shape second,
      face_read (SourceGeometry.layout g) values shape minus,
      face_read (SourceGeometry.layout g) values shape plus]
    rfl
  | normalCut tag stored =>
    simp only [CenteredSelectors.erase, SourceGeometry.boundaryBack, fluxWords,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    rw [face_read (SourceGeometry.layout g) values shape stored]
    rfl
  | closedWall tag =>
    rfl

noncomputable def neighbor (grid : Geometry.ChannelLayout3) (admitted : Navier.Channel3.AdmittedIntegerLayout grid)
    (f : FaceTable.Faces grid) (direction : Geometry.Axis3) (forward : Bool) : Option (FaceTable.Faces grid) :=
  if forward then Viscosity.neighbor grid admitted f direction else Gather.backward grid admitted f direction

theorem neighbor_call (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (direction : Geometry.Axis3) (forward : Bool) :
    cartesian.channel3.layout.ChannelLayout3.component_neighbor g
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) (SourceGeometry.axisBack direction) forward =
    ok ((neighbor (SourceGeometry.layout g) admitted f direction forward).map
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces)) := by
  rw [SourceGeometry.component_neighbor_call, SourceGeometry.axis_forward]
  cases forward with
  | false => exact Gather.backward_source (SourceGeometry.layout g) admitted f direction
  | true => exact Viscosity.neighbor_source (SourceGeometry.layout g) admitted f direction

def wallWord : Option NavierGrid3Source.cartesian.channel3.layout.WallCoefficient3 → I16
  | none => 0#i16
  | some .One => 1#i16
  | some .Two => 2#i16

theorem wallWord_bound (value : Option NavierGrid3Source.cartesian.channel3.layout.WallCoefficient3) :
    0 ≤ (wallWord value).val ∧ (wallWord value).val ≤ 2 := by
  cases value with
  | none => decide
  | some value => cases value <;> decide

theorem wall_word_call (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (lower : Bool) :
    (do
      let value ← cartesian.channel3.layout.ChannelLayout3.wall g
        (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) lower
      ok (match value with | none => 0#i16 | some .One => 1#i16 | some .Two => 2#i16)) =
    ok (wallWord (Viscosity.wallOption (SourceGeometry.layout g) admitted f lower)) := by
  rw [SourceGeometry.wall_call_back, Viscosity.wall_source (SourceGeometry.layout g) admitted f lower]
  cases h : Viscosity.wallOption (SourceGeometry.layout g) admitted f lower with
  | none => rfl
  | some value => cases value <;> rfl

def arrayFromFn {α : Type} (n : Usize) (f : Fin n.val → α) : Array α n :=
  ⟨List.ofFn f, by simp⟩

@[simp] theorem arrayFromFn_at {α : Type} (n : Usize) (f : Fin n.val → α) (i : Fin n.val) :
    SourceRows.arrayAt (arrayFromFn n f) i = f i := by
  simp [SourceRows.arrayAt, arrayFromFn]

theorem array_ext {α : Type} {n : Usize} (first second : Array α n)
    (same : ∀ i : Fin n.val, SourceRows.arrayAt first i = SourceRows.arrayAt second i) : first = second := by
  apply Subtype.ext
  apply List.ext_getElem (by rw [first.property, second.property])
  intro i inside _
  exact same ⟨i, by rw [← first.property]; exact inside⟩

theorem array_read {α : Type} {n : Usize} (values : Array α n) (index : Usize) (inside : index.val < n.val) :
    Array.index_usize values index = ok (SourceRows.arrayAt values ⟨index.val, inside⟩) := by
  have bounded : index.val < values.val.length := by rw [values.property]; exact inside
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec values index bounded)
  simpa only [same, SourceRows.arrayAt] using called

theorem array_update {α : Type} {n : Usize} (values : Array α n) (index : Usize) (value : α)
    (inside : index.val < n.val) : Array.update values index value = ok (Aeneas.Std.Array.set values index value) := by
  have bounded : index.val < values.val.length := by rw [values.property]; exact inside
  obtain ⟨returned, called, same⟩ := spec_imp_exists (Array.update_spec values index value bounded)
  simpa only [same] using called

def Prefix {α : Type} {n : Usize} (actual expected : Array α n) (count : Nat) : Prop :=
  ∀ i : Fin n.val, i.val < count → SourceRows.arrayAt actual i = SourceRows.arrayAt expected i

theorem prefix_zero {α : Type} {n : Usize} (actual expected : Array α n) : Prefix actual expected 0 := by
  intro i before
  omega

theorem prefix_complete {α : Type} {n : Usize} (actual expected : Array α n)
    (complete : Prefix actual expected n.val) : actual = expected :=
  array_ext actual expected (fun i => complete i i.isLt)

theorem prefix_set {α : Type} {n : Usize} (actual expected : Array α n) (index : Usize)
    (inside : index.val < n.val) (before : Prefix actual expected index.val) :
    Prefix (Aeneas.Std.Array.set actual index (SourceRows.arrayAt expected ⟨index.val, inside⟩))
      expected (index.val + 1) := by
  intro i active
  have readBound : i.val < (Aeneas.Std.Array.set actual index
      (SourceRows.arrayAt expected ⟨index.val, inside⟩)).val.length := by
    rw [Aeneas.Std.Array.length_eq]
    exact i.isLt
  by_cases same : index.val = i.val
  · have equal : (⟨index.val, inside⟩ : Fin n.val) = i := Fin.ext same
    change (actual.set index (SourceRows.arrayAt expected ⟨index.val, inside⟩)).val[i.val]'readBound = _
    rw [← Aeneas.Std.Array.getElem_Nat_eq _ _ readBound]
    rw [Aeneas.Std.Array.getElem_Nat_set_eq actual index i.val _ readBound same]
    rw [equal]
  · have earlier : i.val < index.val := by omega
    change (actual.set index (SourceRows.arrayAt expected ⟨index.val, inside⟩)).val[i.val]'readBound = _
    rw [← Aeneas.Std.Array.getElem_Nat_eq _ _ readBound]
    rw [Aeneas.Std.Array.getElem_Nat_set_ne actual index i.val _ readBound same]
    exact before i earlier

noncomputable def expectedWalls (grid : Geometry.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout grid) (f : FaceTable.Faces grid) : Array I16 2#usize :=
  arrayFromFn 2#usize (fun side => wallWord (Viscosity.wallOption grid admitted f
    (FaceTable.wordOfFin 2#usize side = 0#usize)))

theorem expectedWalls_at (grid : Geometry.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout grid) (f : FaceTable.Faces grid)
    (side : Usize) (inside : side.val < 2) :
    SourceRows.arrayAt (expectedWalls grid admitted f) ⟨side.val, inside⟩ =
      wallWord (Viscosity.wallOption grid admitted f (side = 0#usize)) := by
  unfold expectedWalls
  rw [arrayFromFn_at]
  have same : FaceTable.wordOfFin 2#usize ⟨side.val, inside⟩ = side := UScalar.eq_of_val_eq rfl
  rw [same]

theorem walls_body (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (walls : Array I16 2#usize)
    (side : Usize) (active : side.val < 2) :
    accuracy.rows.RowWords3.capture_loop0_loop0.body g
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) walls side =
    (do
      let updated ← Array.update walls side
        (wallWord (Viscosity.wallOption (SourceGeometry.layout g) admitted f (side = 0#usize)))
      let advanced ← side + 1#usize
      ok (ControlFlow.cont (updated, advanced))) := by
  unfold accuracy.rows.RowWords3.capture_loop0_loop0.body
  rw [if_pos (show side < 2#usize from active), SourceGeometry.wall_call_back,
    Viscosity.wall_source (SourceGeometry.layout g) admitted f (side = 0#usize)]
  cases selectedWall : Viscosity.wallOption (SourceGeometry.layout g) admitted f (side = 0#usize) with
  | none => rfl
  | some coefficient => cases coefficient <;> rfl

theorem walls_capture (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) :
    accuracy.rows.RowWords3.capture_loop0_loop0 g
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) (Array.repeat 2#usize 0#i16) 0#usize
      ⦃ walls => walls = expectedWalls (SourceGeometry.layout g) admitted f ⦄ := by
  unfold accuracy.rows.RowWords3.capture_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : Array I16 2#usize × Usize) => 2 - state.2.val)
    (inv := fun (state : Array I16 2#usize × Usize) => state.2.val ≤ 2 ∧
      Prefix state.1 (expectedWalls (SourceGeometry.layout g) admitted f) state.2.val)
    (post := fun walls => walls = expectedWalls (SourceGeometry.layout g) admitted f)
    (body := fun (state : Array I16 2#usize × Usize) => accuracy.rows.RowWords3.capture_loop0_loop0.body g
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) state.1 state.2)
    (x := (Array.repeat 2#usize 0#i16, 0#usize))
  · rintro ⟨walls, side⟩ ⟨bounded, before⟩
    dsimp only at bounded before ⊢
    by_cases active : side.val < 2
    · have write := array_update walls side
        (wallWord (Viscosity.wallOption (SourceGeometry.layout g) admitted f (side = 0#usize))) active
      obtain ⟨advanced, advancedCall, advancedValue⟩ := spec_imp_exists
        (Usize.add_spec (x := side) (y := 1#usize) (by scalar_tac))
      have next : advanced.val = side.val + 1 := by scalar_tac
      rw [walls_body g admitted f walls side active, write]
      simp only [bind_tc_ok, advancedCall, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next, ← expectedWalls_at (SourceGeometry.layout g) admitted f side active]
      exact prefix_set walls (expectedWalls (SourceGeometry.layout g) admitted f) side active before
    · have terminal : side.val = 2 := by omega
      simp only [accuracy.rows.RowWords3.capture_loop0_loop0.body,
        if_neg (show ¬side < 2#usize from active), spec_ok]
      exact prefix_complete walls (expectedWalls (SourceGeometry.layout g) admitted f)
        (by simpa only [terminal, UScalar.ofNatCore_val_eq] using before)
  · exact ⟨by decide, prefix_zero _ _⟩

def cellValue (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.cells.val) (cell : FaceTable.Cells grid) : F64 :=
  sliceAt values cell.val (by rw [shape]; exact cell.isLt)

theorem cell_read (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.cells.val) (cell : FaceTable.Cells grid) :
    Slice.index_usize values (FaceTable.wordOfFin grid.cells cell) = ok (cellValue grid values shape cell) := by
  have inside : (FaceTable.wordOfFin grid.cells cell).val < values.val.length := by
    rw [FaceTable.wordOfFin_val, shape]
    exact cell.isLt
  simpa only [cellValue, FaceTable.wordOfFin_val] using slice_read values _ inside

structure CaptureShapes (grid : Geometry.ChannelLayout3)
    (old first second selected pressure force : Slice F64) : Prop where
  old : old.val.length = grid.faces.val
  first : first.val.length = grid.faces.val
  second : second.val.length = grid.faces.val
  selected : selected.val.length = grid.faces.val
  pressure : pressure.val.length = grid.cells.val
  force : force.val.length = grid.faces.val

def directionOfSlot (index : Fin 6) : Fin 3 := ⟨index.val / 2, by have := index.isLt; omega⟩
def sideOfSlot (index : Fin 6) : Fin 2 := ⟨index.val % 2, Nat.mod_lt _ (by decide)⟩
def forwardOfSlot (index : Fin 6) : Bool := FaceTable.wordOfFin 2#usize (sideOfSlot index) = 1#usize
def axisOfSlot (index : Fin 6) : Geometry.Axis3 := SourceBridge.axisOf (directionOfSlot index)

noncomputable def expectedFlux (grid : Geometry.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout grid) (f : FaceTable.Faces grid)
    (values : Slice F64) (shape : values.val.length = grid.faces.val) : Array accuracy.rows.FluxWords3 6#usize :=
  arrayFromFn 6#usize (fun index => fluxWords grid values shape
    (CenteredSelectors.selected grid admitted f (axisOfSlot index) (forwardOfSlot index)))

noncomputable def expectedNeighbors (grid : Geometry.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout grid) (f : FaceTable.Faces grid)
    (values : Slice F64) (shape : values.val.length = grid.faces.val) : Array (Option U64) 6#usize :=
  arrayFromFn 6#usize (fun index =>
    (neighbor grid admitted f (axisOfSlot index) (forwardOfSlot index)).map
      (fun target => (faceValue grid values shape target).bits))

noncomputable def expectedWords (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force) : accuracy.rows.RowWords3 := {
  old := (faceValue (SourceGeometry.layout g) old shapes.old f).bits,
  first := (faceValue (SourceGeometry.layout g) first shapes.first f).bits,
  second := (faceValue (SourceGeometry.layout g) second shapes.second f).bits,
  selected := (faceValue (SourceGeometry.layout g) selected shapes.selected f).bits,
  force := (faceValue (SourceGeometry.layout g) force shapes.force f).bits,
  timestep := dt.bits,
  inverse := arrayFromFn 3#usize (fun i => (SourceRows.arrayAt inverse i).bits),
  rates := arrayFromFn 3#usize (fun i => (SourceRows.arrayAt rates i).bits),
  pressure := Array.make 2#usize
    [(cellValue (SourceGeometry.layout g) pressure shapes.pressure (FaceTable.tail (SourceGeometry.layout g) admitted f)).bits,
      (cellValue (SourceGeometry.layout g) pressure shapes.pressure (FaceTable.head (SourceGeometry.layout g) admitted f)).bits],
  component := FaceTable.wordOfFin 3#usize (SourceBridge.position (FaceTable.axis (SourceGeometry.layout g) admitted f)),
  flux := expectedFlux (SourceGeometry.layout g) admitted f selected shapes.selected,
  neighbors := expectedNeighbors (SourceGeometry.layout g) admitted f selected shapes.selected,
  walls := expectedWalls (SourceGeometry.layout g) admitted f }

theorem expected_ready (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force) :
    SourceRows.Ready (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) := by
  constructor
  · change (FaceTable.wordOfFin 3#usize (SourceBridge.position (FaceTable.axis (SourceGeometry.layout g) admitted f))).val < 3
    rw [FaceTable.wordOfFin_val]
    exact (SourceBridge.position _).isLt
  · intro side
    change 0 ≤ (SourceRows.arrayAt (expectedWalls (SourceGeometry.layout g) admitted f) side).val ∧
      (SourceRows.arrayAt (expectedWalls (SourceGeometry.layout g) admitted f) side).val ≤ 2
    unfold expectedWalls
    rw [arrayFromFn_at]
    exact wallWord_bound _

theorem axes_read (direction : Usize) (inside : direction.val < 3) :
    Array.index_usize accuracy.rows.AXES direction =
      ok (SourceGeometry.axisBack (SourceBridge.axisOf ⟨direction.val, inside⟩)) := by
  by_cases zero : direction.val = 0
  · have same : direction = 0#usize := UScalar.eq_of_val_eq zero
    subst direction
    rw [array_read _ _ (by decide)]
    simp [accuracy.rows.AXES, SourceRows.arrayAt, Array.make, SourceBridge.axisOf_number, SourceGeometry.axisBack]
  · by_cases one : direction.val = 1
    · have same : direction = 1#usize := UScalar.eq_of_val_eq one
      subst direction
      rw [array_read _ _ (by decide)]
      simp [accuracy.rows.AXES, SourceRows.arrayAt, Array.make, SourceBridge.axisOf_number, SourceGeometry.axisBack]
    · have two : direction.val = 2 := by omega
      have same : direction = 2#usize := UScalar.eq_of_val_eq two
      subst direction
      rw [array_read _ _ (by decide)]
      simp [accuracy.rows.AXES, SourceRows.arrayAt, Array.make, SourceBridge.axisOf_number, SourceGeometry.axisBack]

theorem neighbor_words_call (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (values : Slice F64)
    (shape : values.val.length = (SourceGeometry.layout g).faces.val)
    (direction : Geometry.Axis3) (forward : Bool) :
    (do
      let target ← cartesian.channel3.layout.ChannelLayout3.component_neighbor g
        (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) (SourceGeometry.axisBack direction) forward
      match target with
      | none => ok none
      | some index => do
        let value ← Slice.index_usize values index
        core.f64.F64.to_bits value >>= fun bits => ok (some bits)) =
      ok ((neighbor (SourceGeometry.layout g) admitted f direction forward).map
        (fun target => (faceValue (SourceGeometry.layout g) values shape target).bits)) := by
  rw [neighbor_call g admitted f direction forward]
  cases chosen : neighbor (SourceGeometry.layout g) admitted f direction forward with
  | none => rfl
  | some target =>
    simp only [Option.map_some, bind_tc_ok]
    rw [face_read (SourceGeometry.layout g) values shape target]
    rfl

theorem capture_body_active (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shape : selected.val.length = (SourceGeometry.layout g).faces.val)
    (decoded : cartesian.channel3.layout.ChannelFace3)
    (flux : Array accuracy.rows.FluxWords3 6#usize) (neighbors : Array (Option U64) 6#usize)
    (index : Usize) (active : index.val < 6) :
    accuracy.rows.RowWords3.capture_loop0.body g old first second selected pressure force inverse rates dt
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) decoded flux neighbors index =
    (do
      let newFlux ← Array.update flux index (SourceRows.arrayAt
        (expectedFlux (SourceGeometry.layout g) admitted f selected shape) ⟨index.val, active⟩)
      let newNeighbors ← Array.update neighbors index (SourceRows.arrayAt
        (expectedNeighbors (SourceGeometry.layout g) admitted f selected shape) ⟨index.val, active⟩)
      let advanced ← index + 1#usize
      ok (ControlFlow.cont (newFlux, newNeighbors, advanced))) := by
  obtain ⟨direction, directionCall, directionValue⟩ := spec_imp_exists
    (Usize.div_spec index (y := 2#usize) (by decide))
  obtain ⟨side, sideCall, sideValue⟩ := spec_imp_exists
    (Usize.rem_spec index (y := 2#usize) (by decide))
  have directionBound : direction.val < 3 := by
    simp only [UScalar.ofNatCore_val_eq] at directionValue
    omega
  have sameDirection : SourceBridge.axisOf ⟨direction.val, directionBound⟩ = axisOfSlot ⟨index.val, active⟩ := by
    apply congrArg SourceBridge.axisOf
    apply Fin.ext
    exact directionValue
  have sameSide : side = FaceTable.wordOfFin 2#usize (sideOfSlot ⟨index.val, active⟩) := by
    apply UScalar.eq_of_val_eq
    simpa only [FaceTable.wordOfFin_val, sideOfSlot, UScalar.ofNatCore_val_eq] using sideValue
  unfold accuracy.rows.RowWords3.capture_loop0.body
  rw [if_pos (show index < 6#usize from active), directionCall]
  simp only [bind_tc_ok]
  rw [axes_read direction directionBound, sideCall]
  simp only [bind_tc_ok]
  rw [sameDirection, sameSide, flux_capture g admitted selected shape f]
  simp only [bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  simp only [expectedFlux, expectedNeighbors, arrayFromFn_at, forwardOfSlot]
  apply (bind_eq_iff _ _ _).mpr
  intro updated _
  rw [← bind_assoc_eq]
  exact congrArg (fun (result : Result (Option U64)) => (do
    let next ← result
    let newNeighbors ← Array.update neighbors index next
    let advanced ← index + 1#usize
    ok (ControlFlow.cont (updated, newNeighbors, advanced)) :
      Result (ControlFlow (Array accuracy.rows.FluxWords3 6#usize × Array (Option U64) 6#usize × Usize)
        (Option accuracy.rows.RowWords3))))
    (neighbor_words_call g admitted f selected shape (axisOfSlot ⟨index.val, active⟩)
      (FaceTable.wordOfFin 2#usize (sideOfSlot ⟨index.val, active⟩) = 1#usize))

theorem bits_array (values : Array F64 3#usize) :
    Array.make 3#usize
      [(SourceRows.arrayAt values (0 : Fin 3)).bits, (SourceRows.arrayAt values (1 : Fin 3)).bits,
        (SourceRows.arrayAt values (2 : Fin 3)).bits] =
      arrayFromFn 3#usize (fun i => (SourceRows.arrayAt values i).bits) := by
  apply array_ext
  intro i
  fin_cases i <;> simp [SourceRows.arrayAt, Array.make, arrayFromFn]

theorem capture_body_finish (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (index : Usize) (terminal : 6 ≤ index.val) :
    accuracy.rows.RowWords3.capture_loop0.body g old first second selected pressure force inverse rates dt
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f)
      (SourceGeometry.faceBack (FaceTable.decoded (SourceGeometry.layout g) admitted f))
      (expectedFlux (SourceGeometry.layout g) admitted f selected shapes.selected)
      (expectedNeighbors (SourceGeometry.layout g) admitted f selected shapes.selected) index =
      ok (ControlFlow.done (some (expectedWords g admitted f old first second selected pressure force
        inverse rates dt shapes))) := by
  obtain ⟨walls, wallsCall, wallsSame⟩ := spec_imp_exists (walls_capture g admitted f)
  subst walls
  unfold accuracy.rows.RowWords3.capture_loop0.body
  rw [if_neg (show ¬index < 6#usize from Nat.not_lt.mpr terminal)]
  dsimp only
  rw [wallsCall]
  simp only [bind_tc_ok]
  rw [face_read (SourceGeometry.layout g) old shapes.old f]
  simp only [bind_tc_ok, core.f64.F64.to_bits]
  rw [face_read (SourceGeometry.layout g) first shapes.first f]
  simp only [bind_tc_ok]
  rw [face_read (SourceGeometry.layout g) second shapes.second f]
  simp only [bind_tc_ok]
  rw [face_read (SourceGeometry.layout g) selected shapes.selected f]
  simp only [bind_tc_ok]
  rw [face_read (SourceGeometry.layout g) force shapes.force f]
  simp only [bind_tc_ok]
  rw [array_read inverse 0#usize (by decide), array_read inverse 1#usize (by decide),
    array_read inverse 2#usize (by decide), array_read rates 0#usize (by decide),
    array_read rates 1#usize (by decide), array_read rates 2#usize (by decide)]
  simp only [bind_tc_ok, cartesian.channel3.layout.ChannelFace3.impl.tail,
    cartesian.channel3.layout.ChannelFace3.impl.head, cartesian.channel3.layout.ChannelFace3.impl.axis,
    SourceGeometry.faceBack]
  rw [← (FaceTable.endpoint_words (SourceGeometry.layout g) admitted f).1,
    ← (FaceTable.endpoint_words (SourceGeometry.layout g) admitted f).2,
    cell_read (SourceGeometry.layout g) pressure shapes.pressure (FaceTable.tail (SourceGeometry.layout g) admitted f),
    cell_read (SourceGeometry.layout g) pressure shapes.pressure (FaceTable.head (SourceGeometry.layout g) admitted f)]
  simp only [bind_tc_ok]
  rw [SourceGeometry.axis_index, SourceGeometry.axis_forward,
    SourceBridge.index_contact]
  simp only [bind_tc_ok]
  unfold expectedWords
  rw [← bits_array inverse, ← bits_array rates]
  rfl

theorem capture_loop (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force) :
    accuracy.rows.RowWords3.capture_loop0 g old first second selected pressure force inverse rates dt
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f)
      (SourceGeometry.faceBack (FaceTable.decoded (SourceGeometry.layout g) admitted f))
      (Array.repeat 6#usize accuracy.rows.FluxWords3.Closed) (Array.repeat 6#usize none) 0#usize
      ⦃ words => words = some (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) ⦄ := by
  unfold accuracy.rows.RowWords3.capture_loop0
  apply loop.spec_decr_nat
    (measure := fun (state : Array accuracy.rows.FluxWords3 6#usize × Array (Option U64) 6#usize × Usize) => 6 - state.2.2.val)
    (inv := fun (state : Array accuracy.rows.FluxWords3 6#usize × Array (Option U64) 6#usize × Usize) =>
      state.2.2.val ≤ 6 ∧
      Prefix state.1 (expectedFlux (SourceGeometry.layout g) admitted f selected shapes.selected) state.2.2.val ∧
      Prefix state.2.1 (expectedNeighbors (SourceGeometry.layout g) admitted f selected shapes.selected) state.2.2.val)
    (post := fun words => words = some (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes))
    (body := fun (state : Array accuracy.rows.FluxWords3 6#usize × Array (Option U64) 6#usize × Usize) =>
      accuracy.rows.RowWords3.capture_loop0.body g old first second selected pressure force inverse rates dt
        (FaceTable.wordOfFin (SourceGeometry.layout g).faces f)
        (SourceGeometry.faceBack (FaceTable.decoded (SourceGeometry.layout g) admitted f)) state.1 state.2.1 state.2.2)
    (x := (Array.repeat 6#usize accuracy.rows.FluxWords3.Closed, Array.repeat 6#usize none, 0#usize))
  · rintro ⟨flux, neighbors, index⟩ ⟨bounded, fluxBefore, neighborsBefore⟩
    dsimp only at bounded fluxBefore neighborsBefore ⊢
    by_cases active : index.val < 6
    · have writeFlux := array_update flux index (SourceRows.arrayAt
        (expectedFlux (SourceGeometry.layout g) admitted f selected shapes.selected) ⟨index.val, active⟩) active
      have writeNeighbors := array_update neighbors index (SourceRows.arrayAt
        (expectedNeighbors (SourceGeometry.layout g) admitted f selected shapes.selected) ⟨index.val, active⟩) active
      obtain ⟨advanced, advancedCall, advancedValue⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next : advanced.val = index.val + 1 := by scalar_tac
      rw [capture_body_active g admitted f old first second selected pressure force inverse rates dt shapes.selected
        _ flux neighbors index active, writeFlux, writeNeighbors]
      simp only [bind_tc_ok, advancedCall, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [next]
        exact prefix_set flux (expectedFlux (SourceGeometry.layout g) admitted f selected shapes.selected) index active fluxBefore
      · rw [next]
        exact prefix_set neighbors (expectedNeighbors (SourceGeometry.layout g) admitted f selected shapes.selected) index active neighborsBefore
    · have terminal : index.val = 6 := by omega
      have fluxSame := prefix_complete flux (expectedFlux (SourceGeometry.layout g) admitted f selected shapes.selected)
        (by simpa only [terminal, UScalar.ofNatCore_val_eq] using fluxBefore)
      have neighborsSame := prefix_complete neighbors (expectedNeighbors (SourceGeometry.layout g) admitted f selected shapes.selected)
        (by simpa only [terminal, UScalar.ofNatCore_val_eq] using neighborsBefore)
      subst flux neighbors
      rw [capture_body_finish g admitted f old first second selected pressure force inverse rates dt shapes index (by omega)]
      simp only [spec_ok]
  · exact ⟨by decide, prefix_zero _ _, prefix_zero _ _⟩

theorem capture_source (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force) :
    accuracy.rows.RowWords3.capture g old first second selected pressure force inverse rates dt
      (FaceTable.wordOfFin (SourceGeometry.layout g).faces f) =
      ok (some (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes)) := by
  unfold accuracy.rows.RowWords3.capture
  rw [SourceGeometry.face_call_back, FaceTable.decoded_source]
  simp only [SourceGeometry.mapResult_ok, Option.map_some, bind_tc_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  obtain ⟨words, actual, same⟩ := spec_imp_exists
    (capture_loop g admitted f old first second selected pressure force inverse rates dt shapes)
  simpa only [same] using actual

def faceReal (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.faces.val) : FaceTable.Faces grid → ℝ :=
  fun f => (faceQ grid values shape f : ℝ)

def cellReal (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.cells.val) : FaceTable.Cells grid → ℝ :=
  fun cell => (SourceRows.wordQ (cellValue grid values shape cell).bits : ℝ)

theorem faceReal_congr (grid : Geometry.ChannelLayout3) (first second : Slice F64)
    (firstShape : first.val.length = grid.faces.val) (secondShape : second.val.length = grid.faces.val)
    (same : first = second) : faceReal grid first firstShape = faceReal grid second secondShape := by
  subst second
  rfl

theorem cellReal_congr (grid : Geometry.ChannelLayout3) (first second : Slice F64)
    (firstShape : first.val.length = grid.cells.val) (secondShape : second.val.length = grid.cells.val)
    (same : first = second) : cellReal grid first firstShape = cellReal grid second secondShape := by
  subst second
  rfl

noncomputable def coefficients (values : Array F64 3#usize)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt values i).bits) : Geometry.Axis3 → ℝ≥0 :=
  fun axis => ⟨(SourceRows.wordQ (SourceRows.arrayAt values (SourceBridge.position axis)).bits : ℝ),
    by exact_mod_cast nonnegative (SourceBridge.position axis)⟩

@[simp] theorem coefficients_value (values : Array F64 3#usize)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt values i).bits) (axis : Geometry.Axis3) :
    (coefficients values nonnegative axis : ℝ) =
      (SourceRows.wordQ (SourceRows.arrayAt values (SourceBridge.position axis)).bits : ℝ) := rfl

@[simp] theorem direction_slot (direction : Fin 3) (side : Fin 2) :
    directionOfSlot (SourceRows.slot direction side) = direction := by
  apply Fin.ext
  dsimp only [directionOfSlot, SourceRows.slot]
  have := side.isLt
  omega

@[simp] theorem side_slot (direction : Fin 3) (side : Fin 2) :
    sideOfSlot (SourceRows.slot direction side) = side := by
  apply Fin.ext
  dsimp only [sideOfSlot, SourceRows.slot]
  have := side.isLt
  omega

@[simp] theorem axis_slot (direction : Fin 3) (side : Fin 2) :
    axisOfSlot (SourceRows.slot direction side) = SourceBridge.axisOf direction := by
  simp only [axisOfSlot, direction_slot]

@[simp] theorem forward_slot_zero (direction : Fin 3) :
    forwardOfSlot (SourceRows.slot direction 0) = false := by
  unfold forwardOfSlot
  rw [side_slot]
  decide

@[simp] theorem forward_slot_one (direction : Fin 3) :
    forwardOfSlot (SourceRows.slot direction 1) = true := by
  unfold forwardOfSlot
  rw [side_slot]
  decide

theorem flux_denotes (grid : Geometry.ChannelLayout3) (values : Slice F64)
    (shape : values.val.length = grid.faces.val) (boundary : CenteredSelectors.Boundary grid) :
    (SourceRows.fourFluxQ (fluxWords grid values shape boundary) : ℝ) =
      4 * CenteredFlux.boundaryValue grid (CenteredTransport.flux grid (faceReal grid values shape))
        (CenteredTransport.cutFlux grid (faceReal grid values shape)) boundary := by
  cases boundary <;>
    simp [fluxWords, SourceRows.fourFluxQ, SourceRows.arrayAt, Array.make, CenteredFlux.boundaryValue,
      CenteredFlux.interiorValue, CenteredFlux.cutValue, CenteredTransport.flux, CenteredTransport.cutFlux,
      faceReal, faceQ] <;> ring

theorem convection_denotes (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt inverse i).bits) :
    (SourceRows.convection4Q (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) : ℝ) =
      4 * CenteredTransport.convection (SourceGeometry.layout g) admitted (coefficients inverse nonnegative)
        (faceReal (SourceGeometry.layout g) selected shapes.selected) f := by
  unfold SourceRows.convection4Q CenteredTransport.convection CenteredFlux.gather
  rw [Rat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro direction _
  simp only [expectedWords, expectedFlux, arrayFromFn_at, Rat.cast_mul, Rat.cast_sub,
    axis_slot, forward_slot_zero, forward_slot_one, coefficients_value, SourceBridge.position_axis]
  rw [flux_denotes, flux_denotes]
  ring

abbrev grid (p : PreparedChannelTransport3) : Geometry.ChannelLayout3 :=
  SourceGeometry.layout p.state.current.pair.velocity.operator.layout

def SelectedShapes (p : PreparedChannelTransport3) (s : Selection) : Prop :=
  CaptureShapes (grid p) (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values) (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values) (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values)

noncomputable def selectedWords (p : PreparedChannelTransport3) (admitted : AdmittedIntegerLayout (grid p))
    (f : FaceTable.Faces (grid p)) (s : Selection) (shapes : SelectedShapes p s) : accuracy.rows.RowWords3 :=
  expectedWords p.state.current.pair.velocity.operator.layout admitted f
    (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values) (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values) (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values) p.state.current.pair.velocity.operator.inverse
    p.state.current.pair.velocity.operator.rates p.receipt.timestep shapes

theorem selected_ready (p : PreparedChannelTransport3) (admitted : AdmittedIntegerLayout (grid p))
    (f : FaceTable.Faces (grid p)) (s : Selection) (shapes : SelectedShapes p s) :
    SourceRows.Ready (selectedWords p admitted f s shapes) :=
  expected_ready p.state.current.pair.velocity.operator.layout admitted f _ _ _ _ _ _ _ _ _ shapes

/-- Success itself supplies the active stage and stored face. The only extra
premise is the lengths of the transparently selected input slices. -/
theorem successful_polynomial (p : PreparedChannelTransport3)
    (admitted : AdmittedIntegerLayout (grid p)) (stage face : Usize) (row : accuracy.AccuracyRow3)
    (actual : call p stage face = ok (some row))
    (shapes : ∀ s, selection p stage = some s → SelectedShapes p s) :
    ∃ (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (f : FaceTable.Faces (grid p))
      (s : Selection) (shape : SelectedShapes p s),
      stage = SourceTemporal.stageWord (method p) i ∧ face = FaceTable.wordOfFin (grid p).faces f ∧
      selection p stage = some s ∧
      SourceRows.rowQ row.terms = SourceRows.polynomialQ (selectedWords p admitted f s shape) (method p) i
        (selected_ready p admitted f s shape).component := by
  obtain ⟨stageBound, faceBound, s, words, recorded, terms, chosen, captured, _, assembled, same⟩ :=
    successful_trace p stage face row actual
  let i : Fin (StageAlgebra.count (SourceTemporal.method (method p))) :=
    ⟨stage.val, by rw [← SourceTemporal.count_contact]; exact stageBound⟩
  let f : FaceTable.Faces (grid p) := ⟨face.val, faceBound⟩
  have stageSame : SourceTemporal.stageWord (method p) i = stage := UScalar.eq_of_val_eq rfl
  have faceSame : FaceTable.wordOfFin (grid p).faces f = face := UScalar.eq_of_val_eq rfl
  let shape := shapes s chosen
  have sourceCall := capture_source p.state.current.pair.velocity.operator.layout admitted f
    (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values) (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values) (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values) p.state.current.pair.velocity.operator.inverse
    p.state.current.pair.velocity.operator.rates p.receipt.timestep shape
  rw [faceSame] at sourceCall
  change capture p s face = ok (some (selectedWords p admitted f s shape)) at sourceCall
  have wordsSame : words = selectedWords p admitted f s shape :=
    Option.some.inj (Result.ok.inj (captured.symm.trans sourceCall))
  subst words
  rw [← stageSame] at assembled
  refine ⟨i, f, s, shape, stageSame.symm, faceSame.symm, chosen, ?_⟩
  rw [same]
  exact SourceAssembly.successful_denotation _ (method p) i (selected_ready p admitted f s shape) terms assembled

/-- On admitted geometry and correctly shaped selected slices, every active
stage/face call succeeds; no arithmetic accuracy bound is inferred. -/
theorem ordinary_success (p : PreparedChannelTransport3) (admitted : AdmittedIntegerLayout (grid p))
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (f : FaceTable.Faces (grid p))
    (s : Selection) (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s)
    (shapes : SelectedShapes p s) :
    ∃ row, call p (SourceTemporal.stageWord (method p) i) (FaceTable.wordOfFin (grid p).faces f) = ok (some row) := by
  rw [call_selection]
  unfold observation
  have stageBound : ¬SourceTemporal.stageWord (method p) i ≥ (SourceTemporal.descriptor (method p)).stages := by
    change ¬(SourceTemporal.descriptor (method p)).stages.val ≤ (SourceTemporal.stageWord (method p) i).val
    rw [SourceTemporal.count_contact, SourceTemporal.stageWord_val]
    omega
  have faceBound : ¬FaceTable.wordOfFin (grid p).faces f ≥ p.state.current.pair.velocity.operator.layout.faces := by
    change ¬p.state.current.pair.velocity.operator.layout.faces.val ≤ _
    rw [FaceTable.wordOfFin_val]
    exact Nat.not_le_of_lt f.isLt
  rw [if_neg stageBound, if_neg faceBound, chosen]
  have sourceCall := capture_source p.state.current.pair.velocity.operator.layout admitted f
    (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values) (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values) (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values) p.state.current.pair.velocity.operator.inverse
    p.state.current.pair.velocity.operator.rates p.receipt.timestep shapes
  change capture p s (FaceTable.wordOfFin (grid p).faces f) = ok (some (selectedWords p admitted f s shapes)) at sourceCall
  dsimp only
  rw [sourceCall]
  simp only [bind_tc_ok]
  unfold finish
  have stageTwo : (SourceTemporal.stageWord (method p) i).val < 2 := by
    rw [SourceTemporal.stageWord_val]
    exact i.isLt.trans_le (by cases method p <;> decide)
  rw [array_read p.receipt.times.stages _ stageTwo,
    SourceAssembly.terms_source _ (method p) i (selected_ready p admitted f s shapes)]
  simp only [bind_tc_ok]
  exact ⟨_, rfl⟩

def firstSource (p : PreparedChannelTransport3) (first : ChannelPair3) : Prop :=
  match p.receipt.forcing with
  | .BackwardEuler _ => first = p.candidate.pair
  | .RadauIIA _ _ => p.receipt.intermediate = some first

def pairAt (p : PreparedChannelTransport3) (first : ChannelPair3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) : ChannelPair3 :=
  if i.val = 0 then first else p.candidate.pair

def forceAt (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) : ChannelAcceleration3 :=
  match p.receipt.forcing with
  | .BackwardEuler force => force
  | .RadauIIA first second => if i.val = 0 then first else second

theorem stage_zero (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) :
    SourceTemporal.stageWord (method p) i = 0#usize ↔ i.val = 0 := by
  rw [UScalar.eq_equiv, SourceTemporal.stageWord_val]
  rfl

/-- The original owner determines both stages, the selected pressure pair and
the selected original forcing. No stage data are supplied by the caller. -/
theorem selection_contacts (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (s : Selection)
    (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s) :
    firstSource p s.first ∧ s.second = p.candidate.pair ∧
      s.selected = pairAt p s.first i ∧ s.force = forceAt p i := by
  cases forcing : p.receipt.forcing with
  | BackwardEuler force =>
    simp only [selection, forcing, Option.some.injEq] at chosen
    subst s
    simp only [firstSource, forcing, pairAt, forceAt, ite_self, and_self]
  | RadauIIA first second =>
    cases intermediate : p.receipt.intermediate with
    | none => simp only [selection, forcing, intermediate, Option.map_none, reduceCtorEq] at chosen
    | some pair =>
      simp only [selection, forcing, intermediate, Option.map_some, Option.some.injEq] at chosen
      subst s
      simp only [firstSource, forcing, intermediate, pairAt, forceAt, stage_zero, and_self]

structure StageShapes (p : PreparedChannelTransport3) (firstPair : ChannelPair3) : Prop where
  old : (alloc.vec.Vec.deref p.state.current.pair.velocity.values).val.length = (grid p).faces.val
  first : (alloc.vec.Vec.deref firstPair.velocity.values).val.length = (grid p).faces.val
  endpoint : (alloc.vec.Vec.deref p.candidate.pair.velocity.values).val.length = (grid p).faces.val
  firstPressure : (alloc.vec.Vec.deref firstPair.pressure.values).val.length = (grid p).cells.val
  endpointPressure : (alloc.vec.Vec.deref p.candidate.pair.pressure.values).val.length = (grid p).cells.val
  forces : ∀ i, (alloc.vec.Vec.deref (forceAt p i).values).val.length = (grid p).faces.val

def velocityStages (p : PreparedChannelTransport3) (first : ChannelPair3) (shapes : StageShapes p first) :
    StageAlgebra.Stages (SourceTemporal.method (method p)) (grid p) :=
  SourceTemporal.velocities (method p) (grid p)
    (faceReal (grid p) (alloc.vec.Vec.deref first.velocity.values) shapes.first)
    (faceReal (grid p) (alloc.vec.Vec.deref p.candidate.pair.velocity.values) shapes.endpoint)

def pressureStages (p : PreparedChannelTransport3) (first : ChannelPair3) (shapes : StageShapes p first) :
    StageAlgebra.Pressures (SourceTemporal.method (method p)) (grid p) :=
  fun i => if i.val = 0 then cellReal (grid p) (alloc.vec.Vec.deref first.pressure.values) shapes.firstPressure
    else cellReal (grid p) (alloc.vec.Vec.deref p.candidate.pair.pressure.values) shapes.endpointPressure

def forceStages (p : PreparedChannelTransport3) (first : ChannelPair3) (shapes : StageShapes p first) :
    StageAlgebra.Stages (SourceTemporal.method (method p)) (grid p) :=
  fun i => faceReal (grid p) (alloc.vec.Vec.deref (forceAt p i).values) (shapes.forces i)

theorem selection_shapes (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (s : Selection)
    (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s)
    (shapes : StageShapes p s.first) : SelectedShapes p s := by
  obtain ⟨_, second, selected, force⟩ := selection_contacts p i s chosen
  refine ⟨shapes.old, shapes.first, ?_, ?_, ?_, ?_⟩
  · rw [second]
    exact shapes.endpoint
  · rw [selected]
    unfold pairAt
    split <;> simpa only using (by first | exact shapes.first | exact shapes.endpoint)
  · rw [selected]
    unfold pairAt
    split <;> simpa only using (by first | exact shapes.firstPressure | exact shapes.endpointPressure)
  · rw [force]
    exact shapes.forces i

theorem selected_velocity (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (s : Selection)
    (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s)
    (shapes : StageShapes p s.first)
    (selectedShape : (alloc.vec.Vec.deref s.selected.velocity.values).val.length = (grid p).faces.val) :
    faceReal (grid p) (alloc.vec.Vec.deref s.selected.velocity.values) selectedShape =
      velocityStages p s.first shapes i := by
  obtain ⟨_, _, selected, _⟩ := selection_contacts p i s chosen
  by_cases zero : i.val = 0
  · have selectedEq : s.selected = s.first := by simpa only [pairAt, zero, ↓reduceIte] using selected
    have same := faceReal_congr (grid p) _ _ selectedShape shapes.first
      (congrArg (fun pair : ChannelPair3 => alloc.vec.Vec.deref pair.velocity.values) selectedEq)
    simpa only [velocityStages, SourceTemporal.velocities, zero, ↓reduceIte] using same
  · have selectedEq : s.selected = p.candidate.pair := by simpa only [pairAt, zero, ↓reduceIte] using selected
    have same := faceReal_congr (grid p) _ _ selectedShape shapes.endpoint
      (congrArg (fun pair : ChannelPair3 => alloc.vec.Vec.deref pair.velocity.values) selectedEq)
    simpa only [velocityStages, SourceTemporal.velocities, zero, ↓reduceIte] using same

theorem selected_pressure (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (s : Selection)
    (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s)
    (shapes : StageShapes p s.first)
    (selectedShape : (alloc.vec.Vec.deref s.selected.pressure.values).val.length = (grid p).cells.val) :
    cellReal (grid p) (alloc.vec.Vec.deref s.selected.pressure.values) selectedShape =
      pressureStages p s.first shapes i := by
  obtain ⟨_, _, selected, _⟩ := selection_contacts p i s chosen
  by_cases zero : i.val = 0
  · have selectedEq : s.selected = s.first := by simpa only [pairAt, zero, ↓reduceIte] using selected
    have same := cellReal_congr (grid p) _ _ selectedShape shapes.firstPressure
      (congrArg (fun pair : ChannelPair3 => alloc.vec.Vec.deref pair.pressure.values) selectedEq)
    simpa only [pressureStages, zero, ↓reduceIte] using same
  · have selectedEq : s.selected = p.candidate.pair := by simpa only [pairAt, zero, ↓reduceIte] using selected
    have same := cellReal_congr (grid p) _ _ selectedShape shapes.endpointPressure
      (congrArg (fun pair : ChannelPair3 => alloc.vec.Vec.deref pair.pressure.values) selectedEq)
    simpa only [pressureStages, zero, ↓reduceIte] using same

theorem selected_force (p : PreparedChannelTransport3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (s : Selection)
    (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s)
    (shapes : StageShapes p s.first)
    (selectedShape : (alloc.vec.Vec.deref s.force.values).val.length = (grid p).faces.val) :
    faceReal (grid p) (alloc.vec.Vec.deref s.force.values) selectedShape =
      forceStages p s.first shapes i := by
  obtain ⟨_, _, _, force⟩ := selection_contacts p i s chosen
  rcases s with ⟨first, second, selectedPair, selectedForce⟩
  dsimp only at force ⊢
  subst selectedForce
  rfl

theorem pressure_denotes (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt inverse i).bits)
    (component : (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).component.val < 3) :
    ((SourceRows.wordQ (SourceRows.arrayAt
        (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).inverse
        ⟨(expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).component.val, component⟩) *
      (SourceRows.wordQ (SourceRows.arrayAt
        (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).pressure (1 : Fin 2)) -
       SourceRows.wordQ (SourceRows.arrayAt
        (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).pressure (0 : Fin 2)))) : ℝ) =
      (FaceTable.model (SourceGeometry.layout g) admitted (coefficients inverse nonnegative)).gradient
        (cellReal (SourceGeometry.layout g) pressure shapes.pressure) f := by
  simp only [expectedWords, FaceTable.wordOfFin_val, arrayFromFn_at]
  simp [SourceRows.arrayAt, Array.make,
    FaceTable.model, Navier.Semantics.CartesianProjection.Model.gradient, coefficients_value, cellReal]

private theorem viscosity_neighbor_source (grid : Geometry.ChannelLayout3)
    (admitted : AdmittedIntegerLayout grid) (f : FaceTable.Faces grid)
    (direction : Geometry.Axis3) (forward : Bool) :
    NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3.component_neighbor grid
      (FaceTable.wordOfFin grid.faces f) direction forward =
      ok ((neighbor grid admitted f direction forward).map (FaceTable.wordOfFin grid.faces)) := by
  cases forward with
  | false => exact Gather.backward_source grid admitted f direction
  | true => exact Viscosity.neighbor_source grid admitted f direction

/-- A present Y sample excludes the separately queried wall on the same side. -/
private theorem viscosity_present_wall_none (grid : Geometry.ChannelLayout3)
    (admitted : AdmittedIntegerLayout grid) (f next : FaceTable.Faces grid) (forward : Bool)
    (present : neighbor grid admitted f .Y forward = some next) :
    Viscosity.wallOption grid admitted f (!forward) = none := by
  cases wall : Viscosity.wallOption grid admitted f (!forward) with
  | none => rfl
  | some coefficient =>
    have wallCall := Viscosity.wall_source grid admitted f (!forward)
    rw [wall] at wallCall
    have missing := (NeighborGeometry.wall_missing grid admitted f (!forward)).mpr ⟨coefficient, wallCall⟩
    simp only [Bool.not_not] at missing
    have called := viscosity_neighbor_source grid admitted f .Y forward
    rw [present, missing] at called
    cases called

private theorem viscosity_wallWord_value
    (wall : Option NavierGrid3Source.cartesian.channel3.layout.WallCoefficient3) :
    ((wallWord wall).val : ℝ) = (Viscosity.wallMultiplier wall : ℝ) := by
  cases wall with
  | none => norm_num [wallWord, Viscosity.wallMultiplier]
  | some coefficient => cases coefficient <;> norm_num [wallWord, Viscosity.wallMultiplier]

private theorem viscosity_lower_zero :
    FaceTable.wordOfFin 2#usize (0 : Fin 2) = 0#usize := rfl

private theorem viscosity_lower_one :
    FaceTable.wordOfFin 2#usize (1 : Fin 2) ≠ 0#usize := by decide

attribute [local simp] viscosity_wallWord_value viscosity_lower_zero viscosity_lower_one

private theorem viscosity_boundary_words (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (direction : Fin 3) (forward : Bool) :
    (SourceRows.viscousBoundaryQ
      (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes)
      direction (if forward then 1 else 0) : ℝ) =
    match neighbor (SourceGeometry.layout g) admitted f (SourceBridge.axisOf direction) forward with
    | some next => faceReal (SourceGeometry.layout g) selected shapes.selected f -
        faceReal (SourceGeometry.layout g) selected shapes.selected next
    | none => if direction.val = 1 then
        (Viscosity.wallMultiplier (Viscosity.wallOption (SourceGeometry.layout g) admitted f (!forward)) : ℝ) *
          faceReal (SourceGeometry.layout g) selected shapes.selected f else 0 := by
  cases chosen : neighbor (SourceGeometry.layout g) admitted f (SourceBridge.axisOf direction) forward
  all_goals cases forward
  all_goals by_cases vertical : direction.val = 1
  all_goals simp_all [SourceRows.viscousBoundaryQ, expectedWords, expectedNeighbors, expectedWalls,
    arrayFromFn_at, axis_slot, forward_slot_zero, forward_slot_one, faceReal, faceQ]


private theorem viscosity_axis_y (direction : Fin 3) (vertical : direction.val = 1) :
    SourceBridge.axisOf direction = .Y := by
  rw [SourceBridge.axisOf_number, vertical]
  rfl

private theorem viscosity_side_identity (grid : Geometry.ChannelLayout3)
    (admitted : AdmittedIntegerLayout grid) (f : FaceTable.Faces grid)
    (u : FaceTable.Faces grid → ℝ) (rate : Geometry.Axis3 → ℝ≥0) (direction : Fin 3) (forward : Bool) :
    (rate (SourceBridge.axisOf direction) : ℝ) *
      (match neighbor grid admitted f (SourceBridge.axisOf direction) forward with
      | some next => u f - u next
      | none => if direction.val = 1 then
          (Viscosity.wallMultiplier (Viscosity.wallOption grid admitted f (!forward)) : ℝ) * u f else 0) =
      -(rate (SourceBridge.axisOf direction) : ℝ) *
        Gather.jump grid u f (neighbor grid admitted f (SourceBridge.axisOf direction) forward) +
      (if direction.val = 1 then (Viscosity.wallRate grid admitted rate f (!forward) : ℝ) * u f else 0) := by
  cases chosen : neighbor grid admitted f (SourceBridge.axisOf direction) forward with
  | none =>
    by_cases vertical : direction.val = 1
    · have axis := viscosity_axis_y direction vertical
      simp only [if_pos vertical, Gather.jump, Viscosity.wallRate, NNReal.coe_mul, mul_zero, zero_add]
      rw [axis]
      ring
    · simp [vertical, Gather.jump]
  | some next =>
    by_cases vertical : direction.val = 1
    · have axis := viscosity_axis_y direction vertical
      have presentY : neighbor grid admitted f .Y forward = some next := by simpa only [axis] using chosen
      have noWall := viscosity_present_wall_none grid admitted f next forward presentY
      simp only [if_pos vertical, Gather.jump, Viscosity.wallRate, noWall,
        Viscosity.wallMultiplier, zero_mul, NNReal.coe_zero]
      ring
    · simp only [if_neg vertical, Gather.jump, add_zero]
      ring

private theorem viscosity_side_denotes (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt rates i).bits)
    (direction : Fin 3) (forward : Bool) :
    (SourceRows.wordQ (SourceRows.arrayAt rates direction).bits : ℝ) *
      (SourceRows.viscousBoundaryQ
        (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes)
        direction (if forward then 1 else 0) : ℝ) =
      -(coefficients rates nonnegative (SourceBridge.axisOf direction) : ℝ) *
        Gather.jump (SourceGeometry.layout g) (faceReal (SourceGeometry.layout g) selected shapes.selected) f
          (neighbor (SourceGeometry.layout g) admitted f (SourceBridge.axisOf direction) forward) +
      (if direction.val = 1 then
        (Viscosity.wallRate (SourceGeometry.layout g) admitted (coefficients rates nonnegative) f (!forward) : ℝ) *
          faceReal (SourceGeometry.layout g) selected shapes.selected f else 0) := by
  rw [viscosity_boundary_words]
  have identity := viscosity_side_identity (SourceGeometry.layout g) admitted f
    (faceReal (SourceGeometry.layout g) selected shapes.selected) (coefficients rates nonnegative) direction forward
  simp only [coefficients_value, SourceBridge.position_axis] at identity ⊢
  convert identity using 1
  all_goals cases chosen : neighbor (SourceGeometry.layout g) admitted f (SourceBridge.axisOf direction) forward
  all_goals simp_all

private theorem viscosity_rate_word (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force) (direction : Fin 3) :
    SourceRows.arrayAt
      (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).rates direction =
      (SourceRows.arrayAt rates direction).bits := by
  simp only [expectedWords, arrayFromFn_at]

private theorem viscosity_zero_test (value : ℝ) :
    (if (0 : Fin 3).val = 1 then value else 0) = 0 := rfl

private theorem viscosity_one_test (value : ℝ) :
    (if (1 : Fin 3).val = 1 then value else 0) = value := rfl

private theorem viscosity_two_test (value : ℝ) :
    (if (2 : Fin 3).val = 1 then value else 0) = 0 := rfl

/-- The captured two-sided viscosity is the original source-selected viscous map,
including both independent wall contributions. -/
theorem viscous_denotes (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt rates i).bits) :
    (SourceRows.viscousQ
      (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) : ℝ) =
      WallOperators.viscousMap (SourceGeometry.layout g) admitted (coefficients rates nonnegative)
        (faceReal (SourceGeometry.layout g) selected shapes.selected) f := by
  have x0 := viscosity_side_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative (0 : Fin 3) false
  have x1 := viscosity_side_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative (0 : Fin 3) true
  have y0 := viscosity_side_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative (1 : Fin 3) false
  have y1 := viscosity_side_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative (1 : Fin 3) true
  have z0 := viscosity_side_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative (2 : Fin 3) false
  have z1 := viscosity_side_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative (2 : Fin 3) true
  simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
    viscosity_zero_test, viscosity_one_test, viscosity_two_test] at x0 x1 y0 y1 z0 z1
  simp only [neighbor, Bool.false_eq_true, ↓reduceIte] at x0 x1 y0 y1 z0 z1
  rw [WallOperators.viscous_row]
  unfold SourceRows.viscousQ Gather.gather
  rw [Rat.cast_sum]
  simp only [Rat.cast_mul, Rat.cast_add, viscosity_rate_word, mul_add, Fin.sum_univ_three]
  linear_combination x0 + x1 + y0 + y1 + z0 + z1

def numeratorQ (words : accuracy.rows.RowWords3) (m : ChannelMethod3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method m))) : ℚ :=
  (SourceTemporal.entry m i 0).val * SourceRows.wordQ words.first +
    (SourceTemporal.entry m i 1).val * SourceRows.wordQ words.second -
    (SourceTemporal.source m i).val * SourceRows.wordQ words.old

def pressureQ (words : accuracy.rows.RowWords3) (component : words.component.val < 3) : ℚ :=
  SourceRows.wordQ (SourceRows.arrayAt words.inverse ⟨words.component.val, component⟩) *
    (SourceRows.wordQ (SourceRows.arrayAt words.pressure (1 : Fin 2)) -
      SourceRows.wordQ (SourceRows.arrayAt words.pressure (0 : Fin 2)))

theorem polynomial_grouped (words : accuracy.rows.RowWords3) (m : ChannelMethod3)
    (i : Fin (StageAlgebra.count (SourceTemporal.method m))) (component : words.component.val < 3) :
    SourceRows.polynomialQ words m i component =
      4 * (numeratorQ words m i + (SourceTemporal.descriptor m).scale.val * SourceRows.wordQ words.timestep *
        (SourceRows.convection4Q words / 4 + SourceRows.viscousQ words + pressureQ words component -
          SourceRows.wordQ words.force)) := by
  unfold SourceRows.polynomialQ numeratorQ pressureQ
  ring

theorem numerator_denotes (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (m : ChannelMethod3) (i : Fin (StageAlgebra.count (SourceTemporal.method m))) :
    (numeratorQ (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) m i : ℝ) =
      StageResidual.numerator (SourceTemporal.method m) (SourceGeometry.layout g)
        (faceReal (SourceGeometry.layout g) old shapes.old)
        (SourceTemporal.velocities m (SourceGeometry.layout g) (faceReal (SourceGeometry.layout g) first shapes.first)
          (faceReal (SourceGeometry.layout g) second shapes.second)) i f := by
  simp only [numeratorQ, expectedWords, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
  simpa only [faceReal, faceQ] using SourceTemporal.numerator_contact m (SourceGeometry.layout g)
    (faceReal (SourceGeometry.layout g) old shapes.old) (faceReal (SourceGeometry.layout g) first shapes.first)
    (faceReal (SourceGeometry.layout g) second shapes.second) i f

theorem pressureQ_denotes (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (nonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt inverse i).bits)
    (component : (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).component.val < 3) :
    (pressureQ (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) component : ℝ) =
      (FaceTable.model (SourceGeometry.layout g) admitted (coefficients inverse nonnegative)).gradient
        (cellReal (SourceGeometry.layout g) pressure shapes.pressure) f :=
  by simpa only [pressureQ, Rat.cast_mul, Rat.cast_sub] using
    pressure_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative component

theorem polynomial_contact (g : cartesian.channel3.layout.ChannelLayout3)
    (admitted : Navier.Channel3.AdmittedIntegerLayout (SourceGeometry.layout g))
    (f : FaceTable.Faces (SourceGeometry.layout g)) (old first second selected pressure force : Slice F64)
    (inverse rates : Array F64 3#usize) (dt : F64)
    (shapes : CaptureShapes (SourceGeometry.layout g) old first second selected pressure force)
    (m : ChannelMethod3) (i : Fin (StageAlgebra.count (SourceTemporal.method m)))
    (nonnegative : ∀ j : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt inverse j).bits)
    (component : (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes).component.val < 3) :
    (SourceRows.polynomialQ (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) m i component : ℝ) =
      4 * (StageResidual.numerator (SourceTemporal.method m) (SourceGeometry.layout g)
        (faceReal (SourceGeometry.layout g) old shapes.old)
        (SourceTemporal.velocities m (SourceGeometry.layout g) (faceReal (SourceGeometry.layout g) first shapes.first)
          (faceReal (SourceGeometry.layout g) second shapes.second)) i f +
        StageResidual.sigma (SourceTemporal.method m) * (SourceRows.wordQ dt.bits : ℝ) *
          (CenteredTransport.convection (SourceGeometry.layout g) admitted (coefficients inverse nonnegative)
              (faceReal (SourceGeometry.layout g) selected shapes.selected) f +
            (SourceRows.viscousQ (expectedWords g admitted f old first second selected pressure force inverse rates dt shapes) : ℝ) +
            (FaceTable.model (SourceGeometry.layout g) admitted (coefficients inverse nonnegative)).gradient
              (cellReal (SourceGeometry.layout g) pressure shapes.pressure) f -
            faceReal (SourceGeometry.layout g) force shapes.force f)) := by
  rw [polynomial_grouped]
  simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast]
  rw [numerator_denotes,
    convection_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative,
    pressureQ_denotes g admitted f old first second selected pressure force inverse rates dt shapes nonnegative component,
    SourceTemporal.scale_contact]
  dsimp only [expectedWords, faceReal, faceQ]
  ring

def FiniteSlice (values : Slice F64) : Prop := ∀ value ∈ values.val, SourceRows.FiniteWord value.bits

/-- Checkable input conditions for a finite stored-word interpretation. No
residual, norm, solver diagnostic or radius occurs in this domain. -/
structure Domain (p : PreparedChannelTransport3) (firstPair : ChannelPair3) : Prop extends StageShapes p firstPair where
  finiteOld : FiniteSlice (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
  finiteFirst : FiniteSlice (alloc.vec.Vec.deref firstPair.velocity.values)
  finiteEndpoint : FiniteSlice (alloc.vec.Vec.deref p.candidate.pair.velocity.values)
  finiteFirstPressure : FiniteSlice (alloc.vec.Vec.deref firstPair.pressure.values)
  finiteEndpointPressure : FiniteSlice (alloc.vec.Vec.deref p.candidate.pair.pressure.values)
  finiteForces : ∀ i, FiniteSlice (alloc.vec.Vec.deref (forceAt p i).values)
  finiteInverse : ∀ i : Fin 3, SourceRows.FiniteWord (SourceRows.arrayAt p.state.current.pair.velocity.operator.inverse i).bits
  finiteRates : ∀ i : Fin 3, SourceRows.FiniteWord (SourceRows.arrayAt p.state.current.pair.velocity.operator.rates i).bits
  finiteTimestep : SourceRows.FiniteWord p.receipt.timestep.bits
  inverseNonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt p.state.current.pair.velocity.operator.inverse i).bits
  ratesNonnegative : ∀ i : Fin 3, 0 ≤ SourceRows.wordQ (SourceRows.arrayAt p.state.current.pair.velocity.operator.rates i).bits

theorem selected_scaledResidual (p : PreparedChannelTransport3)
    (admitted : AdmittedIntegerLayout (grid p))
    (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (f : FaceTable.Faces (grid p))
    (s : Selection) (chosen : selection p (SourceTemporal.stageWord (method p) i) = some s)
    (domain : Domain p s.first) :
    let shape := selection_shapes p i s chosen domain.toStageShapes
    (SourceRows.polynomialQ (selectedWords p admitted f s shape) (method p) i
      (selected_ready p admitted f s shape).component : ℝ) =
      4 * StageResidual.scaledResidual (SourceTemporal.method (method p)) (grid p) admitted
        (coefficients p.state.current.pair.velocity.operator.inverse domain.inverseNonnegative)
        (coefficients p.state.current.pair.velocity.operator.rates domain.ratesNonnegative)
        (SourceRows.wordQ p.receipt.timestep.bits : ℝ)
        (faceReal (grid p) (alloc.vec.Vec.deref p.state.current.pair.velocity.values) domain.old)
        (forceStages p s.first domain.toStageShapes) (velocityStages p s.first domain.toStageShapes)
        (pressureStages p s.first domain.toStageShapes) i f := by
  let shape := selection_shapes p i s chosen domain.toStageShapes
  have contact := polynomial_contact p.state.current.pair.velocity.operator.layout admitted f
    (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values) (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values) (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values) p.state.current.pair.velocity.operator.inverse
    p.state.current.pair.velocity.operator.rates p.receipt.timestep shape (method p) i
    domain.inverseNonnegative (selected_ready p admitted f s shape).component
  have viscous := viscous_denotes p.state.current.pair.velocity.operator.layout admitted f
    (alloc.vec.Vec.deref p.state.current.pair.velocity.values)
    (alloc.vec.Vec.deref s.first.velocity.values) (alloc.vec.Vec.deref s.second.velocity.values)
    (alloc.vec.Vec.deref s.selected.velocity.values) (alloc.vec.Vec.deref s.selected.pressure.values)
    (alloc.vec.Vec.deref s.force.values) p.state.current.pair.velocity.operator.inverse
    p.state.current.pair.velocity.operator.rates p.receipt.timestep shape domain.ratesNonnegative
  rw [viscous] at contact
  have second := (selection_contacts p i s chosen).2.1
  have secondView := faceReal_congr (grid p) _ _ shape.second domain.endpoint
    (congrArg (fun pair : ChannelPair3 => alloc.vec.Vec.deref pair.velocity.values) second)
  have stages : SourceTemporal.velocities (method p) (grid p)
      (faceReal (grid p) (alloc.vec.Vec.deref s.first.velocity.values) shape.first)
      (faceReal (grid p) (alloc.vec.Vec.deref s.second.velocity.values) shape.second) =
      velocityStages p s.first domain.toStageShapes := by
    unfold velocityStages
    rw [secondView]
  rw [stages,
    selected_velocity p i s chosen domain.toStageShapes shape.selected,
    selected_pressure p i s chosen domain.toStageShapes shape.pressure,
    selected_force p i s chosen domain.toStageShapes shape.force] at contact
  simpa only [selectedWords, grid, StageResidual.scaledResidual, StageResidual.convectionStages, StageResidual.gradientStages,
    StageAlgebra.liftMap, PressureGraph.gradientMap, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using contact

/-- The actual successful shared-owner call denotes four times the original
finite stage residual. Input-domain conditions supply no residual equation. -/
theorem successful_scaledResidual (p : PreparedChannelTransport3)
    (admitted : AdmittedIntegerLayout (grid p)) (stage face : Usize) (row : accuracy.AccuracyRow3)
    (actual : call p stage face = ok (some row))
    (domain : ∀ first, firstSource p first → Domain p first) :
    ∃ (i : Fin (StageAlgebra.count (SourceTemporal.method (method p)))) (f : FaceTable.Faces (grid p))
      (s : Selection) (input : Domain p s.first),
      stage = SourceTemporal.stageWord (method p) i ∧ face = FaceTable.wordOfFin (grid p).faces f ∧
      selection p stage = some s ∧ firstSource p s.first ∧
      (SourceRows.rowQ row.terms : ℝ) =
        4 * StageResidual.scaledResidual (SourceTemporal.method (method p)) (grid p) admitted
          (coefficients p.state.current.pair.velocity.operator.inverse input.inverseNonnegative)
          (coefficients p.state.current.pair.velocity.operator.rates input.ratesNonnegative)
          (SourceRows.wordQ p.receipt.timestep.bits : ℝ)
          (faceReal (grid p) (alloc.vec.Vec.deref p.state.current.pair.velocity.values) input.old)
          (forceStages p s.first input.toStageShapes) (velocityStages p s.first input.toStageShapes)
          (pressureStages p s.first input.toStageShapes) i f := by
  have active := (successful_trace p stage face row actual).1
  let initial : Fin (StageAlgebra.count (SourceTemporal.method (method p))) :=
    ⟨stage.val, by rw [← SourceTemporal.count_contact]; exact active⟩
  have initialSame : SourceTemporal.stageWord (method p) initial = stage := UScalar.eq_of_val_eq rfl
  have shaped : ∀ s, selection p stage = some s → SelectedShapes p s := by
    intro s chosen
    have typedChosen : selection p (SourceTemporal.stageWord (method p) initial) = some s := by
      rw [initialSame]
      exact chosen
    exact selection_shapes p initial s typedChosen
      (domain s.first (selection_contacts p initial s typedChosen).1).toStageShapes
  obtain ⟨i, f, s, shape, stageSame, faceSame, chosen, polynomial⟩ :=
    successful_polynomial p admitted stage face row actual shaped
  have typedChosen : selection p (SourceTemporal.stageWord (method p) i) = some s := by
    rw [← stageSame]
    exact chosen
  have original := (selection_contacts p i s typedChosen).1
  let input := domain s.first original
  refine ⟨i, f, s, input, stageSame, faceSame, chosen, original, ?_⟩
  rw [polynomial]
  exact selected_scaledResidual p admitted i f s typedChosen input

end Navier.Channel3.Certificate.SourceHost
