import Navier.Arithmetic.PolygonConstruction

/-! Source correspondence for the bounded owned analysis copy and guard adapter. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.OwnedPolygon

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 16384

def arrayAt {α : Type} {width : Std.Usize} (array : Array α width) (fallback : α) (index : Nat) : α :=
  (array.val[index]?).getD fallback

private theorem read_array {α : Type} {width : Std.Usize} (array : Array α width)
    (fallback : α) (index : Std.Usize) (inside : index.val < width.val) :
    Array.index_usize array index = ok (arrayAt array fallback index.val) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec array index (by scalar_tac))
  have bound : index.val < array.val.length := by rw [array.property]; exact inside
  simpa only [arrayAt, List.getElem?_eq_getElem bound, Option.getD_some, same] using called

private theorem update_array {α : Type} {width : Std.Usize} (array : Array α width)
    (index : Std.Usize) (value : α) (inside : index.val < width.val) :
    Array.update array index value = ok (array.set index value) := by
  obtain ⟨updated, called, same⟩ := spec_imp_exists (Array.update_spec array index value (by scalar_tac))
  simpa only [same] using called

private theorem at_set_self {α : Type} {width : Std.Usize} (array : Array α width)
    (fallback value : α) (index : Std.Usize) (inside : index.val < width.val) :
    arrayAt (array.set index value) fallback index.val = value := by
  have bound : index.val < array.val.length := by rw [array.property]; exact inside
  simp only [arrayAt, Array.set_val_eq, List.getElem?_set_self bound, Option.getD_some]

private theorem at_set_other {α : Type} {width : Std.Usize} (array : Array α width)
    (fallback value : α) (index : Std.Usize) (other : Nat) (different : index.val ≠ other) :
    arrayAt (array.set index value) fallback other = arrayAt array fallback other := by
  simp only [arrayAt, Array.set_val_eq, List.getElem?_set_ne different]

private theorem increment (index : Std.Usize) (inside : index.val < 64) :
    ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  have large : 64 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨next, called, arithmetic⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := index) (y := 1#usize) (by change index.val + 1 ≤ Std.Usize.max; omega))
  exact ⟨next, called, by scalar_tac⟩

def PrefixCopied (input : Slice FiniteBinary64) (output : Array FiniteBinary64 64#usize)
    (count : Nat) : Prop :=
  ∀ index, index < count → arrayAt output FiniteBinary64.ZERO index = PolygonCellGuard.cellAt input index

private theorem prefix_written (input : Slice FiniteBinary64) (output : Array FiniteBinary64 64#usize)
    (cell : Std.Usize) (inside : cell.val < 64) (prior : PrefixCopied input output cell.val) :
    PrefixCopied input (output.set cell (PolygonCellGuard.cellAt input cell.val)) (cell.val + 1) := by
  intro index upper
  by_cases current : index = cell.val
  · subst index; exact at_set_self _ _ _ _ inside
  · exact (at_set_other _ _ _ _ index (by omega)).trans (prior index (by omega))

/-- The actual copy terminates within the admitted capacity and retains each finite operand. -/
theorem finite_prefix_spec (input : Slice FiniteBinary64) (cell : Std.Usize)
    (output : Array FiniteBinary64 64#usize) (bounded : input.val.length ≤ 64)
    (prior : PrefixCopied input output cell.val) :
    capture_finite_prefix input cell output ⦃ final => PrefixCopied input final input.val.length ⦄ := by
  generalize remaining_eq : input.val.length - cell.val = remaining
  induction remaining using Nat.strong_induction_on generalizing cell output with
  | h remaining ih =>
    rw [capture_finite_prefix.eq_def]
    by_cases finished : cell ≥ Slice.len input
    · simp only [if_pos finished, spec_ok]
      intro index inside
      have terminal : input.val.length ≤ cell.val := by scalar_tac
      exact prior index (by omega)
    have inside : cell.val < input.val.length := by scalar_tac
    have slot : cell.val < 64 := by omega
    obtain ⟨next, added, advanced⟩ := increment cell slot
    rw [if_neg finished, PolygonCellGuard.read_cell input cell inside,
      bind_tc_ok, update_array output cell _ slot, added, bind_tc_ok]
    exact ih (input.val.length - next.val) (by omega) next
      (output.set cell (PolygonCellGuard.cellAt input cell.val))
      (by simpa only [advanced] using prefix_written input output cell slot prior) rfl

theorem copied_prefix_slice (input : Slice FiniteBinary64) (output : Array FiniteBinary64 64#usize)
    (cells : Std.Usize) (shape : input.val.length = cells.val) (bounded : cells.val ≤ 64)
    (copied : PrefixCopied input output cells.val) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64)) output ⟨cells⟩ = ok input := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, actual, values, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨cells⟩ output.to_slice (by simpa using bounded))
  have same : result = input := by
    apply Subtype.ext
    apply List.ext_getElem
    · simpa [shape] using length
    · intro index in_result in_input
      have inside : index < cells.val := by simpa [Slice.length, length] using in_result
      have digit := copied index inside
      have in_output : index < output.val.length := by rw [output.property]; change index < 64; omega
      simp only [arrayAt, PolygonCellGuard.cellAt, List.getElem?_eq_getElem in_output,
        List.getElem?_eq_getElem in_input, Option.getD_some] at digit
      simp only [values, Array.to_slice, List.slice, Nat.sub_zero, List.drop_zero,
        List.getElem_take]
      exact digit
  rw [same] at actual
  exact actual

def emptySlab : OwnedPolygonSlab :=
  ⟨⟨0#u64, binary64.Finite.ZERO.magnitude⟩, Array.repeat 64#usize FiniteBinary64.ZERO⟩

def slabAt (slabs : Array OwnedPolygonSlab 8#usize) (index : Nat) : OwnedPolygonSlab :=
  arrayAt slabs emptySlab index

def SlabsCopied (bound : PolygonBound) (output : Array OwnedPolygonSlab 8#usize) (count : Nat) : Prop :=
  ∀ index, index < count →
    (slabAt output index).duration = (PolygonCellGuard.slabAt bound index).duration ∧
    PrefixCopied (PolygonCellGuard.slabAt bound index).endpoint (slabAt output index).endpoint
      bound.source.val.length

private theorem slab_written (bound : PolygonBound) (output : Array OwnedPolygonSlab 8#usize)
    (slab : Std.Usize) (endpoint : Array FiniteBinary64 64#usize) (inside : slab.val < 8)
    (prior : SlabsCopied bound output slab.val)
    (copied : PrefixCopied (PolygonCellGuard.slabAt bound slab.val).endpoint endpoint bound.source.val.length) :
    SlabsCopied bound (output.set slab ⟨(PolygonCellGuard.slabAt bound slab.val).duration, endpoint⟩)
      (slab.val + 1) := by
  intro index upper
  by_cases current : index = slab.val
  · subst index
    simp only [slabAt, at_set_self output emptySlab _ slab inside]
    exact ⟨True.intro, copied⟩
  · simpa only [slabAt, at_set_other output emptySlab _ slab index (by omega)] using
      prior index (by omega)

theorem slabs_spec (bound : PolygonBound) (slab : Std.Usize) (output : Array OwnedPolygonSlab 8#usize)
    (admitted : PolygonCellGuard.Admitted bound) (prior : SlabsCopied bound output slab.val) :
    capture_polygon_slabs bound slab output ⦃ final => SlabsCopied bound final bound.slabs.val.length ⦄ := by
  generalize remaining_eq : bound.slabs.val.length - slab.val = remaining
  induction remaining using Nat.strong_induction_on generalizing slab output with
  | h remaining ih =>
    rw [capture_polygon_slabs.eq_def]
    simp only [PolygonBound.impl.slabs, bind_tc_ok]
    by_cases finished : slab ≥ Slice.len bound.slabs
    · simp only [if_pos finished, spec_ok]
      intro index inside
      have terminal : bound.slabs.val.length ≤ slab.val := by scalar_tac
      exact prior index (by omega)
    have inside : slab.val < bound.slabs.val.length := by scalar_tac
    have slot : slab.val < 8 := by have := admitted.slabs; omega
    have target : Array.index_mut_usize output slab = ok (slabAt output slab.val, output.set slab) := by
      simp only [Array.index_mut_usize, read_array output emptySlab slab slot, bind_tc_ok]
      rfl
    obtain ⟨endpoint, copied_call, copied⟩ := spec_imp_exists
      (finite_prefix_spec (PolygonCellGuard.slabAt bound slab.val).endpoint 0#usize
        (slabAt output slab.val).endpoint (by rw [admitted.endpoints slab.val inside]; exact admitted.cells)
        (by intro index upper; scalar_tac))
    obtain ⟨next, added, advanced⟩ := increment slab (by omega)
    rw [if_neg finished, PolygonCellGuard.read_slab bound slab inside, bind_tc_ok, target, bind_tc_ok]
    simp only [PolygonSlab.impl.duration, PolygonSlab.impl.endpoint, bind_tc_ok]
    change (do
      let endpoint ← capture_finite_prefix (PolygonCellGuard.slabAt bound slab.val).endpoint 0#usize
        (slabAt output slab.val).endpoint
      let next ← slab + 1#usize
      capture_polygon_slabs bound next
        (output.set slab ⟨(PolygonCellGuard.slabAt bound slab.val).duration, endpoint⟩))
      ⦃ final => SlabsCopied bound final bound.slabs.val.length ⦄
    rw [copied_call, added, bind_tc_ok]
    apply ih (bound.slabs.val.length - next.val) (by omega) next
    · rw [advanced]
      exact slab_written bound output slab endpoint slot prior
        (by simpa only [admitted.endpoints slab.val inside] using copied)
    · rfl

def GeometrySame (left right : OwnedPolygonBound) : Prop :=
  left.source = right.source ∧ left.cells = right.cells ∧ left.rates = right.rates ∧
    left.slabs = right.slabs ∧ left.count = right.count ∧ left.inherited = right.inherited

def HistoryCopied (charges radii : Array (reference.Register 132#usize) 8#usize)
    (cuts : Array (reference.Register 34#usize) 8#usize) (output : OwnedPolygonBound) (count : Nat) : Prop :=
  ∀ index, index < count →
    arrayAt output.charges (reference.Register.ZERO 132#usize) index = arrayAt charges (reference.Register.ZERO 132#usize) index ∧
    arrayAt output.radii (reference.Register.ZERO 132#usize) index = arrayAt radii (reference.Register.ZERO 132#usize) index ∧
    arrayAt output.cuts (reference.Register.ZERO 34#usize) index = arrayAt cuts (reference.Register.ZERO 34#usize) index

private theorem history_written (charges radii : Array (reference.Register 132#usize) 8#usize)
    (cuts : Array (reference.Register 34#usize) 8#usize) (output : OwnedPolygonBound) (slab : Std.Usize)
    (slot : slab.val < 8) (prior : HistoryCopied charges radii cuts output slab.val) :
    HistoryCopied charges radii cuts
      { output with
        charges := output.charges.set slab (arrayAt charges (reference.Register.ZERO 132#usize) slab.val)
        radii := output.radii.set slab (arrayAt radii (reference.Register.ZERO 132#usize) slab.val)
        cuts := output.cuts.set slab (arrayAt cuts (reference.Register.ZERO 34#usize) slab.val) }
      (slab.val + 1) := by
  intro index upper
  by_cases current : index = slab.val
  · subst index
    exact ⟨at_set_self _ _ _ _ slot, at_set_self _ _ _ _ slot, at_set_self _ _ _ _ slot⟩
  · simpa only [at_set_other _ _ _ slab index (by omega)] using prior index (by omega)

/-- All eight absolute slots are copied, including inactive storage; geometry stays fixed. -/
theorem history_spec (charges radii : Array (reference.Register 132#usize) 8#usize)
    (cuts : Array (reference.Register 34#usize) 8#usize) (slab : Std.Usize) (output : OwnedPolygonBound)
    (prior : HistoryCopied charges radii cuts output slab.val) :
    capture_polygon_history charges radii cuts slab output ⦃ final =>
      GeometrySame final output ∧ HistoryCopied charges radii cuts final 8 ⦄ := by
  generalize remaining_eq : 8 - slab.val = remaining
  induction remaining using Nat.strong_induction_on generalizing slab output with
  | h remaining ih =>
    rw [capture_polygon_history.eq_def]
    by_cases finished : slab ≥ MAX_POLYGON_SLABS
    · simp only [if_pos finished, spec_ok]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      intro index inside
      have terminal : 8 ≤ slab.val := by simp only [MAX_POLYGON_SLABS] at finished; scalar_tac
      exact prior index (by omega)
    have slot : slab.val < 8 := by simp only [MAX_POLYGON_SLABS] at finished; scalar_tac
    obtain ⟨next, added, advanced⟩ := increment slab (by omega)
    rw [if_neg finished, read_array charges (reference.Register.ZERO 132#usize) slab slot]
    simp only [clone_spec, bind_tc_ok]
    rw [update_array output.charges slab _ slot, read_array radii (reference.Register.ZERO 132#usize) slab slot]
    simp only [reference.history.AmountRadius.Insts.CoreCloneClone.clone, clone_spec, bind_tc_ok]
    rw [update_array output.radii slab _ slot, read_array cuts (reference.Register.ZERO 34#usize) slab slot]
    simp only [reference.history.ElapsedTime.Insts.CoreCloneClone.clone, clone_spec, bind_tc_ok]
    rw [update_array output.cuts slab _ slot, added, bind_tc_ok]
    simp only [bind_tc_ok]
    obtain ⟨final, called, same, copied⟩ := spec_imp_exists
      (ih (8 - next.val) (by omega) next _
        (by simpa only [advanced] using history_written charges radii cuts output slab slot prior) rfl)
    rw [called]
    simp only [spec_ok]
    exact ⟨same, copied⟩

private theorem arrays_equal {α : Type} {width : Std.Usize} (left right : Array α width)
    (fallback : α) (same : ∀ index, index < width.val → arrayAt left fallback index = arrayAt right fallback index) :
    left = right := by
  apply Subtype.ext
  apply List.ext_getElem
  · rw [left.property, right.property]
  · intro index in_left in_right
    have equal := same index (by simpa only [left.property] using in_left)
    simpa only [arrayAt, List.getElem?_eq_getElem in_left, List.getElem?_eq_getElem in_right,
      Option.getD_some] using equal

structure GeometryCopied (bound : PolygonBound) (geometry : OwnedPolygonGeometry) : Prop where
  cells : geometry.cells = Slice.len bound.source
  count : geometry.count = Slice.len bound.slabs
  rates : geometry.rates = bound.rates
  inherited : geometry.inherited = bound.inherited
  source : PrefixCopied bound.source geometry.source bound.source.val.length
  slabs : SlabsCopied bound geometry.slabs bound.slabs.val.length

theorem geometry_spec (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound) :
    PolygonBound.capture_geometry bound ⦃ geometry => GeometryCopied bound geometry ⦄ := by
  obtain ⟨source, source_call, source_copied⟩ := spec_imp_exists
    (finite_prefix_spec bound.source 0#usize (Array.repeat 64#usize FiniteBinary64.ZERO)
      admitted.cells (by intro index upper; scalar_tac))
  obtain ⟨slabs, slabs_call, slabs_copied⟩ := spec_imp_exists
    (slabs_spec bound 0#usize (Array.repeat 8#usize
      ⟨(PolygonCellGuard.slabAt bound (0#usize).val).duration, Array.repeat 64#usize FiniteBinary64.ZERO⟩)
      admitted (by intro index upper; scalar_tac))
  unfold PolygonBound.capture_geometry
  simp! only [PolygonBound.impl.source, PolygonBound.impl.slabs, bind_tc_ok,
    PolygonCellGuard.read_slab bound 0#usize (by change 0 < bound.slabs.val.length; have := admitted.nonempty; omega), PolygonSlab.impl.duration,
    source_call, slabs_call, PolygonBound.rate_bits, PolygonBound.impl.inherited,
    reference.history.AmountRadius.Insts.CoreCloneClone.clone, clone_spec, spec_ok]
  exact ⟨rfl, rfl, rfl, rfl, source_copied, slabs_copied⟩

/-- Active geometry and every stored history slot retain the original checked bound. -/
structure Correspondence (bound : PolygonBound) (owned : OwnedPolygonBound) : Prop where
  cells : owned.cells = Slice.len bound.source
  count : owned.count = Slice.len bound.slabs
  rates : owned.rates = bound.rates
  inherited : owned.inherited = bound.inherited
  source : PrefixCopied bound.source owned.source bound.source.val.length
  slabs : SlabsCopied bound owned.slabs bound.slabs.val.length
  charges : owned.charges = bound.charges
  radii : owned.radii = bound.radii
  cuts : owned.cuts = bound.cuts

theorem capture_exhausted (bound : PolygonBound) (budget : PolygonCaptureBudget)
    (empty : budget.remaining = 0#usize) :
    PolygonBound.capture bound budget = ok (.Err .Exhausted, budget) := by
  simp! only [PolygonBound.capture, PolygonCaptureBudget.charge, if_pos empty, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- One credit pays the complete bounded copy; no checked history is recomputed. -/
theorem capture_positive (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget : PolygonCaptureBudget) (positive : 0 < budget.remaining.val) :
    ∃ owned updated, PolygonBound.capture bound budget = ok (.Ok owned, updated) ∧
      Correspondence bound owned ∧ updated.remaining.val + 1 = budget.remaining.val := by
  have nonempty : budget.remaining ≠ 0#usize := by scalar_tac
  obtain ⟨remaining, subtracted, debit⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := budget.remaining) (y := 1#usize) (by scalar_tac))
  have charged : PolygonCaptureBudget.charge budget = ok (.Ok (), ⟨remaining⟩) := by
    simp only [PolygonCaptureBudget.charge, if_neg nonempty, subtracted, bind_tc_ok]
  obtain ⟨geometry, geometry_call, copied⟩ := spec_imp_exists (geometry_spec bound admitted)
  let initial : OwnedPolygonBound :=
    ⟨geometry.source, geometry.cells, geometry.rates, geometry.slabs, geometry.count, geometry.inherited,
      Array.repeat 8#usize ⟨Array.repeat 132#usize 0#u64⟩,
      Array.repeat 8#usize ⟨Array.repeat 132#usize 0#u64⟩,
      Array.repeat 8#usize ⟨Array.repeat 34#usize 0#u64⟩⟩
  obtain ⟨owned, history_call, same, history⟩ := spec_imp_exists
    (history_spec bound.charges bound.radii bound.cuts 0#usize initial (by intro index upper; scalar_tac))
  refine ⟨owned, ⟨remaining⟩, ?_, ?_, by scalar_tac⟩
  · simp! only [PolygonBound.capture, charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      geometry_call]
    dsimp only [initial] at history_call
    rw [history_call, bind_tc_ok]
  · rcases same with ⟨source, cells, rates, slabs, count, inherited⟩
    refine ⟨cells.trans copied.cells, count.trans copied.count, rates.trans copied.rates,
      inherited.trans copied.inherited, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [source] using copied.source
    · simpa only [slabs] using copied.slabs
    · exact arrays_equal _ _ _ (by intro index upper; exact (history index upper).1)
    · exact arrays_equal _ _ _ (by intro index upper; exact (history index upper).2.1)
    · exact arrays_equal _ _ _ (by intro index upper; exact (history index upper).2.2)

/-- Admission is obtained from successful construction, rather than assumed for a public capture. -/
theorem constructed_capture_positive (model : reference.transport.periodic.Periodic)
    (slabs : Slice PolygonSlab) (inherited : reference.history.AmountRadius)
    (polygon afterPolygon : PolygonBudget) (bound : PolygonBound)
    (cells : model.source.val.length ≤ 64)
    (constructed : Periodic.polygon model slabs inherited polygon =
      ok (.Ok bound, afterPolygon))
    (budget : PolygonCaptureBudget) (positive : 0 < budget.remaining.val) :
    ∃ owned updated, PolygonBound.capture bound budget = ok (.Ok owned, updated) ∧
      Correspondence bound owned ∧ updated.remaining.val + 1 = budget.remaining.val :=
  capture_positive bound
    (PolygonConstruction.public_successful_guard_admission model slabs inherited polygon afterPolygon bound cells constructed)
    budget positive

theorem source_slice (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned) :
    OwnedPolygonBound.impl.source owned = ok bound.source := by
  unfold OwnedPolygonBound.impl.source
  exact copied_prefix_slice bound.source owned.source owned.cells
    (by rw [same.cells]; simp only [Slice.len_val, Slice.length])
    (by rw [same.cells]; simpa only [Slice.len_val, Slice.length] using admitted.cells)
    (by simpa only [same.cells, Slice.len_val, Slice.length] using same.source)

private theorem endpoint_slice (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned)
    (slab : Std.Usize) (inside : slab.val < bound.slabs.val.length) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice FiniteBinary64))
      (arrayAt owned.slabs emptySlab slab.val).endpoint ⟨owned.cells⟩ =
      ok (PolygonCellGuard.slabAt bound slab.val).endpoint :=
  copied_prefix_slice _ _ owned.cells
    (by rw [admitted.endpoints slab.val inside, same.cells]; simp only [Slice.len_val, Slice.length])
    (by rw [same.cells]; simpa only [Slice.len_val, Slice.length] using admitted.cells)
    (by simpa only [same.cells, Slice.len_val, Slice.length, slabAt] using (same.slabs slab.val inside).2)

/-- The owned adapter follows the existing checked slab trace with the same predecessor and radius. -/
theorem trace_owned_called (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned)
    (cell : Std.Usize) (threshold : binary64.Finite) (slab : Std.Usize) (first : FiniteBinary64)
    (returned : core.result.Result (Option Std.Usize) CellGuardError) (frames : Nat)
    (trace : PolygonCellGuard.Trace bound cell threshold slab first returned frames) :
    OwnedPolygonBound.cell_guard_from owned slab first cell threshold = ok returned := by
  induction trace with
  | terminal slab first finished =>
    rw [OwnedPolygonBound.cell_guard_from.eq_def]
    simp only [same.count, if_pos finished]
  | refusal slab first error inside refused =>
    have slot : slab.val < 8 := by have := admitted.slabs; omega
    have called := PolygonCellGuard.slab_refusal_called first (PolygonCellGuard.slabAt bound slab.val).endpoint
      bound.radii slab cell threshold error refused
    rw [OwnedPolygonBound.cell_guard_from.eq_def]
    simp! only [same.count, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
      read_array owned.slabs emptySlab slab slot, endpoint_slice bound owned admitted same slab inside,
      same.radii, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | unresolved slab first inside evidence =>
    have slot : slab.val < 8 := by have := admitted.slabs; omega
    rw [OwnedPolygonBound.cell_guard_from.eq_def]
    simp! only [same.count, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
      read_array owned.slabs emptySlab slab slot, endpoint_slice bound owned admitted same slab inside,
      same.radii, evidence.called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      Bool.false_eq_true, ↓reduceIte]
  | next slab next first returned frames inside evidence added advanced rest ih =>
    have slot : slab.val < 8 := by have := admitted.slabs; omega
    rw [OwnedPolygonBound.cell_guard_from.eq_def]
    simp! only [same.count, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
      read_array owned.slabs emptySlab slab slot, endpoint_slice bound owned admitted same slab inside,
      same.radii, evidence.called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      ↓reduceIte, added, evidence.last_read]
    exact ih

/-- Every decision, including first refusal and first unresolved slab, agrees with the borrowed adapter. -/
theorem decision_agrees (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned)
    (cell : Std.Usize) (threshold : reference.observation.Threshold) :
    OwnedPolygonBound.cell_guard_decision owned cell threshold =
      PolygonBound.cell_guard_decision bound cell threshold := by
  obtain ⟨returned, called, decision⟩ := PolygonCellGuard.decision_spec bound cell threshold admitted
  rw [called]
  cases decision with
  | bounds outside =>
    simp! only [OwnedPolygonBound.cell_guard_decision, source_slice bound owned admitted same,
      bind_tc_ok, if_pos outside]
  | threshold inside nonfinite =>
    have refused := AffineFiniteGuard.finite_refused threshold.bits .Threshold cell nonfinite
    simp! only [OwnedPolygonBound.cell_guard_decision, source_slice bound owned admitted same,
      bind_tc_ok, if_neg inside, reference.observation.Threshold.to_bits, refused,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  | suffix inside decoded accepted returned frames trace bounded =>
    simp! only [OwnedPolygonBound.cell_guard_decision, source_slice bound owned admitted same,
      bind_tc_ok, if_neg (show ¬cell ≥ Slice.len bound.source by scalar_tac),
      reference.observation.Threshold.to_bits, accepted, core.result.Result.Insts.CoreOpsTry.branch,
      PolygonCellGuard.read_cell bound.source cell inside]
    exact trace_owned_called bound owned admitted same cell decoded 0#usize _ returned frames trace

theorem check_exhausted (owned : OwnedPolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget)
    (empty : budget.remaining = 0#usize) :
    OwnedPolygonBound.check_cell_guard owned cell threshold budget = ok (.Err .Exhausted, budget) := by
  simp! only [OwnedPolygonBound.check_cell_guard, GuardBudgets.cell_charge_zero budget empty, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- Guard credit is charged before the shared decision, even for malformed thresholds or cells. -/
theorem check_paid (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned)
    (cell : Std.Usize) (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated)) :
    OwnedPolygonBound.check_cell_guard owned cell threshold budget = (do
      let decision ← PolygonBound.cell_guard_decision bound cell threshold
      ok (decision, updated)) := by
  simp! only [OwnedPolygonBound.check_cell_guard, charged, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, decision_agrees bound owned admitted same cell threshold]

theorem capture_returned (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound)
    (budget updated : PolygonCaptureBudget) (owned : OwnedPolygonBound)
    (actual : PolygonBound.capture bound budget = ok (.Ok owned, updated)) :
    Correspondence bound owned ∧ updated.remaining.val + 1 = budget.remaining.val := by
  by_cases empty : budget.remaining = 0#usize
  · rw [capture_exhausted bound budget empty] at actual
    cases actual
  · have positive : 0 < budget.remaining.val := by scalar_tac
    obtain ⟨copied, reached, called, same, debit⟩ := capture_positive bound admitted budget positive
    rw [called] at actual
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at actual
    rcases actual with ⟨rfl, rfl⟩
    exact ⟨same, debit⟩

def CheckOutcome (bound : PolygonBound) (cell : Std.Usize) (threshold : reference.observation.Threshold)
    (budget : CellGuardBudget) (returned : core.result.Result (Option Std.Usize) CellGuardError × CellGuardBudget) : Prop :=
  if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
  else returned.2.remaining.val + 1 = budget.remaining.val ∧
    PolygonCellGuard.Decision bound cell threshold returned.1

theorem check_spec (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned)
    (cell : Std.Usize) (threshold : reference.observation.Threshold) (budget : CellGuardBudget) :
    OwnedPolygonBound.check_cell_guard owned cell threshold budget ⦃ returned =>
      CheckOutcome bound cell threshold budget returned ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [check_exhausted owned cell threshold budget empty, spec_ok, CheckOutcome, if_pos empty]
  · have positive : 0 < budget.remaining.val := by scalar_tac
    obtain ⟨remaining, charged, debit⟩ := GuardBudgets.cell_charge_positive budget positive
    obtain ⟨decision, called, meaning⟩ := PolygonCellGuard.decision_spec bound cell threshold admitted
    rw [check_paid bound owned admitted same cell threshold budget ⟨remaining⟩ charged, called, bind_tc_ok]
    simp only [spec_ok, CheckOutcome, if_neg empty]
    exact ⟨debit, meaning⟩

theorem check_returned (bound : PolygonBound) (owned : OwnedPolygonBound)
    (admitted : PolygonCellGuard.Admitted bound) (same : Correspondence bound owned)
    (cell : Std.Usize) (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (returned : core.result.Result (Option Std.Usize) CellGuardError)
    (actual : OwnedPolygonBound.check_cell_guard owned cell threshold budget = ok (returned, updated)) :
    CheckOutcome bound cell threshold budget (returned, updated) := by
  have checked := check_spec bound owned admitted same cell threshold budget
  simpa only [actual, spec_ok] using checked

end Navier.SourceProofs.Arithmetic.OwnedPolygon

/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.finite_prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.finite_prefix_spec
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.copied_prefix_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.copied_prefix_slice
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.slabs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.slabs_spec
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.history_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.history_spec
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.geometry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.geometry_spec
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.capture_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.capture_exhausted
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.capture_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.capture_positive
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.constructed_capture_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.constructed_capture_positive
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.source_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.source_slice
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.trace_owned_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.trace_owned_called
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.decision_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.decision_agrees
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.check_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.check_exhausted
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.check_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.check_paid
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.capture_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.capture_returned
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.check_spec
/-- info: 'Navier.SourceProofs.Arithmetic.OwnedPolygon.check_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.OwnedPolygon.check_returned
