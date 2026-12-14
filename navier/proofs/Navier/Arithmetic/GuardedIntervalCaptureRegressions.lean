import Navier.Arithmetic.GuardedIntervalCapture

/-! Boundary and custody regressions of the actual bounded native captures. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.GuardedIntervalCapture
open reference.operations reference.transport.periodic.audit.polygon
open hybrid.reference_episode hybrid.reference_episode.guarded

namespace Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def emptyWords : Slice Std.U64 := ⟨[], by scalar_tac⟩
private def emptyNodes : Slice FiniteBinary64 := ⟨[], by scalar_tac⟩
private def oneWord (word : Std.U64) : Slice Std.U64 := ⟨[word], by scalar_tac⟩
private def oneNode (node : FiniteBinary64) : Slice FiniteBinary64 := ⟨[node], by scalar_tac⟩
private def signedZeroAndSubnormal : Slice Std.U64 := ⟨[9223372036854775808#u64, 1#u64], by scalar_tac⟩

theorem empty_source_returns_original_array (source : Array FiniteBinary64 64#usize) :
    capture_source_from emptyWords 0#usize source = ok source :=
  source_trace_called _ _ _ _ _ (SourceTrace.terminal _ _ (by simp only [emptyWords, Slice.len]; scalar_tac))

theorem empty_endpoint_returns_original_array (endpoint : Array Std.U64 64#usize) :
    capture_endpoint_from emptyNodes 0#usize endpoint = ok endpoint :=
  endpoint_trace_called _ _ _ _ _ (EndpointTrace.terminal _ _ (by simp only [emptyNodes, Slice.len]; scalar_tac))

theorem one_source_word_decodes_once_and_retains_suffix (word : Std.U64)
    (source : Array FiniteBinary64 64#usize) (finite : Word.exponent word < 2047) :
    ∃ final, capture_source_from (oneWord word) 0#usize source = ok final ∧
      (sourceAt final 0).bits = word ∧ FiniteOperand.Valid (sourceAt final 0) ∧
      (∀ index, 1 ≤ index → index < 64 → sourceAt final index = sourceAt source index) := by
  have finite_words : FiniteWords (oneWord word) := by
    intro index inside
    have current : index = 0 := by change index < 1 at inside; scalar_tac
    subst index
    exact finite
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_source_spec (oneWord word) 0#usize source (by change 1 ≤ 64; scalar_tac) finite_words
  have first := copied.decoded 0 (by scalar_tac) (by change 0 < 1; scalar_tac)
  exact ⟨final, called, first.2.1, first.2.2,
    fun index after inside => copied.untouched index inside (Or.inr after)⟩

theorem signed_zero_and_least_subnormal_bits_survive (source : Array FiniteBinary64 64#usize) :
    ∃ final, capture_source_from signedZeroAndSubnormal 0#usize source = ok final ∧
      (sourceAt final 0).bits = 9223372036854775808#u64 ∧ (sourceAt final 1).bits = 1#u64 := by
  have finite : FiniteWords signedZeroAndSubnormal := by
    intro index inside
    change index < 2 at inside
    interval_cases index <;> decide
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_source_spec signedZeroAndSubnormal 0#usize source (by decide) finite
  exact ⟨final, called, (copied.decoded 0 (by scalar_tac) (by decide)).2.1,
    (copied.decoded 1 (by scalar_tac) (by decide)).2.1⟩

theorem nine_source_cells_are_within_capture_capacity (words : Slice Std.U64)
    (source : Array FiniteBinary64 64#usize) (count : words.val.length = 9) (finite : FiniteWords words) :
    ∃ final frames, capture_source_from words 0#usize source = ok final ∧
      SourceTrace words 0#usize source final frames ∧ frames = 10 := by
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_source_spec words 0#usize source (by scalar_tac) finite
  exact ⟨final, frames, called, trace, by have exact_frames := source_trace_frames _ _ _ _ _ trace; scalar_tac⟩

theorem sixty_four_source_cells_copy_last_index (words : Slice Std.U64)
    (source : Array FiniteBinary64 64#usize) (count : words.val.length = 64) (finite : FiniteWords words) :
    ∃ final frames, capture_source_from words 0#usize source = ok final ∧ frames = 65 ∧
      (sourceAt final 63).bits = wordAt words 63 ∧ FiniteOperand.Valid (sourceAt final 63) := by
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_source_spec words 0#usize source (by scalar_tac) finite
  have last := copied.decoded 63 (by scalar_tac) (by scalar_tac)
  exact ⟨final, frames, called, by have exact_frames := source_trace_frames _ _ _ _ _ trace; scalar_tac, last.2⟩

theorem source_zero_initialization_keeps_unused_words_zero (words : Slice Std.U64)
    (final : Array FiniteBinary64 64#usize) (bounded : words.val.length ≤ 64) (finite : FiniteWords words)
    (called : capture_source_from words 0#usize (Array.repeat 64#usize FiniteBinary64.ZERO) = ok final) :
    ∀ index, words.val.length ≤ index → index < 64 → sourceAt final index = FiniteBinary64.ZERO :=
  source_zero_suffix words final bounded finite called

theorem one_endpoint_word_keeps_all_other_bits (node : FiniteBinary64) (endpoint : Array Std.U64 64#usize) :
    ∃ final, capture_endpoint_from (oneNode node) 0#usize endpoint = ok final ∧ endpointAt final 0 = node.bits ∧
      (∀ index, 1 ≤ index → index < 64 → endpointAt final index = endpointAt endpoint index) := by
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_endpoint_spec (oneNode node) 0#usize endpoint (by change 1 ≤ 64; scalar_tac)
  exact ⟨final, called, copied.bits 0 (by scalar_tac) (by change 0 < 1; scalar_tac),
    fun index after inside => copied.untouched index inside (Or.inr after)⟩

theorem sixty_four_endpoint_cells_copy_last_bits (nodes : Slice FiniteBinary64)
    (endpoint : Array Std.U64 64#usize) (count : nodes.val.length = 64) :
    ∃ final frames, capture_endpoint_from nodes 0#usize endpoint = ok final ∧ frames = 65 ∧
      endpointAt final 63 = (PolygonCellGuard.cellAt nodes 63).bits := by
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_endpoint_spec nodes 0#usize endpoint (by scalar_tac)
  exact ⟨final, frames, called, by have exact_frames := endpoint_trace_frames _ _ _ _ _ trace; scalar_tac,
    copied.bits 63 (by scalar_tac) (by scalar_tac)⟩

theorem endpoint_capture_retains_arbitrary_unused_suffix (nodes : Slice FiniteBinary64)
    (endpoint final : Array Std.U64 64#usize) (bounded : nodes.val.length ≤ 64)
    (called : capture_endpoint_from nodes 0#usize endpoint = ok final) :
    ∀ index, nodes.val.length ≤ index → index < 64 → endpointAt final index = endpointAt endpoint index := by
  have copied := endpoint_successful_custody nodes 0#usize endpoint final bounded called
  exact fun index after inside => copied.untouched index inside (Or.inr after)

theorem slab_eight_terminal_avoids_array_read (bound : PolygonBound) (checked : Array CheckedSlab 8#usize)
    (admitted : PolygonCellGuard.Admitted bound) : capture_slabs_from bound 8#usize checked = ok checked := by
  have finished : 8#usize ≥ Slice.len bound.slabs := by have bounded := admitted.slabs; scalar_tac
  exact slab_trace_called _ _ _ _ _ (SlabTrace.terminal _ _ finished)

theorem one_slab_keeps_duration_and_original_absolute_slots (bound : PolygonBound)
    (checked : Array CheckedSlab 8#usize) (admitted : PolygonCellGuard.Admitted bound)
    (count : bound.slabs.val.length = 1) :
    ∃ final, capture_slabs_from bound 0#usize checked = ok final ∧
      SlabCopied bound 0 (checkedAt checked 0) (checkedAt final 0) := by
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_slabs_spec bound 0#usize checked admitted
  exact ⟨final, called, copied.slabs 0 (by scalar_tac) (by scalar_tac)⟩

theorem eight_slabs_copy_absolute_last_slots (bound : PolygonBound)
    (checked : Array CheckedSlab 8#usize) (admitted : PolygonCellGuard.Admitted bound)
    (count : bound.slabs.val.length = 8) :
    ∃ final frames, capture_slabs_from bound 0#usize checked = ok final ∧ frames = 9 ∧
      (checkedAt final 7).charge = PolygonConstruction.slot bound.charges 7 ∧
      (checkedAt final 7).radius = PolygonConstruction.slot bound.radii 7 ∧
      (checkedAt final 7).cut = PolygonConstruction.slot bound.cuts 7 := by
  obtain ⟨final, frames, called, trace, copied, bounded⟩ := capture_slabs_spec bound 0#usize checked admitted
  have last := copied.slabs 7 (by scalar_tac) (by scalar_tac)
  exact ⟨final, frames, called, by have exact_frames := slab_trace_frames _ _ _ _ _ trace; scalar_tac,
    last.charge, last.radius, last.cut⟩

theorem zero_initialized_receipt_keeps_unused_rows_and_endpoint_words_zero (bound : PolygonBound)
    (final : Array CheckedSlab 8#usize) (admitted : PolygonCellGuard.Admitted bound)
    (called : capture_slabs_from bound 0#usize (Array.repeat 8#usize zeroSlab) = ok final) :
    (∀ index, bound.slabs.val.length ≤ index → index < 8 → checkedAt final index = zeroSlab) ∧
    (∀ slab, slab < bound.slabs.val.length → ∀ cell,
      (PolygonCellGuard.slabAt bound slab).endpoint.val.length ≤ cell → cell < 64 →
      endpointAt (checkedAt final slab).endpoint cell = 0#u64) :=
  slabs_zero_padding bound final admitted called

theorem released_snapshot_retains_all_origin_status_and_ledger_values (source : EpisodeSnapshot)
    (elapsed : reference.history.ElapsedTime) (ordinal : Std.U64) (released : source.status = .Released elapsed ordinal) :
    ∃ captured, capture_snapshot source = ok captured ∧ captured = source ∧ captured.status = .Released elapsed ordinal :=
  ⟨source, capture_snapshot_spec source, rfl, released⟩

theorem factory_uses_old_radius_and_source (staged : StagedEpisodeDelay) (manifest : Manifest)
    (different_radius : staged.radius ≠ staged.next.radius) (different_snapshot : staged.source ≠ staged.snapshot) :
    ∃ view, IntervalSource.capture staged manifest = ok view ∧ view.inherited = staged.radius ∧
      view.inherited ≠ staged.next.radius ∧ view.snapshot = staged.source ∧
      view.snapshot ≠ staged.snapshot ∧ view.manifest = manifest := by
  obtain ⟨view, called, getter, assessment, radius, snapshot, policy⟩ := interval_source_capture_spec staged manifest
  exact ⟨view, called, radius, by simpa only [radius] using different_radius,
    snapshot, by simpa only [snapshot] using different_snapshot, policy⟩

theorem low_limb_mismatch_refuses_before_later_reads (first last : Array Std.U64 34#usize)
    (different : arrayAt first 0#u64 0 ≠ arrayAt last 0#u64 0) : same_elapsed_from first last 0#usize = ok false :=
  elapsed_trace_called _ _ _ _ _ (ElapsedTrace.different _ (by decide) different)

theorem high_limb_mismatch_is_read_at_frame_thirty_four (first last : Array Std.U64 34#usize)
    (prior : ∀ index, index < 33 → arrayAt first 0#u64 index = arrayAt last 0#u64 index)
    (different : arrayAt first 0#u64 33 ≠ arrayAt last 0#u64 33) :
    ∃ frames, same_elapsed_from first last 0#usize = ok false ∧ ElapsedTrace first last 0#usize false frames ∧ frames = 34 := by
  obtain ⟨returned, frames, called, trace, meaning, bounded⟩ := same_elapsed_from_spec first last 0#usize
  cases returned with
  | true => exact False.elim (different (meaning.1 33 (by scalar_tac) (by scalar_tac)))
  | false =>
    obtain ⟨index, lower, before, unequal, earlier, exact_frames⟩ := meaning
    have current : index = 33 := by
      by_contra other
      exact unequal (prior index (by scalar_tac))
    exact ⟨frames, called, trace, by scalar_tac⟩

theorem elapsed_terminal_at_thirty_four_avoids_limb_reads (first last : Array Std.U64 34#usize) :
    same_elapsed_from first last 34#usize = ok true :=
  elapsed_trace_called _ _ _ _ _ (ElapsedTrace.terminal _ (by scalar_tac))

theorem equal_elapsed_values_have_thirty_five_frames (elapsed : reference.history.ElapsedTime) :
    ∃ frames, same_elapsed elapsed elapsed = ok true ∧ ElapsedTrace elapsed.limbs elapsed.limbs 0#usize true frames ∧ frames = 35 := by
  obtain ⟨returned, frames, called, trace, bounded, equal⟩ := same_elapsed_spec elapsed elapsed
  have flag : returned = true := equal.mpr rfl
  subst returned
  have meaning := elapsed_trace_meaning _ _ _ _ _ trace
  exact ⟨frames, called, trace, by have exact_frames := meaning.2; scalar_tac⟩

end Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.empty_source_returns_original_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.empty_source_returns_original_array

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.empty_endpoint_returns_original_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.empty_endpoint_returns_original_array

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.one_source_word_decodes_once_and_retains_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.one_source_word_decodes_once_and_retains_suffix

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.signed_zero_and_least_subnormal_bits_survive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.signed_zero_and_least_subnormal_bits_survive

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.nine_source_cells_are_within_capture_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.nine_source_cells_are_within_capture_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.sixty_four_source_cells_copy_last_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.sixty_four_source_cells_copy_last_index

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.source_zero_initialization_keeps_unused_words_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.source_zero_initialization_keeps_unused_words_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.one_endpoint_word_keeps_all_other_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.one_endpoint_word_keeps_all_other_bits

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.sixty_four_endpoint_cells_copy_last_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.sixty_four_endpoint_cells_copy_last_bits

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.endpoint_capture_retains_arbitrary_unused_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.endpoint_capture_retains_arbitrary_unused_suffix

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.slab_eight_terminal_avoids_array_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.slab_eight_terminal_avoids_array_read

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.one_slab_keeps_duration_and_original_absolute_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.one_slab_keeps_duration_and_original_absolute_slots

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.eight_slabs_copy_absolute_last_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.eight_slabs_copy_absolute_last_slots

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.zero_initialized_receipt_keeps_unused_rows_and_endpoint_words_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.zero_initialized_receipt_keeps_unused_rows_and_endpoint_words_zero

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.released_snapshot_retains_all_origin_status_and_ledger_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.released_snapshot_retains_all_origin_status_and_ledger_values

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.factory_uses_old_radius_and_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.factory_uses_old_radius_and_source

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.low_limb_mismatch_refuses_before_later_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.low_limb_mismatch_refuses_before_later_reads

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.high_limb_mismatch_is_read_at_frame_thirty_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.high_limb_mismatch_is_read_at_frame_thirty_four

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.elapsed_terminal_at_thirty_four_avoids_limb_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.elapsed_terminal_at_thirty_four_avoids_limb_reads

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.equal_elapsed_values_have_thirty_five_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCaptureRegressions.equal_elapsed_values_have_thirty_five_frames
