import Navier.Arithmetic.PolygonConstruction
import Navier.Arithmetic.FiniteOperand

/-!
Actual bounded capture preserves original words and absolute stored slots.
These value-custody results neither associate independently supplied source views
with an owner nor grant preparation, physical coverage or installation authority.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.operations reference.transport.periodic.audit.polygon
open hybrid.reference_episode hybrid.reference_episode.guarded

namespace Navier.SourceProofs.Arithmetic.GuardedIntervalCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def arrayAt {α : Type} {width : Std.Usize} (array : Array α width) (fallback : α) (index : Nat) : α :=
  (array.val[index]?).getD fallback

def wordAt (words : Slice Std.U64) (index : Nat) : Std.U64 :=
  (words.val[index]?).getD 0#u64

def sourceAt (source : Array FiniteBinary64 64#usize) (index : Nat) : FiniteBinary64 :=
  arrayAt source FiniteBinary64.ZERO index

def endpointAt (endpoint : Array Std.U64 64#usize) (index : Nat) : Std.U64 :=
  arrayAt endpoint 0#u64 index

private theorem read_slice {α : Type} (slice : Slice α) (fallback : α) (index : Std.Usize)
    (inside : index.val < slice.val.length) :
    Slice.index_usize slice index = ok ((slice.val[index.val]?).getD fallback) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Slice.index_usize_spec slice index inside)
  simpa only [List.getElem?_eq_getElem inside, Option.getD_some, same] using called

private theorem read_array {α : Type} {width : Std.Usize} (array : Array α width)
    (fallback : α) (index : Std.Usize) (inside : index.val < width.val) :
    Array.index_usize array index = ok (arrayAt array fallback index.val) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Array.index_usize_spec array index (by scalar_tac))
  have in_array : index.val < array.val.length := by rw [array.property]; exact inside
  simpa only [arrayAt, List.getElem?_eq_getElem in_array, Option.getD_some, same] using called

private theorem update_array {α : Type} {width : Std.Usize} (array : Array α width)
    (index : Std.Usize) (value : α) (inside : index.val < width.val) :
    Array.update array index value = ok (array.set index value) := by
  obtain ⟨updated, called, same⟩ := spec_imp_exists (Array.update_spec array index value (by scalar_tac))
  simpa only [same] using called

private theorem at_set_self {α : Type} {width : Std.Usize} (array : Array α width)
    (fallback value : α) (index : Std.Usize) (inside : index.val < width.val) :
    arrayAt (array.set index value) fallback index.val = value := by
  have in_array : index.val < array.val.length := by rw [array.property]; exact inside
  simp only [arrayAt, Array.set_val_eq, List.getElem?_set_self in_array, Option.getD_some]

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

def FiniteWords (words : Slice Std.U64) : Prop :=
  ∀ index, index < words.val.length → Word.exponent (wordAt words index) < 2047

/-- Ordered evidence of actual decoding calls; no decoder is reproduced here. -/
inductive SourceTrace (words : Slice Std.U64) : Std.Usize → Array FiniteBinary64 64#usize →
    Array FiniteBinary64 64#usize → Nat → Prop
  | terminal (cell : Std.Usize) (source : Array FiniteBinary64 64#usize)
      (finished : cell ≥ Slice.len words) : SourceTrace words cell source source 1
  | next (cell next : Std.Usize) (source final : Array FiniteBinary64 64#usize)
      (operand : FiniteBinary64) (frames : Nat) (inside : cell.val < words.val.length)
      (slot : cell.val < 64)
      (decoded : FiniteBinary64.from_bits (wordAt words cell.val) = ok (some operand))
      (added : cell + 1#usize = ok next) (advanced : next.val = cell.val + 1)
      (rest : SourceTrace words next (source.set cell operand) final frames) :
      SourceTrace words cell source final (frames + 1)

theorem source_trace_called (words : Slice Std.U64) (cell : Std.Usize)
    (source final : Array FiniteBinary64 64#usize) (frames : Nat)
    (trace : SourceTrace words cell source final frames) :
    capture_source_from words cell source = ok final := by
  induction trace with
  | terminal cell source finished =>
    rw [capture_source_from.eq_def]
    simp only [if_pos finished]
  | next cell next source final operand frames inside slot decoded added advanced rest ih =>
    have decoded_word : FiniteBinary64.from_bits ((words.val[cell.val]?).getD 0#u64) = ok (some operand) := decoded
    rw [capture_source_from.eq_def]
    simp only [if_neg (show ¬cell ≥ Slice.len words by scalar_tac),
      read_slice words 0#u64 cell inside, decoded_word, core.option.Option.unwrap,
      ofOption, update_array source cell operand slot, added, bind_tc_ok]
    exact ih

theorem source_trace_frames (words : Slice Std.U64) (cell : Std.Usize)
    (source final : Array FiniteBinary64 64#usize) (frames : Nat)
    (trace : SourceTrace words cell source final frames) :
    frames = words.val.length - cell.val + 1 := by
  induction trace with
  | terminal cell source finished =>
    have lower : words.val.length ≤ cell.val := by scalar_tac
    omega
  | next cell next source final operand frames inside slot decoded added advanced rest ih => omega

structure SourceCopied (words : Slice Std.U64) (start : Nat)
    (source final : Array FiniteBinary64 64#usize) : Prop where
  decoded : ∀ index, start ≤ index → index < words.val.length →
    FiniteBinary64.from_bits (wordAt words index) = ok (some (sourceAt final index)) ∧
      (sourceAt final index).bits = wordAt words index ∧ FiniteOperand.Valid (sourceAt final index)
  untouched : ∀ index, index < 64 → (index < start ∨ words.val.length ≤ index) →
    sourceAt final index = sourceAt source index

theorem source_trace_copied (words : Slice Std.U64) (cell : Std.Usize)
    (source final : Array FiniteBinary64 64#usize) (frames : Nat)
    (trace : SourceTrace words cell source final frames) : SourceCopied words cell.val source final := by
  induction trace with
  | terminal cell source finished =>
    refine ⟨?_, ?_⟩
    · intro index lower upper
      have exhausted : words.val.length ≤ cell.val := by scalar_tac
      omega
    · intro index inside outside; rfl
  | next cell next source final operand frames inside slot decoded added advanced rest ih =>
    have classified := FiniteOperand.from_bits_spec (wordAt words cell.val)
    simp only [decoded, spec_ok] at classified
    refine ⟨?_, ?_⟩
    · intro index lower upper
      by_cases current : index = cell.val
      · subst index
        have retained := ih.untouched cell.val slot (Or.inl (by omega))
        have written : sourceAt final cell.val = operand := retained.trans (at_set_self source _ operand cell slot)
        simpa only [written] using And.intro decoded classified
      · exact ih.decoded index (by omega) upper
    · intro index in_array outside
      have after := ih.untouched index in_array (by
        rcases outside with before | after
        · exact Or.inl (by omega)
        · exact Or.inr after)
      exact after.trans (at_set_other source _ operand cell index (by rcases outside with before | after <;> omega))

theorem capture_source_spec (words : Slice Std.U64) (cell : Std.Usize)
    (source : Array FiniteBinary64 64#usize) (bounded : words.val.length ≤ 64) (finite : FiniteWords words) :
    ∃ final frames, capture_source_from words cell source = ok final ∧
      SourceTrace words cell source final frames ∧ SourceCopied words cell.val source final ∧ frames ≤ 65 := by
  generalize remaining_eq : words.val.length - cell.val = remaining
  induction remaining using Nat.strong_induction_on generalizing cell source with
  | h remaining ih =>
    by_cases finished : cell ≥ Slice.len words
    · have trace := SourceTrace.terminal (words := words) cell source finished
      exact ⟨source, 1, source_trace_called _ _ _ _ _ trace, trace, source_trace_copied _ _ _ _ _ trace, by omega⟩
    have inside : cell.val < words.val.length := by scalar_tac
    obtain ⟨operand, decoded, bits, valid⟩ := FiniteOperand.admitted (wordAt words cell.val) (finite cell.val inside)
    obtain ⟨next, added, advanced⟩ := increment cell (by omega)
    obtain ⟨final, frames, called, rest, copied, frame_bound⟩ :=
      ih (words.val.length - next.val) (by omega) next (source.set cell operand) rfl
    have trace := SourceTrace.next cell next source final operand frames inside (by omega) decoded added advanced rest
    exact ⟨final, frames + 1, source_trace_called _ _ _ _ _ trace, trace,
      source_trace_copied _ _ _ _ _ trace, by have exact_frames := source_trace_frames _ _ _ _ _ trace; omega⟩

inductive EndpointTrace (nodes : Slice FiniteBinary64) : Std.Usize → Array Std.U64 64#usize →
    Array Std.U64 64#usize → Nat → Prop
  | terminal (cell : Std.Usize) (endpoint : Array Std.U64 64#usize)
      (finished : cell ≥ Slice.len nodes) : EndpointTrace nodes cell endpoint endpoint 1
  | next (cell next : Std.Usize) (endpoint final : Array Std.U64 64#usize) (frames : Nat)
      (inside : cell.val < nodes.val.length) (slot : cell.val < 64)
      (added : cell + 1#usize = ok next) (advanced : next.val = cell.val + 1)
      (rest : EndpointTrace nodes next (endpoint.set cell (PolygonCellGuard.cellAt nodes cell.val).bits) final frames) :
      EndpointTrace nodes cell endpoint final (frames + 1)

theorem endpoint_trace_called (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (endpoint final : Array Std.U64 64#usize) (frames : Nat)
    (trace : EndpointTrace nodes cell endpoint final frames) : capture_endpoint_from nodes cell endpoint = ok final := by
  induction trace with
  | terminal cell endpoint finished =>
    rw [capture_endpoint_from.eq_def]
    simp only [if_pos finished]
  | next cell next endpoint final frames inside slot added advanced rest ih =>
    rw [capture_endpoint_from.eq_def]
    simp only [if_neg (show ¬cell ≥ Slice.len nodes by scalar_tac),
      PolygonCellGuard.read_cell nodes cell inside, FiniteBinary64.to_bits,
      update_array endpoint cell _ slot, added, bind_tc_ok]
    exact ih

theorem endpoint_trace_frames (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (endpoint final : Array Std.U64 64#usize) (frames : Nat) (trace : EndpointTrace nodes cell endpoint final frames) :
    frames = nodes.val.length - cell.val + 1 := by
  induction trace with
  | terminal cell endpoint finished =>
    have lower : nodes.val.length ≤ cell.val := by scalar_tac
    omega
  | next cell next endpoint final frames inside slot added advanced rest ih => omega

structure EndpointCopied (nodes : Slice FiniteBinary64) (start : Nat)
    (endpoint final : Array Std.U64 64#usize) : Prop where
  bits : ∀ index, start ≤ index → index < nodes.val.length →
    endpointAt final index = (PolygonCellGuard.cellAt nodes index).bits
  untouched : ∀ index, index < 64 → (index < start ∨ nodes.val.length ≤ index) →
    endpointAt final index = endpointAt endpoint index

theorem endpoint_trace_copied (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (endpoint final : Array Std.U64 64#usize) (frames : Nat) (trace : EndpointTrace nodes cell endpoint final frames) :
    EndpointCopied nodes cell.val endpoint final := by
  induction trace with
  | terminal cell endpoint finished =>
    refine ⟨?_, ?_⟩
    · intro index lower upper
      have exhausted : nodes.val.length ≤ cell.val := by scalar_tac
      omega
    · intro index inside outside; rfl
  | next cell next endpoint final frames inside slot added advanced rest ih =>
    refine ⟨?_, ?_⟩
    · intro index lower upper
      by_cases current : index = cell.val
      · subst index
        exact (ih.untouched cell.val slot (Or.inl (by omega))).trans (at_set_self endpoint _ _ cell slot)
      · exact ih.bits index (by omega) upper
    · intro index in_array outside
      have after := ih.untouched index in_array (by
        rcases outside with before | after
        · exact Or.inl (by omega)
        · exact Or.inr after)
      exact after.trans (at_set_other endpoint _ _ cell index (by rcases outside with before | after <;> omega))

theorem capture_endpoint_spec (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (endpoint : Array Std.U64 64#usize) (bounded : nodes.val.length ≤ 64) :
    ∃ final frames, capture_endpoint_from nodes cell endpoint = ok final ∧
      EndpointTrace nodes cell endpoint final frames ∧ EndpointCopied nodes cell.val endpoint final ∧ frames ≤ 65 := by
  generalize remaining_eq : nodes.val.length - cell.val = remaining
  induction remaining using Nat.strong_induction_on generalizing cell endpoint with
  | h remaining ih =>
    by_cases finished : cell ≥ Slice.len nodes
    · have trace := EndpointTrace.terminal (nodes := nodes) cell endpoint finished
      exact ⟨endpoint, 1, endpoint_trace_called _ _ _ _ _ trace, trace, endpoint_trace_copied _ _ _ _ _ trace, by omega⟩
    have inside : cell.val < nodes.val.length := by scalar_tac
    obtain ⟨next, added, advanced⟩ := increment cell (by omega)
    obtain ⟨final, frames, called, rest, copied, frame_bound⟩ :=
      ih (nodes.val.length - next.val) (by omega) next (endpoint.set cell (PolygonCellGuard.cellAt nodes cell.val).bits) rfl
    have trace := EndpointTrace.next cell next endpoint final frames inside (by omega) added advanced rest
    exact ⟨final, frames + 1, endpoint_trace_called _ _ _ _ _ trace, trace,
      endpoint_trace_copied _ _ _ _ _ trace, by have exact_frames := endpoint_trace_frames _ _ _ _ _ trace; omega⟩

theorem source_successful_custody (words : Slice Std.U64) (cell : Std.Usize)
    (source final : Array FiniteBinary64 64#usize) (bounded : words.val.length ≤ 64) (finite : FiniteWords words)
    (called : capture_source_from words cell source = ok final) : SourceCopied words cell.val source final := by
  obtain ⟨captured, frames, actual, trace, copied, frame_bound⟩ := capture_source_spec words cell source bounded finite
  have same : captured = final := by simpa only [called, ok.injEq] using actual.symm
  simpa only [same] using copied

theorem endpoint_successful_custody (nodes : Slice FiniteBinary64) (cell : Std.Usize)
    (endpoint final : Array Std.U64 64#usize) (bounded : nodes.val.length ≤ 64)
    (called : capture_endpoint_from nodes cell endpoint = ok final) : EndpointCopied nodes cell.val endpoint final := by
  obtain ⟨captured, frames, actual, trace, copied, frame_bound⟩ := capture_endpoint_spec nodes cell endpoint bounded
  have same : captured = final := by simpa only [called, ok.injEq] using actual.symm
  simpa only [same] using copied

private theorem at_repeat {α : Type} {width : Std.Usize} (fallback value : α) (index : Nat)
    (inside : index < width.val) : arrayAt (Array.repeat width value) fallback index = value := by
  have in_list : index < (List.replicate width.val value).length := by simpa only [List.length_replicate] using inside
  simp only [arrayAt, Array.repeat_val, List.getElem?_eq_getElem in_list, List.getElem_replicate, Option.getD_some]

theorem source_zero_suffix (words : Slice Std.U64) (final : Array FiniteBinary64 64#usize)
    (bounded : words.val.length ≤ 64) (finite : FiniteWords words)
    (called : capture_source_from words 0#usize (Array.repeat 64#usize FiniteBinary64.ZERO) = ok final) :
    ∀ index, words.val.length ≤ index → index < 64 → sourceAt final index = FiniteBinary64.ZERO := by
  have copied := source_successful_custody words 0#usize _ final bounded finite called
  intro index after inside
  exact (copied.untouched index inside (Or.inr after)).trans (at_repeat _ _ index inside)

theorem endpoint_zero_suffix (nodes : Slice FiniteBinary64) (final : Array Std.U64 64#usize)
    (bounded : nodes.val.length ≤ 64)
    (called : capture_endpoint_from nodes 0#usize (Array.repeat 64#usize 0#u64) = ok final) :
    ∀ index, nodes.val.length ≤ index → index < 64 → endpointAt final index = 0#u64 := by
  have copied := endpoint_successful_custody nodes 0#usize _ final bounded called
  intro index after inside
  exact (copied.untouched index inside (Or.inr after)).trans (at_repeat _ _ index inside)

def zeroSlab : CheckedSlab :=
  ⟨0#u64, Array.repeat 64#usize 0#u64, reference.Register.ZERO 132#usize,
    reference.Register.ZERO 132#usize, reference.Register.ZERO 34#usize⟩

def checkedAt (checked : Array CheckedSlab 8#usize) (index : Nat) : CheckedSlab :=
  arrayAt checked zeroSlab index

/-- Copies the actual absolute slots; no charge, radius or cut is recomputed. -/
def capturedSlab (bound : PolygonBound) (index : Nat) (endpoint : Array Std.U64 64#usize) : CheckedSlab :=
  ⟨(PolygonCellGuard.slabAt bound index).duration.bits, endpoint,
    PolygonConstruction.slot bound.charges index, PolygonConstruction.slot bound.radii index,
    PolygonConstruction.slot bound.cuts index⟩

private theorem read_charge (bound : PolygonBound) (slab : Std.Usize)
    (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    PolygonBound.slab_charge bound slab = ok (some (PolygonConstruction.slot bound.charges slab.val)) := by
  simp only [PolygonBound.slab_charge, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array bound.charges (reference.Register.ZERO 132#usize) slab slot, bind_tc_ok]
  rfl

private theorem read_slab_radius (bound : PolygonBound) (slab : Std.Usize)
    (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    PolygonBound.slab_radius bound slab = ok (some (PolygonConstruction.slot bound.radii slab.val)) := by
  simp only [PolygonBound.slab_radius, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array bound.radii (reference.Register.ZERO 132#usize) slab slot, bind_tc_ok]
  rfl

private theorem read_cut (bound : PolygonBound) (slab : Std.Usize)
    (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8) :
    PolygonBound.slab_cut bound slab = ok (some (PolygonConstruction.slot bound.cuts slab.val)) := by
  simp only [PolygonBound.slab_cut, if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
    read_array bound.cuts (reference.Register.ZERO 34#usize) slab slot, bind_tc_ok]
  rfl

private theorem amount_clone (radius : reference.history.AmountRadius) :
    reference.history.AmountRadius.Insts.CoreCloneClone.clone radius = ok radius := by
  simp only [reference.history.AmountRadius.Insts.CoreCloneClone.clone, clone_spec, bind_tc_ok]

private theorem elapsed_clone (elapsed : reference.history.ElapsedTime) :
    reference.history.ElapsedTime.Insts.CoreCloneClone.clone elapsed = ok elapsed := by
  simp only [reference.history.ElapsedTime.Insts.CoreCloneClone.clone, clone_spec, bind_tc_ok]

/-- A slab frame retains its endpoint call trace and writes one original absolute index. -/
inductive SlabTrace (bound : PolygonBound) : Std.Usize → Array CheckedSlab 8#usize →
    Array CheckedSlab 8#usize → Nat → Prop
  | terminal (slab : Std.Usize) (checked : Array CheckedSlab 8#usize)
      (finished : slab ≥ Slice.len bound.slabs) : SlabTrace bound slab checked checked 1
  | next (slab next : Std.Usize) (checked final : Array CheckedSlab 8#usize)
      (endpoint : Array Std.U64 64#usize) (endpoint_frames frames : Nat)
      (inside : slab.val < bound.slabs.val.length) (slot : slab.val < 8)
      (endpoint_trace : EndpointTrace (PolygonCellGuard.slabAt bound slab.val).endpoint 0#usize
        (checkedAt checked slab.val).endpoint endpoint endpoint_frames)
      (added : slab + 1#usize = ok next) (advanced : next.val = slab.val + 1)
      (rest : SlabTrace bound next (checked.set slab (capturedSlab bound slab.val endpoint)) final frames) :
      SlabTrace bound slab checked final (frames + 1)

theorem slab_trace_called (bound : PolygonBound) (slab : Std.Usize)
    (checked final : Array CheckedSlab 8#usize) (frames : Nat)
    (trace : SlabTrace bound slab checked final frames) : capture_slabs_from bound slab checked = ok final := by
  induction trace with
  | terminal slab checked finished =>
    rw [capture_slabs_from.eq_def]
    simp only [PolygonBound.impl.slabs, bind_tc_ok, if_pos finished]
  | next slab next checked final endpoint endpoint_frames frames inside slot endpoint_trace added advanced rest ih =>
    have endpoint_called := endpoint_trace_called _ _ _ _ _ endpoint_trace
    have target : Array.index_mut_usize checked slab = ok (checkedAt checked slab.val, checked.set slab) := by
      simp only [Array.index_mut_usize, read_array checked zeroSlab slab slot, bind_tc_ok]
      rfl
    rw [capture_slabs_from.eq_def]
    simp only [PolygonBound.impl.slabs, bind_tc_ok,
      if_neg (show ¬slab ≥ Slice.len bound.slabs by scalar_tac),
      PolygonCellGuard.read_slab bound slab inside, target,
      PolygonSlab.impl.duration, reference.duration.Duration.to_bits,
      PolygonSlab.impl.endpoint,
      read_charge bound slab inside slot, read_slab_radius bound slab inside slot,
      read_cut bound slab inside slot, core.option.Option.unwrap, ofOption,
      clone_spec, amount_clone, elapsed_clone, added]
    change (do
      let copied_endpoint ← capture_endpoint_from (PolygonCellGuard.slabAt bound slab.val).endpoint 0#usize
        (checkedAt checked slab.val).endpoint
      capture_slabs_from bound next (checked.set slab (capturedSlab bound slab.val copied_endpoint))) = ok final
    rw [endpoint_called, bind_tc_ok]
    exact ih

theorem slab_trace_frames (bound : PolygonBound) (slab : Std.Usize)
    (checked final : Array CheckedSlab 8#usize) (frames : Nat) (trace : SlabTrace bound slab checked final frames) :
    frames = bound.slabs.val.length - slab.val + 1 := by
  induction trace with
  | terminal slab checked finished =>
    have lower : bound.slabs.val.length ≤ slab.val := by scalar_tac
    omega
  | next slab next checked final endpoint endpoint_frames frames inside slot endpoint_trace added advanced rest ih => omega

structure SlabCopied (bound : PolygonBound) (index : Nat) (initial final : CheckedSlab) : Prop where
  duration : final.duration = (PolygonCellGuard.slabAt bound index).duration.bits
  endpoint : EndpointCopied (PolygonCellGuard.slabAt bound index).endpoint 0 initial.endpoint final.endpoint
  charge : final.charge = PolygonConstruction.slot bound.charges index
  radius : final.radius = PolygonConstruction.slot bound.radii index
  cut : final.cut = PolygonConstruction.slot bound.cuts index

structure SlabsCopied (bound : PolygonBound) (start : Nat)
    (checked final : Array CheckedSlab 8#usize) : Prop where
  slabs : ∀ index, start ≤ index → index < bound.slabs.val.length →
    SlabCopied bound index (checkedAt checked index) (checkedAt final index)
  untouched : ∀ index, index < 8 → (index < start ∨ bound.slabs.val.length ≤ index) →
    checkedAt final index = checkedAt checked index

theorem slab_trace_copied (bound : PolygonBound) (slab : Std.Usize)
    (checked final : Array CheckedSlab 8#usize) (frames : Nat) (trace : SlabTrace bound slab checked final frames) :
    SlabsCopied bound slab.val checked final := by
  induction trace with
  | terminal slab checked finished =>
    refine ⟨?_, ?_⟩
    · intro index lower upper
      have exhausted : bound.slabs.val.length ≤ slab.val := by scalar_tac
      omega
    · intro index inside outside; rfl
  | next slab next checked final endpoint endpoint_frames frames inside slot endpoint_trace added advanced rest ih =>
    refine ⟨?_, ?_⟩
    · intro index lower upper
      by_cases current : index = slab.val
      · subst index
        have retained := ih.untouched slab.val slot (Or.inl (by omega))
        have written : checkedAt final slab.val = capturedSlab bound slab.val endpoint :=
          retained.trans (at_set_self checked _ _ slab slot)
        rw [written]
        exact ⟨rfl, endpoint_trace_copied _ _ _ _ _ endpoint_trace, rfl, rfl, rfl⟩
      · have retained : checkedAt (checked.set slab (capturedSlab bound slab.val endpoint)) index = checkedAt checked index :=
          at_set_other checked _ _ slab index (by omega)
        simpa only [retained] using ih.slabs index (by omega) upper
    · intro index in_array outside
      have after := ih.untouched index in_array (by
        rcases outside with before | after
        · exact Or.inl (by omega)
        · exact Or.inr after)
      exact after.trans (at_set_other checked _ _ slab index (by rcases outside with before | after <;> omega))

theorem capture_slabs_spec (bound : PolygonBound) (slab : Std.Usize)
    (checked : Array CheckedSlab 8#usize) (admitted : PolygonCellGuard.Admitted bound) :
    ∃ final frames, capture_slabs_from bound slab checked = ok final ∧
      SlabTrace bound slab checked final frames ∧ SlabsCopied bound slab.val checked final ∧ frames ≤ 9 := by
  generalize remaining_eq : bound.slabs.val.length - slab.val = remaining
  induction remaining using Nat.strong_induction_on generalizing slab checked with
  | h remaining ih =>
    by_cases finished : slab ≥ Slice.len bound.slabs
    · have trace := SlabTrace.terminal (bound := bound) slab checked finished
      exact ⟨checked, 1, slab_trace_called _ _ _ _ _ trace, trace, slab_trace_copied _ _ _ _ _ trace, by omega⟩
    have inside : slab.val < bound.slabs.val.length := by scalar_tac
    have slot : slab.val < 8 := by have bounded := admitted.slabs; omega
    have endpoint_bound : (PolygonCellGuard.slabAt bound slab.val).endpoint.val.length ≤ 64 := by
      rw [admitted.endpoints slab.val inside]
      exact admitted.cells
    obtain ⟨endpoint, endpoint_frames, endpoint_called, endpoint_trace, endpoint_copied, endpoint_bound⟩ :=
      capture_endpoint_spec (PolygonCellGuard.slabAt bound slab.val).endpoint 0#usize
        (checkedAt checked slab.val).endpoint endpoint_bound
    obtain ⟨next, added, advanced⟩ := increment slab (by omega)
    obtain ⟨final, frames, called, rest, copied, frame_bound⟩ :=
      ih (bound.slabs.val.length - next.val) (by omega) next (checked.set slab (capturedSlab bound slab.val endpoint)) rfl
    have trace := SlabTrace.next slab next checked final endpoint endpoint_frames frames inside slot endpoint_trace added advanced rest
    exact ⟨final, frames + 1, slab_trace_called _ _ _ _ _ trace, trace,
      slab_trace_copied _ _ _ _ _ trace, by
        have exact_frames := slab_trace_frames _ _ _ _ _ trace
        have bounded := admitted.slabs
        omega⟩

theorem slabs_successful_custody (bound : PolygonBound) (slab : Std.Usize)
    (checked final : Array CheckedSlab 8#usize) (admitted : PolygonCellGuard.Admitted bound)
    (called : capture_slabs_from bound slab checked = ok final) : SlabsCopied bound slab.val checked final := by
  obtain ⟨captured, frames, actual, trace, copied, frame_bound⟩ := capture_slabs_spec bound slab checked admitted
  have same : captured = final := by simpa only [called, ok.injEq] using actual.symm
  simpa only [same] using copied

theorem slabs_zero_padding (bound : PolygonBound) (final : Array CheckedSlab 8#usize)
    (admitted : PolygonCellGuard.Admitted bound)
    (called : capture_slabs_from bound 0#usize (Array.repeat 8#usize zeroSlab) = ok final) :
    (∀ index, bound.slabs.val.length ≤ index → index < 8 → checkedAt final index = zeroSlab) ∧
    (∀ slab, slab < bound.slabs.val.length → ∀ cell,
      (PolygonCellGuard.slabAt bound slab).endpoint.val.length ≤ cell → cell < 64 →
      endpointAt (checkedAt final slab).endpoint cell = 0#u64) := by
  have copied := slabs_successful_custody bound 0#usize _ final admitted called
  refine ⟨?_, ?_⟩
  · intro index after inside
    exact (copied.untouched index inside (Or.inr after)).trans (at_repeat _ _ index inside)
  · intro slab inside cell after in_array
    have slot : slab < 8 := by have bounded := admitted.slabs; omega
    have row := copied.slabs slab (by scalar_tac) inside
    have initial : checkedAt (Array.repeat 8#usize zeroSlab) slab = zeroSlab := at_repeat _ _ slab slot
    have retained := row.endpoint.untouched cell in_array (Or.inr after)
    rw [initial] at retained
    exact retained.trans (at_repeat _ _ cell in_array)

private theorem packet_status_clone (status : EpisodePacketStatus) :
    EpisodePacketStatus.Insts.CoreCloneClone.clone status = ok status := by
  cases status <;> simp only [EpisodePacketStatus.Insts.CoreCloneClone.clone,
    reference.history.PositionRadius.Insts.CoreCloneClone.clone, clone_spec,
    elapsed_clone, core.clone.impls.CloneU64.clone, lift, bind_tc_ok]

/-- Equality of the whole snapshot includes every nested origin, status and ledger value. -/
theorem capture_snapshot_spec (source : EpisodeSnapshot) : capture_snapshot source = ok source := by
  simp only [capture_snapshot, amount_clone, elapsed_clone, packet_status_clone, bind_tc_ok]

/-- The actual factory selects the old radius and source, alongside the prepared assessment. -/
theorem interval_source_capture_spec (staged : StagedEpisodeDelay) (manifest : Manifest) :
    ∃ view, IntervalSource.capture staged manifest = ok view ∧
      hybrid.endpoint.PreparedAuditedDelay.impl.assessment staged.prepared = ok view.assessment ∧
      view.assessment = staged.prepared.assessment ∧ view.inherited = staged.radius ∧
      view.snapshot = staged.source ∧ view.manifest = manifest := by
  have specification : IntervalSource.capture staged manifest ⦃ view =>
      hybrid.endpoint.PreparedAuditedDelay.impl.assessment staged.prepared = ok view.assessment ∧
      view.assessment = staged.prepared.assessment ∧ view.inherited = staged.radius ∧
      view.snapshot = staged.source ∧ view.manifest = manifest ⦄ := by
    simp only [IntervalSource.capture, hybrid.endpoint.PreparedAuditedDelay.impl.assessment, bind_tc_ok, spec_ok]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  exact spec_imp_exists specification

/-- The emitted comparison reads original scalar limbs in ascending absolute order. -/
inductive ElapsedTrace (first last : Array Std.U64 34#usize) : Std.Usize → Bool → Nat → Prop
  | terminal (limb : Std.Usize) (finished : limb ≥ 34#usize) : ElapsedTrace first last limb true 1
  | different (limb : Std.Usize) (inside : limb.val < 34)
      (unequal : arrayAt first 0#u64 limb.val ≠ arrayAt last 0#u64 limb.val) :
      ElapsedTrace first last limb false 1
  | next (limb next : Std.Usize) (returned : Bool) (frames : Nat) (inside : limb.val < 34)
      (equal : arrayAt first 0#u64 limb.val = arrayAt last 0#u64 limb.val)
      (added : limb + 1#usize = ok next) (advanced : next.val = limb.val + 1)
      (rest : ElapsedTrace first last next returned frames) : ElapsedTrace first last limb returned (frames + 1)

theorem elapsed_trace_called (first last : Array Std.U64 34#usize) (limb : Std.Usize)
    (returned : Bool) (frames : Nat) (trace : ElapsedTrace first last limb returned frames) :
    same_elapsed_from first last limb = ok returned := by
  induction trace with
  | terminal limb finished =>
    rw [same_elapsed_from.eq_def]
    simp only [if_pos finished]
  | different limb inside unequal =>
    have comparison : (arrayAt first 0#u64 limb.val != arrayAt last 0#u64 limb.val) = true := by simp [unequal]
    rw [same_elapsed_from.eq_def]
    simp only [if_neg (show ¬limb ≥ 34#usize by scalar_tac),
      read_array first 0#u64 limb inside, read_array last 0#u64 limb inside, bind_tc_ok, comparison, ↓reduceIte]
  | next limb next returned frames inside equal added advanced rest ih =>
    have comparison : (arrayAt first 0#u64 limb.val != arrayAt last 0#u64 limb.val) = false := by simp [equal]
    rw [same_elapsed_from.eq_def]
    simp only [if_neg (show ¬limb ≥ 34#usize by scalar_tac),
      read_array first 0#u64 limb inside, read_array last 0#u64 limb inside, bind_tc_ok, comparison, added]
    exact ih

def ElapsedMeaning (first last : Array Std.U64 34#usize) (start : Nat) (returned : Bool) (frames : Nat) : Prop :=
  if returned then
    (∀ index, start ≤ index → index < 34 → arrayAt first 0#u64 index = arrayAt last 0#u64 index) ∧
      frames = 34 - start + 1
  else
    ∃ index, start ≤ index ∧ index < 34 ∧
      arrayAt first 0#u64 index ≠ arrayAt last 0#u64 index ∧
      (∀ earlier, start ≤ earlier → earlier < index → arrayAt first 0#u64 earlier = arrayAt last 0#u64 earlier) ∧
      frames = index - start + 1

theorem elapsed_trace_meaning (first last : Array Std.U64 34#usize) (limb : Std.Usize)
    (returned : Bool) (frames : Nat) (trace : ElapsedTrace first last limb returned frames) :
    ElapsedMeaning first last limb.val returned frames := by
  induction trace with
  | terminal limb finished =>
    have lower : 34 ≤ limb.val := by scalar_tac
    exact ⟨fun index lower before => by omega, by omega⟩
  | different limb inside unequal =>
    exact ⟨limb.val, Nat.le_refl _, inside, unequal, fun index lower before => by omega, by omega⟩
  | next limb next returned frames inside equal added advanced rest ih =>
    cases returned with
    | true =>
      obtain ⟨same, exact_frames⟩ := ih
      refine ⟨?_, by omega⟩
      intro index lower before
      by_cases current : index = limb.val
      · simpa only [current] using equal
      · exact same index (by omega) before
    | false =>
      obtain ⟨index, lower, before, unequal, same, exact_frames⟩ := ih
      refine ⟨index, by omega, before, unequal, ?_, by omega⟩
      intro earlier from_earlier before_earlier
      by_cases current : earlier = limb.val
      · simpa only [current] using equal
      · exact same earlier (by omega) before_earlier

theorem elapsed_trace_frames_bound (first last : Array Std.U64 34#usize) (limb : Std.Usize)
    (returned : Bool) (frames : Nat) (trace : ElapsedTrace first last limb returned frames) :
    frames ≤ 34 - limb.val + 1 := by
  induction trace with
  | terminal => omega
  | different => omega
  | next limb next returned frames inside equal added advanced rest ih => omega

theorem same_elapsed_from_spec (first last : Array Std.U64 34#usize) (limb : Std.Usize) :
    ∃ returned frames, same_elapsed_from first last limb = ok returned ∧
      ElapsedTrace first last limb returned frames ∧ ElapsedMeaning first last limb.val returned frames ∧ frames ≤ 35 := by
  generalize remaining_eq : 34 - limb.val = remaining
  induction remaining using Nat.strong_induction_on generalizing limb with
  | h remaining ih =>
    by_cases finished : limb ≥ 34#usize
    · have trace := ElapsedTrace.terminal (first := first) (last := last) limb finished
      exact ⟨true, 1, elapsed_trace_called _ _ _ _ _ trace, trace, elapsed_trace_meaning _ _ _ _ _ trace, by omega⟩
    have inside : limb.val < 34 := by scalar_tac
    by_cases equal : arrayAt first 0#u64 limb.val = arrayAt last 0#u64 limb.val
    · obtain ⟨next, added, advanced⟩ := increment limb (by omega)
      obtain ⟨returned, frames, called, rest, meaning, bounded⟩ := ih (34 - next.val) (by omega) next rfl
      have trace := ElapsedTrace.next limb next returned frames inside equal added advanced rest
      exact ⟨returned, frames + 1, elapsed_trace_called _ _ _ _ _ trace, trace,
        elapsed_trace_meaning _ _ _ _ _ trace, by have bound := elapsed_trace_frames_bound _ _ _ _ _ trace; omega⟩
    · have trace := ElapsedTrace.different (first := first) (last := last) limb inside equal
      exact ⟨false, 1, elapsed_trace_called _ _ _ _ _ trace, trace, elapsed_trace_meaning _ _ _ _ _ trace, by omega⟩

private theorem array_equal {width : Std.Usize} (first last : Array Std.U64 width)
    (same : ∀ index, index < width.val → arrayAt first 0#u64 index = arrayAt last 0#u64 index) : first = last := by
  apply Subtype.ext
  apply List.ext_getElem
  · rw [first.property, last.property]
  · intro index in_first in_last
    have inside : index < width.val := by simpa only [first.property] using in_first
    simpa only [arrayAt, List.getElem?_eq_getElem in_first, List.getElem?_eq_getElem in_last, Option.getD_some] using same index inside

/-- Exact equality of the retained register values; both share the same elapsed-time scale. -/
theorem same_elapsed_spec (first last : reference.history.ElapsedTime) :
    ∃ returned frames, same_elapsed first last = ok returned ∧
      ElapsedTrace first.limbs last.limbs 0#usize returned frames ∧ frames ≤ 35 ∧
      (returned = true ↔ first = last) := by
  obtain ⟨returned, frames, called, trace, meaning, bounded⟩ := same_elapsed_from_spec first.limbs last.limbs 0#usize
  refine ⟨returned, frames, ?_, trace, bounded, ?_⟩
  · simpa only [same_elapsed, reference.history.ElapsedTime.numerator, reference.Register.impl.limbs, bind_tc_ok] using called
  · cases returned with
    | true =>
      constructor
      · intro flag
        have equal := array_equal first.limbs last.limbs (fun index inside => meaning.1 index (by scalar_tac) inside)
        cases first; cases last
        cases equal
        rfl
      · intro equal; rfl
    | false =>
      constructor
      · intro flag; cases flag
      · intro equal
        obtain ⟨index, lower, before, unequal, prior, exact_frames⟩ := meaning
        subst last
        exact False.elim (unequal rfl)

end Navier.SourceProofs.Arithmetic.GuardedIntervalCapture

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_trace_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_trace_frames

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_trace_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_trace_copied

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_source_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_source_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_trace_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_trace_frames

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_trace_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_trace_copied

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_endpoint_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_endpoint_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_successful_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_successful_custody

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_successful_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_successful_custody

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_zero_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.source_zero_suffix

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_zero_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.endpoint_zero_suffix

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slab_trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slab_trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slab_trace_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slab_trace_frames

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slab_trace_copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slab_trace_copied

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_slabs_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_slabs_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slabs_successful_custody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slabs_successful_custody

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slabs_zero_padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.slabs_zero_padding

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_snapshot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.capture_snapshot_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.interval_source_capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.interval_source_capture_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.elapsed_trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.elapsed_trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.elapsed_trace_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.elapsed_trace_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.elapsed_trace_frames_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.elapsed_trace_frames_bound

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.same_elapsed_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.same_elapsed_from_spec

/-- info: 'Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.same_elapsed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.GuardedIntervalCapture.same_elapsed_spec
