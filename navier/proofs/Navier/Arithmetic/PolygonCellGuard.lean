import Navier.Arithmetic.PolygonEndpointGuard
import Navier.Arithmetic.AffineFiniteGuard
import Navier.Arithmetic.GuardBudgets

/-!
The actual paid whole-path caller preserves its copied cell, absolute radius slot,
first unresolved slab, immutable report reads, and retained debit. `Admitted`
exposes the private bound's indexing shape after extraction; finite admission is
proved from the actual decoder calls. This slice does not establish path
construction, physical coverage, source-family validity, or installation authority.
-/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.AffineGuard
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.PolygonCellGuard

set_option exponentiation.threshold 16384
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000


def cellAt (slice : Slice FiniteBinary64) (index : Nat) : FiniteBinary64 :=
  (slice.val[index]?).getD ⟨0#u64, binary64.Finite.ZERO⟩

def slabAt (bound : PolygonBound) (index : Nat) : PolygonSlab :=
  (bound.slabs.val[index]?).getD
    ⟨⟨0#u64, binary64.Finite.ZERO.magnitude⟩, ⟨[], by simp only [List.length_nil]; scalar_tac⟩⟩

def radiusAt (radii : Array reference.history.AmountRadius 8#usize) (index : Nat) :
    reference.history.AmountRadius :=
  (radii.val[index]?).getD (reference.Register.ZERO 132#usize)

/-- Bounds retained by the private bound constructor, made explicit after extraction. -/
structure Admitted (bound : PolygonBound) : Prop where
  nonempty : 1 ≤ bound.slabs.val.length
  slabs : bound.slabs.val.length ≤ 8
  cells : bound.source.val.length ≤ 64
  endpoints : ∀ index, index < bound.slabs.val.length →
    (slabAt bound index).endpoint.val.length = bound.source.val.length

noncomputable def wordValue (word : Std.U64) : ℝ :=
  (Signed.signedWord word : ℝ) / 2 ^ 1074

noncomputable def Upper (first last : FiniteBinary64)
    (radius : reference.history.AmountRadius) : ℝ :=
  max (wordValue first.bits) (wordValue last.bits) + radiusValue radius

private theorem decoded_value (word : Std.U64) (value : binary64.Finite)
    (valid : FiniteDecoded word value) : finiteValue value = wordValue word := by
  rw [finiteValue, Signed.decoded_signed word value valid]
  rfl

private theorem read_slice {α : Type} (slice : Slice α) (index : Std.Usize)
    (fallback : α) (inside : index.val < slice.val.length) :
    Slice.index_usize slice index = ok ((slice.val[index.val]?).getD fallback) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists (Slice.index_usize_spec slice index inside)
  have retained : value = (slice.val[index.val]?).getD fallback := by
    simp only [List.getElem?_eq_getElem inside, Option.getD_some, same]
  simpa only [retained] using called

private theorem read_array {α : Type} {N : Std.Usize}
    (array : Array α N) (index : Std.Usize) (fallback : α) (inside : index.val < N.val) :
    Array.index_usize array index = ok ((array.val[index.val]?).getD fallback) := by
  obtain ⟨value, called, same⟩ := spec_imp_exists
    (Array.index_usize_spec array index (by scalar_tac))
  have bound : index.val < array.val.length := by simpa only [array.property] using inside
  have retained : value = (array.val[index.val]?).getD fallback := by
    simp only [List.getElem?_eq_getElem bound, Option.getD_some, same]
  simpa only [retained] using called

theorem read_cell (slice : Slice FiniteBinary64) (cell : Std.Usize)
    (inside : cell.val < slice.val.length) :
    Slice.index_usize slice cell = ok (cellAt slice cell.val) :=
  read_slice slice cell _ inside

theorem read_slab (bound : PolygonBound) (slab : Std.Usize)
    (inside : slab.val < bound.slabs.val.length) :
    Slice.index_usize bound.slabs slab = ok (slabAt bound slab.val) :=
  read_slice bound.slabs slab _ inside

theorem read_radius (radii : Array reference.history.AmountRadius 8#usize)
    (slab : Std.Usize) (inside : slab.val < 8) :
    Array.index_usize radii slab = ok (radiusAt radii slab.val) :=
  read_array radii slab _ inside

theorem slab_first_refusal (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold : binary64.Finite) (error : CellGuardError)
    (refused : finite first.bits .Source cell = ok (.Err error)) :
    slab_cell_below first last radii slab cell threshold = ok (.Err error) := by
  simp! only [slab_cell_below, FiniteBinary64.to_bits, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem slab_last_refusal (first last_word : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold decoded_first : binary64.Finite) (error : CellGuardError)
    (accepted : finite first.bits .Source cell = ok (.Ok decoded_first))
    (read_last : Slice.index_usize last cell = ok last_word)
    (refused : finite last_word.bits .Source cell = ok (.Err error)) :
    slab_cell_below first last radii slab cell threshold = ok (.Err error) := by
  simp! only [slab_cell_below, FiniteBinary64.to_bits, accepted, read_last, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem slab_comparison_refusal (first last_word : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold decoded_first decoded_last : binary64.Finite) (radius : reference.history.AmountRadius)
    (error : reference.signed.Capacity)
    (first_call : finite first.bits .Source cell = ok (.Ok decoded_first))
    (read_last : Slice.index_usize last cell = ok last_word)
    (last_call : finite last_word.bits .Source cell = ok (.Ok decoded_last))
    (read_radius : Array.index_usize radii slab = ok radius)
    (refused : endpoints_below decoded_first decoded_last radius threshold = ok (.Err error)) :
    slab_cell_below first last radii slab cell threshold = ok (.Err .Capacity) := by
  simp! only [slab_cell_below, FiniteBinary64.to_bits, first_call, read_last, last_call,
    read_radius, reference.history.AmountRadius.numerator, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    CellGuardError.Insts.CoreConvertFromCapacity.from]

theorem slab_success_equation (first last_word : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold decoded_first decoded_last : binary64.Finite) (radius : reference.history.AmountRadius)
    (decision : Bool)
    (first_call : finite first.bits .Source cell = ok (.Ok decoded_first))
    (read_last : Slice.index_usize last cell = ok last_word)
    (last_call : finite last_word.bits .Source cell = ok (.Ok decoded_last))
    (read_radius : Array.index_usize radii slab = ok radius)
    (compared : endpoints_below decoded_first decoded_last radius threshold = ok (.Ok decision)) :
    slab_cell_below first last radii slab cell threshold = ok (.Ok decision) := by
  simp! only [slab_cell_below, FiniteBinary64.to_bits, first_call, read_last, last_call,
    read_radius, reference.history.AmountRadius.numerator, compared, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- Successful admission and comparison of the exact copied predecessor and absolute radius slot. -/
structure SlabEvidence (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold : binary64.Finite) (decision : Bool) : Prop where
  called : slab_cell_below first last radii slab cell threshold = ok (.Ok decision)
  last_read : Slice.index_usize last cell = ok (cellAt last cell.val)
  radius_read : Array.index_usize radii slab = ok (radiusAt radii slab.val)
  admissions : ∃ decoded_first decoded_last,
    finite first.bits .Source cell = ok (.Ok decoded_first) ∧
    finite (cellAt last cell.val).bits .Source cell = ok (.Ok decoded_last) ∧
    endpoints_below decoded_first decoded_last (radiusAt radii slab.val) threshold = ok (.Ok decision)
  strict : decision = true ↔ Upper first (cellAt last cell.val) (radiusAt radii slab.val) < finiteValue threshold

inductive SlabRefusal (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (cell : Std.Usize) : CellGuardError → Prop
  | first (nonfinite : Word.exponent first.bits = 2047) :
      SlabRefusal first last cell (.Nonfinite .Source cell)
  | last (decoded : binary64.Finite) (last_word : FiniteBinary64)
      (first_call : finite first.bits .Source cell = ok (.Ok decoded))
      (last_read : Slice.index_usize last cell = ok last_word)
      (nonfinite : Word.exponent last_word.bits = 2047) :
      SlabRefusal first last cell (.Nonfinite .Source cell)

theorem slab_evidence_called (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold : binary64.Finite) (decision : Bool)
    (evidence : SlabEvidence first last radii slab cell threshold decision) :
    slab_cell_below first last radii slab cell threshold = ok (.Ok decision) :=
  evidence.called

theorem slab_refusal_called (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold : binary64.Finite) (error : CellGuardError)
    (refusal : SlabRefusal first last cell error) :
    slab_cell_below first last radii slab cell threshold = ok (.Err error) := by
  cases refusal with
  | first nonfinite =>
    exact slab_first_refusal first last radii slab cell threshold _
      (AffineFiniteGuard.finite_refused _ .Source cell nonfinite)
  | last decoded last_word first_call last_read nonfinite =>
    exact slab_last_refusal first last_word last radii slab cell threshold decoded _
      first_call last_read (AffineFiniteGuard.finite_refused _ .Source cell nonfinite)

theorem slab_spec (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold : binary64.Finite) (inside : cell.val < last.val.length)
    (slot : slab.val < 8) (threshold_valid : MagnitudeValid threshold.magnitude) :
    ∃ returned, slab_cell_below first last radii slab cell threshold = ok returned ∧
      match returned with
      | .Ok decision => SlabEvidence first last radii slab cell threshold decision
      | .Err error => SlabRefusal first last cell error := by
  obtain ⟨first_result, first_call, first_valid⟩ := spec_imp_exists
    (AffineFiniteGuard.finite_spec first.bits .Source cell)
  cases first_result with
  | Err error =>
    have same := first_valid.2
    subst error
    exact ⟨.Err (.Nonfinite .Source cell), slab_first_refusal _ _ _ _ _ _ _ first_call,
      SlabRefusal.first first_valid.1⟩
  | Ok decoded_first =>
    have read_last := read_cell last cell inside
    obtain ⟨last_result, last_call, last_valid⟩ := spec_imp_exists
      (AffineFiniteGuard.finite_spec (cellAt last cell.val).bits .Source cell)
    cases last_result with
    | Err error =>
      have same := last_valid.2
      subst error
      exact ⟨.Err (.Nonfinite .Source cell),
        slab_last_refusal _ _ _ _ _ _ _ _ _ first_call read_last last_call,
        SlabRefusal.last decoded_first _ first_call read_last last_valid.1⟩
    | Ok decoded_last =>
      have read_radius := read_radius radii slab slot
      obtain ⟨decision, compared, sound⟩ := PolygonEndpointGuard.endpoints_success
        decoded_first decoded_last threshold (radiusAt radii slab.val)
        (decoded_valid _ _ first_valid) (decoded_valid _ _ last_valid) threshold_valid
      have called := slab_success_equation first (cellAt last cell.val) last radii slab cell threshold
        decoded_first decoded_last (radiusAt radii slab.val) decision first_call read_last last_call read_radius compared
      refine ⟨.Ok decision, called, called, read_last, read_radius,
        ⟨decoded_first, decoded_last, first_call, last_call, compared⟩, ?_⟩
      simpa only [Upper, decoded_value _ _ first_valid, decoded_value _ _ last_valid] using sound

theorem slab_strict_equality_unresolved (first : FiniteBinary64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (threshold : binary64.Finite) (decision : Bool)
    (evidence : SlabEvidence first last radii slab cell threshold decision)
    (contact : Upper first (cellAt last cell.val) (radiusAt radii slab.val) = finiteValue threshold) :
    slab_cell_below first last radii slab cell threshold = ok (.Ok false) := by
  have rejected : decision = false := by
    cases decision with
    | false => rfl
    | true => have impossible := evidence.strict.mp rfl; rw [contact] at impossible; exact False.elim (lt_irrefl _ impossible)
  simpa only [rejected] using slab_evidence_called first last radii slab cell threshold decision evidence


theorem suffix_terminal (bound : PolygonBound) (slab cell : Std.Usize)
    (first : FiniteBinary64) (threshold : binary64.Finite)
    (finished : slab ≥ Slice.len bound.slabs) :
    PolygonBound.cell_guard_from bound slab first cell threshold = ok (.Ok none) := by
  rw [PolygonBound.cell_guard_from.eq_def]
  simp only [if_pos finished]

theorem suffix_refusal (bound : PolygonBound) (slab cell : Std.Usize)
    (first : FiniteBinary64) (threshold : binary64.Finite) (current : PolygonSlab)
    (error : CellGuardError) (inside : ¬slab ≥ Slice.len bound.slabs)
    (read_slab : Slice.index_usize bound.slabs slab = ok current)
    (refused : slab_cell_below first current.endpoint bound.radii slab cell threshold = ok (.Err error)) :
    PolygonBound.cell_guard_from bound slab first cell threshold = ok (.Err error) := by
  rw [PolygonBound.cell_guard_from.eq_def]
  simp! only [if_neg inside, read_slab, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem suffix_unresolved (bound : PolygonBound) (slab cell : Std.Usize)
    (first : FiniteBinary64) (threshold : binary64.Finite) (current : PolygonSlab)
    (inside : ¬slab ≥ Slice.len bound.slabs)
    (read_slab : Slice.index_usize bound.slabs slab = ok current)
    (unresolved : slab_cell_below first current.endpoint bound.radii slab cell threshold = ok (.Ok false)) :
    PolygonBound.cell_guard_from bound slab first cell threshold = ok (.Ok (some slab)) := by
  rw [PolygonBound.cell_guard_from.eq_def]
  simp! only [if_neg inside, read_slab, unresolved, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte]

/-- The next invocation carries this endpoint's copied cell and increments only the absolute slab. -/
theorem suffix_next (bound : PolygonBound) (slab next cell : Std.Usize)
    (first copied : FiniteBinary64) (threshold : binary64.Finite) (current : PolygonSlab)
    (inside : ¬slab ≥ Slice.len bound.slabs)
    (read_slab : Slice.index_usize bound.slabs slab = ok current)
    (accepted : slab_cell_below first current.endpoint bound.radii slab cell threshold = ok (.Ok true))
    (increment : slab + 1#usize = ok next)
    (read_cell : Slice.index_usize current.endpoint cell = ok copied) :
    PolygonBound.cell_guard_from bound slab first cell threshold =
      PolygonBound.cell_guard_from bound next copied cell threshold := by
  rw [PolygonBound.cell_guard_from.eq_def]
  simp! only [if_neg inside, read_slab, accepted, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, increment, read_cell]

/-- One frame per visited slab and one additional frame only when the suffix is exhausted. -/
inductive Trace (bound : PolygonBound) (cell : Std.Usize) (threshold : binary64.Finite) :
    Std.Usize → FiniteBinary64 → core.result.Result (Option Std.Usize) CellGuardError → Nat → Prop
  | terminal (slab : Std.Usize) (first : FiniteBinary64)
      (finished : slab ≥ Slice.len bound.slabs) : Trace bound cell threshold slab first (.Ok none) 1
  | refusal (slab : Std.Usize) (first : FiniteBinary64) (error : CellGuardError)
      (inside : slab.val < bound.slabs.val.length)
      (refused : SlabRefusal first (slabAt bound slab.val).endpoint cell error) :
      Trace bound cell threshold slab first (.Err error) 1
  | unresolved (slab : Std.Usize) (first : FiniteBinary64)
      (inside : slab.val < bound.slabs.val.length)
      (evidence : SlabEvidence first (slabAt bound slab.val).endpoint bound.radii slab cell threshold false) :
      Trace bound cell threshold slab first (.Ok (some slab)) 1
  | next (slab next : Std.Usize) (first : FiniteBinary64) (returned) (frames : Nat)
      (inside : slab.val < bound.slabs.val.length)
      (evidence : SlabEvidence first (slabAt bound slab.val).endpoint bound.radii slab cell threshold true)
      (increment : slab + 1#usize = ok next) (advanced : next.val = slab.val + 1)
      (rest : Trace bound cell threshold next
        (cellAt (slabAt bound slab.val).endpoint cell.val) returned frames) :
      Trace bound cell threshold slab first returned (frames + 1)

theorem trace_called (bound : PolygonBound) (cell : Std.Usize) (threshold : binary64.Finite)
    (slab : Std.Usize) (first : FiniteBinary64) (returned) (frames : Nat)
    (trace : Trace bound cell threshold slab first returned frames) :
    PolygonBound.cell_guard_from bound slab first cell threshold = ok returned := by
  induction trace with
  | terminal slab first finished => exact suffix_terminal bound slab cell first threshold finished
  | refusal slab first error inside refused =>
    exact suffix_refusal bound slab cell first threshold _ error (by scalar_tac)
      (read_slab bound slab inside) (slab_refusal_called _ _ _ _ _ _ _ refused)
  | unresolved slab first inside evidence =>
    exact suffix_unresolved bound slab cell first threshold _ (by scalar_tac)
      (read_slab bound slab inside) evidence.called
  | next slab next first returned frames inside evidence increment advanced rest ih =>
    exact (suffix_next bound slab next cell first _ threshold _ (by scalar_tac)
      (read_slab bound slab inside) evidence.called increment evidence.last_read).trans ih

theorem trace_frames_bound (bound : PolygonBound) (cell : Std.Usize) (threshold : binary64.Finite)
    (slab : Std.Usize) (first : FiniteBinary64) (returned) (frames : Nat)
    (trace : Trace bound cell threshold slab first returned frames) :
    frames ≤ bound.slabs.val.length - slab.val + 1 := by
  induction trace with
  | terminal => omega
  | refusal => omega
  | unresolved => omega
  | next slab next first returned frames inside evidence increment advanced rest ih => omega

theorem suffix_spec (bound : PolygonBound) (cell : Std.Usize) (threshold : binary64.Finite)
    (slab : Std.Usize) (first : FiniteBinary64) (admitted : Admitted bound)
    (inside_cell : cell.val < bound.source.val.length)
    (threshold_valid : MagnitudeValid threshold.magnitude) :
    ∃ returned frames, PolygonBound.cell_guard_from bound slab first cell threshold = ok returned ∧
      Trace bound cell threshold slab first returned frames ∧ frames ≤ 9 := by
  generalize remaining_eq : bound.slabs.val.length - slab.val = remaining
  induction remaining using Nat.strong_induction_on generalizing slab first with
  | h remaining ih =>
    by_cases finished : slab ≥ Slice.len bound.slabs
    · refine ⟨.Ok none, 1, suffix_terminal bound slab cell first threshold finished,
        Trace.terminal slab first finished, by omega⟩
    have inside : slab.val < bound.slabs.val.length := by scalar_tac
    have endpoint_inside : cell.val < (slabAt bound slab.val).endpoint.val.length := by
      rw [admitted.endpoints slab.val inside]
      exact inside_cell
    obtain ⟨decision, called, checked⟩ := slab_spec first (slabAt bound slab.val).endpoint
      bound.radii slab cell threshold endpoint_inside (by have := admitted.slabs; omega) threshold_valid
    cases decision with
    | Err error =>
      have trace := Trace.refusal (bound := bound) (threshold := threshold) slab first error inside checked
      exact ⟨.Err error, 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
    | Ok decision =>
      cases decision with
      | false =>
        have trace := Trace.unresolved (bound := bound) slab first inside checked
        exact ⟨.Ok (some slab), 1, trace_called _ _ _ _ _ _ _ trace, trace, by omega⟩
      | true =>
        have bounded : slab.val + (1#usize).val ≤ Std.Usize.max := by
          change slab.val + 1 ≤ Std.Usize.max
          have := admitted.slabs
          have max_large : 8 ≤ Std.Usize.max := by scalar_tac
          omega
        obtain ⟨next, increment, advanced⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := slab) (y := 1#usize) bounded)
        have next_value : next.val = slab.val + 1 := by scalar_tac
        have smaller : bound.slabs.val.length - next.val < remaining := by omega
        obtain ⟨returned, frames, rest_called, rest, frames_bound⟩ := ih
          (bound.slabs.val.length - next.val) smaller next
          (cellAt (slabAt bound slab.val).endpoint cell.val) rfl
        have trace := Trace.next slab next first returned frames inside checked increment next_value rest
        refine ⟨returned, frames + 1, trace_called _ _ _ _ _ _ _ trace, trace, ?_⟩
        have := trace_frames_bound _ _ _ _ _ _ _ trace
        have := admitted.slabs
        omega

theorem decision_bounds_refusal (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (outside : cell ≥ Slice.len bound.source) :
    PolygonBound.cell_guard_decision bound cell threshold =
      ok (.Err (.Cell cell (Slice.len bound.source))) := by
  simp only [PolygonBound.cell_guard_decision, if_pos outside]

theorem decision_threshold_refusal (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (error : CellGuardError)
    (inside : ¬cell ≥ Slice.len bound.source)
    (refused : finite threshold.bits .Threshold cell = ok (.Err error)) :
    PolygonBound.cell_guard_decision bound cell threshold = ok (.Err error) := by
  simp! only [PolygonBound.cell_guard_decision, if_neg inside,
    reference.observation.Threshold.to_bits, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem decision_suffix (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (decoded : binary64.Finite)
    (inside : ¬cell ≥ Slice.len bound.source)
    (accepted : finite threshold.bits .Threshold cell = ok (.Ok decoded))
    (read_source : Slice.index_usize bound.source cell = ok (cellAt bound.source cell.val)) :
    PolygonBound.cell_guard_decision bound cell threshold =
      PolygonBound.cell_guard_from bound 0#usize (cellAt bound.source cell.val) cell decoded := by
  simp! only [PolygonBound.cell_guard_decision, if_neg inside,
    reference.observation.Threshold.to_bits, accepted, read_source, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

inductive Decision (bound : PolygonBound) (cell : Std.Usize) (threshold : reference.observation.Threshold) :
    core.result.Result (Option Std.Usize) CellGuardError → Prop
  | bounds (outside : cell ≥ Slice.len bound.source) :
      Decision bound cell threshold (.Err (.Cell cell (Slice.len bound.source)))
  | threshold (inside : ¬cell ≥ Slice.len bound.source)
      (nonfinite : Word.exponent threshold.bits = 2047) :
      Decision bound cell threshold (.Err (.Nonfinite .Threshold cell))
  | suffix (inside : cell.val < bound.source.val.length) (decoded : binary64.Finite)
      (accepted : finite threshold.bits .Threshold cell = ok (.Ok decoded))
      (returned) (frames : Nat)
      (trace : Trace bound cell decoded 0#usize (cellAt bound.source cell.val) returned frames)
      (bounded : frames ≤ 9) : Decision bound cell threshold returned

theorem decision_spec (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (admitted : Admitted bound) :
    ∃ returned, PolygonBound.cell_guard_decision bound cell threshold = ok returned ∧
      Decision bound cell threshold returned := by
  by_cases outside : cell ≥ Slice.len bound.source
  · exact ⟨_, decision_bounds_refusal bound cell threshold outside, Decision.bounds outside⟩
  have inside : cell.val < bound.source.val.length := by scalar_tac
  obtain ⟨threshold_result, threshold_call, threshold_valid⟩ := spec_imp_exists
    (AffineFiniteGuard.finite_spec threshold.bits .Threshold cell)
  cases threshold_result with
  | Err error =>
    have same := threshold_valid.2
    subst error
    exact ⟨_, decision_threshold_refusal bound cell threshold _ outside threshold_call,
      Decision.threshold outside threshold_valid.1⟩
  | Ok decoded =>
    obtain ⟨returned, frames, called, trace, bounded⟩ := suffix_spec bound cell decoded 0#usize
      (cellAt bound.source cell.val) admitted inside (decoded_valid _ _ threshold_valid)
    exact ⟨returned, (decision_suffix bound cell threshold decoded outside threshold_call
      (read_cell bound.source cell inside)).trans called,
      Decision.suffix inside decoded threshold_call returned frames trace bounded⟩


def predecessorAt (bound : PolygonBound) (start : Std.Usize) (first : FiniteBinary64)
    (cell : Std.Usize) (index : Nat) : FiniteBinary64 :=
  if index = start.val then first else cellAt (slabAt bound (index - 1)).endpoint cell.val

noncomputable def suffixUpper (bound : PolygonBound) (start : Std.Usize) (first : FiniteBinary64)
    (cell : Std.Usize) (index : Nat) : ℝ :=
  Upper (predecessorAt bound start first cell index) (cellAt (slabAt bound index).endpoint cell.val)
    (radiusAt bound.radii index)

private theorem suffixUpper_next (bound : PolygonBound) (start next : Std.Usize)
    (first : FiniteBinary64) (cell : Std.Usize) (index : Nat)
    (advanced : next.val = start.val + 1) (after : next.val ≤ index) :
    suffixUpper bound start first cell index =
      suffixUpper bound next (cellAt (slabAt bound start.val).endpoint cell.val) cell index := by
  have not_start : index ≠ start.val := by omega
  by_cases at_next : index = next.val
  · have previous : index - 1 = start.val := by omega
    simp only [suffixUpper, predecessorAt, if_neg not_start, if_pos at_next, previous]
  · simp only [suffixUpper, predecessorAt, if_neg not_start, if_neg at_next]

def TraceMeaning (bound : PolygonBound) (start : Std.Usize) (first : FiniteBinary64)
    (cell : Std.Usize) (threshold : binary64.Finite) :
    core.result.Result (Option Std.Usize) CellGuardError → Prop
  | .Err error => error = .Nonfinite .Source cell
  | .Ok none => ∀ index, start.val ≤ index → index < bound.slabs.val.length →
      suffixUpper bound start first cell index < finiteValue threshold
  | .Ok (some stop) => start.val ≤ stop.val ∧ stop.val < bound.slabs.val.length ∧
      finiteValue threshold ≤ suffixUpper bound start first cell stop.val ∧
      ∀ index, start.val ≤ index → index < stop.val →
        suffixUpper bound start first cell index < finiteValue threshold

/-- The first false comparison is returned; no later radius or endpoint contributes to earlier comparisons. -/
theorem trace_meaning (bound : PolygonBound) (cell : Std.Usize) (threshold : binary64.Finite)
    (start : Std.Usize) (first : FiniteBinary64) (returned) (frames : Nat)
    (trace : Trace bound cell threshold start first returned frames) :
    TraceMeaning bound start first cell threshold returned := by
  induction trace with
  | terminal slab first finished =>
    intro index lower upper
    have exhausted : bound.slabs.val.length ≤ slab.val := by scalar_tac
    omega
  | refusal slab first error inside refused =>
    cases refused <;> rfl
  | unresolved slab first inside evidence =>
    refine ⟨le_rfl, inside, ?_, ?_⟩
    · have not_below : ¬Upper first (cellAt (slabAt bound slab.val).endpoint cell.val)
          (radiusAt bound.radii slab.val) < finiteValue threshold := by
        intro below
        have impossible := evidence.strict.mpr below
        cases impossible
      simpa only [suffixUpper, predecessorAt, ↓reduceIte] using le_of_not_gt not_below
    · intro index lower upper
      omega
  | next slab next first returned frames inside evidence increment advanced rest ih =>
    have current : suffixUpper bound slab first cell slab.val < finiteValue threshold := by
      simpa only [suffixUpper, predecessorAt, ↓reduceIte] using evidence.strict.mp rfl
    cases returned with
    | Err error => exact ih
    | Ok stop =>
      cases stop with
      | none =>
        intro index lower upper
        by_cases at_current : index = slab.val
        · simpa only [at_current] using current
        · have after : next.val ≤ index := by omega
          rw [suffixUpper_next bound slab next first cell index advanced after]
          exact ih index after upper
      | some stop =>
        rcases ih with ⟨lower_stop, upper_stop, contact, earlier⟩
        refine ⟨by omega, upper_stop, ?_, ?_⟩
        · rw [suffixUpper_next bound slab next first cell stop.val advanced lower_stop]
          exact contact
        · intro index lower upper
          by_cases at_current : index = slab.val
          · simpa only [at_current] using current
          · have after : next.val ≤ index := by omega
            rw [suffixUpper_next bound slab next first cell index advanced after]
            exact earlier index after upper

theorem trace_no_capacity (bound : PolygonBound) (cell : Std.Usize) (threshold : binary64.Finite)
    (start : Std.Usize) (first : FiniteBinary64) (frames : Nat) :
    ¬Trace bound cell threshold start first (.Err .Capacity) frames := by
  intro trace
  have impossible := trace_meaning bound cell threshold start first (.Err .Capacity) frames trace
  cases impossible

noncomputable def cellUpper (bound : PolygonBound) (cell : Std.Usize) (index : Nat) : ℝ :=
  suffixUpper bound 0#usize (cellAt bound.source cell.val) cell index

theorem decision_success_meaning (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (unresolved : Option Std.Usize)
    (checked : Decision bound cell threshold (.Ok unresolved)) :
    cell.val < bound.source.val.length ∧
    ∃ decoded frames, finite threshold.bits .Threshold cell = ok (.Ok decoded) ∧
      FiniteDecoded threshold.bits decoded ∧
      Trace bound cell decoded 0#usize (cellAt bound.source cell.val) (.Ok unresolved) frames ∧
      frames ≤ 9 ∧
      (match unresolved with
      | none => ∀ index, index < bound.slabs.val.length → cellUpper bound cell index < wordValue threshold.bits
      | some stop => stop.val < bound.slabs.val.length ∧ wordValue threshold.bits ≤ cellUpper bound cell stop.val ∧
          ∀ index, index < stop.val → cellUpper bound cell index < wordValue threshold.bits) := by
  cases checked with
  | suffix inside decoded accepted returned frames trace bounded =>
    have valid := AffineFiniteGuard.decoded_success threshold.bits .Threshold cell decoded accepted
    have meaning := trace_meaning bound cell decoded 0#usize (cellAt bound.source cell.val) _ frames trace
    refine ⟨inside, decoded, frames, accepted, valid, trace, bounded, ?_⟩
    cases unresolved with
    | none =>
      intro index upper
      simpa only [cellUpper, decoded_value _ _ valid] using meaning index (Nat.zero_le index) upper
    | some stop =>
      refine ⟨meaning.2.1, ?_, ?_⟩
      · simpa only [cellUpper, decoded_value _ _ valid] using meaning.2.2.1
      · intro index upper
        simpa only [cellUpper, decoded_value _ _ valid] using meaning.2.2.2 index (Nat.zero_le index) upper

theorem decision_no_capacity (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (admitted : Admitted bound) :
    PolygonBound.cell_guard_decision bound cell threshold ≠ ok (.Err .Capacity) := by
  obtain ⟨returned, called, checked⟩ := decision_spec bound cell threshold admitted
  intro refused
  have same : returned = .Err .Capacity := by simpa only [called, Result.ok.injEq] using refused
  subst returned
  cases checked with
  | suffix inside decoded accepted returned frames trace bounded =>
    exact trace_no_capacity _ _ _ _ _ _ trace

def reportOf (bound : PolygonBound) (cell : Std.Usize) (threshold : reference.observation.Threshold)
    (unresolved : Option Std.Usize) : PolygonCellGuard :=
  ⟨bound, cell, threshold, match unresolved with | none => .StrictlyBelow | some _ => .Unresolved,
    unresolved⟩

theorem bound_eq (report : PolygonCellGuard) : PolygonCellGuard.impl.bound report = ok report.bound := rfl

theorem cell_eq (report : PolygonCellGuard) : PolygonCellGuard.impl.cell report = ok report.cell := rfl

theorem threshold_eq (report : PolygonCellGuard) :
    PolygonCellGuard.impl.threshold report = ok report.threshold := rfl

theorem conclusion_eq (report : PolygonCellGuard) :
    PolygonCellGuard.impl.conclusion report = ok report.conclusion := rfl

theorem unresolved_eq (report : PolygonCellGuard) :
    PolygonCellGuard.unresolved_slab report = ok report.unresolved := rfl

theorem observers_total (report : PolygonCellGuard) :
    (∃ value, PolygonCellGuard.impl.bound report = ok value) ∧
    (∃ value, PolygonCellGuard.impl.cell report = ok value) ∧
    (∃ value, PolygonCellGuard.impl.threshold report = ok value) ∧
    (∃ value, PolygonCellGuard.impl.conclusion report = ok value) ∧
    (∃ value, PolygonCellGuard.unresolved_slab report = ok value) :=
  ⟨⟨_, bound_eq report⟩, ⟨_, cell_eq report⟩, ⟨_, threshold_eq report⟩,
    ⟨_, conclusion_eq report⟩, ⟨_, unresolved_eq report⟩⟩

theorem check_exhausted (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget)
    (empty : budget.remaining = 0#usize) :
    PolygonBound.check_cell_guard bound cell threshold budget = ok (.Err .Exhausted, budget) := by
  simp! only [PolygonBound.check_cell_guard, GuardBudgets.cell_charge_zero budget empty, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem check_refusal (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (error : CellGuardError) (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (refused : PolygonBound.cell_guard_decision bound cell threshold = ok (.Err error)) :
    PolygonBound.check_cell_guard bound cell threshold budget = ok (.Err error, updated) := by
  simp! only [PolygonBound.check_cell_guard, charged, refused, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem check_success_equation (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (unresolved : Option Std.Usize) (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (decided : PolygonBound.cell_guard_decision bound cell threshold = ok (.Ok unresolved)) :
    PolygonBound.check_cell_guard bound cell threshold budget =
      ok (.Ok (reportOf bound cell threshold unresolved), updated) := by
  cases unresolved <;>
    simp! only [PolygonBound.check_cell_guard, charged, decided, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none, reportOf, Bool.false_eq_true, ↓reduceIte]

structure Readout (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (report : PolygonCellGuard) : Prop where
  bound_read : PolygonCellGuard.impl.bound report = ok bound
  cell_read : PolygonCellGuard.impl.cell report = ok cell
  threshold_read : PolygonCellGuard.impl.threshold report = ok threshold
  conclusion_read : PolygonCellGuard.impl.conclusion report =
    ok (match report.unresolved with | none => .StrictlyBelow | some _ => .Unresolved)
  unresolved_read : PolygonCellGuard.unresolved_slab report = ok report.unresolved
  decision : PolygonBound.cell_guard_decision bound cell threshold = ok (.Ok report.unresolved)

/-- Every successful public report reads back its original inputs and exact decision, without arithmetic premises. -/
theorem successful_observers (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (report : PolygonCellGuard)
    (called : PolygonBound.check_cell_guard bound cell threshold budget = ok (.Ok report, updated)) :
    updated.remaining.val + 1 = budget.remaining.val ∧ Readout bound cell threshold report := by
  by_cases empty : budget.remaining = 0#usize
  · rw [check_exhausted bound cell threshold budget empty] at called
    cases called
  obtain ⟨remaining, charged, debit⟩ := GuardBudgets.cell_charge_positive budget (by scalar_tac)
  cases decided : PolygonBound.cell_guard_decision bound cell threshold with
  | fail error =>
    simp! only [PolygonBound.check_cell_guard, charged, decided, bind_tc_ok, bind_tc_fail,
      core.result.Result.Insts.CoreOpsTry.branch] at called
    cases called
  | div =>
    simp! only [PolygonBound.check_cell_guard, charged, decided, bind_tc_ok, bind_tc_div,
      core.result.Result.Insts.CoreOpsTry.branch] at called
    cases called
  | ok decision =>
    cases decision with
    | Err error =>
      rw [check_refusal bound cell threshold budget ⟨remaining⟩ error charged decided] at called
      cases called
    | Ok unresolved =>
      rw [check_success_equation bound cell threshold budget ⟨remaining⟩ unresolved charged decided] at called
      have equality : reportOf bound cell threshold unresolved = report ∧ ⟨remaining⟩ = updated := by
        simpa only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] using called
      rcases equality with ⟨rfl, rfl⟩
      exact ⟨debit, ⟨rfl, rfl, rfl, rfl, rfl, decided⟩⟩

def Outcome (bound : PolygonBound) (cell : Std.Usize) (threshold : reference.observation.Threshold) :
    core.result.Result PolygonCellGuard CellGuardError → Prop
  | .Ok report => report = reportOf bound cell threshold report.unresolved ∧
      Decision bound cell threshold (.Ok report.unresolved)
  | .Err error => Decision bound cell threshold (.Err error)

theorem check_spec (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget) (admitted : Admitted bound) :
    PolygonBound.check_cell_guard bound cell threshold budget ⦃ returned =>
      if budget.remaining = 0#usize then returned = (.Err .Exhausted, budget)
      else returned.2.remaining.val + 1 = budget.remaining.val ∧
        Outcome bound cell threshold returned.1 ⦄ := by
  by_cases empty : budget.remaining = 0#usize
  · simp only [check_exhausted bound cell threshold budget empty, spec_ok, if_pos empty]
  obtain ⟨remaining, charged, debit⟩ := GuardBudgets.cell_charge_positive budget (by scalar_tac)
  obtain ⟨decision, decided, checked⟩ := decision_spec bound cell threshold admitted
  cases decision with
  | Err error =>
    rw [check_refusal bound cell threshold budget ⟨remaining⟩ error charged decided]
    simp only [spec_ok, if_neg empty, Outcome]
    exact ⟨debit, checked⟩
  | Ok unresolved =>
    rw [check_success_equation bound cell threshold budget ⟨remaining⟩ unresolved charged decided]
    simp only [spec_ok, if_neg empty, Outcome, reportOf]
    exact ⟨debit, trivial, checked⟩

theorem check_total (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget) (admitted : Admitted bound) :
    ∃ returned, PolygonBound.check_cell_guard bound cell threshold budget = ok returned := by
  obtain ⟨returned, called, _⟩ := spec_imp_exists (check_spec bound cell threshold budget admitted)
  exact ⟨returned, called⟩

theorem check_no_runtime_failure (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget) (admitted : Admitted bound)
    (error : Aeneas.Std.Error) : PolygonBound.check_cell_guard bound cell threshold budget ≠ .fail error := by
  obtain ⟨returned, called⟩ := check_total bound cell threshold budget admitted
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem check_no_divergence (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget : CellGuardBudget) (admitted : Admitted bound) :
    PolygonBound.check_cell_guard bound cell threshold budget ≠ .div := by
  obtain ⟨returned, called⟩ := check_total bound cell threshold budget admitted
  simp only [called, ne_eq, reduceCtorEq, not_false_eq_true]

theorem refusal_keeps_debit (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (error : CellGuardError) (admitted : Admitted bound) (available : 0 < budget.remaining.val)
    (called : PolygonBound.check_cell_guard bound cell threshold budget = ok (.Err error, updated)) :
    updated.remaining.val + 1 = budget.remaining.val ∧ Decision bound cell threshold (.Err error) := by
  have nonempty : budget.remaining ≠ 0#usize := by scalar_tac
  have checked := check_spec bound cell threshold budget admitted
  simpa only [called, spec_ok, if_neg nonempty, Outcome] using checked

theorem paid_error_then_exhaustion (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (error : CellGuardError)
    (refused : PolygonBound.cell_guard_decision bound cell threshold = ok (.Err error)) :
    PolygonBound.check_cell_guard bound cell threshold ⟨1#usize⟩ = ok (.Err error, ⟨0#usize⟩) ∧
      PolygonBound.check_cell_guard bound cell threshold ⟨0#usize⟩ = ok (.Err .Exhausted, ⟨0#usize⟩) := by
  exact ⟨check_refusal bound cell threshold ⟨1#usize⟩ ⟨0#usize⟩ error
    (GuardBudgets.cell_charge_success_iff _ _ |>.mpr (by decide)) refused,
    check_exhausted bound cell threshold ⟨0#usize⟩ rfl⟩


theorem suffix_equality_unresolved (bound : PolygonBound) (slab cell : Std.Usize)
    (first : FiniteBinary64) (threshold : binary64.Finite) (decision : Bool)
    (inside : slab.val < bound.slabs.val.length)
    (evidence : SlabEvidence first (slabAt bound slab.val).endpoint bound.radii slab cell threshold decision)
    (contact : Upper first (cellAt (slabAt bound slab.val).endpoint cell.val)
      (radiusAt bound.radii slab.val) = finiteValue threshold) :
    PolygonBound.cell_guard_from bound slab first cell threshold = ok (.Ok (some slab)) :=
  suffix_unresolved bound slab cell first threshold _ (by scalar_tac) (read_slab bound slab inside)
    (slab_strict_equality_unresolved _ _ _ _ _ _ _ evidence contact)

theorem check_comparison_forwarding (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (charged : CellGuardBudget.charge budget = ok (.Ok (), updated))
    (refused : PolygonBound.cell_guard_decision bound cell threshold = ok (.Err .Capacity)) :
    PolygonBound.check_cell_guard bound cell threshold budget = ok (.Err .Capacity, updated) :=
  check_refusal bound cell threshold budget updated .Capacity charged refused

theorem check_no_capacity (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (admitted : Admitted bound) :
    PolygonBound.check_cell_guard bound cell threshold budget ≠ ok (.Err .Capacity, updated) := by
  intro refused
  have checked := check_spec bound cell threshold budget admitted
  simp only [refused, spec_ok] at checked
  by_cases empty : budget.remaining = 0#usize
  · simp only [if_pos empty, Prod.mk.injEq, core.result.Result.Err.injEq, reduceCtorEq,
      false_and] at checked
  · simp only [if_neg empty, Outcome] at checked
    have decision := decision_spec bound cell threshold admitted
    obtain ⟨returned, called, sound⟩ := decision
    have impossible : PolygonBound.cell_guard_decision bound cell threshold = ok (.Err .Capacity) := by
      cases checked.2 with
      | suffix inside decoded accepted returned frames trace bounded =>
        exact False.elim (trace_no_capacity _ _ _ _ _ _ trace)
    exact decision_no_capacity bound cell threshold admitted impossible

theorem successful_decision (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (report : PolygonCellGuard) (admitted : Admitted bound)
    (called : PolygonBound.check_cell_guard bound cell threshold budget = ok (.Ok report, updated)) :
    Decision bound cell threshold (.Ok report.unresolved) := by
  have checked := check_spec bound cell threshold budget admitted
  simp only [called, spec_ok] at checked
  by_cases empty : budget.remaining = 0#usize
  · simp only [if_pos empty, Prod.mk.injEq, reduceCtorEq, false_and] at checked
  · simp only [if_neg empty, Outcome] at checked
    exact checked.2.2

theorem check_earliest_unresolved (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (report : PolygonCellGuard) (stop : Std.Usize) (admitted : Admitted bound)
    (called : PolygonBound.check_cell_guard bound cell threshold budget = ok (.Ok report, updated))
    (unresolved : PolygonCellGuard.unresolved_slab report = ok (some stop)) :
    stop.val < bound.slabs.val.length ∧ wordValue threshold.bits ≤ cellUpper bound cell stop.val ∧
      ∀ index, index < stop.val → cellUpper bound cell index < wordValue threshold.bits := by
  have decision := successful_decision bound cell threshold budget updated report admitted called
  have exact_stop : report.unresolved = some stop := by
    simpa only [unresolved_eq, Result.ok.injEq] using unresolved
  rw [exact_stop] at decision
  obtain ⟨_, decoded, frames, _, _, _, _, meaning⟩ := decision_success_meaning bound cell threshold
    (some stop) decision
  exact meaning

theorem check_strictly_below (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (report : PolygonCellGuard) (admitted : Admitted bound)
    (called : PolygonBound.check_cell_guard bound cell threshold budget = ok (.Ok report, updated))
    (resolved : PolygonCellGuard.unresolved_slab report = ok none) :
    ∀ index, index < bound.slabs.val.length → cellUpper bound cell index < wordValue threshold.bits := by
  have decision := successful_decision bound cell threshold budget updated report admitted called
  have exact_none : report.unresolved = none := by
    simpa only [unresolved_eq, Result.ok.injEq] using resolved
  rw [exact_none] at decision
  obtain ⟨_, decoded, frames, _, _, _, _, meaning⟩ := decision_success_meaning bound cell threshold none decision
  exact meaning

theorem successful_conclusion (bound : PolygonBound) (cell : Std.Usize)
    (threshold : reference.observation.Threshold) (budget updated : CellGuardBudget)
    (report : PolygonCellGuard)
    (called : PolygonBound.check_cell_guard bound cell threshold budget = ok (.Ok report, updated)) :
    (PolygonCellGuard.impl.conclusion report = ok .StrictlyBelow ↔
      PolygonCellGuard.unresolved_slab report = ok none) ∧
    (PolygonCellGuard.impl.conclusion report = ok .Unresolved ↔
      ∃ stop, PolygonCellGuard.unresolved_slab report = ok (some stop)) := by
  have readout := (successful_observers bound cell threshold budget updated report called).2
  rw [readout.conclusion_read, readout.unresolved_read]
  cases report.unresolved <;> simp

end Navier.SourceProofs.Arithmetic.PolygonCellGuard

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.read_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.read_cell

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.read_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.read_slab

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.read_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.read_radius

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_first_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_first_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_last_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_last_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_comparison_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_comparison_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_success_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_success_equation

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_evidence_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_evidence_called

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_refusal_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_refusal_called

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_strict_equality_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.slab_strict_equality_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_terminal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_next

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_called

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_frames_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_frames_bound

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_bounds_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_bounds_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_threshold_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_threshold_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_suffix

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.trace_no_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_success_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_success_meaning

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.decision_no_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.bound_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.bound_eq

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.cell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.cell_eq

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.threshold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.threshold_eq

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.conclusion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.conclusion_eq

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.unresolved_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.unresolved_eq

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.observers_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.observers_total

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_exhausted

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_success_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_success_equation

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.successful_observers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.successful_observers

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_total

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_no_runtime_failure

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_no_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_no_divergence

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.refusal_keeps_debit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.refusal_keeps_debit

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.paid_error_then_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.paid_error_then_exhaustion

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_equality_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.suffix_equality_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_comparison_forwarding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_comparison_forwarding

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_no_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_no_capacity

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.successful_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.successful_decision

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_earliest_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_earliest_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_strictly_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.check_strictly_below

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuard.successful_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuard.successful_conclusion
