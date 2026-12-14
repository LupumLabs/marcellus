import Navier.Stokes3MidpointWordCapture.Funs
import Navier.Stokes3MidpointWordCapture.PrimaryModel

/-! The actual X midpoint reads each of its five inputs in the original order. -/

namespace Navier.Stokes3MidpointWordCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open NavierStokes3MidpointWordCapture.cartesian.stokes3.certificate.observation.row (word midpoint_word midpoint_word_loop)
open NavierStokes3MidpointWordCapture.cartesian.stokes3.stress.patch (PeriodicPatch3 PatchOrientation3)
open NavierStokes3MidpointWordCapture.cartesian.stokes3.stress.patch.geometry
open Navier.Stokes3PatchWeightCapture (frequencyAt primaryWords midpointTurnX MidpointSuccessX)
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (read_call)
open Navier.Stokes3PiPilot (word_modular_floor)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

noncomputable section

private abbrev Cursor := core.ops.range.Range Usize
private abbrev cursor (start : Usize) : Cursor := ⟨start, 2#usize⟩
private abbrev nextRange := core.iter.range.IteratorRange.next core.iter.range.StepUsize
private abbrev widen := core.convert.num.FromI128I64.from
private abbrev widenTurn := core.convert.num.FromU64U32.from
private abbrev addWord := core.num.U64.wrapping_add

private theorem next_active (start next : Usize) (active : start.val < (2#usize).val)
    (advance : next.val = start.val + 1) :
    nextRange (cursor start) = ok (some start, cursor next) := by
  obtain ⟨⟨item, after⟩, called, same, afterStart, afterEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec (cursor start) active)
  have equal : after.start = next := UScalar.eq_of_val_eq (afterStart.trans advance.symm)
  have rest : after = cursor next := by cases after; simp_all
  simpa only [same, rest] using called

private theorem next_done : nextRange (cursor 2#usize) = ok (none, cursor 2#usize) := by
  obtain ⟨⟨item, after⟩, called, empty, same⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec (cursor 2#usize) (by decide))
  simpa only [empty, same] using called

private theorem unroll (iter : Cursor) (frequency : Frequency) (patch : PeriodicPatch3) (turn : U64) :
    midpoint_word_loop iter frequency 0#usize patch.starts patch.spans turn =
      match midpoint_word_loop.body frequency 0#usize patch.starts patch.spans iter turn with
      | .ok (.cont (next, accumulated)) => midpoint_word_loop next frequency 0#usize patch.starts patch.spans accumulated
      | .ok (.done returned) => ok returned
      | .fail error => .fail error
      | .div => .div := by
  unfold midpoint_word_loop
  rw (occs := [1]) [loop.eq_def]
  dsimp only
  cases midpoint_word_loop.body frequency 0#usize patch.starts patch.spans iter turn with
  | fail error => rfl
  | div => rfl
  | ok flow =>
    cases flow with
    | done result => rfl
    | cont state => rcases state with ⟨next, accumulated⟩; rfl

private theorem add_index (a b out : Usize) (value : out.val = a.val + b.val) : a + b = ok out := by
  have fits : a.val + b.val ≤ Usize.max := by rw [← value]; scalar_tac
  obtain ⟨actual, called, exactValue⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := b) fits)
  have same : actual = out := UScalar.eq_of_val_eq (exactValue.trans value.symm)
  exact same ▸ called

private theorem rem_index (n : Usize) (small : n.val < (3#usize).val) : n % 3#usize = ok n := by
  obtain ⟨actual, called, value⟩ := spec_imp_exists (Usize.rem_spec (x := n) (y := 3#usize) (by decide))
  have same : actual = n := UScalar.eq_of_val_eq (value.trans (Nat.mod_eq_of_lt small))
  exact same ▸ called

private theorem double_denominator (n out : U64) (value : out.val = (2#u64).val * n.val) :
    2#u64 * n = ok out := by
  have fits : (2#u64).val * n.val ≤ U64.max := by rw [← value]; scalar_tac
  obtain ⟨actual, called, exactValue⟩ := spec_imp_exists (U64.mul_spec (x := 2#u64) (y := n) fits)
  have same : actual = out := UScalar.eq_of_val_eq (exactValue.trans value.symm)
  exact same ▸ called

private theorem widened_turn (n : U32) (out : U64) (value : out.val = n.val) : widenTurn n = out :=
  UScalar.eq_of_val_eq ((core.convert.num.FromU64U32.from_val_eq n).trans value.symm)

/-- The selected, unchanged midpoint body first reads the plane, then the
Y start and half span, then the Z start and half span. -/
theorem primary_midpoint_source (orientation : PatchOrientation3) (frequency : Frequency) :
    midpoint_word (primaryWords orientation) frequency = primaryMidpointWords frequency := by
  let patch := primaryWords orientation
  have readX : Array.index_usize frequency 0#usize = ok (frequencyAt frequency 0) := read_call _ _ (by decide)
  have readY : Array.index_usize frequency 1#usize = ok (frequencyAt frequency 1) := read_call _ _ (by decide)
  have readZ : Array.index_usize frequency 2#usize = ok (frequencyAt frequency 2) := read_call _ _ (by decide)
  have startY : Array.index_usize patch.starts 0#usize = ok ⟨9#u32, 10#u32⟩ := rfl
  have startZ : Array.index_usize patch.starts 1#usize = ok ⟨22#u32, 25#u32⟩ := rfl
  have spanY : Array.index_usize patch.spans 0#usize = ok ⟨4#u32, 15#u32⟩ := rfl
  have spanZ : Array.index_usize patch.spans 1#usize = ok ⟨6#u32, 25#u32⟩ := rfl
  have nextY := next_active 0#usize 1#usize (by decide) (by decide)
  have nextZ := next_active 1#usize 2#usize (by decide) (by decide)
  obtain ⟨plane, planeCall, _⟩ := word_modular_floor (widen (frequencyAt frequency 0)) 7#u64 20#u64 (by decide)
  obtain ⟨yStart, yStartCall, _⟩ := word_modular_floor (widen (frequencyAt frequency 1)) 9#u64 10#u64 (by decide)
  obtain ⟨ySpan, ySpanCall, _⟩ := word_modular_floor (widen (frequencyAt frequency 1)) 4#u64 30#u64 (by decide)
  obtain ⟨zStart, zStartCall, _⟩ := word_modular_floor (widen (frequencyAt frequency 2)) 22#u64 25#u64 (by decide)
  obtain ⟨zSpan, zSpanCall, _⟩ := word_modular_floor (widen (frequencyAt frequency 2)) 6#u64 50#u64 (by decide)
  let afterY := addWord (addWord plane yStart) ySpan
  let afterZ := addWord (addWord afterY zStart) zSpan
  have y : midpoint_word_loop.body frequency 0#usize patch.starts patch.spans (cursor 0#usize) plane =
      ok (.cont (cursor 1#usize, afterY)) := by
    simp only [midpoint_word_loop.body, nextY, bind_tc_ok]
    simp! only [bind_tc_ok, add_index 0#usize 1#usize 1#usize (by decide),
      add_index 1#usize 0#usize 1#usize (by decide),
      rem_index 1#usize (by decide), readY, startY, spanY, lift, RationalTurn3.numerator,
      RationalTurn3.denominator, TurnSpan3.numerator, TurnSpan3.denominator,
      widened_turn 9#u32 9#u64 (by decide), widened_turn 10#u32 10#u64 (by decide),
      widened_turn 4#u32 4#u64 (by decide), widened_turn 15#u32 15#u64 (by decide),
      double_denominator 15#u64 30#u64 (by decide), yStartCall, ySpanCall, afterY]
  have z : midpoint_word_loop.body frequency 0#usize patch.starts patch.spans (cursor 1#usize) afterY =
      ok (.cont (cursor 2#usize, afterZ)) := by
    simp only [midpoint_word_loop.body, nextZ, bind_tc_ok]
    simp! only [bind_tc_ok, add_index 0#usize 1#usize 1#usize (by decide),
      add_index 1#usize 1#usize 2#usize (by decide),
      rem_index 2#usize (by decide), readZ, startZ, spanZ, lift, RationalTurn3.numerator,
      RationalTurn3.denominator, TurnSpan3.numerator, TurnSpan3.denominator,
      widened_turn 22#u32 22#u64 (by decide), widened_turn 25#u32 25#u64 (by decide),
      widened_turn 6#u32 6#u64 (by decide), double_denominator 25#u64 50#u64 (by decide),
      zStartCall, zSpanCall, afterZ]
  have finished : midpoint_word_loop.body frequency 0#usize patch.starts patch.spans (cursor 2#usize) afterZ =
      ok (.done afterZ) := by
    simp only [midpoint_word_loop.body, next_done, bind_tc_ok]
    rfl
  have model : primaryMidpointWords frequency = ok afterZ := by
    simp only [primaryMidpointWords, planeCall, yStartCall, ySpanCall, zStartCall, zSpanCall, bind_tc_ok, afterY, afterZ]
  rw [model]
  have index : NavierStokes3MidpointWordCapture.cartesian.grid3.Axis3.index patch.axis = ok 0#usize := rfl
  change midpoint_word patch frequency = _
  simp only [midpoint_word, PeriodicPatch3.axis, index, bind_tc_ok, PeriodicPatch3.plane, PeriodicPatch3.starts,
    PeriodicPatch3.spans, readX, lift, RationalTurn3.numerator, RationalTurn3.denominator,
    show patch.plane.numerator = 7#u32 by rfl, show patch.plane.denominator = 20#u32 by rfl,
    widened_turn 7#u32 7#u64 (by decide), widened_turn 20#u32 20#u64 (by decide), planeCall]
  rw [unroll (cursor 0#usize) frequency patch plane, y]
  dsimp only
  rw [unroll (cursor 1#usize) frequency patch afterY, z]
  dsimp only
  rw [unroll (cursor 2#usize) frequency patch afterZ, finished]

/-- The exact retained midpoint output is below the physical turn by less than
five Q64 units after removing whole turns. -/
theorem primary_midpoint_displaced (orientation : PatchOrientation3) (frequency : Frequency)
    {out : U64} (actual : midpoint_word (primaryWords orientation) frequency = ok out) :
    Displaced 5 out (midpointTurnX (primaryWords orientation) frequency) :=
  primary_midpoint_words_displaced orientation frequency ((primary_midpoint_source orientation frequency).symm.trans actual)

/-- Bind the actually captured midpoint to the existing weight caller. The original
phase provider and its separate three-word displacement remain explicit. -/
abbrev useCapturedMidpoint (calls : NavierStokes3PatchWeightCapture.Calls) : NavierStokes3PatchWeightCapture.Calls :=
  { calls with midpoint := midpoint_word }

theorem primary_midpoint_success (calls : NavierStokes3PatchWeightCapture.Calls)
    (orientation : PatchOrientation3) (frequency : Frequency) (original : U64) (originalTurn : ℝ)
    (phase : Displaced 3 original originalTurn) :
    @MidpointSuccessX (useCapturedMidpoint calls) (primaryWords orientation) frequency original originalTurn := by
  intro midpoint called
  exact midpoint_plus_original (primary_midpoint_displaced orientation frequency called) phase

/-- Use the original three seed turns once each. The raw row supplies its own
indices, physical frequency and exact wrapping join. -/
theorem primary_midpoint_success_of_phase_words (calls : NavierStokes3PatchWeightCapture.Calls)
    (orientation : PatchOrientation3) (frequency : Frequency) (x y z : I32) (a b c original : U64)
    (first : word (core.convert.num.FromI128I32.from x) 1#u64 7#u64 = ok a)
    (second : word (core.convert.num.FromI128I32.from y) 2#u64 9#u64 = ok b)
    (third : word (core.convert.num.FromI128I32.from z) 3#u64 11#u64 = ok c)
    (joined : original = core.num.U64.wrapping_add (core.num.U64.wrapping_add a b) c) :
    @MidpointSuccessX (useCapturedMidpoint calls) (primaryWords orientation) frequency original
      ((x.val : ℝ) * (1 / 7) + (y.val : ℝ) * (2 / 9) + (z.val : ℝ) * (3 / 11)) :=
  primary_midpoint_success calls orientation frequency original _
    (primary_phase_from_words x y z a b c original first second third joined)

end
end Navier.Stokes3MidpointWordCapture

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_midpoint_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_midpoint_source

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_midpoint_displaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_midpoint_displaced

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_midpoint_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_midpoint_success

/-- info: 'Navier.Stokes3MidpointWordCapture.primary_midpoint_success_of_phase_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3MidpointWordCapture.primary_midpoint_success_of_phase_words
