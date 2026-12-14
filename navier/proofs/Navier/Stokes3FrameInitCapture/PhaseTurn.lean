import Navier.Stokes3FrameInitCapture.PhaseWord
import Navier.Stokes3FrameInitCapture.PhaseFrequency

/-! The eight actual floor operations, with integer winding through wrapping sums. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseTurn

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Frequency (coordinate)
open PhaseWord (represented target)

abbrev Turn := cartesian.stokes3.stress.patch.RationalTurn3
abbrev Span := cartesian.stokes3.stress.patch.TurnSpan3
abbrev Patch := cartesian.stokes3.stress.patch.PeriodicPatch3
abbrev Axis := cartesian.grid3.Axis3
abbrev Phase := row.FramePhase3

def turnValue (t : Turn) : ℚ := (t.numerator.val : ℚ) / t.denominator.val

def halfSpan (s : Span) : ℚ := (s.numerator.val : ℚ) / (2 * s.denominator.val)

def axisIndex : Axis → Fin 3
  | .X => 0
  | .Y => 1
  | .Z => 2

def tangent (a : Axis) (t : Fin 2) : Fin 3 :=
  ⟨((axisIndex a).val + 1 + t.val) % 3, Nat.mod_lt _ (by decide)⟩

def coordinateTwo {T : Type} (a : Array T 2#usize) (i : Fin 2) : T :=
  a.val[i.val]'(by rw [a.length_eq]; exact i.isLt)

def inputTurns (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) : ℚ :=
  ∑ i : Fin 3, (coordinate m i).val * turnValue (coordinate phases i)

def midpointTurns (patch : Patch) (l : PhaseFrequency.Frequencies) : ℚ :=
  (coordinate l (axisIndex patch.axis)).val * turnValue patch.plane +
    (coordinate l (tangent patch.axis 0)).val *
      (turnValue (coordinateTwo patch.starts 0) + halfSpan (coordinateTwo patch.spans 0)) +
    (coordinate l (tangent patch.axis 1)).val *
      (turnValue (coordinateTwo patch.starts 1) + halfSpan (coordinateTwo patch.spans 1))

def originalTurns (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies) (phase : Phase) : ℚ :=
  inputTurns m phase.input_phases + midpointTurns phase.patch l

def PositivePhases (phases : Array Turn 3#usize) : Prop :=
  ∀ i : Fin 3, 0 < (coordinate phases i).denominator.val

def PositivePatch (patch : Patch) : Prop :=
  0 < patch.plane.denominator.val ∧
    (∀ i : Fin 2, 0 < (coordinateTwo patch.starts i).denominator.val) ∧
    (∀ i : Fin 2, 0 < (coordinateTwo patch.spans i).denominator.val)

def Lifted (theta : ℚ) (word : U64) (budget : ℚ) : Prop :=
  ∃ winding : Int, 0 ≤ theta - winding - represented word ∧
    theta - winding - represented word < budget

theorem wrapping_carry (a b : U64) :
    represented (core.num.U64.wrapping_add a b) = represented a + represented b -
      (((a.val + b.val) / 2^64 : Nat) : ℚ) := by
  have count := Nat.mod_add_div (a.val + b.val) (2^64)
  have cast : (((a.val + b.val) % 2^64 : Nat) : ℚ) +
      (2^64 : ℚ) * (((a.val + b.val) / 2^64 : Nat) : ℚ) = (a.val : ℚ) + b.val := by
    exact_mod_cast count
  unfold represented
  rw [core.num.U64.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.U64_numBits_eq]
  change (((a.val + b.val) % 2^64 : Nat) : ℚ) / 2^64 = _
  linarith

theorem add_lifted (x y ex ey : ℚ) (a b : U64)
    (first : Lifted x a ex) (second : Lifted y b ey) :
    Lifted (x + y) (core.num.U64.wrapping_add a b) (ex + ey) := by
  obtain ⟨za, aNonnegative, aUpper⟩ := first
  obtain ⟨zb, bNonnegative, bUpper⟩ := second
  let carry : Nat := (a.val + b.val) / 2^64
  refine ⟨za + zb + (carry : Int), ?_, ?_⟩
  all_goals rw [wrapping_carry]
  all_goals simp only [Int.cast_add, Int.cast_natCast, carry]
  · linarith
  · linarith

namespace Internal

def wide32 (n : U32) : U64 := core.convert.num.FromU64U32.from n
def signed32 (n : I32) : I128 := core.convert.num.FromI128I32.from n
def signed64 (n : I64) : I128 := core.convert.num.FromI128I64.from n

def doubled (n : U32) : U64 := ⟨BitVec.ofNat 64 (2 * n.val)⟩

theorem doubled_value (n : U32) : (doubled n).val = 2 * n.val := by
  have bound : n.val < 2^32 := by simpa only [UScalarTy.U32_numBits_eq] using n.hmax
  change (2 * n.val) % 2^64 = 2 * n.val
  exact Nat.mod_eq_of_lt (by omega)

theorem doubling_call (n : U32) : 2#u64 * wide32 n = ok (doubled n) := by
  have bound : (2#u64).val * (wide32 n).val ≤ UScalar.max .U64 := by
    have upper : n.val < 2^32 := by simpa only [UScalarTy.U32_numBits_eq] using n.hmax
    simp only [wide32, core.convert.num.FromU64U32.from_val_eq]
    scalar_tac
  obtain ⟨out, called, meaning⟩ := spec_imp_exists (UScalar.mul_bv_spec bound)
  have same : out = doubled n := by
    apply UScalar.eq_of_val_eq
    rw [meaning.1, doubled_value]
    simp only [wide32, core.convert.num.FromU64U32.from_val_eq]
    rfl
  simpa only [same] using called

theorem index_two {T : Type} (a : Array T 2#usize) (i : Usize) (inside : i.val < 2) :
    Array.index_usize a i = ok (coordinateTwo a ⟨i.val, inside⟩) := by
  have bound : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq]
    exact inside
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i bound)
  rw [called]
  exact congrArg ok value

theorem index_two_zero {T : Type} (a : Array T 2#usize) :
    Array.index_usize a 0#usize = ok (coordinateTwo a 0) := index_two a _ (by decide)

theorem index_two_one {T : Type} (a : Array T 2#usize) :
    Array.index_usize a 1#usize = ok (coordinateTwo a 1) := index_two a _ (by decide)

abbrev Range := core.ops.range.Range Usize

theorem next_small (start stop next : Usize) (inside : start.val < stop.val)
    (increment : next.val = start.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      (⟨start, stop⟩ : Range) = ok (some start, (⟨next, stop⟩ : Range)) := by
  obtain ⟨⟨choice, range⟩, called, meaning⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_UScalar_some_spec
      (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ => rfl) (fun _ _ => rfl) (⟨start, stop⟩ : Range) inside)
  obtain ⟨rfl, value, last⟩ := meaning
  change range.start.val = start.val + 1 at value
  have first : range.start = next := UScalar.eq_of_val_eq (by omega)
  have same : range = (⟨next, stop⟩ : Range) := by cases range; cases first; cases last; rfl
  simpa only [same] using called

theorem next_zero_three : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨0#usize, 3#usize⟩ : Range) = ok (some 0#usize, (⟨1#usize, 3#usize⟩ : Range)) :=
  next_small _ _ _ (by decide) rfl

theorem next_one_three : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨1#usize, 3#usize⟩ : Range) = ok (some 1#usize, (⟨2#usize, 3#usize⟩ : Range)) :=
  next_small _ _ _ (by decide) rfl

theorem next_two_three : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨2#usize, 3#usize⟩ : Range) = ok (some 2#usize, (⟨3#usize, 3#usize⟩ : Range)) :=
  next_small _ _ _ (by decide) rfl

theorem next_three_three : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨3#usize, 3#usize⟩ : Range) = ok (none, (⟨3#usize, 3#usize⟩ : Range)) := by rfl


def rawCall (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) (i : Fin 3) : Result U64 :=
  row.word (signed32 (coordinate m i)) (wide32 (coordinate phases i).numerator)
    (wide32 (coordinate phases i).denominator)

theorem raw_body_zero (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) (turn : U64) :
    row.raw_phase_word_loop.body m phases (⟨0#usize, 3#usize⟩ : Range) turn = (do
      let word ← rawCall m phases 0
      ok (ControlFlow.cont ((⟨1#usize, 3#usize⟩ : Range), core.num.U64.wrapping_add turn word))) := by
  unfold row.raw_phase_word_loop.body
  rw [next_zero_three, bind_tc_ok]
  change (do
    let coefficient ← Array.index_usize m 0#usize
    let phase ← Array.index_usize phases 0#usize
    let word ← row.word (signed32 coefficient) (wide32 phase.numerator) (wide32 phase.denominator)
    ok (ControlFlow.cont ((⟨1#usize, 3#usize⟩ : Range), core.num.U64.wrapping_add turn word))) = _
  rw [PhaseFrequency.Internal.index_zero, bind_tc_ok,
    PhaseFrequency.Internal.index_zero, bind_tc_ok]
  rfl

theorem raw_body_one (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) (turn : U64) :
    row.raw_phase_word_loop.body m phases (⟨1#usize, 3#usize⟩ : Range) turn = (do
      let word ← rawCall m phases 1
      ok (ControlFlow.cont ((⟨2#usize, 3#usize⟩ : Range), core.num.U64.wrapping_add turn word))) := by
  unfold row.raw_phase_word_loop.body
  rw [next_one_three, bind_tc_ok]
  change (do
    let coefficient ← Array.index_usize m 1#usize
    let phase ← Array.index_usize phases 1#usize
    let word ← row.word (signed32 coefficient) (wide32 phase.numerator) (wide32 phase.denominator)
    ok (ControlFlow.cont ((⟨2#usize, 3#usize⟩ : Range), core.num.U64.wrapping_add turn word))) = _
  rw [PhaseFrequency.Internal.index_one, bind_tc_ok,
    PhaseFrequency.Internal.index_one, bind_tc_ok]
  rfl

theorem raw_body_two (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) (turn : U64) :
    row.raw_phase_word_loop.body m phases (⟨2#usize, 3#usize⟩ : Range) turn = (do
      let word ← rawCall m phases 2
      ok (ControlFlow.cont ((⟨3#usize, 3#usize⟩ : Range), core.num.U64.wrapping_add turn word))) := by
  unfold row.raw_phase_word_loop.body
  rw [next_two_three, bind_tc_ok]
  change (do
    let coefficient ← Array.index_usize m 2#usize
    let phase ← Array.index_usize phases 2#usize
    let word ← row.word (signed32 coefficient) (wide32 phase.numerator) (wide32 phase.denominator)
    ok (ControlFlow.cont ((⟨3#usize, 3#usize⟩ : Range), core.num.U64.wrapping_add turn word))) = _
  rw [PhaseFrequency.Internal.index_two, bind_tc_ok,
    PhaseFrequency.Internal.index_two, bind_tc_ok]
  rfl

theorem raw_body_done (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) (turn : U64) :
    row.raw_phase_word_loop.body m phases (⟨3#usize, 3#usize⟩ : Range) turn = ok (ControlFlow.done turn) := by
  unfold row.raw_phase_word_loop.body
  rw [next_three_three, bind_tc_ok]
  rfl

theorem raw_calls (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize) (w0 w1 w2 : U64)
    (c0 : rawCall m phases 0 = ok w0) (c1 : rawCall m phases 1 = ok w1)
    (c2 : rawCall m phases 2 = ok w2) :
    row.raw_phase_word m phases = ok (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add 0#u64 w0) w1) w2) := by
  unfold row.raw_phase_word row.raw_phase_word_loop
  rw [loop]
  dsimp only
  rw [raw_body_zero, c0, bind_tc_ok]
  dsimp only
  rw [loop]
  dsimp only
  rw [raw_body_one, c1, bind_tc_ok]
  dsimp only
  rw [loop]
  dsimp only
  rw [raw_body_two, c2, bind_tc_ok]
  dsimp only
  rw [loop]
  dsimp only
  rw [raw_body_done]

def axisWord : Axis → Usize
  | .X => 0#usize
  | .Y => 1#usize
  | .Z => 2#usize

def afterAxis : Axis → Usize
  | .X => 1#usize
  | .Y => 2#usize
  | .Z => 3#usize

def offsetWord (a : Axis) (t : Fin 2) : Usize :=
  match a, t.val with
  | .X, 0 => 1#usize
  | .X, _ => 2#usize
  | .Y, 0 => 2#usize
  | .Y, _ => 3#usize
  | .Z, 0 => 3#usize
  | .Z, _ => 4#usize

def tangentWord (a : Axis) (t : Fin 2) : Usize :=
  match a, t.val with
  | .X, 0 => 1#usize
  | .X, _ => 2#usize
  | .Y, 0 => 2#usize
  | .Y, _ => 0#usize
  | .Z, 0 => 0#usize
  | .Z, _ => 1#usize

theorem usize_add (a b out : Usize) (value : out.val = a.val + b.val) : a + b = ok out := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (UScalar.add_spec (x := a) (y := b) (by
    rw [← value]
    scalar_tac))
  have same : result = out := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

theorem usize_rem (a b out : Usize) (nonzero : b.val ≠ 0) (value : out.val = a.val % b.val) :
    a % b = ok out := by
  obtain ⟨result, called, meaning⟩ := spec_imp_exists (UScalar.rem_spec a nonzero)
  have same : result = out := UScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

theorem axis_add (a : Axis) : axisWord a + 1#usize = ok (afterAxis a) := by
  cases a <;> apply usize_add <;> rfl

theorem offset_add (a : Axis) (t : Fin 2) :
    afterAxis a + (if t = 0 then 0#usize else 1#usize) = ok (offsetWord a t) := by
  cases a <;> fin_cases t <;> apply usize_add <;> rfl

theorem offset_zero (a : Axis) : afterAxis a + 0#usize = ok (offsetWord a 0) := by
  cases a <;> apply usize_add <;> rfl

theorem offset_one (a : Axis) : afterAxis a + 1#usize = ok (offsetWord a 1) := by
  cases a <;> apply usize_add <;> rfl

theorem offset_rem (a : Axis) (t : Fin 2) : offsetWord a t % 3#usize = ok (tangentWord a t) := by
  cases a <;> fin_cases t <;> apply usize_rem <;> decide

theorem index_axis (l : PhaseFrequency.Frequencies) (a : Axis) :
    Array.index_usize l (axisWord a) = ok (coordinate l (axisIndex a)) := by
  cases a
  · exact PhaseFrequency.Internal.index_zero l
  · exact PhaseFrequency.Internal.index_one l
  · exact PhaseFrequency.Internal.index_two l

theorem index_tangent (l : PhaseFrequency.Frequencies) (a : Axis) (t : Fin 2) :
    Array.index_usize l (tangentWord a t) = ok (coordinate l (tangent a t)) := by
  cases a <;> fin_cases t
  · exact PhaseFrequency.Internal.index_one l
  · exact PhaseFrequency.Internal.index_two l
  · exact PhaseFrequency.Internal.index_two l
  · exact PhaseFrequency.Internal.index_zero l
  · exact PhaseFrequency.Internal.index_zero l
  · exact PhaseFrequency.Internal.index_one l


theorem next_zero_two : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨0#usize, 2#usize⟩ : Range) = ok (some 0#usize, (⟨1#usize, 2#usize⟩ : Range)) :=
  next_small _ _ _ (by decide) rfl

theorem next_one_two : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨1#usize, 2#usize⟩ : Range) = ok (some 1#usize, (⟨2#usize, 2#usize⟩ : Range)) :=
  next_small _ _ _ (by decide) rfl

theorem next_two_two : core.iter.range.IteratorRange.next core.iter.range.StepUsize
    (⟨2#usize, 2#usize⟩ : Range) = ok (none, (⟨2#usize, 2#usize⟩ : Range)) := by rfl

def planeCall (patch : Patch) (l : PhaseFrequency.Frequencies) : Result U64 :=
  row.word (signed64 (coordinate l (axisIndex patch.axis))) (wide32 patch.plane.numerator)
    (wide32 patch.plane.denominator)

def startCall (a : Axis) (l : PhaseFrequency.Frequencies) (starts : Array Turn 2#usize) (t : Fin 2) : Result U64 :=
  row.word (signed64 (coordinate l (tangent a t))) (wide32 (coordinateTwo starts t).numerator)
    (wide32 (coordinateTwo starts t).denominator)

def spanCall (a : Axis) (l : PhaseFrequency.Frequencies) (spans : Array Span 2#usize) (t : Fin 2) : Result U64 :=
  row.word (signed64 (coordinate l (tangent a t))) (wide32 (coordinateTwo spans t).numerator)
    (doubled (coordinateTwo spans t).denominator)

theorem midpoint_body_zero (a : Axis) (l : PhaseFrequency.Frequencies)
    (starts : Array Turn 2#usize) (spans : Array Span 2#usize) (turn : U64) :
    row.midpoint_word_loop.body l (axisWord a) starts spans (⟨0#usize, 2#usize⟩ : Range) turn = (do
      let first ← startCall a l starts 0
      let second ← spanCall a l spans 0
      ok (ControlFlow.cont ((⟨1#usize, 2#usize⟩ : Range),
        core.num.U64.wrapping_add (core.num.U64.wrapping_add turn first) second))) := by
  unfold row.midpoint_word_loop.body
  rw [next_zero_two, bind_tc_ok]
  change (do
    let firstIndex ← axisWord a + 1#usize
    let offset ← firstIndex + 0#usize
    let index ← offset % 3#usize
    let coefficient ← Array.index_usize l index
    let start ← Array.index_usize starts 0#usize
    let first ← row.word (signed64 coefficient) (wide32 start.numerator) (wide32 start.denominator)
    let span ← Array.index_usize spans 0#usize
    let denominator ← 2#u64 * wide32 span.denominator
    let second ← row.word (signed64 coefficient) (wide32 span.numerator) denominator
    ok (ControlFlow.cont ((⟨1#usize, 2#usize⟩ : Range),
      core.num.U64.wrapping_add (core.num.U64.wrapping_add turn first) second))) = _
  rw [axis_add, bind_tc_ok, offset_zero,
    bind_tc_ok, offset_rem a 0, bind_tc_ok, index_tangent, bind_tc_ok,
    index_two_zero, bind_tc_ok]
  change (do
    let first ← startCall a l starts 0
    let span ← Array.index_usize spans 0#usize
    let denominator ← 2#u64 * wide32 span.denominator
    let second ← row.word (signed64 (coordinate l (tangent a 0))) (wide32 span.numerator) denominator
    ok (ControlFlow.cont ((⟨1#usize, 2#usize⟩ : Range),
      core.num.U64.wrapping_add (core.num.U64.wrapping_add turn first) second))) = _
  rw [index_two_zero]
  simp only [bind_tc_ok, doubling_call]
  rfl

theorem midpoint_body_one (a : Axis) (l : PhaseFrequency.Frequencies)
    (starts : Array Turn 2#usize) (spans : Array Span 2#usize) (turn : U64) :
    row.midpoint_word_loop.body l (axisWord a) starts spans (⟨1#usize, 2#usize⟩ : Range) turn = (do
      let first ← startCall a l starts 1
      let second ← spanCall a l spans 1
      ok (ControlFlow.cont ((⟨2#usize, 2#usize⟩ : Range),
        core.num.U64.wrapping_add (core.num.U64.wrapping_add turn first) second))) := by
  unfold row.midpoint_word_loop.body
  rw [next_one_two, bind_tc_ok]
  change (do
    let firstIndex ← axisWord a + 1#usize
    let offset ← firstIndex + 1#usize
    let index ← offset % 3#usize
    let coefficient ← Array.index_usize l index
    let start ← Array.index_usize starts 1#usize
    let first ← row.word (signed64 coefficient) (wide32 start.numerator) (wide32 start.denominator)
    let span ← Array.index_usize spans 1#usize
    let denominator ← 2#u64 * wide32 span.denominator
    let second ← row.word (signed64 coefficient) (wide32 span.numerator) denominator
    ok (ControlFlow.cont ((⟨2#usize, 2#usize⟩ : Range),
      core.num.U64.wrapping_add (core.num.U64.wrapping_add turn first) second))) = _
  rw [axis_add, bind_tc_ok, offset_one,
    bind_tc_ok, offset_rem a 1, bind_tc_ok, index_tangent, bind_tc_ok,
    index_two_one, bind_tc_ok]
  change (do
    let first ← startCall a l starts 1
    let span ← Array.index_usize spans 1#usize
    let denominator ← 2#u64 * wide32 span.denominator
    let second ← row.word (signed64 (coordinate l (tangent a 1))) (wide32 span.numerator) denominator
    ok (ControlFlow.cont ((⟨2#usize, 2#usize⟩ : Range),
      core.num.U64.wrapping_add (core.num.U64.wrapping_add turn first) second))) = _
  rw [index_two_one]
  simp only [bind_tc_ok, doubling_call]
  rfl

theorem midpoint_body_done (a : Axis) (l : PhaseFrequency.Frequencies)
    (starts : Array Turn 2#usize) (spans : Array Span 2#usize) (turn : U64) :
    row.midpoint_word_loop.body l (axisWord a) starts spans (⟨2#usize, 2#usize⟩ : Range) turn =
      ok (ControlFlow.done turn) := by
  unfold row.midpoint_word_loop.body
  rw [next_two_two, bind_tc_ok]
  rfl

theorem midpoint_calls (patch : Patch) (l : PhaseFrequency.Frequencies) (p s0 h0 s1 h1 : U64)
    (cp : planeCall patch l = ok p) (cs0 : startCall patch.axis l patch.starts 0 = ok s0)
    (ch0 : spanCall patch.axis l patch.spans 0 = ok h0)
    (cs1 : startCall patch.axis l patch.starts 1 = ok s1)
    (ch1 : spanCall patch.axis l patch.spans 1 = ok h1) :
    row.midpoint_word patch l = ok (core.num.U64.wrapping_add
      (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add p s0) h0) s1) h1) := by
  have axisCall : cartesian.grid3.Axis3.index patch.axis = ok (axisWord patch.axis) := by
    cases patch.axis <;> rfl
  unfold row.midpoint_word
  simp only [cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.axis,
    cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.plane,
    cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.starts,
    cartesian.stokes3.stress.patch.geometry.PeriodicPatch3.spans, bind_tc_ok, axisCall]
  rw [index_axis, bind_tc_ok]
  change (do
    let p ← planeCall patch l
    row.midpoint_word_loop (⟨0#usize, 2#usize⟩ : Range) l (axisWord patch.axis)
      patch.starts patch.spans p) = _
  rw [cp, bind_tc_ok]
  unfold row.midpoint_word_loop
  rw [loop]
  dsimp only
  rw [midpoint_body_zero, cs0, bind_tc_ok, ch0, bind_tc_ok]
  dsimp only
  rw [loop]
  dsimp only
  rw [midpoint_body_one, cs1, bind_tc_ok, ch1, bind_tc_ok]
  dsimp only
  rw [loop]
  dsimp only
  rw [midpoint_body_done]

end Internal

private theorem turn_piece32 (k : I32) (t : Turn) (positive : 0 < t.denominator.val) :
    ∃ word, row.word (Internal.signed32 k) (Internal.wide32 t.numerator)
      (Internal.wide32 t.denominator) = ok word ∧
      Lifted ((k.val : ℚ) * turnValue t) word (1 / (2^64 : ℚ)) := by
  obtain ⟨word, called, meaning⟩ := PhaseWord.word_lift (Internal.signed32 k)
    (Internal.wide32 t.numerator) (Internal.wide32 t.denominator)
    (by simpa only [Internal.wide32, core.convert.num.FromU64U32.from_val_eq] using positive)
  refine ⟨word, called, ?_⟩
  simpa only [Lifted, target, turnValue, Internal.signed32, Internal.wide32,
    core.convert.num.FromI128I32.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
    mul_div_assoc] using meaning

private theorem turn_piece64 (k : I64) (t : Turn) (positive : 0 < t.denominator.val) :
    ∃ word, row.word (Internal.signed64 k) (Internal.wide32 t.numerator)
      (Internal.wide32 t.denominator) = ok word ∧
      Lifted ((k.val : ℚ) * turnValue t) word (1 / (2^64 : ℚ)) := by
  obtain ⟨word, called, meaning⟩ := PhaseWord.word_lift (Internal.signed64 k)
    (Internal.wide32 t.numerator) (Internal.wide32 t.denominator)
    (by simpa only [Internal.wide32, core.convert.num.FromU64U32.from_val_eq] using positive)
  refine ⟨word, called, ?_⟩
  simpa only [Lifted, target, turnValue, Internal.signed64, Internal.wide32,
    core.convert.num.FromI128I64.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
    mul_div_assoc] using meaning

private theorem span_piece64 (k : I64) (t : Span) (positive : 0 < t.denominator.val) :
    ∃ word, row.word (Internal.signed64 k) (Internal.wide32 t.numerator)
      (Internal.doubled t.denominator) = ok word ∧
      Lifted ((k.val : ℚ) * halfSpan t) word (1 / (2^64 : ℚ)) := by
  obtain ⟨word, called, meaning⟩ := PhaseWord.word_lift (Internal.signed64 k)
    (Internal.wide32 t.numerator) (Internal.doubled t.denominator)
    (by rw [Internal.doubled_value]; omega)
  refine ⟨word, called, ?_⟩
  simpa only [Lifted, target, halfSpan, Internal.signed64, Internal.wide32,
    core.convert.num.FromI128I64.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
    Internal.doubled_value, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using meaning

theorem raw_returns (m : PhaseFrequency.Modes) (phases : Array Turn 3#usize)
    (positive : PositivePhases phases) :
    ∃ word, row.raw_phase_word m phases = ok word ∧
      Lifted (inputTurns m phases) word (3 / (2^64 : ℚ)) := by
  obtain ⟨w0, c0, e0⟩ := turn_piece32 (coordinate m 0) (coordinate phases 0) (positive 0)
  obtain ⟨w1, c1, e1⟩ := turn_piece32 (coordinate m 1) (coordinate phases 1) (positive 1)
  obtain ⟨w2, c2, e2⟩ := turn_piece32 (coordinate m 2) (coordinate phases 2) (positive 2)
  have zero : core.num.U64.wrapping_add 0#u64 w0 = w0 := by
    apply UScalar.eq_of_val_eq
    simp only [core.num.U64.wrapping_add_val_eq]
    change (0 + w0.val) % UScalar.size .U64 = w0.val
    simpa only [zero_add, UScalar.size] using Nat.mod_eq_of_lt w0.hmax
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add w0 w1) w2, ?_, ?_⟩
  · simpa only [zero] using Internal.raw_calls m phases w0 w1 w2 c0 c1 c2
  · have combined := add_lifted _ _ _ _ _ _ (add_lifted _ _ _ _ _ _ e0 e1) e2
    have budget : 1 / (2^64 : ℚ) + 1 / (2^64 : ℚ) + 1 / (2^64 : ℚ) = 3 / (2^64 : ℚ) := by ring
    rw [budget] at combined
    simpa only [inputTurns, Fin.sum_univ_three] using combined

theorem midpoint_returns (patch : Patch) (l : PhaseFrequency.Frequencies)
    (positive : PositivePatch patch) :
    ∃ word, row.midpoint_word patch l = ok word ∧
      Lifted (midpointTurns patch l) word (5 / (2^64 : ℚ)) := by
  obtain ⟨p, cp, ep⟩ := turn_piece64 (coordinate l (axisIndex patch.axis)) patch.plane positive.1
  obtain ⟨s0, cs0, es0⟩ := turn_piece64 (coordinate l (tangent patch.axis 0))
    (coordinateTwo patch.starts 0) (positive.2.1 0)
  obtain ⟨h0, ch0, eh0⟩ := span_piece64 (coordinate l (tangent patch.axis 0))
    (coordinateTwo patch.spans 0) (positive.2.2 0)
  obtain ⟨s1, cs1, es1⟩ := turn_piece64 (coordinate l (tangent patch.axis 1))
    (coordinateTwo patch.starts 1) (positive.2.1 1)
  obtain ⟨h1, ch1, eh1⟩ := span_piece64 (coordinate l (tangent patch.axis 1))
    (coordinateTwo patch.spans 1) (positive.2.2 1)
  let word := core.num.U64.wrapping_add
    (core.num.U64.wrapping_add (core.num.U64.wrapping_add (core.num.U64.wrapping_add p s0) h0) s1) h1
  refine ⟨word, Internal.midpoint_calls patch l p s0 h0 s1 h1 cp cs0 ch0 cs1 ch1, ?_⟩
  have combined := add_lifted _ _ _ _ _ _
    (add_lifted _ _ _ _ _ _ (add_lifted _ _ _ _ _ _ (add_lifted _ _ _ _ _ _ ep es0) eh0) es1) eh1
  have budget : 1 / (2^64 : ℚ) + 1 / (2^64 : ℚ) + 1 / (2^64 : ℚ) +
      1 / (2^64 : ℚ) + 1 / (2^64 : ℚ) = 5 / (2^64 : ℚ) := by ring
  rw [budget] at combined
  convert combined using 1
  unfold midpointTurns
  ring

theorem frame_turn_returns (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies) (phase : Phase)
    (phasesPositive : PositivePhases phase.input_phases) (patchPositive : PositivePatch phase.patch) :
    ∃ word, row.frame_turn m l phase = ok word ∧
      Lifted (originalTurns m l phase) word (8 / (2^64 : ℚ)) := by
  obtain ⟨raw, rawCall, rawError⟩ := raw_returns m phase.input_phases phasesPositive
  obtain ⟨midpoint, midpointCall, midpointError⟩ := midpoint_returns phase.patch l patchPositive
  refine ⟨core.num.U64.wrapping_add raw midpoint, ?_, ?_⟩
  · simp only [row.frame_turn, rawCall, midpointCall, bind_tc_ok]
  · have combined := add_lifted _ _ _ _ _ _ rawError midpointError
    have budget : 3 / (2^64 : ℚ) + 5 / (2^64 : ℚ) = 8 / (2^64 : ℚ) := by ring
    simpa only [budget, originalTurns] using combined

theorem frame_turn_successful (m : PhaseFrequency.Modes) (l : PhaseFrequency.Frequencies)
    (phase : Phase) (word : U64) (phasesPositive : PositivePhases phase.input_phases)
    (patchPositive : PositivePatch phase.patch) (called : row.frame_turn m l phase = ok word) :
    Lifted (originalTurns m l phase) word (8 / (2^64 : ℚ)) := by
  obtain ⟨out, outCall, meaning⟩ := frame_turn_returns m l phase phasesPositive patchPositive
  have same : out = word := Result.ok.inj (outCall.symm.trans called)
  simpa only [same] using meaning

end Navier.Stokes3FrameInitCapture.PhaseTurn

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurn.wrapping_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurn.wrapping_carry

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurn.add_lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurn.add_lifted

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurn.raw_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurn.raw_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurn.midpoint_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurn.midpoint_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurn.frame_turn_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurn.frame_turn_returns

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurn.frame_turn_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurn.frame_turn_successful
