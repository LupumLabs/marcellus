import Navier.StepEnvelopeCapture.Spatial.PeakWord
import Navier.RK3Capture.GroupSamples
import Navier.ExactSumCapture.Extrema

/-! The spatial peak scan appends operands to one accumulator.
The step merges the same terms from separate work ledgers. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Correct signedBy value_eq)
open Navier.SourceProofs

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.RK3Capture.Weighted (Sample)
open Navier.StaggeredCapture (difference)
open Worker (Entry Face negated score)

namespace Push

inductive Mode where
  | periodic (drive : Sample)
  | walled (skipUniform : Bool)

structure Heat where
  coefficient : Sample
  below : Sample
  above : Sample
  neutral : Sample

structure Input where
  field : Sample
  speed : Sample
  active : Option Heat
  holds : List (Sample × Sample)
  count : holds.length < 2^61

def body (mode : Mode) (f : Sample) : ℝ :=
  match mode with
  | .periodic d => d.value + f.value
  | .walled skip => if skip then 0 else f.value

def head (mode : Mode) (scan : Bool) (f : Sample) : List Entry :=
  match mode with
  | .periodic d =>
    if scan then (if d.value = 0 then [] else [.word d.bits]) ++ [.word f.bits]
    else [.word d.bits, .word f.bits, .word (negated 0#u64)]
  | .walled skip => if skip then [] else [.word f.bits]

theorem head_spec (mode : Mode) (scan : Bool) (f : Sample) :
    Worker.Finite (head mode scan f) ∧ (head mode scan f).length ≤ 3 ∧
      score (head mode scan f) = body mode f := by
  have hf := f.finite
  cases mode with
  | periodic d =>
    have hd := d.finite
    have hz : Word.exponent 0#u64 < 2047 := by decide
    cases scan <;> by_cases zero : realValue d.bits = 0 <;>
      simp [head, body, Worker.Finite, Entry.finite, score, Entry.real,
        (Worker.negated_spec _).1, (Worker.negated_spec _).2, Saturation.zero_value,
        hf, hd, hz, zero, Sample.value]
  | walled skip =>
    cases skip <;> simp [head, body, Worker.Finite, Entry.finite, score, Entry.real, hf, Sample.value]

def reference (mode : Mode) (scan : Bool) (h : Heat) : Option U64 :=
  match mode with
  | .periodic _ => if scan then some 0#u64 else none
  | .walled _ => some h.neutral.bits

def heatTerms (mode : Mode) (scan : Bool) : Option Heat → List Entry
  | none => []
  | some h =>
    let b := h.coefficient.bits
    [.pair b h.below.bits .Half, .pair b h.above.bits .Half] ++
      (reference mode scan h).toList.map (fun z => .pair (negated b) z .Full)

def liftValue (mode : Mode) : Option Heat → ℝ
  | none => 0
  | some h => Navier.StaggeredCapture.lift h.coefficient.value h.below.value h.above.value
      (match mode with | .periodic _ => 0 | .walled _ => h.neutral.value)

theorem heat_spec (mode : Mode) (scan : Bool) (active : Option Heat) :
    Worker.Finite (heatTerms mode scan active) ∧ (heatTerms mode scan active).length ≤ 3 ∧
      score (heatTerms mode scan active) = liftValue mode active := by
  cases active with
  | none => simp [heatTerms, Worker.Finite, score, liftValue]
  | some h =>
    have finite : ∀ z ∈ reference mode scan h, Word.exponent z < 2047 := by
      cases mode <;> cases scan <;> simp [reference, h.neutral.finite]
      decide
    obtain ⟨ok, count⟩ := Face.thermal_ready h.coefficient.finite
      h.below.finite h.above.finite finite
    refine ⟨ok, count, ?_⟩
    change (Face.thermal _ _ _ (reference mode scan h)).acceleration = _
    rw [Face.thermal_eq, liftValue.eq_def]
    cases mode <;> cases scan <;> simp [reference, Saturation.zero_value, Sample.value]

namespace Input

variable (p : Input) (mode : Mode)

def pulls := p.holds.map fun pair => (pair.1.bits, pair.2.bits)

def dragTerms : List Entry := p.pulls.flatMap fun pair =>
  [.pair pair.1 pair.2 .Full, .pair pair.1 (negated p.speed.bits) .Full]

def drag : ℝ :=
  (p.pulls.map fun (k, target) => difference (realValue k) p.speed.value (realValue target)).sum

theorem drag_spec :
    Worker.Finite p.dragTerms ∧ p.dragTerms.length = 2 * p.holds.length ∧
      score p.dragTerms = p.drag := by
  have finite : ∀ pair ∈ p.pulls,
      Word.exponent pair.1 < 2047 ∧ Word.exponent pair.2 < 2047 := by
    intro pair hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨q.1.finite, q.2.finite⟩
  obtain ⟨valid, count⟩ := Face.drag_ready p.speed.finite p.pulls finite
  rw [show p.pulls.length = p.holds.length by simp [pulls]] at count
  exact ⟨valid, count, Face.drag_eq _ _⟩

def push : ℝ := body mode p.field + liftValue mode p.active + p.drag

def scanned : Face :=
  .entries (head mode true p.field ++ heatTerms mode true p.active ++ p.dragTerms)

def applied : Face :=
  let base := Face.entries (head mode false p.field)
  let start := match mode with
    | .periodic _ => (Face.entries []).merge base false
    | .walled _ => base
  let terms := match p.active with
    | none => start
    | some _ => start.merge (.entries (heatTerms mode false p.active)) false
  terms.merge (.entries p.dragTerms) false

def Ready (x : ℝ) (f : Face) : Prop :=
  f.finite ∧ f.size < 2^63 ∧ f.acceleration = x

theorem scan_ready : Ready (p.push mode) (p.scanned mode) := by
  obtain ⟨ha, na, va⟩ := head_spec mode true p.field
  obtain ⟨hb, nb, vb⟩ := heat_spec mode true p.active
  obtain ⟨hc, nc, vc⟩ := p.drag_spec
  have concat {xs ys : List Entry} (a : Worker.Finite xs) (b : Worker.Finite ys) :
      Worker.Finite (xs ++ ys) := by
    intro t h
    exact (List.mem_append.mp h).elim (a t) (b t)
  refine ⟨concat (concat ha hb) hc, ?_, ?_⟩
  · simp only [scanned, Face.size, List.length_append]
    have := p.count
    omega
  · simp only [scanned, Face.acceleration, push]
    simp only [score, List.map_append, List.sum_append] at va vb vc ⊢
    rw [va, vb, vc]

theorem apply_ready : Ready (p.push mode) (p.applied mode) := by
  obtain ⟨ha, na, va⟩ := head_spec mode false p.field
  obtain ⟨hb, nb, vb⟩ := heat_spec mode false p.active
  obtain ⟨hc, nc, vc⟩ := p.drag_spec
  have bound := p.count
  have empty : Worker.Finite [] := by simp [Worker.Finite]
  have score_nil : score [] = 0 := by simp [score]
  have noHeat (m : Mode) : liftValue m none = 0 := rfl
  cases mode <;> cases e : p.active <;>
    simp only [e, Ready, applied, Face.finite, Face.size, Face.acceleration, push,
      direction, Bool.false_eq_true, if_false, Int.cast_one, one_mul, List.length_nil] at * <;>
    simp only [ha, hb, hc, empty, true_and, va, vb, vc, score_nil, noHeat, add_zero, zero_add, and_true] <;>
    omega

end Input
end Push

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.head_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.head_spec

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.heat_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.heat_spec

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.Input.scan_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.Input.scan_ready

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.Input.apply_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.Input.apply_ready

end
end Navier.StepEnvelopeCapture.Spatial
