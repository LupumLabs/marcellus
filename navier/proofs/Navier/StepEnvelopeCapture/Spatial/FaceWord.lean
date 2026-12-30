import Navier.StepEnvelopeCapture.Spatial.Inputs

/-! Exact peak and step arithmetic agree across periodic and walled
branches. The common offset may itself exceed the binary64 range. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Correct signedBy value_eq)
open Navier.SourceProofs

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Worker (Acc Good Prepared Represents)
open Extrema (zero)
open NavierExactSumCapture

namespace Push

def Small (r : Acc) : Prop := ∃ n < 2^63, Prepared r n

theorem Small.good {r : Acc} (h : Small r) : Good r := by
  obtain ⟨_, _, p⟩ := h
  exact p.good

theorem small_zero : Small zero := by
  refine ⟨0, by decide, initial, ?_, ?_⟩ <;>
    simp [Worker.integer, zero, empty_value initial.1]

theorem Input.Ready.result {x : ℝ} {f : Worker.Face} (h : Input.Ready x f) :
    ∃ r, f.run = ok r ∧ Small r ∧ Extrema.value r = x := by
  obtain ⟨finite, size, eq⟩ := h
  obtain ⟨r, call, prepared, repr⟩ := spec_imp_exists
    (f.prepare_spec finite (size.trans (by decide)))
  exact ⟨r, call, ⟨_, size, prepared⟩, repr.trans eq⟩

theorem Input.agree (p : Input) (m : Mode) :
    ∃ r, (p.scanned m).run = ok r ∧ (p.applied m).run = ok r ∧
      Small r ∧ Extrema.value r = p.push m := by
  obtain ⟨r, scan, small, eq⟩ := (p.scan_ready m).result
  obtain ⟨a, call, ok, repr⟩ := (p.apply_ready m).result
  rw [Extrema.eq ok.good small.good (repr.trans eq.symm)] at call
  exact ⟨_, scan, call, small, eq⟩

/-- The peak scan subtracts zero even on a periodic axis. -/
def shifted (x z : Acc) : Result Acc :=
  kulisch.merge x.2 x.1 z.2 z.1 true

theorem subtraction {x z : Acc} (hx : Small x) (hz : Small z) :
    Represents (shifted x z) (Extrema.value x - Extrema.value z) := by
  obtain ⟨m, a, left⟩ := hx
  obtain ⟨n, b, right⟩ := hz
  obtain ⟨r, call, prepared, eq⟩ :=
    spec_imp_exists (Worker.combine left right (by omega) true)
  rw [Worker.Represents, shifted, call, spec_ok]
  refine ⟨prepared.good, ?_⟩
  simp only [eq, direction, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul, Extrema.value,
    add_div, neg_div, sub_eq_add_neg]

def written (p : Input) (mode : Mode) (offset : Acc) : Result Acc := do
  let r ← (p.applied mode).run
  match mode with
  | .periodic _ => ok r
  | .walled _ => shifted r offset

def Compatible (mode : Mode) (z : Acc) : Prop :=
  match mode with
  | .periodic _ => z = zero
  | .walled _ => Small z

theorem Compatible.small {mode : Mode} {z : Acc} (h : Compatible mode z) : Small z := by
  cases mode with
  | walled _ => exact h
  | periodic _ => rw [Compatible] at h; rw [h]; exact small_zero

theorem written_spec (p : Input) (mode : Mode) (z : Acc) (offset : Compatible mode z) :
    Represents (written p mode z) (p.push mode - Extrema.value z) := by
  obtain ⟨r, _, call, small, eq⟩ := p.agree mode
  rw [written, call, bind_tc_ok, ← eq]
  cases mode with
  | walled _ => exact subtraction small offset
  | periodic _ =>
    rw [Compatible] at offset
    simp only [offset, Extrema.value_zero, sub_zero, Worker.Represents, spec_ok]
    exact ⟨small.good, rfl⟩

theorem endpoint {x z : Acc} (hx : Small x) (hz : Small z) :
    let y := Extrema.value x - Extrema.value z
    ∃ w, Correct y (decide (y < 0)) w ∧
      ∀ scratch, report (shifted x z) scratch = ok w := by
  obtain ⟨r, call, good, eq⟩ := spec_imp_exists (subtraction hx hz)
  obtain ⟨w, correct, both⟩ := same_total call call good eq
  exact ⟨w, correct, fun s => (both s).1⟩

/-- The word written by `push_exact`, the one observed for work and
the corresponding endpoint conversion all use the same rounding. -/
theorem same_word (p : Input) (mode : Mode) {x z : Acc}
    (scan : (p.scanned mode).run = ok x) (offset : Compatible mode z) :
    let y := p.push mode - Extrema.value z
    ∃ w, Correct y (decide (y < 0)) w ∧
      ∀ scratch, report (written p mode z) scratch = ok w ∧
        report (shifted x z) scratch = ok w := by
  obtain ⟨r, call, _, small, eq⟩ := p.agree mode
  obtain rfl := Result.ok.inj (call.symm.trans scan)
  have second := subtraction small offset.small
  rw [eq] at second
  obtain ⟨acc, left, right, good, repr⟩ := (written_spec p mode z offset).agree second
  exact same_total left right good repr

end Push

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.Input.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.Input.agree

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.subtraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.subtraction

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.written_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.written_spec

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.same_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.same_word

end
end Navier.StepEnvelopeCapture.Spatial
