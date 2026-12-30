import Navier.StepEnvelopeCapture.Spatial.FaceWord

/-! An axis scan certifies the actual endpoint word and every
finite face it covers, including exact cancellation and signed underflow. -/

namespace Navier.StepEnvelopeCapture.Spatial

open Aeneas Aeneas.Std Result WP
open Navier.ExactSumCapture
open Navier.ExactRoundCapture (Correct signedBy value_eq)
open Navier.SourceProofs

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Worker (Acc)
open Extrema (Scan zero)

namespace Push

def endpoints (b : Extrema.Band) : Acc × Acc := b.getD (zero, zero)

def common : Mode → Extrema.Band → Result Acc
  | .periodic _, _ => ok zero
  | .walled _, b => Extrema.offset b

def read (b : Extrema.Band) (z : Acc) (scratch : Storage) : Result U64 := do
  let l ← report (shifted (endpoints b).1 z) scratch
  let h ← report (shifted (endpoints b).2 z) scratch
  ok (Saturation.peak l h)

variable (mode : Mode) (scan : Scan)

/-- The captured arithmetic supplies the values. Grid traversal and
selection of the right scalar samples and drag entries are inputs. -/
def FromFaces : Prop :=
  ∀ x ∈ scan.samples, ∃ p : Input, (p.scanned mode).run = ok x

def Visited (p : Input) : Prop :=
  ∃ x ∈ scan.samples, (p.scanned mode).run = ok x

variable {mode scan} in
theorem FromFaces.small (h : FromFaces mode scan) {x : Acc} (hx : x ∈ scan.samples) :
    Small x := by
  obtain ⟨p, hp⟩ := h x hx
  obtain ⟨r, eq, _, bound, _⟩ := p.agree mode
  rwa [Result.ok.inj (eq.symm.trans hp)] at bound

theorem witnesses (h : FromFaces mode scan) :
    ∃ b, scan.run = ok b ∧ Small (endpoints b).1 ∧ Small (endpoints b).2 ∧
      ∀ x ∈ scan.samples, Extrema.value (endpoints b).1 ≤ Extrema.value x ∧
        Extrema.value x ≤ Extrema.value (endpoints b).2 := by
  obtain ⟨b, run, selects⟩ := spec_imp_exists (scan.bounds (fun _ hx => (h.small hx).good))
  refine ⟨b, run, ?_⟩
  rcases b with _ | ⟨lo, hi⟩
  · have empty : scan.samples = [] := selects
    exact ⟨small_zero, small_zero, by simp [empty]⟩
  · exact ⟨h.small selects.1, h.small selects.2.1, selects.2.2⟩

theorem choose (b : Extrema.Band) (left : Small (endpoints b).1)
    (right : Small (endpoints b).2) :
    ∃ z, common mode b = ok z ∧ Compatible mode z := by
  cases mode with
  | periodic _ => exact ⟨_, rfl, rfl⟩
  | walled skip =>
    rcases b with _ | ⟨lo, hi⟩
    · exact ⟨zero, rfl, small_zero⟩
    · change Small lo at left
      change Small hi at right
      rw [common, Extrema.common _ _ left.good right.good]
      split
      · exact ⟨_, rfl, left⟩
      · split
        · exact ⟨_, rfl, right⟩
        · exact ⟨_, rfl, small_zero⟩

structure Observed (z : Acc) (p : Input) (measurement : Applied) (w : U64) : Prop where
  correct : Correct (p.push mode - Extrema.value z)
    (decide (p.push mode - Extrema.value z < 0)) w
  written : ∀ scratch, report (Push.written p mode z) scratch = ok w
  bound : Word.exponent w < 2047 → |realValue w| ≤ measurement.sample.value

/-- The hydrostatic and stability scans may have different merge trees.
The step never substitutes the saturated endpoint for an overflowing face. -/
theorem peak (other : Scan) (h : FromFaces mode scan) (perm : scan.samples.Perm other.samples) :
    ∃ b z code, ∃ measurement : Applied,
      scan.run = ok b ∧ other.run = ok b ∧ common mode b = ok z ∧
      (∀ scratch, read b z scratch = ok code) ∧ decode code = ok measurement.reported.stored ∧
      measurement.low = Extrema.value (endpoints b).1 ∧
      measurement.high = Extrema.value (endpoints b).2 ∧
      measurement.offset = Extrema.value z ∧ measurement.rounding = Saturation.rounding ∧
      ∀ p : Input, Visited mode scan p → ∃ word, Observed mode z p measurement word := by
  obtain ⟨b, first, left, right, contains⟩ := witnesses mode scan h
  have second := (scan.agreement other (fun _ hx => (h.small hx).good) perm).symm.trans first
  obtain ⟨z, projection, compatible⟩ := choose mode b left right
  obtain ⟨l, lo, low⟩ := endpoint left compatible.small
  obtain ⟨u, hi, high⟩ := endpoint right compatible.small
  obtain ⟨m, ml, mh, mz, rounding, call, cover⟩ := Saturation.measurement _ _ _ lo hi
  refine ⟨b, z, Saturation.peak l u, m, first, second, projection, ?_, call, ml, mh, mz,
    rounding, ?_⟩
  · intro scratch
    simp only [read, low, high, bind_tc_ok]
  · rintro p ⟨x, hx, scanned⟩
    obtain ⟨word, exactWord, runs⟩ := same_word p mode scanned compatible
    obtain ⟨r, eq, _, _, value⟩ := p.agree mode
    rw [Result.ok.inj (eq.symm.trans scanned)] at value
    obtain ⟨a, d⟩ := contains x hx
    rw [value] at a d
    exact ⟨word, exactWord, fun s => (runs s).1, cover _ _ a d exactWord⟩

end Push

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.witnesses

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.choose

/-- info: 'Navier.StepEnvelopeCapture.Spatial.Push.peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Push.peak

end
end Navier.StepEnvelopeCapture.Spatial
