import Navier.ExactSumCapture.FaceWork
import Navier.StaggeredCapture.Driving

/-! Build the force, thermal and drag inputs of `push_exact` from
binary64 words. Negative factors are exact sign changes, never rounded
differences. Faces may have different numbers of overlapping drags. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

namespace Worker

open Navier.SourceProofs.Word (fraction)
open Navier.StaggeredCapture (lift difference)

def negated (x : U64) : U64 :=
  let v := if x.val < 2^63 then x.val + 2^63 else x.val - 2^63
  UScalar.ofNatCore v (by
    have h := digit_lt x
    change x.val < 2^64 at h
    change v < 2^64
    dsimp only [v]
    split <;> omega)

theorem negated_spec (x : U64) :
    exponent (negated x) = exponent x ∧ realValue (negated x) = -realValue x := by
  have h : (negated x).val = if x.val < 2^63 then x.val + 2^63 else x.val - 2^63 :=
    UScalar.ofNatCore_val_eq _
  have size : x.val < 2^64 := digit_lt x
  have e : exponent (negated x) = exponent x := by
    rw [exponent, exponent, h]
    split <;> omega
  have f : fraction (negated x) = fraction x := by
    rw [fraction, fraction, h]
    split <;> omega
  have m : Navier.SourceProofs.Word.magnitude (negated x) = Navier.SourceProofs.Word.magnitude x := by
    simp only [Navier.SourceProofs.Word.magnitude, f, e]
  have neg : signedWord (negated x) = -signedWord x := by
    rw [signedWord, signedWord, m, h]
    split_ifs <;> omega
  refine ⟨e, ?_⟩
  rw [← units_real, ← units_real, units, units, neg, neg_mul, Int.cast_neg, neg_div]

namespace Face

/-- Uniform drive, sample and (possibly zero) spatial reference. -/
def force (drive field offset : U64) : Face :=
  entries [.word drive, .word field, .word (negated offset)]

def thermal (b lo hi : U64) (neutral : Option U64) : Face :=
  entries ([.pair b lo .Half, .pair b hi .Half] ++
    neutral.toList.map (fun z => .pair (negated b) z .Full))

def drag (u : U64) (holds : List (U64 × U64)) : Face :=
  entries (holds.flatMap fun (k, v) => [.pair k v .Full, .pair k (negated u) .Full])

theorem force_eq (d f z : U64) : (force d f z).acceleration =
    realValue d + realValue f - realValue z := by
  simp only [force, acceleration, score, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Entry.real, (negated_spec z).2]
  ring

theorem thermal_eq (b lo hi : U64) (reference : Option U64) :
    (thermal b lo hi reference).acceleration =
      Navier.StaggeredCapture.lift (realValue b) (realValue lo) (realValue hi)
        ((reference.map realValue).getD 0) := by
  cases reference <;>
    simp [thermal, acceleration, score, Entry.real, Contribution.real, discount,
      (negated_spec b).2, Navier.StaggeredCapture.lift] <;> ring

theorem drag_eq (u : U64) (holds : List (U64 × U64)) :
    (drag u holds).acceleration =
      (holds.map fun (k,v) => difference (realValue k) (realValue u) (realValue v)).sum := by
  induction holds with
  | nil => simp [drag, acceleration, score]
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [drag, acceleration, score, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Entry.real, Contribution.real,
      discount, (negated_spec u).2, difference] at ih ⊢
    rw [ih]
    ring


theorem force_ready {d f z : U64} (hd : exponent d < 2047) (hf : exponent f < 2047)
    (hz : exponent z < 2047) : (force d f z).finite ∧ (force d f z).size = 3 := by
  simp [force, finite, size, Finite, Entry.finite, (negated_spec z).1, hd, hf, hz]

theorem thermal_ready {b lo hi : U64} {reference : Option U64} (hb : exponent b < 2047)
    (hl : exponent lo < 2047) (hh : exponent hi < 2047) (hz : ∀ z ∈ reference, exponent z < 2047) :
    (thermal b lo hi reference).finite ∧ (thermal b lo hi reference).size ≤ 3 := by
  cases reference <;>
    simp [thermal, finite, size, Finite, Entry.finite, Contribution.finite,
      (negated_spec b).1, hb, hl, hh] at hz ⊢
  exact hz

theorem drag_ready {u : U64} (hu : exponent u < 2047) (holds : List (U64 × U64))
    (hf : ∀ p ∈ holds, exponent p.1 < 2047 ∧ exponent p.2 < 2047) :
    (drag u holds).finite ∧ (drag u holds).size = 2 * holds.length := by
  induction holds with
  | nil => simp [drag, finite, size, Finite]
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    have head := hf (k, v) (by simp)
    obtain ⟨tail, num⟩ := ih (fun x h => hf x (by simp [h]))
    simp only [drag, finite, size, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at tail num ⊢
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact head
        · exact ⟨head.1, by rw [(negated_spec u).1]; exact hu⟩
      · exact tail x h
    · omega

end Face
end Worker
end
/-- info: 'Navier.ExactSumCapture.Worker.negated_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.negated_spec

/-- info: 'Navier.ExactSumCapture.Worker.Face.force_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.force_eq

/-- info: 'Navier.ExactSumCapture.Worker.Face.thermal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.thermal_eq

/-- info: 'Navier.ExactSumCapture.Worker.Face.drag_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.drag_eq

/-- info: 'Navier.ExactSumCapture.Worker.Face.force_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.force_ready

/-- info: 'Navier.ExactSumCapture.Worker.Face.thermal_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.thermal_ready

/-- info: 'Navier.ExactSumCapture.Worker.Face.drag_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.Face.drag_ready

end Navier.ExactSumCapture
