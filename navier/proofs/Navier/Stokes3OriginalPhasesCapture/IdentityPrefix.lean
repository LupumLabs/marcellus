import Navier.Stokes3OriginalPhasesCapture.Turns

/-! The length-prefixed part of the `ProblemId` encoding through the three sine modes. -/

namespace Navier.Stokes3OriginalPhasesCapture

open Aeneas Aeneas.Std
open Navier.FreeSurfaceResponseResidualSource.ClockWordTransport (readAt)
open NavierStokes3PatchWeightCapture.cartesian.stokes3.stress.patch (RationalTurn3)

set_option autoImplicit false

/-- Each natural here is the decoded value of one stored byte. -/
abbrev Bytes := List Nat

def prefixed (digits : Bytes) : Bytes := digits.length / 256 :: digits.length % 256 :: digits

def bigEndianValue (digits : Bytes) : Nat := digits.foldl (fun n byte => 256 * n + byte) 0

structure RationalCode where
  sign : Nat
  numerator : Bytes
  denominator : Bytes

def RationalCode.bytes (r : RationalCode) : Bytes :=
  r.sign :: (prefixed r.numerator ++ prefixed r.denominator)

private def rationals (values : List RationalCode) : Bytes := values.flatMap RationalCode.bytes

private theorem prefixed_inj {a b left right : Bytes}
    (same : prefixed a ++ left = prefixed b ++ right) : a = b ∧ left = right := by
  simp only [prefixed, List.cons_append, List.cons.injEq] at same
  obtain ⟨hi, lo, rest⟩ := same
  have length : a.length = b.length := by
    rw [← Nat.mod_add_div a.length 256, ← Nat.mod_add_div b.length 256, hi, lo]
  exact List.append_inj rest length

private theorem rational_inj {a b : RationalCode} {left right : Bytes}
    (same : a.bytes ++ left = b.bytes ++ right) : a = b ∧ left = right := by
  simp only [RationalCode.bytes, List.cons_append, List.cons.injEq, List.append_assoc] at same
  obtain ⟨ns, rest⟩ := prefixed_inj same.2
  obtain ⟨ds, tails⟩ := prefixed_inj rest
  exact ⟨by cases a; cases b; simp_all, tails⟩

private theorem rational_prefix {a b : List RationalCode} {left right : Bytes}
    (counts : a.length = b.length)
    (same : rationals a ++ left = rationals b ++ right) : left = right := by
  induction a generalizing b with
  | nil =>
    have empty := List.length_eq_zero_iff.mp counts.symm
    subst b
    exact same
  | cons r rest ih =>
    cases b with
    | nil => simp at counts
    | cons s tail =>
      have pair : r.bytes ++ (rationals rest ++ left) = s.bytes ++ (rationals tail ++ right) := by
        simpa only [rationals, List.flatMap_cons, List.append_assoc] using same
      exact ih (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using counts) (rational_inj pair).2

/-- `problem::encode` writes twelve frequency bytes, three velocity
rationals, the sine phase, then its prescribed pressure. -/
structure ModeCode where
  frequency : { bytes : Bytes // bytes.length = 12 }
  velocity : { words : List RationalCode // words.length = 3 }
  phase : RationalCode
  pressure : RationalCode

def ModeCode.bytes (mode : ModeCode) : Bytes :=
  mode.frequency.val ++ rationals mode.velocity.val ++ mode.phase.bytes ++ mode.pressure.bytes

private theorem mode_phase_inj {a b : ModeCode} {left right : Bytes}
    (same : a.bytes ++ left = b.bytes ++ right) : a.phase = b.phase ∧ left = right := by
  simp only [ModeCode.bytes, List.append_assoc] at same
  have afterFrequency := List.append_inj_right same (a.frequency.property.trans b.frequency.property.symm)
  have afterVelocity := rational_prefix (a.velocity.property.trans b.velocity.property.symm) afterFrequency
  obtain ⟨phase, afterPhase⟩ := rational_inj afterVelocity
  exact ⟨phase, (rational_inj afterPhase).2⟩

def problemTag : Bytes := "navier.stokes3.terminal-problem.v2".toUTF8.data.toList.map UInt8.toNat

/-- The suffix holds the axis pressure and gauge, forcing and field bytes. -/
structure ProblemCode where
  leading : { words : List RationalCode // words.length = 5 }
  mode : Fin 3 → ModeCode
  suffix : Bytes

def ProblemCode.bytes (p : ProblemCode) : Bytes :=
  problemTag ++ rationals p.leading.val ++ (3 :: (p.mode 0).bytes ++ (p.mode 1).bytes ++ (p.mode 2).bytes ++ p.suffix)

theorem phase_bytes_of_identity {p q : ProblemCode} (same : p.bytes = q.bytes) :
    ∀ i, (p.mode i).phase = (q.mode i).phase := by
  simp only [ProblemCode.bytes, List.append_assoc] at same
  have body := List.append_cancel_left same
  have header := rational_prefix (p.leading.property.trans q.leading.property.symm) body
  have modes := (List.cons.inj header).2
  obtain ⟨first, afterFirst⟩ := mode_phase_inj modes
  obtain ⟨second, afterSecond⟩ := mode_phase_inj afterFirst
  obtain ⟨third, _⟩ := mode_phase_inj afterSecond
  intro i
  fin_cases i
  · exact first
  · exact second
  · exact third

private abbrev Phases := Array RationalTurn3 3#usize

/-- Byte correspondence for the unchanged native encoding of the retained
mode fields. Each magnitude evaluates to the stored reduced turn word. -/
def StoredPhaseCodes (p : ProblemCode) (phases : Phases) : Prop :=
  ∀ i : Fin 3, let phase := (p.mode i).phase
    bigEndianValue phase.numerator = (readAt phases i).numerator.val ∧
    bigEndianValue phase.denominator = (readAt phases i).denominator.val

private theorem turn_eq {a b : RationalTurn3} (n : a.numerator = b.numerator)
    (d : a.denominator = b.denominator) : a = b := by cases a; cases b; simp_all

/-- Use equality of the full native identity bytes once the encoder contact
is provided for both owners. The ordered phases must then coincide. -/
theorem phases_eq_of_id_bytes {p q : ProblemCode} {actual primary : Bytes} {read reference : Phases}
    (same : actual = primary) (encodeActual : actual = p.bytes) (encodePrimary : primary = q.bytes)
    (actualFields : StoredPhaseCodes p read) (primaryFields : StoredPhaseCodes q reference) :
    read = reference := by
  have runs := phase_bytes_of_identity (encodeActual.symm.trans (same.trans encodePrimary))
  apply Subtype.ext
  apply List.ext_getElem (read.property.trans reference.property.symm)
  intro j hj hk
  let i : Fin 3 := ⟨j, by rw [read.property] at hj; exact hj⟩
  obtain ⟨an, ad⟩ := actualFields i
  obtain ⟨bn, bd⟩ := primaryFields i
  rw [runs i] at an ad
  have n := UScalar.eq_of_val_eq (an.symm.trans bn)
  have d := UScalar.eq_of_val_eq (ad.symm.trans bd)
  exact turn_eq n d

end Navier.Stokes3OriginalPhasesCapture

/-- info: 'Navier.Stokes3OriginalPhasesCapture.phases_eq_of_id_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3OriginalPhasesCapture.phases_eq_of_id_bytes
