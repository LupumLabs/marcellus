import Navier.Grid3ConstructorCapture.Funs
import Navier.Grid3.Admission
import Navier.Arithmetic.TripleRow
import Navier.PeriodicPatchTractionSource.SharedArithmetic
import Mathlib.Tactic.FinCases

/-! Source contact for the native three-axis numerical suffix. The individual
floating primitives retain their own calls and returned words. -/

namespace Navier.Grid3ConstructorCapture

open Aeneas Aeneas.Std Result WP
open NavierGrid3ConstructorCapture (F64 GeometryOperations NumericalError)
open NavierGrid3ConstructorCapture.cartesian.grid3 (Grid3Error grid3_axis_spacing grid3_geometry)
open NavierGrid3Source.cartesian.grid3 (Axis3)
open Navier.Grid3 (Triple component)
open Navier.SourceProofs.Word (exponent)
open Navier.SourceProofs.Arithmetic.TripleRow (rationalWord)
open Navier.PeriodicPatchTractionSource.SharedArithmetic (bind_success)

set_option autoImplicit false
set_option maxHeartbeats 3500000

noncomputable section

abbrev GridWords := Std.Array F64 3#usize

def wordAt (words : GridWords) (index : Nat) : F64 := words.val[index]!

abbrev FiniteLength (length : F64) : Prop := exponent length.bits < 2047

abbrev AdmittedLength (length : F64) : Prop :=
  FiniteLength length ∧ 0 < rationalWord length.bits

/-- The two native guard meanings on original binary64 words. The second
predicate is reached only on finite input. -/
structure GeometryWordLaws (numerical : GeometryOperations) : Prop where
  finite : ∀ length, numerical.isFinite length = ok (decide (FiniteLength length))
  nonpositive : ∀ length, FiniteLength length →
    numerical.nonpositiveLength length = ok (decide (rationalWord length.bits ≤ 0))

/-- The individual emitted spacing operations, including the original count
cast and the single fallible round. -/
def spacingArithmetic (numerical : GeometryOperations) (length : F64) (count : Usize) :
    Result (core.result.Result F64 NumericalError) := do
  let numerator ← numerical.scaledNew length
  let countFloat ← numerical.countWord count
  let denominator ← numerical.scaledNew countFloat
  let quotient ← numerical.scaledDiv numerator denominator
  numerical.scaledRound quotient

/-- The left-associated scaled product of the three returned spacing words
followed by the same single volume round. -/
def volumeArithmetic (numerical : GeometryOperations) (sx sy sz : F64) :
    Result (core.result.Result F64 NumericalError) := do
  let x ← numerical.scaledNew sx
  let y ← numerical.scaledNew sy
  let xy ← numerical.scaledMul x y
  let z ← numerical.scaledNew sz
  let xyz ← numerical.scaledMul xy z
  numerical.scaledRound xyz

theorem axis_spacing_call (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (axis : Axis3) (length : F64) (count : Usize) :
    grid3_axis_spacing numerical axis length count =
      if AdmittedLength length then do
        let rounded ← spacingArithmetic numerical length count
        ok (match rounded with
          | .Ok spacing => core.result.Result.Ok spacing
          | .Err _ => core.result.Result.Err (Grid3Error.Spacing axis))
      else ok (.Err (.Length axis)) := by
  by_cases finite : FiniteLength length
  · by_cases positive : 0 < rationalWord length.bits
    · rw [if_pos ⟨finite, positive⟩]
      simp only [grid3_axis_spacing, words.finite, finite, decide_true, bind_tc_ok, if_true,
        words.nonpositive _ finite, not_le.mpr positive, decide_false, Bool.false_eq_true, if_false,
        spacingArithmetic, bind_assoc_eq]
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro numerator _
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro countFloat _
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro denominator _
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro quotient _
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro rounded _
      cases rounded <;> rfl
    · simp [grid3_axis_spacing, words.finite, finite, words.nonpositive _ finite,
        le_of_not_gt positive, positive]
  · simp [grid3_axis_spacing, words.finite, finite]

private theorem array_read {a : Type} [Inhabited a] (values : Std.Array a 3#usize)
    (i : Usize) (inside : i.val < 3) :
    Std.Array.index_usize values i = ok values.val[i.val]! := by
  have valid : i.val < values.val.length := by simpa using inside
  obtain ⟨word, called, same⟩ := spec_imp_exists (Std.Array.index_usize_spec values i valid)
  simpa only [getElem!_pos values.val i.val valid, same] using called

private def thenGeometry {A B : Type} (stage : Result (core.result.Result A Grid3Error))
    (next : A → Result (core.result.Result B Grid3Error)) :
    Result (core.result.Result B Grid3Error) := do
  let status ← stage
  match status with
  | .Ok value => next value
  | .Err cause => ok (.Err cause)

/-- The actual native evaluation keeps each axis as a gate before the next
axis or volume calculation. Every ordinary refusal is propagated in place. -/
theorem geometry_call (numerical : GeometryOperations) (shape : Triple) (lengths : GridWords) :
    grid3_geometry numerical shape lengths =
      thenGeometry (grid3_axis_spacing numerical .X (wordAt lengths 0) (component shape 0)) (fun sx =>
        thenGeometry (grid3_axis_spacing numerical .Y (wordAt lengths 1) (component shape 1)) (fun sy =>
          thenGeometry (grid3_axis_spacing numerical .Z (wordAt lengths 2) (component shape 2)) (fun sz => do
            let result ← volumeArithmetic numerical sx sy sz
            ok (match result with
              | .Ok volume => core.result.Result.Ok (Std.Array.make 3#usize [sx, sy, sz], volume)
              | .Err _ => core.result.Result.Err Grid3Error.Volume)))) := by
  simp only [grid3_geometry, array_read shape 0#usize (by decide), array_read shape 1#usize (by decide),
    array_read shape 2#usize (by decide), array_read lengths 0#usize (by decide),
    array_read lengths 1#usize (by decide), array_read lengths 2#usize (by decide),
    show (0#usize : Usize).val = 0 by rfl, show (1#usize : Usize).val = 1 by rfl,
    show (2#usize : Usize).val = 2 by rfl, bind_tc_ok, thenGeometry, component, wordAt]
  apply (Aeneas.Std.bind_eq_iff _ _ _).2
  intro first _
  cases first with
  | Err _ => rfl
  | Ok sx =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply (Aeneas.Std.bind_eq_iff _ _ _).2
    intro second _
    cases second with
    | Err _ => rfl
    | Ok sy =>
      simp only [bind_tc_ok]
      apply (Aeneas.Std.bind_eq_iff _ _ _).2
      intro third _
      cases third with
      | Err _ => rfl
      | Ok sz =>
        simp only [bind_tc_ok, volumeArithmetic, bind_assoc_eq]
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro x _
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro y _
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro xy _
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro z _
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro xyz _
        apply (Aeneas.Std.bind_eq_iff _ _ _).2
        intro rounded _
        cases rounded <;> rfl

private theorem thenGeometry_success {A B : Type} (stage : Result (core.result.Result A Grid3Error))
    (next : A → Result (core.result.Result B Grid3Error)) (returned : B)
    (actual : thenGeometry stage next = ok (.Ok returned)) :
    ∃ value, stage = ok (.Ok value) ∧ next value = ok (.Ok returned) := by
  unfold thenGeometry at actual
  obtain ⟨status, called, nextCall⟩ := bind_success stage
    (fun status => match status with
      | .Ok value => next value
      | .Err cause => ok (.Err cause)) (.Ok returned) actual
  cases status with
  | Err _ => cases nextCall
  | Ok value => exact ⟨value, called, nextCall⟩

theorem axis_spacing_successful (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (axis : Axis3) (length : F64) (count : Usize) (spacing : F64)
    (actual : grid3_axis_spacing numerical axis length count = ok (.Ok spacing)) :
    AdmittedLength length ∧ spacingArithmetic numerical length count = ok (.Ok spacing) := by
  rw [axis_spacing_call numerical words axis length count] at actual
  by_cases admitted : AdmittedLength length
  · rw [if_pos admitted] at actual
    obtain ⟨status, called, tail⟩ := bind_success (spacingArithmetic numerical length count)
      (fun rounded => ok (match rounded with
        | .Ok output => core.result.Result.Ok output
        | .Err _ => core.result.Result.Err (Grid3Error.Spacing axis)))
      (core.result.Result.Ok spacing) actual
    cases status with
    | Err _ => cases tail
    | Ok output =>
      have same : output = spacing := core.result.Result.Ok.inj (Result.ok.inj tail)
      exact ⟨admitted, same ▸ called⟩
  · rw [if_neg admitted] at actual
    cases actual

/-- Admission of the original three lengths and exact operand contact for
all four successful rounding calls from the emitted body. -/
structure GeometryReturned (numerical : GeometryOperations) (shape : Triple)
    (lengths spacing : GridWords) (volume : F64) : Prop where
  lengthsAdmitted : ∀ i : Fin 3, AdmittedLength (wordAt lengths i.val)
  spacingX : spacingArithmetic numerical (wordAt lengths 0) (component shape 0) = ok (.Ok (wordAt spacing 0))
  spacingY : spacingArithmetic numerical (wordAt lengths 1) (component shape 1) = ok (.Ok (wordAt spacing 1))
  spacingZ : spacingArithmetic numerical (wordAt lengths 2) (component shape 2) = ok (.Ok (wordAt spacing 2))
  volumeRounded : volumeArithmetic numerical (wordAt spacing 0) (wordAt spacing 1) (wordAt spacing 2) =
    ok (.Ok volume)

theorem geometry_successful (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths spacing : GridWords) (volume : F64)
    (actual : grid3_geometry numerical shape lengths = ok (.Ok (spacing, volume))) :
    GeometryReturned numerical shape lengths spacing volume := by
  rw [geometry_call] at actual
  obtain ⟨sx, firstCall, tail⟩ := thenGeometry_success _ _ _ actual
  obtain ⟨sy, secondCall, tail⟩ := thenGeometry_success _ _ _ tail
  obtain ⟨sz, thirdCall, tail⟩ := thenGeometry_success _ _ _ tail
  obtain ⟨rounded, volumeCall, tail⟩ := bind_success (volumeArithmetic numerical sx sy sz)
    (fun result => ok (match result with
      | .Ok word => core.result.Result.Ok (Std.Array.make 3#usize [sx, sy, sz], word)
      | .Err _ => core.result.Result.Err Grid3Error.Volume))
    (core.result.Result.Ok (spacing, volume)) tail
  cases rounded with
  | Err _ => cases tail
  | Ok word =>
    have same : (Std.Array.make 3#usize [sx, sy, sz], word) = (spacing, volume) :=
      core.result.Result.Ok.inj (Result.ok.inj tail)
    cases same
    obtain ⟨lx, xRound⟩ := axis_spacing_successful numerical words .X _ _ _ firstCall
    obtain ⟨ly, yRound⟩ := axis_spacing_successful numerical words .Y _ _ _ secondCall
    obtain ⟨lz, zRound⟩ := axis_spacing_successful numerical words .Z _ _ _ thirdCall
    refine ⟨?_, xRound, yRound, zRound, volumeCall⟩
    intro i
    fin_cases i <;> assumption

/-- This source-level failure is independent of any of the numerical leaves. -/
theorem geometry_refuses_x (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords) (invalid : ¬AdmittedLength (wordAt lengths 0)) :
    grid3_geometry numerical shape lengths = ok (.Err (.Length .X)) := by
  rw [geometry_call, axis_spacing_call numerical words .X _ _, if_neg invalid]
  rfl

/-- An earlier spacing refusal preempts validation of the next length. -/
theorem geometry_x_spacing_precedes_y (numerical : GeometryOperations) (words : GeometryWordLaws numerical)
    (shape : Triple) (lengths : GridWords)
    (validX : AdmittedLength (wordAt lengths 0)) (error : NumericalError)
    (failed : spacingArithmetic numerical (wordAt lengths 0) (component shape 0) = ok (.Err error)) :
    grid3_geometry numerical shape lengths = ok (.Err (.Spacing .X)) := by
  rw [geometry_call, axis_spacing_call numerical words .X _ _, if_pos validX, failed]
  rfl

end
end Navier.Grid3ConstructorCapture

/-- info: 'Navier.Grid3ConstructorCapture.geometry_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.geometry_call

/-- info: 'Navier.Grid3ConstructorCapture.geometry_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3ConstructorCapture.geometry_successful
