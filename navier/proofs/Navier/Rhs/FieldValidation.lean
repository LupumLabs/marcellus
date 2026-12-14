import Navier.Rhs.NativeReturn
import Navier.Rhs.Admission

/-! Actual field validation classifies captured words through the signed decoder. -/

open Aeneas Aeneas.Std Result WP
open NavierRhsCallerSource

namespace Navier.SourceProofs.RhsNative

def FinitePrefix (values : Slice F64) (count : Nat) : Prop :=
  ∀ cell < count, Word.exponent values.val[cell]!.bits < 2047

def FirstNonfinite (values : Slice F64) : Prop :=
  ∃ cell < values.val.length, FinitePrefix values cell ∧
    Word.exponent values.val[cell]!.bits = 2047

theorem decoder_shared : binary64.Finite.from_bits =
    NavierArithmeticSource.binary64.Finite.from_bits := by rfl

theorem field_loop_spec (values : Slice F64) :
    periodic.PeriodicTransport.check_field_loop ⟨values, 0⟩ ⦃ returned =>
      match returned with
      | .Ok _ => FinitePrefix values values.val.length
      | .Err error => error = .Nonfinite ∧ FirstNonfinite values ⦄ := by
  unfold periodic.PeriodicTransport.check_field_loop
  apply loop.spec_decr_nat
    (measure := fun iter => values.val.length - iter.i)
    (inv := fun iter => iter.slice = values ∧ iter.i ≤ values.val.length ∧ FinitePrefix values iter.i)
    (post := fun returned => match returned with
      | .Ok _ => FinitePrefix values values.val.length
      | .Err error => error = .Nonfinite ∧ FirstNonfinite values)
    (body := periodic.PeriodicTransport.check_field_loop.body)
    (x := ⟨values, 0⟩)
  · rintro ⟨slice, index⟩ ⟨same, bounded, prior⟩
    dsimp only at same bounded prior ⊢
    by_cases inside : index < values.val.length
    · have advanced : core.slice.iter.IteratorSliceIter.next ⟨slice, index⟩ =
          ok (some values.val[index]!, ⟨slice, index + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, same, inside, getElem!_pos]
      obtain ⟨decoded, called, valid⟩ := spec_imp_exists
        (Arithmetic.FiniteDecoding.finite_from_bits_spec values.val[index]!.bits)
      rw [← decoder_shared] at called
      cases decoded with
      | none =>
        simp! only [periodic.PeriodicTransport.check_field_loop.body, advanced, bind_tc_ok,
          core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, called,
          core.option.Option.is_none, Option.isNone_none, ↓reduceIte, spec_ok]
        exact ⟨trivial, index, inside, prior, valid⟩
      | some decoded =>
        simp! only [periodic.PeriodicTransport.check_field_loop.body, advanced, bind_tc_ok,
          core.f64.F64.to_bits, NavierSource.core.f64.F64.to_bits, called,
          core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨⟨same, by omega, ?_⟩, by omega⟩
        intro cell before
        by_cases earlier : cell < index
        · exact prior cell earlier
        · have same : cell = index := by omega
          subst cell
          exact RhsAudit.decoded_finite _ _ valid
    · have finished : core.slice.iter.IteratorSliceIter.next ⟨slice, index⟩ =
          ok (none, ⟨slice, index⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next, same, inside]
      simp! only [periodic.PeriodicTransport.check_field_loop.body, finished, bind_tc_ok, spec_ok]
      have last : index = values.val.length := by omega
      simpa only [last] using prior
  · dsimp only
    exact ⟨rfl, Nat.zero_le _, fun _ h => by omega⟩

variable [NavierSource.PublicTypes]

theorem field_checked_call (model : periodic.PeriodicTransport) (values : Slice F64)
    (shape : values.val.length = model.cells.val) :
    periodic.PeriodicTransport.check_field model values =
      periodic.PeriodicTransport.check_field_loop ⟨values, 0⟩ := by
  have same : Slice.len values = model.cells := by scalar_tac
  simp only [periodic.PeriodicTransport.check_field, same, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]

theorem checked_finite (model : periodic.PeriodicTransport) (values : Slice F64)
    (actual : periodic.PeriodicTransport.check_field model values = ok (.Ok ())) :
    FinitePrefix values values.val.length := by
  have shape := checked_shape model values actual
  rw [field_checked_call model values shape] at actual
  have specification := field_loop_spec values
  simpa only [actual, spec_ok] using specification

theorem finite_checked (model : periodic.PeriodicTransport) (values : Slice F64)
    (shape : values.val.length = model.cells.val)
    (finite : FinitePrefix values values.val.length) :
    periodic.PeriodicTransport.check_field model values = ok (.Ok ()) := by
  rw [field_checked_call model values shape]
  obtain ⟨returned, called, valid⟩ := spec_imp_exists (field_loop_spec values)
  cases returned with
  | Ok checked => cases checked; exact called
  | Err error =>
    obtain ⟨_, cell, inside, _, nonfinite⟩ := valid
    have admitted := finite cell inside
    omega

theorem field_nonfinite (model : periodic.PeriodicTransport) (values : Slice F64)
    (shape : values.val.length = model.cells.val)
    (nonfinite : ¬FinitePrefix values values.val.length) :
    periodic.PeriodicTransport.check_field model values = ok (.Err .Nonfinite) := by
  rw [field_checked_call model values shape]
  obtain ⟨returned, called, valid⟩ := spec_imp_exists (field_loop_spec values)
  cases returned with
  | Ok checked => exact False.elim (nonfinite valid)
  | Err error => rw [valid.1] at called; exact called

theorem field_nonfinite_first (model : periodic.PeriodicTransport) (values : Slice F64)
    (actual : periodic.PeriodicTransport.check_field model values = ok (.Err .Nonfinite)) :
    values.val.length = model.cells.val ∧ FirstNonfinite values := by
  have shape : values.val.length = model.cells.val := by
    by_contra different
    rw [shape_refused model values different] at actual
    cases actual
  rw [field_checked_call model values shape] at actual
  have specification := field_loop_spec values
  simp only [actual, spec_ok] at specification
  exact ⟨shape, specification.2⟩

variable [Operations]

theorem rhs_finite (model : periodic.PeriodicTransport) (source : Slice F64)
    (returned : alloc.vec.Vec F64)
    (actual : periodic.PeriodicTransport.rhs model source = ok (.Ok returned)) :
    FinitePrefix source source.val.length ∧
      FinitePrefix (alloc.vec.Vec.deref returned) returned.val.length := by
  have execution := rhs_returned model source returned actual
  exact ⟨checked_finite model source execution.input_checked,
    checked_finite model (alloc.vec.Vec.deref returned) execution.output_checked⟩

end Navier.SourceProofs.RhsNative

/-- info: 'Navier.SourceProofs.RhsNative.FinitePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.FinitePrefix

/-- info: 'Navier.SourceProofs.RhsNative.FirstNonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.FirstNonfinite

/-- info: 'Navier.SourceProofs.RhsNative.decoder_shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.decoder_shared

/-- info: 'Navier.SourceProofs.RhsNative.field_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.field_loop_spec

/-- info: 'Navier.SourceProofs.RhsNative.field_checked_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.field_checked_call

/-- info: 'Navier.SourceProofs.RhsNative.checked_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.checked_finite

/-- info: 'Navier.SourceProofs.RhsNative.finite_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.finite_checked

/-- info: 'Navier.SourceProofs.RhsNative.field_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.field_nonfinite

/-- info: 'Navier.SourceProofs.RhsNative.field_nonfinite_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.field_nonfinite_first

/-- info: 'Navier.SourceProofs.RhsNative.rhs_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.RhsNative.rhs_finite
