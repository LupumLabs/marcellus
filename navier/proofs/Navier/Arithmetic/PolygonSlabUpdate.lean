import Navier.Arithmetic.PolygonTraversal
import Navier.Arithmetic.HistoryDelay

/-! The actual slab update returns one complete amount/time prefix or its first error. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.PolygonCharge
open Navier.SourceProofs.Arithmetic.PolygonTraversal
open Navier.SourceProofs.Arithmetic.HistoryDelay
open reference.operations reference.transport.periodic.audit.polygon

namespace Navier.SourceProofs.Arithmetic.PolygonSlabUpdate

set_option exponentiation.threshold 16384
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

def chargeNumerator (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : Std.U64) : Nat :=
  (partialNumerator first last rates duration .Start first.val.length +
    partialNumerator first last rates duration .Finish first.val.length) * 2 ^ 1074

def Outcome (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime) :
    core.result.Result SlabUpdate PolygonError → Prop
  | .Ok update =>
    denote update.charge = chargeNumerator first last rates duration.bits ∧
    denote update.radius = denote radius + chargeNumerator first last rates duration.bits ∧
    denote update.elapsed = denote elapsed + Word.magnitude duration.bits ∧
    denote radius + chargeNumerator first last rates duration.bits < radix ^ 132 ∧
    denote elapsed + Word.magnitude duration.bits < radix ^ 34
  | .Err error =>
    (error = .History slab (.Capacity .FieldAmount) ∧
      radix ^ 132 ≤ denote radius + chargeNumerator first last rates duration.bits) ∨
    (error = .History slab (.Capacity .ElapsedTime) ∧
      denote radius + chargeNumerator first last rates duration.bits < radix ^ 132 ∧
      radix ^ 34 ≤ denote elapsed + Word.magnitude duration.bits)

theorem forwards_charge_error (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (error : PolygonError) (called : slab_charge first last rates duration slab = ok (.Err error)) :
    advance_slab first last rates duration slab radius elapsed = ok (.Err error) := by
  simp! only [advance_slab, called, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

theorem advance_slab_spec (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration) :
    advance_slab first last rates duration slab radius elapsed ⦃ returned =>
      Outcome first last rates duration slab radius elapsed returned ⦄ := by
  obtain ⟨charge, charged, charge_value, _⟩ := slab_charge_success first last rates duration slab valid
  change denote charge = chargeNumerator first last rates duration.bits at charge_value
  obtain ⟨amount_result, amount_called, amount_spec⟩ := spec_imp_exists (amount_after_delay_spec radius charge)
  unfold advance_slab
  simp only [charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [amount_called, bind_tc_ok]
  cases amount_result with
  | Err error =>
    simp only [spec_ok, Outcome]
    exact Or.inl ⟨congrArg (PolygonError.History slab) amount_spec.1,
      by simpa only [charge_value] using amount_spec.2⟩
  | Ok next_radius =>
    obtain ⟨time_result, time_called, time_spec⟩ := spec_imp_exists
      (elapsed_after_delay_spec elapsed duration valid.duration_valid)
    simp only []
    rw [time_called, bind_tc_ok]
    cases time_result with
    | Err error =>
      simp only [spec_ok, Outcome]
      exact Or.inr ⟨congrArg (PolygonError.History slab) time_spec.1,
        by simpa only [charge_value] using amount_spec.2, time_spec.2⟩
    | Ok next_elapsed =>
      simp only [spec_ok, Outcome]
      exact ⟨charge_value, by simpa only [charge_value] using amount_spec.1, time_spec.1,
        by simpa only [charge_value] using amount_spec.2, time_spec.2⟩

theorem advance_slab_success (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration)
    (amount_fits : denote radius + chargeNumerator first last rates duration.bits < radix ^ 132)
    (time_fits : denote elapsed + Word.magnitude duration.bits < radix ^ 34) :
    ∃ update, advance_slab first last rates duration slab radius elapsed = ok (.Ok update) ∧
      Outcome first last rates duration slab radius elapsed (.Ok update) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (advance_slab_spec first last rates duration slab radius elapsed valid)
  cases returned with
  | Ok update => exact ⟨update, called, checked⟩
  | Err error =>
    rcases checked with ⟨_, overflow⟩ | ⟨_, _, overflow⟩ <;> omega

theorem advance_slab_success_iff (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration) :
    (∃ update, advance_slab first last rates duration slab radius elapsed = ok (.Ok update)) ↔
      denote radius + chargeNumerator first last rates duration.bits < radix ^ 132 ∧
      denote elapsed + Word.magnitude duration.bits < radix ^ 34 := by
  constructor
  · rintro ⟨update, called⟩
    have checked := advance_slab_spec first last rates duration slab radius elapsed valid
    simp only [called, spec_ok, Outcome] at checked
    exact checked.2.2.2
  · rintro ⟨amount_fits, time_fits⟩
    obtain ⟨update, called, _⟩ := advance_slab_success first last rates duration slab radius elapsed valid
      amount_fits time_fits
    exact ⟨update, called⟩

theorem amount_refusal (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration)
    (overflow : radix ^ 132 ≤ denote radius + chargeNumerator first last rates duration.bits) :
    advance_slab first last rates duration slab radius elapsed =
      ok (.Err (.History slab (.Capacity .FieldAmount))) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (advance_slab_spec first last rates duration slab radius elapsed valid)
  cases returned with
  | Ok update => simp only [Outcome] at checked; have := checked.2.2.2.1; omega
  | Err error =>
    rcases checked with ⟨same, _⟩ | ⟨_, fits, _⟩
    · simpa only [same] using called
    · omega

theorem elapsed_refusal (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration)
    (amount_fits : denote radius + chargeNumerator first last rates duration.bits < radix ^ 132)
    (overflow : radix ^ 34 ≤ denote elapsed + Word.magnitude duration.bits) :
    advance_slab first last rates duration slab radius elapsed =
      ok (.Err (.History slab (.Capacity .ElapsedTime))) := by
  obtain ⟨returned, called, checked⟩ := spec_imp_exists
    (advance_slab_spec first last rates duration slab radius elapsed valid)
  cases returned with
  | Ok update => simp only [Outcome] at checked; have := checked.2.2.2.2; omega
  | Err error =>
    rcases checked with ⟨_, exhausted⟩ | ⟨same, _, _⟩
    · omega
    · simpa only [same] using called

theorem amount_refusal_iff (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration) :
    advance_slab first last rates duration slab radius elapsed =
        ok (.Err (.History slab (.Capacity .FieldAmount))) ↔
      radix ^ 132 ≤ denote radius + chargeNumerator first last rates duration.bits := by
  constructor
  · intro called
    have checked := advance_slab_spec first last rates duration slab radius elapsed valid
    simpa [called, spec_ok, Outcome] using checked
  · exact amount_refusal first last rates duration slab radius elapsed valid

theorem elapsed_refusal_iff (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration) :
    advance_slab first last rates duration slab radius elapsed =
        ok (.Err (.History slab (.Capacity .ElapsedTime))) ↔
      denote radius + chargeNumerator first last rates duration.bits < radix ^ 132 ∧
      radix ^ 34 ≤ denote elapsed + Word.magnitude duration.bits := by
  constructor
  · intro called
    have checked := advance_slab_spec first last rates duration slab radius elapsed valid
    simpa [called, spec_ok, Outcome] using checked
  · rintro ⟨amount_fits, overflow⟩
    exact elapsed_refusal first last rates duration slab radius elapsed valid amount_fits overflow

theorem successful_lattice (first last : Slice FiniteBinary64) (rates : Array Std.U64 2#usize)
    (duration : reference.duration.Duration) (slab : Std.Usize)
    (radius : reference.history.AmountRadius) (elapsed : reference.history.ElapsedTime)
    (valid : Admitted first last rates duration) (update : SlabUpdate)
    (called : advance_slab first last rates duration slab radius elapsed = ok (.Ok update)) :
    radiusValue update.charge =
        (partialNorm first last rates duration.bits .Start first.val.length +
          partialNorm first last rates duration.bits .Finish first.val.length) / 2 ∧
      (denote update.radius : ℚ) / 2 ^ 4297 =
        (denote radius : ℚ) / 2 ^ 4297 + radiusValue update.charge ∧
      (denote update.elapsed : ℚ) / 2 ^ 1074 =
        (denote elapsed : ℚ) / 2 ^ 1074 + (Word.magnitude duration.bits : ℚ) / 2 ^ 1074 := by
  have checked := advance_slab_spec first last rates duration slab radius elapsed valid
  simp only [called, spec_ok, Outcome] at checked
  obtain ⟨charge, _, exact_value, lattice⟩ := slab_charge_success first last rates duration slab valid
  have same : denote update.charge = denote charge := checked.1.trans exact_value.symm
  refine ⟨by simpa only [radiusValue, same] using lattice, ?_, ?_⟩
  · have arithmetic : denote update.radius = denote radius + denote update.charge := by
      rw [checked.1]; exact checked.2.1
    simp only [radiusValue, arithmetic, Nat.cast_add, add_div]
  · rw [checked.2.2.1, Nat.cast_add, add_div]

end Navier.SourceProofs.Arithmetic.PolygonSlabUpdate

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.chargeNumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.chargeNumerator

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.Outcome

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.forwards_charge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.forwards_charge_error

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.advance_slab_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.advance_slab_spec

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.advance_slab_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.advance_slab_success

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.advance_slab_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.advance_slab_success_iff

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.amount_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.amount_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.elapsed_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.elapsed_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.amount_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.amount_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.elapsed_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.elapsed_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.successful_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonSlabUpdate.successful_lattice
