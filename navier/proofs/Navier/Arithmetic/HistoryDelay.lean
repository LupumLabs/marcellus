import Navier.Arithmetic.Duration
import Navier.Arithmetic.ReleaseTiming

/-! Shared-input history updates in amount units 2^-4297 and time units 2^-1074. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic.DecodedProduct

namespace Navier.SourceProofs.Arithmetic.HistoryDelay

set_option exponentiation.threshold 8192

theorem amount_after_delay_spec (old : reference.history.AmountRadius)
    (charge : reference.Register 132#usize) :
    reference.history.delay.AmountRadius.after_delay old charge ⦃ returned =>
      match returned with
      | .Ok result => denote result = denote old + denote charge ∧
          denote old + denote charge < radix ^ 132
      | .Err error => error = .Capacity .FieldAmount ∧
          radix ^ 132 ≤ denote old + denote charge ⦄ := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (checked_sum_spec old charge .FieldAmount)
  have width : (132#usize).val = 132 := rfl
  unfold reference.history.delay.AmountRadius.after_delay
  rw [called, bind_tc_ok]
  cases returned <;>
    simpa! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, spec_ok, width] using arithmetic

theorem amount_after_delay_success (old : reference.history.AmountRadius)
    (charge : reference.Register 132#usize)
    (fits : denote old + denote charge < radix ^ 132) :
    ∃ result, reference.history.delay.AmountRadius.after_delay old charge = ok (.Ok result) ∧
      denote result = denote old + denote charge := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists (amount_after_delay_spec old charge)
  cases returned with
  | Ok result => exact ⟨result, called, arithmetic.1⟩
  | Err error => simp only at arithmetic; omega

theorem amount_after_delay_refusal (old : reference.history.AmountRadius)
    (charge : reference.Register 132#usize)
    (exhausted : radix ^ 132 ≤ denote old + denote charge) :
    reference.history.delay.AmountRadius.after_delay old charge =
      ok (.Err (.Capacity .FieldAmount)) := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists (amount_after_delay_spec old charge)
  cases returned with
  | Ok result => simp only at arithmetic; omega
  | Err error => simpa only [arithmetic.1] using called

theorem amount_after_delay_success_iff (old : reference.history.AmountRadius)
    (charge : reference.Register 132#usize) :
    (∃ result, reference.history.delay.AmountRadius.after_delay old charge = ok (.Ok result)) ↔
      denote old + denote charge < radix ^ 132 := by
  constructor
  · rintro ⟨result, called⟩
    have arithmetic := amount_after_delay_spec old charge
    simp only [called, spec_ok] at arithmetic
    exact arithmetic.2
  · intro fits
    obtain ⟨result, called, _⟩ := amount_after_delay_success old charge fits
    exact ⟨result, called⟩

theorem amount_after_delay_refusal_iff (old : reference.history.AmountRadius)
    (charge : reference.Register 132#usize) :
    reference.history.delay.AmountRadius.after_delay old charge =
        ok (.Err (.Capacity .FieldAmount)) ↔
      radix ^ 132 ≤ denote old + denote charge := by
  constructor
  · intro called
    have arithmetic := amount_after_delay_spec old charge
    simp only [called, spec_ok] at arithmetic
    exact arithmetic.2
  · exact amount_after_delay_refusal old charge

theorem duration_fits (duration : reference.duration.Duration) (valid : Duration.Valid duration) :
    scaledMagnitude duration.decoded < radix ^ 34 := by
  have small := Word.magnitude_bound duration.bits valid.1.1
  have same : scaledMagnitude duration.decoded = Word.magnitude duration.bits := valid.2.1
  rw [same]
  exact Nat.lt_trans small (by
    change 2 ^ 2098 < (2 ^ 64) ^ 34
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide))

theorem duration_decoder_success (duration : reference.duration.Duration)
    (valid : Duration.Valid duration) :
    ∃ elapsed, reference.history.decoded 34#usize duration.decoded .ElapsedTime = ok (.Ok elapsed) ∧
      denote elapsed = Word.magnitude duration.bits := by
  obtain ⟨elapsed, called, arithmetic⟩ := ReleaseTiming.decoded_success
    34#usize duration.decoded .ElapsedTime (by decide) (duration_fits duration valid)
  exact ⟨elapsed, called, arithmetic.trans valid.2.1⟩

theorem elapsed_after_delay_spec (old : reference.history.ElapsedTime)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration) :
    reference.history.delay.ElapsedTime.after_delay old duration ⦃ returned =>
      match returned with
      | .Ok result => denote result = denote old + Word.magnitude duration.bits ∧
          denote old + Word.magnitude duration.bits < radix ^ 34
      | .Err error => error = .Capacity .ElapsedTime ∧
          radix ^ 34 ≤ denote old + Word.magnitude duration.bits ⦄ := by
  obtain ⟨elapsed, decoded, magnitude⟩ := duration_decoder_success duration valid
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists
    (checked_sum_spec old elapsed .ElapsedTime)
  have width : (34#usize).val = 34 := rfl
  unfold reference.history.delay.ElapsedTime.after_delay
  simp! only [reference.duration.Duration.magnitude, decoded,
    core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, called]
  cases returned <;>
    simpa! only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, spec_ok, magnitude, width] using arithmetic

theorem elapsed_after_delay_success (old : reference.history.ElapsedTime)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration)
    (fits : denote old + Word.magnitude duration.bits < radix ^ 34) :
    ∃ result, reference.history.delay.ElapsedTime.after_delay old duration = ok (.Ok result) ∧
      denote result = denote old + Word.magnitude duration.bits := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists (elapsed_after_delay_spec old duration valid)
  cases returned with
  | Ok result => exact ⟨result, called, arithmetic.1⟩
  | Err error => simp only at arithmetic; omega

theorem elapsed_after_delay_refusal (old : reference.history.ElapsedTime)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration)
    (exhausted : radix ^ 34 ≤ denote old + Word.magnitude duration.bits) :
    reference.history.delay.ElapsedTime.after_delay old duration =
      ok (.Err (.Capacity .ElapsedTime)) := by
  obtain ⟨returned, called, arithmetic⟩ := spec_imp_exists (elapsed_after_delay_spec old duration valid)
  cases returned with
  | Ok result => simp only at arithmetic; omega
  | Err error => simpa only [arithmetic.1] using called

theorem elapsed_after_delay_success_iff (old : reference.history.ElapsedTime)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration) :
    (∃ result, reference.history.delay.ElapsedTime.after_delay old duration = ok (.Ok result)) ↔
      denote old + Word.magnitude duration.bits < radix ^ 34 := by
  constructor
  · rintro ⟨result, called⟩
    have arithmetic := elapsed_after_delay_spec old duration valid
    simp only [called, spec_ok] at arithmetic
    exact arithmetic.2
  · intro fits
    obtain ⟨result, called, _⟩ := elapsed_after_delay_success old duration valid fits
    exact ⟨result, called⟩

theorem elapsed_after_delay_refusal_iff (old : reference.history.ElapsedTime)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration) :
    reference.history.delay.ElapsedTime.after_delay old duration =
        ok (.Err (.Capacity .ElapsedTime)) ↔
      radix ^ 34 ≤ denote old + Word.magnitude duration.bits := by
  constructor
  · intro called
    have arithmetic := elapsed_after_delay_spec old duration valid
    simp only [called, spec_ok] at arithmetic
    exact arithmetic.2
  · exact elapsed_after_delay_refusal old duration valid

theorem elapsed_after_delay_admitted (old : reference.history.ElapsedTime) (word : Std.U64)
    (domain : Word.Admitted word) (fits : denote old + Word.magnitude word < radix ^ 34) :
    ∃ duration result, reference.duration.Duration.from_bits word = ok (.Ok duration) ∧
      duration.bits = word ∧
      reference.history.delay.ElapsedTime.after_delay old duration = ok (.Ok result) ∧
      denote result = denote old + Word.magnitude word := by
  obtain ⟨duration, admitted, bits, valid⟩ := Duration.admitted word domain
  obtain ⟨result, called, arithmetic⟩ := elapsed_after_delay_success old duration valid (by
    simpa only [bits] using fits)
  exact ⟨duration, result, admitted, bits, called, by simpa only [bits] using arithmetic⟩

theorem amount_after_delay_lattice (old : reference.history.AmountRadius)
    (charge : reference.Register 132#usize) (result : reference.history.AmountRadius)
    (called : reference.history.delay.AmountRadius.after_delay old charge = ok (.Ok result)) :
    (denote result : ℚ) / 2 ^ 4297 =
      (denote old : ℚ) / 2 ^ 4297 + (denote charge : ℚ) / 2 ^ 4297 := by
  have arithmetic := amount_after_delay_spec old charge
  simp only [called, spec_ok] at arithmetic
  rw [arithmetic.1, Nat.cast_add, add_div]

theorem elapsed_after_delay_lattice (old : reference.history.ElapsedTime)
    (duration : reference.duration.Duration) (valid : Duration.Valid duration)
    (result : reference.history.ElapsedTime)
    (called : reference.history.delay.ElapsedTime.after_delay old duration = ok (.Ok result)) :
    (denote result : ℚ) / 2 ^ 1074 =
      (denote old : ℚ) / 2 ^ 1074 + (Word.magnitude duration.bits : ℚ) / 2 ^ 1074 := by
  have arithmetic := elapsed_after_delay_spec old duration valid
  simp only [called, spec_ok] at arithmetic
  rw [arithmetic.1, Nat.cast_add, add_div]

end Navier.SourceProofs.Arithmetic.HistoryDelay

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_spec

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_success

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_success_iff

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.duration_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.duration_fits

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.duration_decoder_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.duration_decoder_success

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_spec

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_success

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_refusal

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_success_iff

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_refusal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_refusal_iff

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_admitted

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.amount_after_delay_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.HistoryDelay.elapsed_after_delay_lattice
