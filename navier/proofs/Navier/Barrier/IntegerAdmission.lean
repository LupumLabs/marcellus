import Navier.Barrier.IntegerBits

/-! Native rational admission checks magnitudes, not denominator validity. -/

open Aeneas Aeneas.Std Result NavierBigIntSource
open Navier.SourceProofs.Barrier.IntegerBits

namespace Navier.SourceProofs.Barrier.IntegerAdmission

abbrev Value := num_rational.Ratio Signed

abbrev Within (a : Value) : Prop :=
  (integer a.numer).natAbs.size ≤ 4096 ∧ (integer a.denom).natAbs.size ≤ 4096

/-- Denominator evidence is needed only after the numerator passes. -/
theorem admit_spec (a : Value) (numerator_valid : Valid a.numer)
    (numerator_bounded : Reportable a.numer.data)
    (denominator : (integer a.numer).natAbs.size ≤ 4096 →
      Valid a.denom ∧ Reportable a.denom.data) :
    barrier.arithmetic.Arithmetic.admit a = ok
      (if Within a then core.result.Result.Ok a else .Err .Arithmetic) := by
  obtain ⟨n, hn, nv⟩ := signed_bits_spec a.numer numerator_valid numerator_bounded
  by_cases nb : (integer a.numer).natAbs.size ≤ 4096
  · obtain ⟨valid, bounded⟩ := denominator nb
    obtain ⟨d, hd, dv⟩ := signed_bits_spec a.denom valid bounded
    simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
      num_rational.Ratio.impl.denom, hn, hd, barrier.arithmetic.MAX_BITS,
      UScalar.lt_equiv, nv, dv, not_lt.mpr nb, Within, nb]
    split <;> simp_all
  · simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
      hn, barrier.arithmetic.MAX_BITS, UScalar.lt_equiv, nv, Nat.lt_of_not_ge nb,
      Within, nb]

theorem admitted_value (a result : Value) (numerator_valid : Valid a.numer)
    (numerator_bounded : Reportable a.numer.data)
    (denominator : (integer a.numer).natAbs.size ≤ 4096 →
      Valid a.denom ∧ Reportable a.denom.data)
    (accepted : barrier.arithmetic.Arithmetic.admit a = ok (.Ok result)) :
    result = a ∧ Within result := by
  rw [admit_spec a numerator_valid numerator_bounded denominator] at accepted
  split at accepted
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at accepted
    subst result
    exact ⟨rfl, by assumption⟩
  · simp at accepted

theorem zero_denominator_passes_width_gate :
    let zero : Signed := ⟨.NoSign, ⟨.Inline none⟩⟩
    let a : Value := ⟨zero, zero⟩
    barrier.arithmetic.Arithmetic.admit a = ok (.Ok a) := by
  simp [barrier.arithmetic.Arithmetic.admit, num_rational.Ratio.impl.numer,
    num_rational.Ratio.impl.denom, num_bigint.bigint.BigInt.bits,
    num_bigint.biguint.BigUint.bits, num_bigint.big_digit.BigDigits.last,
    core.option.Option.as_ref, barrier.arithmetic.MAX_BITS]

/-- info: 'Navier.SourceProofs.Barrier.IntegerAdmission.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admit_spec

/-- info: 'Navier.SourceProofs.Barrier.IntegerAdmission.admitted_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admitted_value

/-- info: 'Navier.SourceProofs.Barrier.IntegerAdmission.zero_denominator_passes_width_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_denominator_passes_width_gate

end Navier.SourceProofs.Barrier.IntegerAdmission
