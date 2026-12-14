import Navier.Arithmetic.UpperBoundEnclosure
import Navier.Arithmetic.UpperBoundIntegers

/-! Rational values of the actual integer conversion on the fixed-probe cell
range, reusing the existing source-derived exact-integer theorem. -/

namespace Navier.SourceProofs.Arithmetic.UpperBoundSmallNatural

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Handoff.Rounding

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Small integers are represented exactly by the actual native conversion. -/
theorem from_u64_exact_spec (word : Std.U64) (small : word.val ≤ 64) :
    reference.observation.upper.UpperBound.from_u64 word ⦃ reply =>
      ∃ returned, reply = .Ok returned ∧ FiniteWord returned.bits ∧
        UpperBoundEnclosure.value returned.bits = (word.val : ℚ) ⦄ := by
  obtain ⟨returned, called, finite, represented⟩ :=
    UpperBoundIntegers.from_u64_exact word (by omega)
  simp only [called, spec_ok]
  refine ⟨returned, rfl, finite, ?_⟩
  unfold UpperBoundEnclosure.value
  rw [represented]
  push_cast
  exact mul_div_cancel_right₀ (word.val : ℚ)
    (pow_ne_zero 1074 (by decide : (2 : ℚ) ≠ 0))

theorem from_u64_value_of_success
    (word : Std.U64) (returned : reference.observation.upper.UpperBound)
    (small : word.val ≤ 64)
    (actual : reference.observation.upper.UpperBound.from_u64 word = ok (.Ok returned)) :
    FiniteWord returned.bits ∧ UpperBoundEnclosure.value returned.bits = (word.val : ℚ) := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists (from_u64_exact_spec word small)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  rcases contract with ⟨bound, same_bound, finite, represented⟩
  have equal := core.result.Result.Ok.inj same_bound
  simpa only [← equal] using (And.intro finite represented)

end Navier.SourceProofs.Arithmetic.UpperBoundSmallNatural

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSmallNatural.from_u64_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSmallNatural.from_u64_exact_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSmallNatural.from_u64_value_of_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSmallNatural.from_u64_value_of_success
