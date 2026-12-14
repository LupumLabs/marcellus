import Navier.Stokes3ViscosityProducerCapture.LimbGcdMath
import Navier.Stokes3ViscosityProducerCapture.LimbShiftLeft
import Navier.Stokes3ViscosityProducerCapture.LimbAddSubtract

/-! The emitted binary gcd preserves the integer gcd and its common power of two. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private theorem odd_positive (n : Nat) (odd : Odd n) : 0 < n := by
  obtain ⟨k, h⟩ := odd
  omega

theorem gcd_loop_spec (a b : Words) (aOdd : Odd (wordsValue a)) (bOdd : Odd (wordsValue b)) :
    gcd_loop b a ⦃ out => wordsValue out = Nat.gcd (wordsValue a) (wordsValue b) ⦄ := by
  let expected := Nat.gcd (wordsValue a) (wordsValue b)
  unfold gcd_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Words × Words) => wordsValue s.1 + wordsValue s.2)
    (inv := fun (s : Words × Words) => Odd (wordsValue s.2) ∧ Odd (wordsValue s.1) ∧
      Nat.gcd (wordsValue s.2) (wordsValue s.1) = expected)
    (post := fun (out : Words) => wordsValue out = expected)
    (body := fun (s : Words × Words) => gcd_loop.body s.1 s.2)
    (x := (b, a))
  · rintro ⟨currentB, currentA⟩ ⟨oddA, oddB, invariant⟩
    dsimp only at oddA oddB invariant
    have aPositive := odd_positive _ oddA
    have bPositive := odd_positive _ oddB
    obtain ⟨order, orderCall, orderValue⟩ := spec_imp_exists (compare_spec currentA currentB)
    rw [orderValue] at orderCall
    unfold gcd_loop.body
    rw [orderCall, bind_tc_ok]
    cases comparison : compare (wordsValue currentA) (wordsValue currentB) with
    | lt =>
        have less := compare_lt_iff_lt.mp comparison
        obtain ⟨difference, differenceCall, differenceValue⟩ :=
          spec_imp_exists (subtract_assign_spec currentB currentA less.le)
        have nonzero : wordsValue difference ≠ 0 := by rw [differenceValue]; omega
        obtain ⟨count, countCall, _, divides, oddQuotient⟩ :=
          spec_imp_exists (trailing_zeros_spec difference nonzero)
        obtain ⟨quotient, quotientCall, quotientValue⟩ := spec_imp_exists (shift_right_spec difference count)
        simp only [differenceCall, bind_tc_ok, countCall, quotientCall, spec_ok]
        refine ⟨⟨oddA, ?_, ?_⟩, ?_⟩
        · simpa only [quotientValue] using oddQuotient
        · have same := LimbGcdMath.strip_odd (wordsValue difference) (wordsValue currentA) count.val divides oddA
          rw [differenceValue, Nat.gcd_sub_self_left less.le] at same
          rw [quotientValue, differenceValue, Nat.gcd_comm, same, Nat.gcd_comm]
          exact invariant
        · have bounded := Nat.div_le_self (wordsValue difference) (2 ^ count.val)
          rw [differenceValue] at bounded
          rw [quotientValue, differenceValue]
          omega
    | eq =>
        simp only [spec_ok]
        have same := compare_eq_iff_eq.mp comparison
        simpa only [← same, Nat.gcd_self] using invariant
    | gt =>
        have less := compare_gt_iff_gt.mp comparison
        obtain ⟨difference, differenceCall, differenceValue⟩ :=
          spec_imp_exists (subtract_assign_spec currentA currentB less.le)
        have nonzero : wordsValue difference ≠ 0 := by rw [differenceValue]; omega
        obtain ⟨count, countCall, _, divides, oddQuotient⟩ :=
          spec_imp_exists (trailing_zeros_spec difference nonzero)
        obtain ⟨quotient, quotientCall, quotientValue⟩ := spec_imp_exists (shift_right_spec difference count)
        simp only [differenceCall, bind_tc_ok, countCall, quotientCall, spec_ok]
        refine ⟨⟨?_, oddB, ?_⟩, ?_⟩
        · simpa only [quotientValue] using oddQuotient
        · have same := LimbGcdMath.strip_odd (wordsValue difference) (wordsValue currentB) count.val divides oddB
          rw [differenceValue, Nat.gcd_sub_self_left less.le] at same
          rw [quotientValue, differenceValue, same]
          exact invariant
        · have bounded := Nat.div_le_self (wordsValue difference) (2 ^ count.val)
          rw [differenceValue] at bounded
          rw [quotientValue, differenceValue]
          omega
  · exact ⟨aOdd, bOdd, rfl⟩

/-- The final shift fits because its exact integer value is the original gcd. -/
theorem gcd_spec (a b : Words) (aNonzero : wordsValue a ≠ 0) (bNonzero : wordsValue b ≠ 0) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.gcd a b
      ⦃ out => wordsValue out = Nat.gcd (wordsValue a) (wordsValue b) ⦄ := by
  obtain ⟨za, zaCall, _, aDivides, aOdd⟩ := spec_imp_exists (trailing_zeros_spec a aNonzero)
  obtain ⟨zb, zbCall, _, bDivides, bOdd⟩ := spec_imp_exists (trailing_zeros_spec b bNonzero)
  obtain ⟨aa, aaCall, aaValue⟩ := spec_imp_exists (shift_right_spec a za)
  obtain ⟨bb, bbCall, bbValue⟩ := spec_imp_exists (shift_right_spec b zb)
  obtain ⟨common, commonCall, commonValue⟩ := spec_imp_exists
    (gcd_loop_spec aa bb (by simpa only [aaValue] using aOdd) (by simpa only [bbValue] using bOdd))
  obtain ⟨count, countCall, countValue⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_U32.spec za zb)
  have countVal : count.val = min za.val zb.val := by
    rw [countValue]
    exact core.cmp.impls.OrdU32.min_val za zb
  have restored : wordsValue common * 2 ^ count.val = Nat.gcd (wordsValue a) (wordsValue b) := by
    rw [commonValue, aaValue, bbValue, countVal, Nat.mul_comm]
    exact (LimbGcdMath.restore _ _ _ _ aDivides bDivides aOdd bOdd).symm
  have fits : wordsValue common * 2 ^ count.val < radix ^ 160 := by
    rw [restored]
    have bounded := Nat.gcd_le_left (wordsValue b) (Nat.pos_of_ne_zero aNonzero)
    exact bounded.trans_lt (prefix_bound a.val 160)
  obtain ⟨out, outCall, outValue⟩ := shift_left_fits common count fits
  unfold NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.gcd
  simp only [zaCall, bind_tc_ok, zbCall, aaCall, bbCall, commonCall, countCall, outCall,
    NavierStokes3ViscosityProducerCapture.core.result.Result.unwrap_or, spec_ok]
  exact outValue.trans restored

theorem gcd_successful (a b out : Words) (aNonzero : wordsValue a ≠ 0) (bNonzero : wordsValue b ≠ 0)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.gcd a b = ok out) :
    wordsValue out = Nat.gcd (wordsValue a) (wordsValue b) := by
  have meaning := gcd_spec a b aNonzero bNonzero
  simpa only [called, spec_ok] using meaning

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.gcd_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.gcd_loop_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.gcd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.gcd_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.gcd_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.gcd_successful
