import Navier.Stokes3ViscosityProducerCapture.LimbDivisionBits
import Navier.Stokes3ViscosityProducerCapture.LimbDivisionDouble
import Navier.Stokes3ViscosityProducerCapture.LimbDivisionMath
import Navier.Stokes3ViscosityProducerCapture.LimbCapacity
import Navier.Stokes3ViscosityProducerCapture.LimbBits
import Navier.Stokes3ViscosityProducerCapture.LimbAddSubtract

/-! Long division over the complete 160-limb register, including the overflow borrow. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

private abbrev DivState := Words × Words × U32

private def inputExpr (a : Words) (bit : U32) : Result U64 := do
  let whole ← bit / 64#u32
  let index ← lift (UScalar.cast .Usize whole)
  let word ← Array.index_usize a index
  let offset ← bit % 64#u32
  let shifted ← word >>> offset
  lift (shifted &&& 1#u64)

private theorem input_bind {T : Type} (a : Words) (bit : U32) (next : U64 → Result T) :
    (do
      let whole ← bit / 64#u32
      let index ← lift (UScalar.cast .Usize whole)
      let word ← Array.index_usize a index
      let offset ← bit % 64#u32
      let shifted ← word >>> offset
      let carry ← lift (shifted &&& 1#u64)
      next carry) = (do let carry ← inputExpr a bit; next carry) := by
  simp only [inputExpr, bind_assoc_eq]

private def setExpr (q : Words) (bit : U32) : Result Words := do
  let offset ← bit % 64#u32
  let mask ← 1#u64 <<< offset
  let whole ← bit / 64#u32
  let index ← lift (UScalar.cast .Usize whole)
  let word ← Array.index_usize q index
  let merged ← lift (word ||| mask)
  Array.update q index merged

private theorem set_bind {T : Type} (q : Words) (bit : U32) (next : Words → Result T) :
    (do
      let offset ← bit % 64#u32
      let mask ← 1#u64 <<< offset
      let whole ← bit / 64#u32
      let index ← lift (UScalar.cast .Usize whole)
      let word ← Array.index_usize q index
      let merged ← lift (word ||| mask)
      let out ← Array.update q index merged
      next out) = (do let out ← setExpr q bit; next out) := by
  simp only [setExpr, bind_assoc_eq]

private def afterSubtract (q r divisor : Words) (bit : U32) : Result (ControlFlow DivState Words) := do
  let nextR ← subtract_assign r divisor
  let offset ← bit % 64#u32
  let mask ← 1#u64 <<< offset
  let whole ← bit / 64#u32
  let index ← lift (UScalar.cast .Usize whole)
  let word ← Array.index_usize q index
  let merged ← lift (word ||| mask)
  let nextQ ← Array.update q index merged
  ok (.cont (nextQ, nextR, bit))

private theorem afterSubtract_returns (q r divisor nextR : Words) (bit : U32)
    (inside : bit.val < 10240) (qZero : 2 ^ (bit.val + 1) ∣ wordsValue q)
    (subtractCall : subtract_assign r divisor = ok nextR) :
    ∃ nextQ, afterSubtract q r divisor bit = ok (.cont (nextQ, nextR, bit)) ∧
      wordsValue nextQ = wordsValue q + 2 ^ bit.val ∧ 2 ^ bit.val ∣ wordsValue nextQ := by
  obtain ⟨nextQ, nextCall, nextValue, nextZero⟩ := spec_imp_exists (divide_set_bit_spec q bit inside qZero)
  have called : setExpr q bit = ok nextQ := nextCall
  unfold afterSubtract
  rw [subtractCall, bind_tc_ok, set_bind, called, bind_tc_ok]
  exact ⟨nextQ, rfl, nextValue, nextZero⟩

private theorem ordering_ne_lt (a b : Nat) :
    core.cmp.PartialEq.ne.trait_default
      NavierStokes3ViscosityProducerCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering
      (compare a b) .lt = ok (decide (b ≤ a)) := by
  cases h : compare a b with
  | lt =>
      have less := compare_lt_iff_lt.mp h
      have no : ¬ b ≤ a := by omega
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        NavierStokes3ViscosityProducerCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
        bind_tc_ok, no, decide_false]
      rfl
  | eq =>
      have equal := compare_eq_iff_eq.mp h
      have yes : b ≤ a := by omega
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        NavierStokes3ViscosityProducerCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
        bind_tc_ok, yes, decide_true]
      rfl
  | gt =>
      have less := compare_gt_iff_gt.mp h
      have yes : b ≤ a := by omega
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        NavierStokes3ViscosityProducerCapture.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,
        bind_tc_ok, yes, decide_true]
      rfl

private def DivInvariant (number divisor : Nat) (s : DivState) : Prop :=
  s.2.2.val ≤ 10240 ∧ wordsValue s.2.1 < divisor ∧
    2 ^ s.2.2.val ∣ wordsValue s.1 ∧
    number = divisor * wordsValue s.1 + wordsValue s.2.1 * 2 ^ s.2.2.val + number % 2 ^ s.2.2.val

private theorem quotient_final (number divisor quotient remainder : Nat) (small : remainder < divisor)
    (identity : number = divisor * quotient + remainder) : quotient = number / divisor := by
  apply Eq.symm
  apply Nat.div_eq_of_lt_le <;> nlinarith

/-- The divisor's actual active length supplies the remainder window. -/
theorem divide_loop_spec (a divisor : Words) (n window : Usize) (count : U32)
    (positive : 0 < wordsValue divisor) (nCall : length divisor = ok n)
    (windowValue : window.val = min (n.val + 1) 160)
    (countBound : count.val ≤ 10240) (magnitude : wordsValue a < 2 ^ count.val) :
    divide_loop0 a divisor window (Array.repeat 160#usize 0#u64) (Array.repeat 160#usize 0#u64)
      count ⦃ out => wordsValue out = wordsValue a / wordsValue divisor ⦄ := by
  have nMeaning := length_successful divisor n nCall
  have nBound := nMeaning.1
  have divisorSmall := length_capacity divisor n nMeaning
  have windowBound : window.val ≤ 160 := by rw [windowValue]; exact min_le_right _ _
  have nWindow : n.val ≤ window.val := by rw [windowValue]; omega
  have divisorWindow : wordsValue divisor < radix ^ window.val :=
    divisorSmall.trans_le (Nat.pow_le_pow_right (by decide) nWindow)
  unfold divide_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : DivState) => s.2.2.val)
    (inv := DivInvariant (wordsValue a) (wordsValue divisor))
    (post := fun (out : Words) => wordsValue out = wordsValue a / wordsValue divisor)
    (body := fun (s : DivState) => divide_loop0.body a divisor window s.1 s.2.1 s.2.2)
    (x := (Array.repeat 160#usize 0#u64, Array.repeat 160#usize 0#u64, count))
  · rintro ⟨quotient, remainder, bit⟩ ⟨bitBound, remainderBound, quotientZero, invariant⟩
    dsimp only at bitBound remainderBound quotientZero invariant
    unfold divide_loop0.body
    dsimp only
    by_cases zero : bit = 0#u32
    · simp only [zero, bne_self_eq_false, Bool.false_eq_true, reduceIte, spec_ok]
      have identity : wordsValue a = wordsValue divisor * wordsValue quotient + wordsValue remainder := by
        rw [zero] at invariant
        simpa only [show (0#u32).val = 0 from rfl, pow_zero, mul_one, Nat.mod_one, add_zero] using invariant
      exact quotient_final _ _ _ _ remainderBound identity
    · have bitNonzero : bit.val ≠ 0 := by
        intro equal
        exact zero (UScalar.eq_of_val_eq equal)
      have bitPositive : 0 < bit.val := Nat.pos_of_ne_zero bitNonzero
      obtain ⟨previous, previousCall, previousValue⟩ := spec_imp_exists
        (U32.sub_spec (x := bit) (y := 1#u32) (by change 1 ≤ bit.val; omega))
      have predecessor : previous.val + 1 = bit.val := by
        have h := previousValue.1
        change previous.val = bit.val - 1 at h
        omega
      have previousInside : previous.val < 10240 := by omega
      obtain ⟨input, inputCall, inputValue, inputBound⟩ := spec_imp_exists
        (divide_input_bit_spec a previous previousInside)
      have inputCalled : inputExpr a previous = ok input := inputCall
      have oldIdentity : wordsValue a = wordsValue divisor * wordsValue quotient +
          wordsValue remainder * 2 ^ (previous.val + 1) + wordsValue a % 2 ^ (previous.val + 1) := by
        simpa only [predecessor] using invariant
      have qZero : 2 ^ (previous.val + 1) ∣ wordsValue quotient := by simpa only [predecessor] using quotientZero
      have remainderSuffix : ZeroSuffix remainder window.val :=
        suffix_of_capacity remainder window.val (remainderBound.trans divisorWindow)
      obtain ⟨⟨low, carry⟩, doubleCall, carryBound, lowSuffix, doubleValue⟩ := spec_imp_exists
        (divide_double_spec remainder window input windowBound remainderSuffix inputBound)
      have preBound : 2 * wordsValue remainder + input.val < 2 * wordsValue divisor := by omega
      simp only [bne_iff_ne, if_pos zero, previousCall, bind_tc_ok]
      rw [input_bind, inputCalled, bind_tc_ok, doubleCall, bind_tc_ok]
      dsimp! only
      by_cases carried : carry ≠ 0#u64
      · simp only [if_pos carried]
        have carryNonzero : carry.val ≠ 0 := by
          intro equal
          exact carried (UScalar.eq_of_val_eq equal)
        have carryValue : carry.val = 1 := by omega
        have overflow : radix ^ window.val ≤ 2 * wordsValue remainder + input.val := by
          rw [carryValue, one_mul] at doubleValue
          omega
        have nFull : n.val = 160 := by
          by_contra notFull
          have smaller : n.val < 160 := by omega
          have windowNext : window.val = n.val + 1 := by rw [windowValue, min_eq_left (by omega)]
          have cannot := active_double_capacity (wordsValue divisor) n.val divisorSmall
          rw [← windowNext] at cannot
          omega
        have windowFull : window.val = 160 := by rw [windowValue, nFull]; decide
        have lowSmaller : wordsValue low < wordsValue divisor := by
          rw [carryValue, one_mul] at doubleValue
          omega
        obtain ⟨la, laCall, laMeaning⟩ := spec_imp_exists (length_spec low)
        have full : max la.val n.val = 160 := by rw [nFull]; exact max_eq_right laMeaning.1
        obtain ⟨nextR, subtractCall, borrow, subtractBalance⟩ := spec_imp_exists
          (subtract_assign_full_width_spec low divisor la n laCall nCall full)
        have nextBalance : wordsValue nextR + wordsValue divisor = 2 * wordsValue remainder + input.val := by
          cases borrow with
          | false => simp only [Bool.toNat_false, zero_mul, add_zero] at subtractBalance; omega
          | true =>
              simp only [Bool.toNat_true, one_mul] at subtractBalance
              rw [windowFull, carryValue, one_mul] at doubleValue
              omega
        have nextBound : wordsValue nextR < wordsValue divisor := by omega
        obtain ⟨nextQ, nextCall, nextQValue, nextQZero⟩ :=
          afterSubtract_returns quotient low divisor nextR previous previousInside qZero subtractCall
        change afterSubtract quotient low divisor previous ⦃ _ ⦄
        rw [nextCall, spec_ok]
        dsimp! only [DivInvariant]
        refine ⟨⟨previousInside.le, nextBound, nextQZero, ?_⟩, by omega⟩
        exact LimbDivisionMath.subtract _ _ _ _ _ _ _ _ oldIdentity inputValue nextBalance nextQValue
      · have carryZero : carry = 0#u64 := Classical.byContradiction carried
        have noCarry : wordsValue low = 2 * wordsValue remainder + input.val := by
          rw [carryZero] at doubleValue
          change wordsValue low + 0 * radix ^ window.val = _ at doubleValue
          simpa only [zero_mul, add_zero] using doubleValue
        simp only [if_neg carried]
        obtain ⟨order, orderCall, orderValue⟩ := spec_imp_exists (compare_spec low divisor)
        rw [orderValue] at orderCall
        rw [orderCall, bind_tc_ok, ordering_ne_lt, bind_tc_ok]
        by_cases ordered : wordsValue divisor ≤ wordsValue low
        · simp only [ordered, decide_true, reduceIte]
          obtain ⟨nextR, subtractCall, nextRValue⟩ := spec_imp_exists (subtract_assign_spec low divisor ordered)
          have nextBalance : wordsValue nextR + wordsValue divisor = 2 * wordsValue remainder + input.val := by
            rw [nextRValue, Nat.sub_add_cancel ordered, noCarry]
          have nextBound : wordsValue nextR < wordsValue divisor := by omega
          obtain ⟨nextQ, nextCall, nextQValue, nextQZero⟩ :=
            afterSubtract_returns quotient low divisor nextR previous previousInside qZero subtractCall
          change afterSubtract quotient low divisor previous ⦃ _ ⦄
          rw [nextCall, spec_ok]
          dsimp! only [DivInvariant]
          refine ⟨⟨previousInside.le, nextBound, nextQZero, ?_⟩, by omega⟩
          exact LimbDivisionMath.subtract _ _ _ _ _ _ _ _ oldIdentity inputValue nextBalance nextQValue
        · simp only [ordered, decide_false, Bool.false_eq_true, reduceIte, spec_ok]
          have newZero : 2 ^ previous.val ∣ wordsValue quotient :=
            (Nat.pow_dvd_pow 2 (by omega : previous.val ≤ previous.val + 1)).trans qZero
          refine ⟨⟨previousInside.le, Nat.lt_of_not_ge ordered, newZero, ?_⟩, by omega⟩
          exact LimbDivisionMath.keep _ _ _ _ _ _ _ oldIdentity inputValue noCarry
  · unfold DivInvariant
    dsimp only
    rw [LimbProduct.wordsValue_repeat_zero]
    refine ⟨countBound, positive, dvd_zero _, ?_⟩
    rw [mul_zero, zero_mul, zero_add, zero_add]
    exact (Nat.mod_eq_of_lt magnitude).symm

/-- The complete emitted quotient is the natural-number quotient on every positive divisor. -/
theorem divide_spec (a divisor : Words) (positive : 0 < wordsValue divisor) :
    NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.divide a divisor
      ⦃ out => wordsValue out = wordsValue a / wordsValue divisor ⦄ := by
  obtain ⟨n, nCall, nMeaning⟩ := spec_imp_exists (length_spec divisor)
  have room : 161 ≤ Usize.max :=
    (show (161 : Nat) ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1
  obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := n) (y := 1#usize) (by
      change n.val + 1 ≤ Usize.max
      have bounded := nMeaning.1
      omega))
  have nextVal : next.val = n.val + 1 := nextValue
  obtain ⟨window, windowCall, windowValue⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec next 160#usize)
  have windowVal : window.val = min (n.val + 1) 160 := by
    rw [windowValue, core.cmp.impls.OrdUsize.min_val, nextVal]
    rfl
  obtain ⟨count, countCall, countBound, magnitude⟩ := spec_imp_exists (bits_spec a)
  obtain ⟨out, outCall, outValue⟩ := spec_imp_exists
    (divide_loop_spec a divisor n window count positive nCall windowVal countBound magnitude)
  unfold NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.divide
  simp only [nCall, bind_tc_ok, nextCall, LIMBS, CERTIFICATE_LIMBS, windowCall, countCall, outCall, spec_ok]
  exact outValue

theorem divide_successful (a divisor out : Words) (positive : 0 < wordsValue divisor)
    (called : NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic.divide a divisor = ok out) :
    wordsValue out = wordsValue a / wordsValue divisor := by
  have meaning := divide_spec a divisor positive
  simpa only [called, spec_ok] using meaning

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.divide_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.divide_loop_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.divide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.divide_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.divide_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.divide_successful
