import Navier.XPatchPressureRatioCapture.Funs
import Mathlib.Tactic

open Aeneas Aeneas.Std Result WP
open NavierXPatchPressureRatioCapture.cartesian.stokes3.certificate.dyadic

namespace Navier.XPatchPressureRatioCapture

set_option maxHeartbeats 1800000

private abbrev half128 : U128 := 664613997892457936451903530140172288#u128
private abbrev top128 : U128 := 1329227995784915872903807060280344576#u128

private theorem half_word : HALF = ok half128 := by
  change NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.HALF = _
  rw [NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.HALF.eq_def,
    NavierStokes3DyadicProductCapture.cartesian.stokes3.certificate.dyadic.DYADIC_BITS.eq_def]
  rfl

private theorem word_width (n : U128) : n.val < 2 ^ 128 := n.hBounds

/-- The high bit and wrapped low word encode the exact doubled remainder. -/
private theorem doubled_parts (r high low : U128)
    (highVal : high.val = r.val / 2 ^ 127)
    (lowVal : low.val = (r.val * 2) % 2 ^ 128) :
    high.val ≤ 1 ∧ low.val + high.val * 2 ^ 128 = r.val * 2 := by
  have bound := word_width r
  have quotient : (r.val * 2) / 2 ^ 128 = high.val := by
    rw [highVal]
    omega
  refine ⟨by omega, ?_⟩
  rw [Nat.mul_comm high.val (2 ^ 128), lowVal, ← quotient]
  exact Nat.mod_add_div (r.val * 2) (2 ^ 128)

private theorem reduced_word (denominator r high low : U128)
    (proper : r.val < denominator.val)
    (highBound : high.val ≤ 1)
    (split : low.val + high.val * 2 ^ 128 = r.val * 2)
    (taken : denominator.val ≤ r.val * 2) :
    (core.num.U128.wrapping_sub low denominator).val + denominator.val = r.val * 2 := by
  have dWidth := word_width denominator
  rw [core.num.U128.wrapping_sub_val_eq, UScalar.size_UScalarTyU128,
    show U128.size = 2 ^ 128 from U128.size_eq]
  by_cases h : high.val = 0
  · rw [h, zero_mul, add_zero] at split
    have lowDiff : low.val - denominator.val < 2 ^ 128 := by omega
    have regroup : low.val + (2 ^ 128 - denominator.val) =
        low.val - denominator.val + 2 ^ 128 := by omega
    rw [regroup, Nat.add_mod_right, Nat.mod_eq_of_lt lowDiff]
    omega
  · have highOne : high.val = 1 := by omega
    rw [highOne, one_mul] at split
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cont_step (denominator q r : U128) (e : I64)
    (small : q.val < 2 ^ 120) (proper : r.val < denominator.val)
    (elo : -248 ≤ e.val) (ehi : e.val ≤ 0) :
    ∃ q' r' e', divide_loop.body denominator q r e = ok (.cont (q', r', e')) ∧
      q'.val ≤ q.val * 2 + 1 ∧ r'.val < denominator.val ∧
      q'.val * denominator.val + r'.val = 2 * (q.val * denominator.val + r.val) ∧
      e'.val = e.val - 1 := by
  have smallWord : q < top128 := (UScalar.lt_equiv _ _).2 small
  obtain ⟨high, highCall, highVal, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec r 127#i32 (by decide) (by decide))
  obtain ⟨low, lowCall, lowVal, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec r 1#i32 (by decide) (by decide))
  obtain ⟨twice, twiceCall, twiceVal, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec q 1#i32 (by decide) (by decide))
  change high.val = r.val >>> 127 at highVal
  change low.val = (r.val <<< 1) % U128.size at lowVal
  change twice.val = (q.val <<< 1) % U128.size at twiceVal
  rw [show U128.size = 2 ^ 128 from U128.size_eq] at lowVal twiceVal
  rw [Nat.shiftRight_eq_div_pow] at highVal
  rw [Nat.shiftLeft_eq, pow_one] at lowVal twiceVal
  rw [Nat.mod_eq_of_lt (by omega)] at twiceVal
  obtain ⟨highBound, split⟩ := doubled_parts r high low highVal lowVal
  have setOne : (twice ||| 1#u128).val = q.val * 2 + 1 := by
    rw [UScalar.val_or, twiceVal]
    change q.val * 2 ||| 1 = q.val * 2 + 1
    rw [Nat.mul_comm q.val 2]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) q.val).symm
  have lower : I64.min ≤ e.val - (1#i64).val := by
    rw [I64.min_eq]
    change -9223372036854775808 ≤ e.val - 1
    omega
  have upper : e.val - (1#i64).val ≤ I64.max := by
    rw [I64.max_eq]
    change e.val - 1 ≤ 9223372036854775807
    omega
  obtain ⟨prev, prevCall, prevVal⟩ := spec_imp_exists (I64.sub_spec lower upper)
  change prev.val = e.val - 1 at prevVal
  let nextR := core.num.U128.wrapping_sub low denominator
  have onTake (taken : denominator.val ≤ r.val * 2) :
      (twice ||| 1#u128).val ≤ q.val * 2 + 1 ∧ nextR.val < denominator.val ∧
      (twice ||| 1#u128).val * denominator.val + nextR.val =
        2 * (q.val * denominator.val + r.val) ∧ prev.val = e.val - 1 := by
    have rv := reduced_word denominator r high low proper highBound split taken
    change nextR.val + denominator.val = r.val * 2 at rv
    refine ⟨setOne.le, by omega, ?_, prevVal⟩
    rw [setOne, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm q.val 2, Nat.mul_comm _ 2,
      Nat.mul_add, Nat.mul_comm 2 r.val, ← rv]
    omega
  unfold divide_loop.body
  rw [half_word, bind_tc_ok]
  have topCall : half128 <<< 1#i32 = ok top128 := rfl
  rw [topCall, bind_tc_ok, if_pos smallWord, highCall, bind_tc_ok, lowCall, bind_tc_ok,
    twiceCall, bind_tc_ok]
  by_cases highOne : high = 1#u128
  · have hv : high.val = 1 := by rw [highOne]; rfl
    have width := word_width denominator
    refine ⟨twice ||| 1#u128, nextR, prev, ?_, onTake (by omega)⟩
    simp [if_pos highOne, lift, prevCall, nextR]
  · by_cases lowLarge : low ≥ denominator
    · have dv := (UScalar.le_equiv _ _).1 lowLarge
      refine ⟨twice ||| 1#u128, nextR, prev, ?_, onTake (by omega)⟩
      simp [dv, lift, prevCall, nextR]
    · have highZero : high.val = 0 := by
        have hn : high.val ≠ 1 := by
          intro h
          exact highOne (UScalar.eq_of_val_eq h)
        omega
      have lowSmall : low.val < denominator.val := by
        have := lowLarge
        rw [ge_iff_le, UScalar.le_equiv] at this
        omega
      rw [highZero, zero_mul, add_zero] at split
      refine ⟨twice, low, prev, ?_, by omega, lowSmall, ?_, prevVal⟩
      · simp [if_neg highOne, Nat.not_le_of_lt lowSmall, prevCall]
      · rw [twiceVal, split, Nat.mul_right_comm q.val 2, Nat.mul_comm _ 2,
          Nat.mul_add, Nat.mul_comm 2 r.val]

private def invariant (n d : U128) (q r : U128) (e : I64) : Prop :=
  ∃ k : ℕ, k ≤ 248 ∧ e.val = -(k : ℤ) ∧
    q.val * d.val + r.val = n.val * 2 ^ k ∧ r.val < d.val ∧ (0 < k → q.val < 2 ^ 121)

private theorem steps_left (n d q r : U128) (k : ℕ) (positive : 0 < n.val) (kBound : k ≤ 248)
    (balanced : q.val * d.val + r.val = n.val * 2 ^ k) (small : q.val < 2 ^ 120)
    (proper : r.val < d.val) : k < 248 := by
  by_contra saturated
  have ke : k = 248 := by omega
  subst k
  have a : q.val * d.val + r.val < (q.val + 1) * d.val := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have b : (q.val + 1) * d.val ≤ 2 ^ 120 * d.val := Nat.mul_le_mul_right _ (by omega)
  have c : 2 ^ 120 * d.val < 2 ^ 120 * 2 ^ 128 :=
    Nat.mul_lt_mul_of_pos_left (word_width d) (by decide)
  have d' : 1 * 2 ^ 248 ≤ n.val * 2 ^ 248 := Nat.mul_le_mul_right _ (by omega)
  rw [← balanced] at d'
  norm_num at c d'
  omega

private theorem loop_words (n d q r : U128) (e : I64) (positive : 0 < n.val)
    (start : invariant n d q r e) :
    divide_loop d q r e ⦃ out => invariant n d out.1 out.2.1 out.2.2 ∧ 2 ^ 120 ≤ out.1.val ⦄ := by
  unfold divide_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, exp) => (248 + exp.val).toNat)
    (inv := fun (u, v, exp) => invariant n d u v exp)
  · rintro ⟨u, v, exp⟩ ⟨k, kBound, expVal, balanced, proper, qBound⟩
    dsimp only
    by_cases small : u.val < 2 ^ 120
    · have taking := steps_left n d u v k positive kBound balanced small proper
      obtain ⟨u', v', exp', bodyCall, ub, vb, step, newExponent⟩ :=
        cont_step d u v exp small proper (by omega) (by omega)
      rw [bodyCall, spec_ok]
      change invariant n d u' v' exp' ∧ (248 + exp'.val).toNat < (248 + exp.val).toNat
      refine ⟨⟨k + 1, by omega, by omega, ?_, vb, by omega⟩, by omega⟩
      rw [step, balanced, pow_succ]
      ac_rfl
    · have enough : ¬u < top128 := fun h => small ((UScalar.lt_equiv _ _).1 h)
      have topCall : half128 <<< 1#i32 = ok top128 := rfl
      unfold divide_loop.body
      rw [half_word, bind_tc_ok, topCall, bind_tc_ok, if_neg enough, spec_ok]
      change invariant n d u v exp ∧ 2 ^ 120 ≤ u.val
      exact ⟨⟨k, kBound, expVal, balanced, proper, qBound⟩, by omega⟩
  · exact start

/-- The original divide has no artificial exponent or fixed fractional precision.
Its stopped quotient and exact remainder specify the full scaled input. -/
theorem divide_words (n d : U128) (nPositive : 0 < n.val) (dPositive : 0 < d.val) :
    ∃ (q : U128) (e : I64) (k : ℕ) (r : U128), divide n d = ok (q, e, r != 0#u128) ∧ k ≤ 248 ∧
      e.val = -(k : ℤ) ∧ 2 ^ 120 ≤ q.val ∧ q.val * d.val + r.val = n.val * 2 ^ k ∧
      r.val < d.val ∧ (0 < k → q.val < 2 ^ 121) := by
  have nNonzero : n ≠ 0#u128 := by intro h; rw [h] at nPositive; exact (by decide : ¬0 < (0#u128 : U128).val) nPositive
  obtain ⟨q, qc, qv⟩ := spec_imp_exists (U128.div_spec n (by omega : d.val ≠ 0))
  obtain ⟨r, rc, rv⟩ := spec_imp_exists (U128.rem_spec n (by omega : d.val ≠ 0))
  have initial : invariant n d q r 0#i64 := by
    refine ⟨0, by decide, rfl, ?_, ?_, by omega⟩
    · rw [qv, rv, pow_zero, Nat.mul_one, Nat.mul_comm _ d.val, Nat.add_comm]
      exact Nat.mod_add_div n.val d.val
    · rw [rv]
      exact Nat.mod_lt _ dPositive
  obtain ⟨⟨q', r', e'⟩, lc, ⟨k, kb, ev, step, rb, qb⟩, enough⟩ :=
    spec_imp_exists (loop_words n d q r 0#i64 nPositive initial)
  refine ⟨q', e', k, r', ?_, kb, ev, enough, step, rb, qb⟩
  unfold divide
  rw [if_neg nNonzero, qc, bind_tc_ok, rc, bind_tc_ok, lc]
  rfl

theorem divide_zero (d : U128) : divide 0#u128 d = ok (0#u128, 0#i64, false) := by
  unfold divide
  rw [if_pos rfl]

private theorem exponent_unique (n d : ℕ) (q r k q' r' k' : ℕ)
    (top : 2 ^ 120 ≤ q) (top' : 2 ^ 120 ≤ q')
    (balanced : q * d + r = n * 2 ^ k) (balanced' : q' * d + r' = n * 2 ^ k')
    (reduced : r < d) (reduced' : r' < d)
    (short : 0 < k → q < 2 ^ 121) (short' : 0 < k' → q' < 2 ^ 121) : k = k' := by
  have cannot : ∀ (a b u v i j : ℕ), i < j → 2 ^ 120 ≤ a →
      (0 < j → b < 2 ^ 121) → v < d →
      a * d + u = n * 2 ^ i → b * d + v = n * 2 ^ j → False := by
    intro a b u v i j ij atop bshort vreduced av bv
    have aScale : 2 ^ 120 * d ≤ n * 2 ^ i := by
      rw [← av]
      exact (Nat.mul_le_mul_right d atop).trans (Nat.le_add_right _ _)
    have bScale : n * 2 ^ j < 2 ^ 121 * d := by
      rw [← bv]
      have step : b * d + v < (b + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
      exact step.trans_le (Nat.mul_le_mul_right d (by have := bshort (by omega); omega))
    have scale : 2 ^ 121 * d ≤ n * 2 ^ j := calc
      2 ^ 121 * d = (2 ^ 120 * d) * 2 := by rw [show 121 = 120 + 1 by decide, pow_succ]; ac_rfl
      _ ≤ (n * 2 ^ i) * 2 := Nat.mul_le_mul_right 2 aScale
      _ = n * 2 ^ (i + 1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ n * 2 ^ j := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) ij)
    omega
  exact le_antisymm (by
    by_contra h
    exact cannot q' q r' r k' k (by omega) top' short reduced balanced' balanced) (by
    by_contra h
    exact cannot q q' r r' k k' (by omega) top short' reduced' balanced balanced')

/-- Dividing both input words by a positive common factor preserves the exact source
quotient, exponent and sticky bit. This includes both directions and signed zero
when the shared round is called with the same sign. -/
theorem divide_common_factor (n d n' d' : U128) (g : ℕ) (gPositive : 0 < g)
    (dPositive : 0 < d'.val) (numerator : n.val = g * n'.val)
    (denominator : d.val = g * d'.val) : divide n d = divide n' d' := by
  by_cases empty : n'.val = 0
  · have n'Zero : n' = 0#u128 := UScalar.eq_of_val_eq empty
    have nZero : n = 0#u128 := UScalar.eq_of_val_eq (by rw [numerator, empty, mul_zero]; rfl)
    rw [nZero, n'Zero, divide_zero, divide_zero]
  · obtain ⟨q, e, k, r, actual, _, ev, top, balance, remainder, normal⟩ :=
      divide_words n d (by rw [numerator]; positivity) (by rw [denominator]; positivity)
    obtain ⟨q', e', k', r', actual', _, ev', top', balance', remainder', normal'⟩ :=
      divide_words n' d' (by omega) dPositive
    have rescaled : q'.val * d.val + g * r'.val = n.val * 2 ^ k' := by
      rw [denominator, numerator, Nat.mul_assoc, ← balance']
      ring
    have rBound : g * r'.val < d.val := by
      rw [denominator]
      exact Nat.mul_lt_mul_of_pos_left remainder' gPositive
    have kEq := exponent_unique n.val d.val q.val r.val k q'.val (g * r'.val) k'
      top top' balance rescaled remainder rBound normal normal'
    subst k'
    have quotient_unique (a b : ℕ) (rest : b < d.val) : (a * d.val + b) / d.val = a := by
      have dp : 0 < d.val := by omega
      rw [Nat.mul_comm a d.val, Nat.add_comm, Nat.add_mul_div_left _ _ dp,
        Nat.div_eq_of_lt rest, Nat.zero_add]
    have qEq : q.val = q'.val := by
      have h := congrArg (fun t : ℕ => t / d.val) (balance.trans rescaled.symm)
      simpa only [quotient_unique _ _ remainder, quotient_unique _ _ rBound] using h
    have rEq : r.val = g * r'.val := by
      rw [qEq] at balance
      omega
    have flags : (r != 0#u128) = (r' != 0#u128) := by
      have z (a : U128) : a = 0#u128 ↔ a.val = 0 :=
        ⟨fun h => by subst a; rfl, fun h => UScalar.eq_of_val_eq (show a.val = (0#u128 : U128).val from h)⟩
      have iffZero : r = 0#u128 ↔ r' = 0#u128 := by
        rw [z, z, rEq, Nat.mul_eq_zero]
        omega
      by_cases h : r = 0#u128
      · simp [h, iffZero.mp h]
      · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr (mt iffZero.mpr h)]
    have eEq : e = e' := IScalar.eq_of_val_eq (ev.trans ev'.symm)
    rw [actual, actual', UScalar.eq_of_val_eq qEq, eEq, flags]

end Navier.XPatchPressureRatioCapture

/-- info: 'Navier.XPatchPressureRatioCapture.divide_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.divide_words

/-- info: 'Navier.XPatchPressureRatioCapture.divide_common_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.XPatchPressureRatioCapture.divide_common_factor
