import Max.Generated.BranchHeatCutoffSource
import Max.Arithmetic.CompactBinary64

/-! Exact interpretation of the bounded dyadic cutoff arithmetic. -/

namespace Max.BranchHeatCutoffArithmetic

open Aeneas Aeneas.Std Result WP
open MaxBranchHeatCutoffSource.heat.branch_probe
open Max.CompactBinary64 (FiniteWord valueUnits)

set_option autoImplicit false

/-- Interpretation in integer units, with the scale supplied by the caller. -/
def units (x : cutoff.Dyadic) : ℕ := x.significand.val * 2 ^ x.exponent.val

theorem units_eq_zero (x : cutoff.Dyadic) : units x = 0 ↔ x.significand = 0#u128 := by
  simp [units, UScalar.eq_equiv]

def WhenSome {α : Type} (post : α → Prop) : Post (Option α)
  | none => True
  | some x => post x

theorem known_option {α : Type} {o : Option α} {p : α → Prop} (h : WhenSome p o) :
    (ok o : Result (Option α)) ⦃ WhenSome p ⦄ := (spec_ok _).mpr h

theorem checkedAdd32 (x y : U32) :
    WhenSome (fun z => z.val = x.val + y.val) (U32.checked_add x y) := by
  have h := U32.checked_add_bv_spec x y
  cases run : U32.checked_add x y with
  | none => trivial
  | some z => rw [run] at h; exact h.2.1

private theorem checkedAdd128 (x y : U128) :
    WhenSome (fun z => z.val = x.val + y.val) (U128.checked_add x y) := by
  have h := U128.checked_add_bv_spec x y
  cases run : U128.checked_add x y with
  | none => trivial
  | some z => rw [run] at h; exact h.2.1

private theorem checkedSub128 (x y : U128) :
    WhenSome (fun z => z.val + y.val = x.val) (U128.checked_sub x y) := by
  have h := U128.checked_sub_bv_spec x y
  cases run : U128.checked_sub x y with
  | none => trivial
  | some z =>
    rw [run] at h
    change z.val + y.val = x.val
    exact h.2.1 ▸ Nat.sub_add_cancel h.1

private theorem checkedMul128 (x y : U128) :
    WhenSome (fun z => z.val = x.val * y.val) (U128.checked_mul x y) := by
  have h := U128.checked_mul_bv_spec x y
  cases run : U128.checked_mul x y with
  | none => trivial
  | some z => rw [run] at h; exact h.2.1

private theorem scaled {m e f : ℕ} (order : e ≤ f) :
    m * 2 ^ (f - e) * 2 ^ e = m * 2 ^ f := by
  rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel order]

private theorem strip_power_spec (x : cutoff.Dyadic) (amount : U32) :
    cutoff.strip_power x amount ⦃ WhenSome (fun y => units y = units x) ⦄ := by
  unfold cutoff.strip_power
  split
  · simp [WhenSome]
  next outside =>
    have small : amount.val < 128 := by simpa [UScalar.le_equiv] using outside
    step as ⟨part, partVal, _⟩
    step as ⟨restored, restoredVal, _⟩
    change part.val = x.significand.val >>> amount.val at partVal
    rw [Nat.shiftRight_eq_div_pow] at partVal
    have fits : part.val * 2 ^ amount.val < 2 ^ 128 := by
      rw [partVal]
      exact (Nat.div_mul_le_self ..).trans_lt (U128.lt_succ_max x.significand)
    rw [Nat.shiftLeft_eq] at restoredVal
    simp only [U128.size, U128.numBits, UScalarTy.U128_numBits_eq] at restoredVal
    change restored.val = (part.val * 2 ^ amount.val) % (2 ^ 128) at restoredVal
    rw [Nat.mod_eq_of_lt fits] at restoredVal
    split
    · simp [WhenSome]
    next exactShift =>
      have back : restored.val = x.significand.val := by simpa using exactShift
      have value : part.val * 2 ^ amount.val = x.significand.val :=
        restoredVal.symm.trans back
      simp only [lift]
      refine spec_bind (known_option (checkedAdd32 x.exponent amount)) ?_
      rintro (_ | e) he
      · simp [WhenSome]
      change e.val = x.exponent.val + amount.val at he
      simp only [spec_ok, WhenSome, units, he, pow_add]
      rw [Nat.mul_comm (2 ^ x.exponent.val), ← Nat.mul_assoc, value]

private def stripBlocks (x : cutoff.Dyadic) : List U32 → Result (Option cutoff.Dyadic)
  | [] => cutoff.strip_power x 1#u32
  | b :: rest => do
    let stripped ← cutoff.strip_power x b
    match stripped with
    | none => ok none
    | some y => stripBlocks y rest

private theorem stripBlocks_spec (x : cutoff.Dyadic) (blocks : List U32) :
    stripBlocks x blocks ⦃ WhenSome (fun y => units y = units x) ⦄ := by
  induction blocks generalizing x with
  | nil => exact strip_power_spec x 1#u32
  | cons b rest ih =>
    rw [stripBlocks]
    refine spec_bind (strip_power_spec x b) ?_
    rintro (_ | y) hy
    · simp [WhenSome]
    change units y = units x at hy
    simpa only [hy] using ih y

section

attribute [local irreducible] cutoff.strip_power

theorem normalize_spec (significand : U128) (exponent : U32) :
    cutoff.normalize significand exponent ⦃
      WhenSome (fun y => units y = significand.val * 2 ^ exponent.val) ⦄ := by
  unfold cutoff.normalize
  split
  next h => simp [WhenSome, units, h]
  · exact stripBlocks_spec ⟨significand, exponent⟩ [64#u32, 32#u32, 16#u32, 8#u32, 4#u32, 2#u32]

end

private theorem shift_left_spec (x : U128) (amount : U32) :
    cutoff.shift_left x amount ⦃ fun out =>
      match out with
      | none => 2 ^ 128 ≤ x.val * 2 ^ amount.val
      | some y => y.val = x.val * 2 ^ amount.val ⦄ := by
  unfold cutoff.shift_left
  split
  next h => simp [h]
  next nonzero =>
    split
    next large =>
      have large : 128 ≤ amount.val := by simpa [UScalar.le_equiv] using large
      have positive : 0 < x.val := Nat.pos_of_ne_zero (fun h => nonzero (UScalar.eq_of_val_eq h))
      simp only [spec_ok]
      exact (Nat.pow_le_pow_right (by decide) large).trans
        (Nat.le_mul_of_pos_left _ positive)
    next small =>
      have small : amount.val < 128 := by simpa [UScalar.le_equiv] using small
      step as ⟨shifted, shiftedVal, _⟩
      step as ⟨restored, restoredVal, _⟩
      rw [Nat.shiftRight_eq_div_pow] at restoredVal
      rw [Nat.shiftLeft_eq] at shiftedVal
      simp only [U128.size, U128.numBits, UScalarTy.U128_numBits_eq] at shiftedVal
      change shifted.val = (x.val * 2 ^ amount.val) % (2 ^ 128) at shiftedVal
      split
      next lost =>
        simp only [spec_ok]
        by_contra! fits
        rw [Nat.mod_eq_of_lt fits] at shiftedVal
        have equal : restored.val = x.val := by
          rw [restoredVal, shiftedVal, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
        exact (by simpa using lost : restored ≠ x) (UScalar.eq_of_val_eq equal)
      next exactShift =>
        have back : restored.val = x.val := by simpa using exactShift
        have fits : x.val * 2 ^ amount.val < 2 ^ 128 := by
          have h := Nat.div_mul_le_self shifted.val (2 ^ amount.val)
          rw [← restoredVal, back] at h
          exact h.trans_lt (U128.lt_succ_max shifted)
        simpa only [spec_ok, Nat.mod_eq_of_lt fits] using shiftedVal

private theorem align_spec (x y : cutoff.Dyadic) :
    cutoff.align x y ⦃ WhenSome (fun t =>
      t.1.val * 2 ^ t.2.2.val = units x ∧ t.2.1.val * 2 ^ t.2.2.val = units y) ⦄ := by
  unfold cutoff.align
  split
  next zero => simp [WhenSome, units, zero]
  · split
    next zero => simp [WhenSome, units, zero]
    · split
      next order =>
        have order := (UScalar.le_equiv _ _).mp order
        step as ⟨d, hd, _⟩
        refine spec_bind (shift_left_spec y.significand d) ?_
        intro out ho
        cases out with
        | none => simp [WhenSome]
        | some shifted =>
          simp only [spec_ok, WhenSome, units, true_and]
          change shifted.val = y.significand.val * 2 ^ d.val at ho
          rw [ho, hd]
          exact scaled order
      next order =>
        have order : y.exponent.val ≤ x.exponent.val :=
          (le_of_lt (not_le.mp (fun h => order ((UScalar.le_equiv _ _).mpr h))))
        step as ⟨d, hd, _⟩
        refine spec_bind (shift_left_spec x.significand d) ?_
        intro out ho
        cases out with
        | none => simp [WhenSome]
        | some shifted =>
          simp only [spec_ok, WhenSome, units, and_true]
          change shifted.val = x.significand.val * 2 ^ d.val at ho
          rw [ho, hd]
          exact scaled order

theorem add_spec (x y : cutoff.Dyadic) :
    cutoff.add x y ⦃ WhenSome (fun z => units z = units x + units y) ⦄ := by
  unfold cutoff.add
  refine spec_bind (align_spec x y) ?_
  rintro (_ | ⟨l, r, e⟩) h
  · simp [WhenSome]
  obtain ⟨hl, hr⟩ := h
  change (match U128.checked_add l r with
    | none => ok none
    | some z => cutoff.normalize z e) ⦃ WhenSome (fun z => units z = units x + units y) ⦄
  change l.val * 2 ^ e.val = units x at hl
  change r.val * 2 ^ e.val = units y at hr
  have hz := checkedAdd128 l r
  cases run : U128.checked_add l r with
  | none => simp [WhenSome]
  | some z =>
    rw [run] at hz
    change z.val = l.val + r.val at hz
    simpa only [hz, Nat.add_mul, hl, hr] using normalize_spec z e

theorem subtract_spec (x y : cutoff.Dyadic) :
    cutoff.subtract x y ⦃ WhenSome (fun z => units z + units y = units x) ⦄ := by
  unfold cutoff.subtract
  refine spec_bind (align_spec x y) ?_
  rintro (_ | ⟨l, r, e⟩) h
  · simp [WhenSome]
  obtain ⟨hl, hr⟩ := h
  change (match U128.checked_sub l r with
    | none => ok none
    | some z => cutoff.normalize z e) ⦃ WhenSome (fun z => units z + units y = units x) ⦄
  change l.val * 2 ^ e.val = units x at hl
  change r.val * 2 ^ e.val = units y at hr
  have hz := checkedSub128 l r
  cases run : U128.checked_sub l r with
  | none => simp [WhenSome]
  | some z =>
    rw [run] at hz
    change z.val + r.val = l.val at hz
    refine spec_mono (normalize_spec z e) ?_
    rintro (_ | v) ho
    · trivial
    change units v = z.val * 2 ^ e.val at ho
    change units v + units y = units x
    rw [ho, ← hr, ← Nat.add_mul, hz, hl]

theorem multiply_spec (x y : cutoff.Dyadic) :
    cutoff.multiply x y ⦃ WhenSome (fun z => units z = units x * units y) ⦄ := by
  simp only [cutoff.multiply, lift]
  refine spec_bind (known_option (checkedMul128 x.significand y.significand)) ?_
  rintro (_ | m) hm
  · simp [WhenSome]
  change m.val = x.significand.val * y.significand.val at hm
  refine spec_bind (known_option (checkedAdd32 x.exponent y.exponent)) ?_
  rintro (_ | e) he
  · simp [WhenSome]
  change e.val = x.exponent.val + y.exponent.val at he
  simp only [spec_ok, WhenSome, units, hm, he, pow_add]
  ac_rfl

theorem at_most_spec (x y : cutoff.Dyadic) :
    cutoff.at_most x y ⦃ fun b => b = decide (units x ≤ units y) ⦄ := by
  unfold cutoff.at_most
  split
  next order =>
    have order := (UScalar.le_equiv _ _).mp order
    step as ⟨d, hd, _⟩
    refine spec_bind (shift_left_spec y.significand d) ?_
    intro out ho
    have shiftOrder : units x ≤ units y ↔ x.significand.val ≤ y.significand.val * 2 ^ d.val := by
      unfold units
      rw [← scaled (m := y.significand.val) order, hd, Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide))]
    cases out with
    | none =>
      have enough : x.significand.val ≤ y.significand.val * 2 ^ d.val :=
        (U128.lt_succ_max x.significand).le.trans ho
      simp [shiftOrder, enough]
    | some s =>
      change s.val = y.significand.val * 2 ^ d.val at ho
      simp [UScalar.le_equiv, shiftOrder, ho]
  next order =>
    have order : y.exponent.val ≤ x.exponent.val :=
      (le_of_lt (not_le.mp (fun h => order ((UScalar.le_equiv _ _).mpr h))))
    step as ⟨d, hd, _⟩
    refine spec_bind (shift_left_spec x.significand d) ?_
    intro out ho
    have shiftOrder : units x ≤ units y ↔ x.significand.val * 2 ^ d.val ≤ y.significand.val := by
      unfold units
      rw [← scaled (m := x.significand.val) order, hd, Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide))]
    cases out with
    | none =>
      have tooSmall : ¬x.significand.val * 2 ^ d.val ≤ y.significand.val :=
        not_le.mpr ((U128.lt_succ_max y.significand).trans_le ho)
      simp [shiftOrder, tooSmall]
    | some s =>
      change s.val = x.significand.val * 2 ^ d.val at ho
      simp [UScalar.le_equiv, shiftOrder, ho]

/-- Accepted input words are finite, and the decoded magnitude is their
nonnegative value in minimum-subnormal units. -/
theorem decode_spec (word : U64) :
    cutoff.decode word ⦃ WhenSome (fun d => FiniteWord word ∧ (units d : ℤ) = valueUnits word) ⦄ := by
  unfold cutoff.decode
  split
  next negZero =>
    have wordZero : valueUnits word = 0 := by rw [negZero]; decide +kernel
    have finite : FiniteWord word := by rw [negZero]; unfold FiniteWord; decide +kernel
    refine spec_mono (normalize_spec 0#u128 0#u32) ?_
    rintro (_ | d) hd
    · trivial
    have val : units d = 0 := by simpa [WhenSome] using hd
    exact ⟨finite, by simp [val, wordZero]⟩
  · split
    · simp [WhenSome]
    next admitted =>
      have belowInf : word.val < 9218868437227405312 := by
        simpa [UScalar.le_equiv] using admitted
      have belowSign : word.val < 2 ^ 63 := by omega
      have finite : FiniteWord word := by
        unfold FiniteWord
        rw [Max.CompactBinary64.magnitudeCode_eq, Nat.mod_eq_of_lt belowSign]
        exact belowInf
      have sign : Max.CompactBinary64.isNegative word = false := by
        unfold Max.CompactBinary64.isNegative
        rw [BitVec.msb_eq_decide]
        exact decide_eq_false (Nat.not_le.mpr belowSign)
      have nonnegative : 0 ≤ valueUnits word := by simp [valueUnits, sign]
      have restore (d : cutoff.Dyadic) (hd : units d = (valueUnits word).natAbs) :
          FiniteWord word ∧ (units d : ℤ) = valueUnits word :=
        ⟨finite, by rw [hd, Int.natAbs_of_nonneg nonnegative]⟩
      have rightShift : (word >>> 52#i32 : Result U64) = ok ⟨word.bv >>> 52⟩ := rfl
      have implicitBit : (1#u128 <<< 52#i32 : Result U128) = ok 4503599627370496#u128 := rfl
      simp only [rightShift, implicitBit, lift, bind_tc_ok]
      let e : U32 := UScalar.cast .U32 ((⟨word.bv >>> 52⟩ : U64) &&& 2047#u64)
      let m : U128 := UScalar.cast .U128 (word &&& 4503599627370495#u64)
      have eVal : e.val = (word.val / 2 ^ 52) % 2 ^ 11 := by
        unfold e
        rw [UScalar.cast_val_eq, UScalar.val_and]
        change ((word.bv >>> 52).toNat &&& (2 ^ 11 - 1)) % 2 ^ 32 = _
        rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 2 ^ 11)).trans (by decide))
      have mVal : m.val = word.val % 2 ^ 52 := by
        unfold m
        rw [UScalar.cast_val_eq, UScalar.val_and]
        change (word.val &&& (2 ^ 52 - 1)) % 2 ^ 128 = _
        rw [Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 2 ^ 52)).trans (by decide))
      have decodeValue : (valueUnits word).natAbs =
          (if e.val = 0 then m.val else 2 ^ 52 + m.val) * 2 ^ (e.val - 1) := by
        rw [Max.CompactBinary64.natAbs_valueUnits_fields, eVal, mVal]
      change (if e = 0#u32 then cutoff.normalize m 0#u32 else do
        let a ← 4503599627370496#u128 + m
        let b ← e - 1#u32
        cutoff.normalize a b) ⦃ WhenSome (fun d => FiniteWord word ∧ (units d : ℤ) = valueUnits word) ⦄
      split
      next zero =>
        have zero : e.val = 0 := congrArg UScalar.val zero
        refine spec_mono (normalize_spec m 0#u32) ?_
        rintro (_ | d) hd
        · trivial
        apply restore d
        simpa [WhenSome, decodeValue, zero] using hd
      next nonzero =>
        have nonzero : e.val ≠ 0 := fun h => nonzero (UScalar.eq_of_val_eq h)
        have positive : 0 < e.val := Nat.pos_of_ne_zero nonzero
        have mSmall : m.val < 2 ^ 52 := by rw [mVal]; exact Nat.mod_lt _ (by decide)
        step as ⟨a, ha⟩
        step as ⟨b, hb, _⟩
        refine spec_mono (normalize_spec a b) ?_
        rintro (_ | d) hd
        · trivial
        apply restore d
        simpa [WhenSome, decodeValue, nonzero, ha, hb] using hd

end Max.BranchHeatCutoffArithmetic
