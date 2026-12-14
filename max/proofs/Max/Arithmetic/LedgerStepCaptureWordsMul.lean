import Max.Arithmetic.LedgerStepCaptureWordsCore
import Mathlib.Tactic.LinearCombination

/-!
# Checked multiplication of sixteen-limb words

`append_product_spec` and `mul_magnitudes_spec` show that the extracted Horner step and product
return the exact magnitude below `2 ^ 512` and `none` otherwise. `mul_spec` relates the signed
product to the model's `word`.
-/

namespace Max.LedgerStepCapture

open Aeneas Aeneas.Std Result ControlFlow WP
open MaxLedgerStepSource
open RotationPolygonWords (radix Digits.low Digits.digit Digits.index Digits.update Digits.low_succ
  Digits.low_set_succ Digits.low_full Digits.value_lt Digits.zeros)

set_option autoImplicit false

/-! ## Checked magnitudes -/

/-- The disjunctive form of `MagChecked`. -/
private def Exact (run : Result (Option Limbs)) (value : ℕ) : Prop :=
  (∃ out, run = ok (some out) ∧ magnitude out = value) ∨
    (run = ok none ∧ radix ^ 16 ≤ value)

private theorem magChecked_of_exact {run : Result (Option Limbs)} {value : ℕ}
    (spec : Exact run value) : MagChecked run value := by
  rcases spec with ⟨out, returned, exactValue⟩ | ⟨returned, overflow⟩
  · refine ⟨some out, returned, ?_⟩
    rw [if_pos (by rw [wordBound_eq, ← exactValue]; exact magnitude_lt out), Option.map_some,
      exactValue]
  · refine ⟨none, returned, ?_⟩
    rw [if_neg (by rw [wordBound_eq]; omega), Option.map_none]

private theorem exact_of_magChecked {run : Result (Option Limbs)} {value : ℕ}
    (spec : MagChecked run value) : Exact run value := by
  obtain ⟨r, returned, map⟩ := spec
  rw [wordBound_eq] at map
  cases r with
  | none =>
    refine Or.inr ⟨returned, ?_⟩
    by_contra small
    rw [if_pos (Nat.lt_of_not_le small)] at map
    simp at map
  | some out =>
    refine Or.inl ⟨out, returned, ?_⟩
    by_cases small : value < radix ^ 16
    · rw [if_pos small] at map
      simpa using map
    · rw [if_neg small] at map
      simp at map

/-! ## Horner step -/

private theorem product_digit (x d shifted : U32) (carry : U64) (hc : carry.val < radix) :
    ∃ p t s : U64, UScalar.cast .U64 x * UScalar.cast .U64 d = ok p ∧
      p + UScalar.cast .U64 shifted = ok t ∧ t + carry = ok s ∧
      s.val = x.val * d.val + shifted.val + carry.val := by
  have hx := U32.lt_succ_max x
  have hd := U32.lt_succ_max d
  have hs := U32.lt_succ_max shifted
  change carry.val < 4294967296 at hc
  have productBound := Nat.mul_le_mul (show x.val ≤ 4294967295 by omega)
    (show d.val ≤ 4294967295 by omega)
  have pf : (UScalar.cast .U64 x).val * (UScalar.cast .U64 d).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]
    omega
  obtain ⟨p, pr, pv⟩ := spec_imp_exists (U64.mul_spec pf)
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at pv
  have tf : p.val + (UScalar.cast .U64 shifted).val ≤ U64.max := by
    rw [U32.cast_U64_val_eq, U64.max_eq]
    omega
  obtain ⟨t, tr, tv⟩ := spec_imp_exists (U64.add_spec tf)
  rw [U32.cast_U64_val_eq] at tv
  have sf : t.val + carry.val ≤ U64.max := by rw [U64.max_eq]; omega
  obtain ⟨s, sr, sv⟩ := spec_imp_exists (U64.add_spec sf)
  exact ⟨p, t, s, pr, tr, sr, by rw [sv, tv, pv]⟩

-- At position i, the carry and the last accumulator limb both have weight radix ^ i.
private theorem append_loop (acc left : Limbs) (d : U32) (a : Limbs) (carry : U64)
    (shifted : U32) (i : Usize) (bound : i.val ≤ 16) (small : carry.val < radix)
    (past : Digits.low a i.val + radix ^ i.val * (carry.val + shifted.val) =
      Digits.low left i.val * d.val + radix * Digits.low acc i.val) :
    ∃ out c hi, ledger_step.word.append_product_loop acc left d a carry shifted i =
        ok (out, c, hi) ∧
      magnitude out + radix ^ 16 * (c.val + hi.val) =
        magnitude left * d.val + radix * magnitude acc := by
  by_cases more : i.val < 16
  · let x := Digits.digit left i.val
    let high := Digits.digit acc i.val
    obtain ⟨p, t, s, pr, tr, sr, sv⟩ := product_digit x d shifted carry small
    obtain ⟨r, q, remRun, divRun, split, qSmall⟩ := split_word s
    let v := UScalar.cast .U32 r
    obtain ⟨j, inc, jv⟩ := usize_succ i 16 more
    have body : ledger_step.word.append_product_loop.body acc left d a carry shifted i =
        ok (cont (a.set i v, q, high, j)) := by
      simp only [ledger_step.word.append_product_loop.body, ledger_step.word.LIMBS,
        UScalar.lt_equiv, show (16#usize : Usize).val = 16 by simp, more, if_true,
        Digits.index left i more, Digits.index acc i more, lift, bind_tc_ok,
        ← show x = Digits.digit left i.val from rfl,
        ← show high = Digits.digit acc i.val from rfl, pr, tr, sr, remRun,
        ← show v = UScalar.cast .U32 r from rfl, Digits.update a i v more, divRun, inc]
    have limb : v.val + radix * q.val = x.val * d.val + shifted.val + carry.val := split.trans sv
    have nextPast : Digits.low (a.set i v) j.val + radix ^ j.val * (q.val + high.val) =
        Digits.low left j.val * d.val + radix * Digits.low acc j.val := by
      rw [jv, Digits.low_set_succ a i v more, Digits.low_succ left _ more,
        Digits.low_succ acc _ more, pow_succ]
      change _ = (Digits.low left i.val + radix ^ i.val * x.val) * d.val +
        radix * (Digits.low acc i.val + radix ^ i.val * high.val)
      linear_combination past + radix ^ i.val * limb
    obtain ⟨out, c, hi, run, value⟩ :=
      append_loop acc left d (a.set i v) q high j (by omega) qSmall nextPast
    refine ⟨out, c, hi, ?_, value⟩
    change loop _ (a, carry, shifted, i) = _
    rw [loop.eq_1]
    simp only [body]
    exact run
  · have finish : i.val = (16#usize : Usize).val := by change i.val = 16; omega
    refine ⟨a, carry, shifted, ?_, ?_⟩
    · change loop _ (a, carry, shifted, i) = _
      rw [loop.eq_1]
      simp [ledger_step.word.append_product_loop.body, ledger_step.word.LIMBS, UScalar.lt_equiv,
        more]
    · rw [finish, Digits.low_full, Digits.low_full, Digits.low_full] at past
      exact past
termination_by 16 - i.val
decreasing_by omega

/-- One Horner step returns `2 ^ 32 * acc + a * d` if it is below `2 ^ 512` and `none` otherwise. -/
theorem append_product_spec (acc a : Limbs) (d : U32) :
    MagChecked (ledger_step.word.append_product acc a d)
      (2 ^ 32 * magnitude acc + magnitude a * d.val) := by
  obtain ⟨out, c, hi, run, conserved⟩ := append_loop acc a d (Std.Array.repeat 16#usize 0#u32)
    0#u64 0#u32 0#usize (by decide) (by decide) (by simp)
  have value : 2 ^ 32 * magnitude acc + magnitude a * d.val =
      magnitude out + radix ^ 16 * (c.val + hi.val) := by
    rw [conserved]
    ring
  apply magChecked_of_exact
  rw [value]
  by_cases carryZero : c = 0#u64
  · by_cases highZero : hi = 0#u32
    · exact Or.inl ⟨out, by simp [ledger_step.word.append_product, run, carryZero, highZero],
        by simp [carryZero, highZero]⟩
    · refine Or.inr ⟨by simp [ledger_step.word.append_product, run, carryZero, highZero],
        overflow_of_remaining rfl ?_⟩
      have nonzero : hi.val ≠ 0 := fun h => highZero (UScalar.eq_of_val_eq h)
      omega
  · refine Or.inr ⟨by simp [ledger_step.word.append_product, run, carryZero],
      overflow_of_remaining rfl ?_⟩
    have nonzero : c.val ≠ 0 := fun h => carryZero (UScalar.eq_of_val_eq h)
    omega

/-! ## Product of magnitudes -/

-- The i low limbs of right remain to be appended to the product prefix held in acc.
private theorem mul_loop (left right acc : Limbs) (i : Usize) (bound : i.val ≤ 16) :
    Exact (ledger_step.word.mul_magnitudes_loop left right acc i)
      (magnitude acc * radix ^ i.val + magnitude left * Digits.low right i.val) := by
  by_cases more : 0 < i.val
  · have positive : (1#usize : Usize).val ≤ i.val := more
    obtain ⟨j, sub, jv, _⟩ := spec_imp_exists (Usize.sub_spec positive)
    change j.val = i.val - 1 at jv
    have next : j.val + 1 = i.val := by omega
    have inBounds : j.val < 16 := by omega
    let d := Digits.digit right j.val
    let part := 2 ^ 32 * magnitude acc + magnitude left * d.val
    have expand : magnitude acc * radix ^ i.val + magnitude left * Digits.low right i.val =
        part * radix ^ j.val + magnitude left * Digits.low right j.val := by
      rw [← next, pow_succ, Digits.low_succ right _ inBounds]
      dsimp only [part, d]
      ring
    have body (o : Option Limbs) (append : ledger_step.word.append_product acc left d = ok o) :
        ledger_step.word.mul_magnitudes_loop.body left right acc i =
          ok (match o with | some y => cont (y, j) | none => done none) := by
      cases o <;>
        simp only [ledger_step.word.mul_magnitudes_loop.body, if_pos (show 0#usize < i from more),
          sub, bind_tc_ok, Digits.index right j inBounds,
          ← show d = Digits.digit right j.val from rfl, append]
    rcases exact_of_magChecked (append_product_spec acc left d) with
      ⟨y, appended, value⟩ | ⟨appended, overflow⟩
    · change Exact (loop _ (acc, i)) _
      rw [loop.eq_1]
      simp only [body _ appended]
      rw [expand, ← show magnitude y = part from value]
      exact mul_loop left right y j inBounds.le
    · refine Or.inr ⟨?_, ?_⟩
      · change loop _ (acc, i) = _
        rw [loop.eq_1]
        simp [body _ appended]
      · rw [expand]
        have le := Nat.le_mul_of_pos_right part (Nat.pow_pos (n := j.val) (by decide : 0 < radix))
        exact overflow.trans (le.trans (Nat.le_add_right _ _))
  · have zero : i.val = 0 := by omega
    refine Or.inl ⟨acc, ?_, by simp [zero]⟩
    change loop _ (acc, i) = _
    rw [loop.eq_1]
    simp [ledger_step.word.mul_magnitudes_loop.body, UScalar.lt_equiv, more]
termination_by i.val
decreasing_by omega

/-- The product of two magnitudes is exact below `2 ^ 512` and `none` otherwise. -/
theorem mul_magnitudes_spec (a b : Limbs) :
    MagChecked (ledger_step.word.mul_magnitudes a b) (magnitude a * magnitude b) := by
  have run := mul_loop a b (Std.Array.repeat 16#usize 0#u32) 16#usize (by decide)
  rw [Digits.low_full] at run
  have zero : magnitude (Std.Array.repeat 16#usize 0#u32) = 0 := by
    simp only [magnitude, Std.Array.repeat_val, Digits.zeros]
  rw [zero, zero_mul, zero_add] at run
  apply magChecked_of_exact
  simp only [ledger_step.word.mul_magnitudes, ledger_step.word.LIMBS]
  exact run

/-! ## Signed product -/

private theorem natAbs_val (w : ledger_step.word.Word) :
    (Word.val w).natAbs = magnitude w.limbs := by
  cases h : w.negative
  · rw [word_val_of_nonnegative h, Int.natAbs_natCast]
  · rw [word_val_of_negative h, Int.natAbs_neg, Int.natAbs_natCast]

/-- The signed product is the model's `word` of the product, with a canonical sign. -/
theorem mul_spec (x y : ledger_step.word.Word) :
    WordChecked (ledger_step.word.Word.mul x y) (Word.val x * Word.val y) := by
  have natAbs : (Word.val x * Word.val y).natAbs = magnitude x.limbs * magnitude y.limbs := by
    rw [Int.natAbs_mul, natAbs_val, natAbs_val]
  obtain ⟨r, run, map⟩ := mul_magnitudes_spec x.limbs y.limbs
  cases r with
  | none =>
    have big : ¬ magnitude x.limbs * magnitude y.limbs < Max.LedgerStepReplay.wordBound := by
      intro small
      rw [if_pos small] at map
      simp at map
    refine ⟨none, by simp [ledger_step.word.Word.mul, run], ?_, by simp⟩
    simp only [Option.map_none, Max.LedgerStepReplay.word, natAbs, if_neg big]
  | some l =>
    have small : magnitude x.limbs * magnitude y.limbs < Max.LedgerStepReplay.wordBound := by
      by_contra big
      rw [if_neg big] at map
      simp at map
    rw [if_pos small, Option.map_some, Option.some_inj] at map
    obtain ⟨w, signedRun, _, wv, canonical⟩ :=
      signed_spec (x.negative != y.negative) l
    refine ⟨some w, by simp [ledger_step.word.Word.mul, run, signedRun], ?_, ?_⟩
    · simp only [Option.map_some, Max.LedgerStepReplay.word, natAbs, if_pos small, Option.some_inj]
      rw [wv, map]
      cases hx : x.negative <;> cases hy : y.negative <;>
        simp [word_val_of_negative, word_val_of_nonnegative, hx, hy]
    · intro v hv
      cases hv
      exact canonical

end Max.LedgerStepCapture
