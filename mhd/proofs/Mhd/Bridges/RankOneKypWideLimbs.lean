import Mhd.Generated.RankOneKypWideWitness

/-! Integer semantics for the fixed-width operations used by the wide witness checker. -/

namespace Mhd.RankOneKypWideLimbs

open Aeneas Aeneas.Std Result WP ControlFlow
open Mhd.Generated.RankOneKypWideWitness.wide_witness

set_option autoImplicit false

private abbrev Words := Array U64 48#usize

private def radix : ℕ := 2 ^ 64

private theorem radix_pos : 0 < radix := by decide

private def limb (words : Words) (i : ℕ) : U64 :=
  words.val[i]?.getD 0#u64

private def partialValue (words : Words) : ℕ → ℕ
  | 0 => 0
  | i + 1 => partialValue words i + radix ^ i * (limb words i).val

private def magnitude (words : Words) : ℕ := partialValue words 48

/-- Integer represented by the extracted sign bit and little-endian magnitude. -/
def value (x : limbs.Int) : ℤ :=
  if x.negative then -(magnitude x.words : ℤ) else magnitude x.words

private theorem length (words : Words) : words.val.length = 48 := words.property

private theorem read (words : Words) (i : Usize) (hi : i.val < 48) :
    words.index_usize i = ok (limb words i.val) := by
  have hlen : i.val < words.val.length := by rwa [length]
  obtain ⟨v, hv, hval⟩ := spec_imp_exists (Array.index_usize_spec words i hlen)
  rw [hv]
  congr 1
  simpa [limb, List.getElem?_eq_getElem hlen, Array.getElem!_Nat_eq,
    List.getElem!_eq_getElem?_getD] using hval

private theorem write (words : Words) (i : Usize) (v : U64) (hi : i.val < 48) :
    ∃ out, words.update i v = ok out ∧
      ∀ k, limb out k = if k = i.val then v else limb words k := by
  have hlen : i.val < words.val.length := by rwa [length]
  obtain ⟨out, hout, hlist⟩ := spec_imp_exists (Array.update_spec words i v hlen)
  refine ⟨out, hout, fun k => ?_⟩
  rw [hlist]
  by_cases heq : k = i.val
  · subst k
    simp [limb, List.getElem?_set_self hlen]
  · simp [limb, heq, List.getElem?_set_ne (Ne.symm heq)]

private theorem partial_congr (a b : Words) (i : ℕ)
    (h : ∀ k < i, limb a k = limb b k) : partialValue a i = partialValue b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [partialValue, ih (fun k hk => h k (by omega)), h i (by omega)]

private theorem partial_write {words out : Words} {i : ℕ} {v : U64}
    (h : ∀ k, limb out k = if k = i then v else limb words k) :
    partialValue out (i + 1) = partialValue words i + radix ^ i * v.val := by
  rw [partialValue, partial_congr out words i, h i, if_pos rfl]
  intro k hk
  rw [h k, if_neg (by omega)]

private theorem partial_extend_zero (words : Words) (i count : ℕ)
    (h : ∀ k, i ≤ k → k < i + count → limb words k = 0#u64) :
    partialValue words (i + count) = partialValue words i := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [show i + (count + 1) = i + count + 1 by omega, partialValue, h (i + count) (by omega)
      (by omega), ih (fun k hk1 hk2 => h k hk1 (by omega))]
    simp

private theorem limb_zero (i : ℕ) : limb (Array.repeat 48#usize 0#u64) i = 0#u64 := by
  exact List.getElem?_getD_replicate_default_eq 0#u64 48 i

private theorem magnitude_zero : magnitude (Array.repeat 48#usize 0#u64) = 0 := by
  simpa [magnitude, partialValue] using
    partial_extend_zero (Array.repeat 48#usize 0#u64) 0 48 (fun k _ _ => limb_zero k)

private theorem word_lt (x : U64) : x.val < radix := x.hmax

private theorem u128_max : U128.max = radix ^ 2 - 1 := by
  rw [U128.max_eq]
  decide

private theorem u128_lt (x : U128) : x.val < radix ^ 2 := by
  have := x.hmax
  simpa [radix] using this

private theorem widen (x : U64) : (UScalar.cast .U128 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U128 x (by decide)

private theorem low (x : U128) : (UScalar.cast .U64 x).val = x.val % radix := by
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits]
  simp [BitVec.toNat_setWidth, radix]

private theorem high (x : U128) :
    ∃ y : U128, x >>> 64#i32 = ok y ∧ y.val = x.val / radix := by
  obtain ⟨y, hy, hval⟩ := spec_imp_exists
    (UScalar.ShiftRight_IScalar_spec (x := x) (y := 64#i32) (by decide) (by decide))
  exact ⟨y, hy, by simpa [radix, Nat.shiftRight_eq_div_pow] using hval.1⟩

private theorem high_lt {x y : U128} (h : y.val = x.val / radix) : y.val < radix := by
  rw [h, Nat.div_lt_iff_lt_mul radix_pos, ← pow_two]
  exact u128_lt x

private theorem split_word {x y : U128} (h : y.val = x.val / radix) :
    (UScalar.cast .U64 x).val + radix * y.val = x.val := by
  rw [low, h, Nat.mod_add_div]

private theorem u128_add {x y : U128} (h : x.val + y.val ≤ U128.max) :
    ∃ z : U128, x + y = ok z ∧ z.val = x.val + y.val :=
  spec_imp_exists (U128.add_spec (x := x) (y := y) h)

private theorem u128_sub {x y : U128} (h : y.val ≤ x.val) :
    ∃ z : U128, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hval, _⟩ := spec_imp_exists (U128.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hval⟩

private theorem u128_mul {x y : U128} (h : x.val * y.val ≤ U128.max) :
    ∃ z : U128, x * y = ok z ∧ z.val = x.val * y.val :=
  spec_imp_exists (U128.mul_spec (x := x) (y := y) h)

private theorem increment {i : Usize} (h : i.val < 48) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have hmax : 4294967295 ≤ Usize.max := Usize.cMax_bound.1
  exact spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by change i.val + 1 ≤ Usize.max; omega))

private theorem decrement {i : Usize} (h : 0 < i.val) :
    ∃ j : Usize, i - 1#usize = ok j ∧ j.val + 1 = i.val := by
  obtain ⟨j, hj, hval, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
  refine ⟨j, hj, ?_⟩
  change j.val = i.val - 1 at hval
  omega

private theorem u64_zero_iff (x : U64) : x = 0#u64 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem u128_zero_iff (x : U128) : x = 0#u128 ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem usize_zero_iff (x : Usize) : x = 0#usize ↔ x.val = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem used_words_spec (words : Words) :
    limbs.used_words words ⦃ fun i =>
      i.val ≤ 48 ∧ partialValue words i.val = magnitude words ∧
      (i.val = 0 ↔ magnitude words = 0) ⦄ := by
  let inv (i : Usize) : Prop := i.val ≤ 48 ∧ partialValue words i.val = magnitude words
  change loop (limbs.used_words_loop.body words) (48#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun i => i.val) inv
  · rintro i ⟨hi, hm⟩
    unfold limbs.used_words_loop.body
    by_cases hpos : i > 0#usize
    · have hipos : 0 < i.val := hpos
      obtain ⟨j, hj, hjv⟩ := decrement hipos
      have hread := read words j (by omega)
      rw [← hjv, partialValue] at hm
      by_cases hz : limb words j.val = 0#u64
      · have hpartial : partialValue words j.val = magnitude words := by simpa [hz] using hm
        have hnext : inv j ∧ j.val < i.val := ⟨⟨by omega, hpartial⟩, by omega⟩
        simpa [hpos, hj, hread, hz] using hnext
      · have hz' := (not_congr (u64_zero_iff (limb words j.val))).mp hz
        have hword : 0 < (limb words j.val).val := Nat.pos_of_ne_zero hz'
        have hmul := Nat.mul_pos (pow_pos radix_pos j.val) hword
        have hret : i.val ≤ 48 ∧ partialValue words i.val = magnitude words ∧
            (i.val = 0 ↔ magnitude words = 0) := by
          refine ⟨hi, ?_, by omega⟩
          rw [← hjv, partialValue]
          exact hm
        simpa [hpos, hj, hread, hz'] using hret
    · have hiv : i.val = 0 := by
        change ¬ 0 < i.val at hpos
        omega
      simp only [hpos]
      change 0 ≤ 48 ∧ partialValue words 0 = magnitude words ∧ (0 = 0 ↔ magnitude words = 0)
      rw [hiv] at hm
      simp [← hm, partialValue]
  · exact ⟨le_rfl, rfl⟩

/-- The strict sign test treats a zero magnitude with either sign as zero. -/
theorem positive_spec (x : limbs.Int) :
    limbs.positive x ⦃ fun out => out = decide (0 < value x) ⦄ := by
  cases hx : x.negative
  · obtain ⟨i, hi, _, _, hzero⟩ := spec_imp_exists (used_words_spec x.words)
    have hz := (usize_zero_iff i).trans hzero
    by_cases hm : magnitude x.words = 0
    · simp [limbs.positive, value, hx, hi, hz.mpr hm, hm]
    · have hp : 0 < magnitude x.words := Nat.pos_of_ne_zero hm
      have hin : i ≠ 0#usize := fun hiz => hm (hz.mp hiz)
      simp [limbs.positive, value, hx, hi, hin, hp]
  · simp [limbs.positive, value, hx]

/-- Negation changes only the sign. -/
theorem neg_spec (x : limbs.Int) :
    limbs.neg x ⦃ fun out => value out = -value x ⦄ := by
  cases hx : x.negative <;> simp [limbs.neg, value, hx]

private theorem pack_spec (negative : Bool) (raw : U128) :
    (do
      let words := Array.repeat 48#usize 0#u64
      let digit ← lift (UScalar.cast .U64 raw)
      let words1 ← words.update 0#usize digit
      let upper ← raw >>> 64#i32
      let digit1 ← lift (UScalar.cast .U64 upper)
      let words2 ← words1.update 1#usize digit1
      ok ({ negative, words := words2 } : limbs.Int)) ⦃ fun out =>
        value out = if negative then -(raw.val : ℤ) else raw.val ⦄ := by
  obtain ⟨words1, hwrite0, hlimb0⟩ := write (Array.repeat 48#usize 0#u64) 0#usize
    (UScalar.cast .U64 raw) (by decide)
  obtain ⟨upper, hupper, hupperv⟩ := high raw
  obtain ⟨words2, hwrite1, hlimb1⟩ := write words1 1#usize
    (UScalar.cast .U64 upper) (by decide)
  change ∀ k, limb words1 k = if k = 0 then UScalar.cast .U64 raw else _ at hlimb0
  change ∀ k, limb words2 k = if k = 1 then UScalar.cast .U64 upper else _ at hlimb1
  have htail : magnitude words2 = partialValue words2 2 := by
    apply partial_extend_zero words2 2 46
    intro k hk _
    rw [hlimb1 k, if_neg (by omega), hlimb0 k, if_neg (by omega)]
    exact limb_zero k
  have hm : magnitude words2 = raw.val := by
    rw [htail]
    simp only [partialValue, pow_zero, pow_one, zero_add, one_mul]
    rw [hlimb1 1, if_pos rfl, hlimb1 0, if_neg (by decide), hlimb0 0, if_pos rfl,
      low upper, Nat.mod_eq_of_lt (high_lt hupperv)]
    exact split_word hupperv
  simp [lift, hwrite0, hupper, hwrite1, value, hm]

private theorem i128_bounds (x : I128) :
    -(2 : ℤ)^127 ≤ x.val ∧ x.val < 2^127 := x.hBounds

private theorem signed_cast (x : I128) (hx : 0 ≤ x.val) :
    ((IScalar.hcast .U128 x).val : ℤ) = x.val := by
  have hlt := (i128_bounds x).2
  rw [IScalar.hcast_val_eq]
  change ((x.val % (2 ^ 128)).toNat : ℤ) = x.val
  rw [Int.emod_eq_of_lt hx (by omega), Int.toNat_of_nonneg hx]

/-- Conversion is exact at every signed 128-bit value, including its minimum. -/
theorem from_i128_spec (x : I128) :
    limbs.from_i128 x ⦃ fun out => value out = x.val ⦄ := by
  by_cases h : x < 0#i128
  · have hx : x.val < 0 := h
    have ⟨hlo, hhi⟩ := i128_bounds x
    obtain ⟨i, hi, hiv⟩ := spec_imp_exists (I128.add_spec (x := x) (y := 1#i128)
      (by rw [I128.min_eq]; change -170141183460469231731687303715884105728 ≤ x.val + 1; omega)
      (by rw [I128.max_eq]; change x.val + 1 ≤ 170141183460469231731687303715884105727; omega))
    change i.val = x.val + 1 at hiv
    obtain ⟨absolute, habs, habsv⟩ := spec_imp_exists (IScalar.neg_step i (by
      rw [IScalar.min]
      change i.val ≠ -(2 : ℤ)^127
      omega))
    have habs' : -. i = ok absolute := habs
    have hnonneg : 0 ≤ absolute.val := by omega
    have hcast := signed_cast absolute hnonneg
    obtain ⟨raw, hraw, hrawv⟩ := u128_add (x := IScalar.hcast .U128 absolute) (y := 1#u128)
      (by rw [u128_max]; change _ + 1 ≤ radix ^ 2 - 1; unfold radix; omega)
    have heq : -(raw.val : ℤ) = x.val := by
      change raw.val = (IScalar.hcast .U128 absolute).val + 1 at hrawv
      omega
    unfold limbs.from_i128
    simp only [if_pos h, hi, bind_tc_ok, habs', lift, hraw]
    have hp := pack_spec true raw
    simp only [if_true, heq] at hp
    exact hp
  · have hx : 0 ≤ x.val := by
      change ¬ x.val < 0 at h
      omega
    unfold limbs.from_i128
    simp only [if_neg h, lift, bind_tc_ok]
    have hp := pack_spec false (IScalar.hcast .U128 x)
    simp only [Bool.false_eq_true, if_false, signed_cast x hx] at hp
    exact hp

private theorem add_words_loop_spec (a b : Words) :
    limbs.add_words_loop a b (Array.repeat 48#usize 0#u64) 0#u128 0#usize ⦃
      fun (out, carry) => magnitude out + radix ^ 48 * carry.val = magnitude a + magnitude b ⦄ := by
  let inv : Words × U128 × Usize → Prop := fun (out, carry, i) =>
    i.val ≤ 48 ∧ carry.val ≤ 1 ∧
      partialValue out i.val + radix ^ i.val * carry.val =
        partialValue a i.val + partialValue b i.val
  change loop (fun (out, carry, i) => limbs.add_words_loop.body a b out carry i)
    (Array.repeat 48#usize 0#u64, 0#u128, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun st => 48 - st.2.2.val) inv
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hval⟩
    unfold limbs.add_words_loop.body
    by_cases h : i < 48#usize
    · have hilt : i.val < 48 := h
      have ha := word_lt (limb a i.val)
      have hb := word_lt (limb b i.val)
      obtain ⟨s, hs, hsv⟩ := u128_add
        (x := UScalar.cast .U128 (limb a i.val)) (y := UScalar.cast .U128 (limb b i.val))
        (by rw [widen, widen, u128_max]; simp only [radix] at ha hb ⊢; omega)
      rw [widen, widen] at hsv
      obtain ⟨sum, hsum, hsumv⟩ := u128_add (x := s) (y := carry)
        (by rw [hsv, u128_max]; simp only [radix] at ha hb ⊢; omega)
      rw [hsv] at hsumv
      obtain ⟨out', hout, hw⟩ := write out i (UScalar.cast .U64 sum) hilt
      obtain ⟨carry', hcarry, hcarryv⟩ := high sum
      obtain ⟨j, hj, hjv⟩ := increment hilt
      have hcarry' : carry'.val ≤ 1 := by
        rw [hcarryv]
        apply Nat.lt_succ_iff.mp
        rw [Nat.div_lt_iff_lt_mul radix_pos]
        omega
      have hnew := partial_write hw
      have hval' : partialValue out' j.val + radix ^ j.val * carry'.val =
          partialValue a j.val + partialValue b j.val := by
        simp only [hjv, hnew, pow_succ, partialValue]
        calc
          _ = partialValue out i.val +
              radix ^ i.val * ((UScalar.cast .U64 sum).val + radix * carry'.val) := by ring
          _ = partialValue out i.val + radix ^ i.val * carry.val +
              radix ^ i.val * ((limb a i.val).val + (limb b i.val).val) := by
            rw [split_word hcarryv, hsumv]
            ring
          _ = _ := by rw [hval]; ring
      have hnext : inv (out', carry', j) ∧ 48 - j.val < 48 - i.val :=
        ⟨⟨by omega, hcarry', hval'⟩, by omega⟩
      simpa only [if_pos h, read a i hilt, read b i hilt, lift, bind_tc_ok, hs, hsum, hout,
        hcarry, hj, spec_ok] using hnext
    · have hieq : i.val = 48 := by
        change ¬ i.val < 48 at h
        omega
      rw [hieq] at hval
      simpa only [if_neg h, spec_ok, magnitude] using hval
  · exact ⟨by decide, by decide, rfl⟩

private theorem add_words_spec (a b : Words) :
    limbs.add_words a b ⦃ fun r => ∀ out, r = some out →
      magnitude out = magnitude a + magnitude b ⦄ := by
  obtain ⟨⟨out, carry⟩, hrun, hresult⟩ := spec_imp_exists (add_words_loop_spec a b)
  unfold limbs.add_words
  dsimp only
  rw [hrun, bind_tc_ok]
  change (if carry = 0#u128 then ok (some out) else ok none) ⦃ _ ⦄
  by_cases h : carry = 0#u128
  · have hcv := (u128_zero_iff carry).mp h
    rw [if_pos h]
    rintro _ ⟨rfl⟩
    simpa [hcv] using hresult
  · rw [if_neg h]
    exact fun _ h' => by cases h'

private theorem sub_words_loop_spec (a b : Words) :
    limbs.sub_words_loop a b (Array.repeat 48#usize 0#u64) 0#u128 0#usize ⦃
      fun (out, borrow) => magnitude out + magnitude b = magnitude a + radix ^ 48 * borrow.val ⦄ := by
  let inv : Words × U128 × Usize → Prop := fun (out, borrow, i) =>
    i.val ≤ 48 ∧ borrow.val ≤ 1 ∧
      partialValue out i.val + partialValue b i.val =
        partialValue a i.val + radix ^ i.val * borrow.val
  change loop (fun (out, borrow, i) => limbs.sub_words_loop.body a b out borrow i)
    (Array.repeat 48#usize 0#u64, 0#u128, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun st => 48 - st.2.2.val) inv
  · rintro ⟨out, borrow, i⟩ ⟨hi, hborr, hval⟩
    unfold limbs.sub_words_loop.body
    by_cases h : i < 48#usize
    · have hilt : i.val < 48 := h
      have ha := word_lt (limb a i.val)
      have hb := word_lt (limb b i.val)
      have hbase : (18446744073709551616#u128 : U128).val = radix := rfl
      obtain ⟨biased, hbiased, hbv⟩ := u128_add
        (x := 18446744073709551616#u128) (y := UScalar.cast .U128 (limb a i.val))
        (by rw [hbase, widen, u128_max]; simp only [radix] at ha ⊢; omega)
      rw [hbase, widen] at hbv
      obtain ⟨part, hpart, hpv⟩ := u128_sub (x := biased) (y := UScalar.cast .U128 (limb b i.val))
        (by rw [hbv, widen]; omega)
      rw [hbv, widen] at hpv
      obtain ⟨diff, hdiff, hdv⟩ := u128_sub (x := part) (y := borrow) (by omega)
      obtain ⟨out', hout, hw⟩ := write out i (UScalar.cast .U64 diff) hilt
      obtain ⟨highDigit, hhigh, hhighv⟩ := high diff
      have hbit : highDigit.val ≤ 1 := by
        rw [hhighv]
        apply Nat.lt_succ_iff.mp
        rw [Nat.div_lt_iff_lt_mul radix_pos]
        omega
      obtain ⟨borrow', hborrow, hborrowv⟩ := u128_sub (x := 1#u128) (y := highDigit) hbit
      change borrow'.val = 1 - highDigit.val at hborrowv
      obtain ⟨j, hj, hjv⟩ := increment hilt
      have hsplit := split_word hhighv
      have hlocal : (UScalar.cast .U64 diff).val + (limb b i.val).val + borrow.val =
          (limb a i.val).val + radix * borrow'.val := by
        have hfull : diff.val + (limb b i.val).val + borrow.val = radix + (limb a i.val).val := by
          omega
        simp only [radix] at hsplit hfull ⊢
        omega
      have hnew := partial_write hw
      have hval' : partialValue out' j.val + partialValue b j.val =
          partialValue a j.val + radix ^ j.val * borrow'.val := by
        simp only [hjv, hnew, pow_succ, partialValue]
        calc
          _ = (partialValue out i.val + partialValue b i.val) +
              radix ^ i.val * ((UScalar.cast .U64 diff).val + (limb b i.val).val) := by ring
          _ = partialValue a i.val + radix ^ i.val *
              ((UScalar.cast .U64 diff).val + (limb b i.val).val + borrow.val) := by
            rw [hval]
            ring
          _ = _ := by rw [hlocal]; ring
      have hnext : inv (out', borrow', j) ∧ 48 - j.val < 48 - i.val :=
        ⟨⟨by omega, by omega, hval'⟩, by omega⟩
      simpa only [if_pos h, read a i hilt, read b i hilt, lift, bind_tc_ok, hbiased, hpart,
        hdiff, hout, hhigh, hborrow, hj, spec_ok] using hnext
    · have hieq : i.val = 48 := by
        change ¬ i.val < 48 at h
        omega
      rw [hieq] at hval
      simpa only [if_neg h, spec_ok, magnitude] using hval
  · exact ⟨by decide, by decide, rfl⟩

private theorem sub_words_spec (a b : Words) :
    limbs.sub_words a b ⦃ fun r => ∀ out, r = some out →
      (magnitude out : ℤ) = (magnitude a : ℤ) - magnitude b ⦄ := by
  obtain ⟨⟨out, borrow⟩, hrun, hresult⟩ := spec_imp_exists (sub_words_loop_spec a b)
  unfold limbs.sub_words
  dsimp only
  rw [hrun, bind_tc_ok]
  change (if borrow = 0#u128 then ok (some out) else ok none) ⦃ _ ⦄
  by_cases h : borrow = 0#u128
  · have hbv := (u128_zero_iff borrow).mp h
    rw [if_pos h]
    rintro _ ⟨rfl⟩
    have hdiff : magnitude out + magnitude b = magnitude a := by simpa [hbv] using hresult
    omega
  · rw [if_neg h]
    exact fun _ h' => by cases h'

private theorem sub_signed (a b : limbs.Int) (words : Words) (h : a.negative ≠ b.negative)
    (hm : (magnitude words : ℤ) = (magnitude a.words : ℤ) - magnitude b.words) :
    value { a with words } = value a + value b := by
  cases ha : a.negative <;> cases hb : b.negative <;> simp [ha, hb] at h <;>
    simp [value, ha, hb, hm] <;> ring

/-- A successful sum represents the exact sum of the operand values. -/
theorem add_spec (a b : limbs.Int) :
    limbs.add a b ⦃ fun r => ∀ out, r = some out → value out = value a + value b ⦄ := by
  unfold limbs.add
  by_cases h : a.negative = b.negative
  · obtain ⟨r, hr, hv⟩ := spec_imp_exists (add_words_spec a.words b.words)
    rw [if_pos h, hr, bind_tc_ok]
    cases r with
    | none => simp
    | some words =>
      simp only [spec_ok]
      rintro _ ⟨rfl⟩
      have hm : (magnitude words : ℤ) = magnitude a.words + magnitude b.words := by
        exact_mod_cast hv words rfl
      cases ha : a.negative
      · simp [value, ← h, ha, hm]
      · simp [value, ← h, ha, hm, add_comm]
  · obtain ⟨r, hr, hv⟩ := spec_imp_exists (sub_words_spec a.words b.words)
    rw [if_neg h, hr, bind_tc_ok]
    cases r with
    | none =>
      obtain ⟨r', hr', hv'⟩ := spec_imp_exists (sub_words_spec b.words a.words)
      simp only [hr', bind_tc_ok]
      cases r' with
      | none => simp
      | some words =>
        simp only [spec_ok]
        rintro _ ⟨rfl⟩
        rw [sub_signed b a words (Ne.symm h) (hv' words rfl), add_comm]
    | some words =>
      simp only [spec_ok]
      rintro _ ⟨rfl⟩
      exact sub_signed a b words h (hv words rfl)

/-- A successful difference represents the exact difference of the operand values. -/
theorem sub_spec (a b : limbs.Int) :
    limbs.sub a b ⦃ fun r => ∀ out, r = some out → value out = value a - value b ⦄ := by
  obtain ⟨negative, hr, hv⟩ := spec_imp_exists (neg_spec b)
  rw [limbs.sub, hr, bind_tc_ok]
  simpa only [hv, sub_eq_add_neg] using add_spec a negative

private theorem mul_step_loop_spec (acc b : Words) (digit : U64) :
    limbs.mul_step_loop acc b digit (Array.repeat 48#usize 0#u64) 0#u64 0#u128 0#usize ⦃
      fun (out, shifted, carry) =>
        magnitude out + radix ^ 48 * (carry.val + shifted.val) =
          radix * magnitude acc + magnitude b * digit.val ⦄ := by
  -- The old accumulator's current limb shifts into the next position, alongside the carry.
  let inv : Words × U64 × U128 × Usize → Prop := fun (out, shifted, carry, i) =>
    i.val ≤ 48 ∧ carry.val < radix ∧
      partialValue out i.val + radix ^ i.val * (carry.val + shifted.val) =
        radix * partialValue acc i.val + partialValue b i.val * digit.val
  change loop (fun (out, shifted, carry, i) =>
      limbs.mul_step_loop.body acc b digit out shifted carry i)
    (Array.repeat 48#usize 0#u64, 0#u64, 0#u128, 0#usize) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun st => 48 - st.2.2.2.val) inv
  · rintro ⟨out, shifted, carry, i⟩ ⟨hi, hc, hval⟩
    unfold limbs.mul_step_loop.body
    by_cases h : i < 48#usize
    · have hilt : i.val < 48 := h
      have hsft := word_lt shifted
      have hpBound : (limb b i.val).val * digit.val ≤ (radix - 1) * (radix - 1) :=
        Nat.mul_le_mul (by have := word_lt (limb b i.val); omega) (by have := word_lt digit; omega)
      obtain ⟨product, hp, hpv⟩ := u128_mul
        (x := UScalar.cast .U128 (limb b i.val)) (y := UScalar.cast .U128 digit)
        (by rw [widen, widen, u128_max]; simp only [radix] at hpBound ⊢; omega)
      rw [widen, widen] at hpv
      obtain ⟨part, hpart, hpartv⟩ := u128_add
        (x := product) (y := UScalar.cast .U128 shifted)
        (by rw [widen, hpv, u128_max]; simp only [radix] at hsft hpBound ⊢; omega)
      rw [widen, hpv] at hpartv
      obtain ⟨sum, hsum, hsumv⟩ := u128_add (x := part) (y := carry)
        (by rw [hpartv, u128_max]; simp only [radix] at hc hsft hpBound ⊢; omega)
      rw [hpartv] at hsumv
      obtain ⟨out', hout, hw⟩ := write out i (UScalar.cast .U64 sum) hilt
      obtain ⟨carry', hcarry, hcarryv⟩ := high sum
      obtain ⟨j, hj, hjv⟩ := increment hilt
      have hnew := partial_write hw
      have hval' : partialValue out' j.val + radix ^ j.val *
            (carry'.val + (limb acc i.val).val) =
          radix * partialValue acc j.val + partialValue b j.val * digit.val := by
        simp only [hjv, hnew, pow_succ, partialValue]
        calc
          _ = partialValue out i.val +
              radix ^ i.val * ((UScalar.cast .U64 sum).val + radix * carry'.val) +
              radix * (radix ^ i.val * (limb acc i.val).val) := by ring
          _ = (partialValue out i.val + radix ^ i.val * (carry.val + shifted.val)) +
              radix ^ i.val * ((limb b i.val).val * digit.val) +
              radix * (radix ^ i.val * (limb acc i.val).val) := by
            rw [split_word hcarryv, hsumv]
            ring
          _ = _ := by rw [hval]; ring
      have hnext : inv (out', limb acc i.val, carry', j) ∧ 48 - j.val < 48 - i.val :=
        ⟨⟨by omega, high_lt hcarryv, hval'⟩, by omega⟩
      simpa only [if_pos h, read b i hilt, read acc i hilt, lift, bind_tc_ok, hp, hpart,
        hsum, hout, hcarry, hj, spec_ok] using hnext
    · have hieq : i.val = 48 := by
        change ¬ i.val < 48 at h
        omega
      rw [hieq] at hval
      simpa only [if_neg h, spec_ok, magnitude] using hval
  · refine ⟨by decide, by decide, ?_⟩
    change 0 = radix * 0 + 0 * digit.val
    simp

private theorem mul_step_spec (acc b : Words) (digit : U64) :
    limbs.mul_step acc b digit ⦃ fun r => ∀ out, r = some out →
      magnitude out = radix * magnitude acc + magnitude b * digit.val ⦄ := by
  obtain ⟨⟨out, shifted, carry⟩, hrun, hresult⟩ :=
    spec_imp_exists (mul_step_loop_spec acc b digit)
  unfold limbs.mul_step
  dsimp only
  rw [hrun, bind_tc_ok]
  change (if shifted = 0#u64 then
    if carry = 0#u128 then ok (some out) else ok none else ok none) ⦃ _ ⦄
  by_cases hs : shifted = 0#u64
  · by_cases hc : carry = 0#u128
    · have hsv := (u64_zero_iff shifted).mp hs
      have hcv := (u128_zero_iff carry).mp hc
      rw [if_pos hs, if_pos hc]
      rintro _ ⟨rfl⟩
      simpa [hsv, hcv] using hresult
    · rw [if_pos hs, if_neg hc]
      exact fun _ h' => by cases h'
  · rw [if_neg hs]
    exact fun _ h' => by cases h'

private theorem mul_signed (a b : limbs.Int) (words : Words)
    (h : magnitude words = magnitude a.words * magnitude b.words) :
    value { negative := (a.negative != b.negative), words } = value a * value b := by
  cases ha : a.negative <;> cases hb : b.negative <;> simp [value, ha, hb, h]

/-- A successful product represents the exact product of the operand values. -/
theorem mul_spec (a b : limbs.Int) :
    limbs.mul a b ⦃ fun r => ∀ out, r = some out → value out = value a * value b ⦄ := by
  obtain ⟨start, hstart, hstart_bound, hstart_prefix, _⟩ :=
    spec_imp_exists (used_words_spec a.words)
  unfold limbs.mul
  rw [hstart, bind_tc_ok]
  -- The processed high limbs have weight radix^i relative to the unprocessed prefix.
  let inv : Usize × Words → Prop := fun (i, out) =>
    i.val ≤ 48 ∧ partialValue a.words i.val * magnitude b.words + radix ^ i.val * magnitude out =
      magnitude a.words * magnitude b.words
  change loop (fun (i, out) => limbs.mul_loop.body a.negative a.words b i out)
    (start, Array.repeat 48#usize 0#u64) ⦃ _ ⦄
  apply loop.spec_decr_nat (fun st => st.1.val) inv
  · rintro ⟨i, out⟩ ⟨hi, hval⟩
    unfold limbs.mul_loop.body
    dsimp only
    by_cases h : i > 0#usize
    · have hipos : 0 < i.val := h
      obtain ⟨j, hj, hjv⟩ := decrement hipos
      have hread := read a.words j (by omega)
      obtain ⟨r, hr, hrv⟩ :=
        spec_imp_exists (mul_step_spec out b.words (limb a.words j.val))
      rw [if_pos h, hj, bind_tc_ok, hread, bind_tc_ok, hr, bind_tc_ok]
      cases r with
      | none => simp
      | some next =>
        have hnext : inv (j, next) ∧ j.val < i.val := by
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          rw [hrv next rfl]
          calc
            _ = (partialValue a.words j.val + radix ^ j.val * (limb a.words j.val).val) *
                  magnitude b.words + (radix ^ j.val * radix) * magnitude out := by ring
            _ = _ := by simpa only [← hjv, partialValue, pow_succ] using hval
        exact hnext
    · have hiv : i.val = 0 := by
        change ¬ 0 < i.val at h
        omega
      rw [if_neg h]
      simp only [spec_ok]
      rintro _ ⟨rfl⟩
      apply mul_signed
      simpa only [hiv, partialValue, pow_zero, zero_mul, zero_add, one_mul] using hval
  · refine ⟨hstart_bound, ?_⟩
    change partialValue a.words start.val * magnitude b.words +
      radix ^ start.val * magnitude (Array.repeat 48#usize 0#u64) =
        magnitude a.words * magnitude b.words
    rw [hstart_prefix, magnitude_zero, mul_zero, add_zero]

end Mhd.RankOneKypWideLimbs
