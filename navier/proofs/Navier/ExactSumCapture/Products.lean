import Navier.ExactSumCapture.Input

/-! Integer factorization before the accumulator shift. A pair is exact
even if the real product lies outside the range of binary64. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture
open Navier.SourceProofs.Word (exponent magnitude)
open Navier.SourceProofs.Arithmetic.Signed (signedWord)
open Navier.UnitSignCapture (radix value digit_lt)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

variable {n : Usize}

def digits (p : kulisch.Product n) : ℕ := value p.limbs.val n.val

def coefficient (p : kulisch.Product n) : ℤ := direction p.negative * (digits p : ℤ)

def encoded (p : kulisch.Product n) : ℤ := coefficient p * 2 ^ position p.exponent

def discount : kulisch.Weight → ℕ
  | .Full => 0
  | .Half => 1

theorem signed_factor (w : U64) (m : U64) (e : I32)
    (mag : m.val * 2 ^ (e.val + 1074).toNat = magnitude w) :
    direction (negative w) * (m.val : ℤ) * 2 ^ (e.val + 1074).toNat = signedWord w := by
  rw [mul_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ← Nat.cast_mul, mag]
  simp only [direction, negative, decide_eq_true_eq, signedWord]
  split_ifs <;> simp_all only [one_mul, neg_one_mul]

theorem sign_product (x y : Bool) :
    direction (x ^^ y) = direction x * direction y := by
  cases x <;> cases y <;> decide

private abbrev widen := core.convert.num.FromU128U64.from

theorem multiply (x y : U64) :
    ∃ p, (widen x * widen y : Result U128) = ok p ∧
      p.val = x.val * y.val ∧ p.val ≤ (radix - 1)^2 := by
  have bound : x.val * y.val ≤ (radix-1)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (by have := digit_lt x; omega) (by have := digit_lt y; omega)
  obtain ⟨p, mul, hp⟩ := spec_imp_exists
    (U128.mul_spec (x := widen x) (y := widen y) (by
      rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
      exact bound.trans (by unfold radix; scalar_tac)))
  rw [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq] at hp
  exact ⟨p, mul, hp, hp ▸ bound⟩

theorem halves (x : U128) :
    ∃ h, (x >>> 64#i32 : Result U128) = ok h ∧ h.val < radix ∧
      (UScalar.cast .U64 h).val = h.val ∧
      (UScalar.cast .U64 x).val + h.val * radix = x.val := by
  obtain ⟨h, run, val, _⟩ := spec_imp_exists
    (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  have high : h.val = x.val / radix := by simpa [Nat.shiftRight_eq_div_pow, radix] using val
  have size : h.val < radix := by
    rw [high, Nat.div_lt_iff_lt_mul (by decide)]
    unfold radix
    scalar_tac
  refine ⟨h, run, size, Nat.mod_eq_of_lt size, ?_⟩
  rw [UScalar.cast_val_eq, high, mul_comm _ radix]
  exact Nat.mod_add_div _ _

private theorem two (x y : U64) (e : I32) (s : Bool) :
    digits (n := 2#usize) ⟨Array.make 2#usize [x,y], e, s⟩ = x.val + y.val * radix := by
  change 0 + x.val * radix ^ 0 + y.val * radix ^ 1 = _
  simp

private theorem three (x y z : U64) (e : I32) (s : Bool) :
    digits (n := 3#usize) ⟨Array.make 3#usize [x,y,z], e, s⟩ =
      x.val + y.val * radix + z.val * radix^2 := by
  change 0 + x.val * radix ^ 0 + y.val * radix ^ 1 + z.val * radix ^ 2 = _
  simp


private theorem pair_exponent (a b : I32) (weight : kulisch.Weight)
    (ha : -1074 ≤ a.val ∧ a.val ≤ 971) (hb : -1074 ≤ b.val ∧ b.val ≤ 971) :
    ∃ e, (match weight with
      | .Full => a + b
      | .Half => do
        let t ← a + b
        t - 1#i32) = ok e ∧ e.val = a.val + b.val - (discount weight : ℤ) := by
  obtain ⟨s, sum, hs⟩ := spec_imp_exists (I32.add_spec (x := a) (y := b)
    (by scalar_tac) (by scalar_tac))
  cases weight with
  | Full => exact ⟨s, sum, by simp [discount, hs]⟩
  | Half =>
    obtain ⟨e, sub, he⟩ := spec_imp_exists (I32.sub_spec (x := s) (y := 1#i32)
      (by scalar_tac) (by scalar_tac))
    exact ⟨e, by simp only [sum, bind_tc_ok, sub], by simp [discount, he, hs]⟩

/-- Two signed inputs produce a 106-bit significand and an exact
exponent. The averaging weight costs one additional low bit. -/
theorem pair_spec (a b : U64) (weight : kulisch.Weight) (ha : exponent a < 2047)
    (hb : exponent b < 2047) :
    kulisch.pair a b weight ⦃ p =>
      -2148 - (discount weight : ℤ) ≤ p.exponent.val ∧ p.exponent.val ≤ 1942 ∧
      coefficient p * 2 ^ (p.exponent.val + 2148 + discount weight).toNat =
        signedWord a * signedWord b ⦄ := by
  obtain ⟨x, e, left, _, elo, ehi, hx⟩ := unpack_spec a ha
  obtain ⟨y, f, right, _, flo, fhi, hy⟩ := unpack_spec b hb
  obtain ⟨u, product, hu, _⟩ := multiply x y
  obtain ⟨v, shift, _, cast, split⟩ := halves u
  obtain ⟨w, power, hw⟩ := pair_exponent e f weight ⟨elo, ehi⟩ ⟨flo, fhi⟩
  obtain ⟨l, signL, hl⟩ := sign_bit a
  obtain ⟨r, signR, hr⟩ := sign_bit b
  let p : kulisch.Product 2#usize :=
    ⟨Array.make 2#usize [UScalar.cast .U64 u, UScalar.cast .U64 v], w, negative a ^^ negative b⟩
  have run : kulisch.pair a b weight = ok p := by
    cases weight <;> simp only at power <;>
      simp! only [kulisch.pair, left, right, lift, bind_tc_ok, product, power, shift,
        signL, signR, hl, hr, p]
  rw [run, spec_ok]
  simp only [p, coefficient, two, cast, split, hu]
  refine ⟨by omega, by omega, ?_⟩
  rw [show (w.val + 2148 + (discount weight : ℤ)).toNat =
    (e.val + 1074).toNat + (f.val + 1074).toNat by omega, pow_add, sign_product,
    Nat.cast_mul, ← signed_factor a x e hx, ← signed_factor b y f hy]
  ring


private theorem pair_digits (p : kulisch.Product 2#usize) :
    ∃ x y, Array.index_usize p.limbs 0#usize = ok x ∧
      Array.index_usize p.limbs 1#usize = ok y ∧ digits p = x.val + y.val * radix := by
  rcases p with ⟨⟨l, len⟩, e, s⟩
  change l.length = 2 at len
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp len
  exact ⟨x, y, rfl, rfl, two x y e s⟩

/-- The low carry fits even for two unrestricted 64-bit digits.
No bound on the number of leading zeros of a worker's digit is needed. -/
theorem times_spec (p : kulisch.Product 2#usize) (m : U64) (e : I32) (neg : Bool)
    (hp : -2149 ≤ p.exponent.val ∧ p.exponent.val ≤ 1942)
    (he : -4352 ≤ e.val ∧ e.val ≤ 4288) :
    kulisch.times_word p m e neg ⦃ q =>
      q.exponent.val = p.exponent.val + e.val ∧
      coefficient q = coefficient p * (direction neg * m.val) ⦄ := by
  obtain ⟨x, y, first, second, hd⟩ := pair_digits p
  obtain ⟨l, left, hl, _⟩ := multiply x m
  obtain ⟨t, right, ht, small⟩ := multiply y m
  obtain ⟨carry, lower, hc, _, low⟩ := halves l
  obtain ⟨h, add, hh⟩ := spec_imp_exists
    (U128.add_spec (x := t) (y := carry) (by unfold radix at *; scalar_tac))
  obtain ⟨z, upper, _, cast, high⟩ := halves h
  obtain ⟨d, sum, eq⟩ := spec_imp_exists (I32.add_spec (x := p.exponent) (y := e)
    (by scalar_tac) (by scalar_tac))
  have size : (UScalar.cast .U64 l).val + (UScalar.cast .U64 h).val * radix +
      z.val * radix ^ 2 = digits p * m.val := by
    calc
      _ = (UScalar.cast .U64 l).val + ((UScalar.cast .U64 h).val + z.val * radix) * radix := by ring
      _ = ((UScalar.cast .U64 l).val + carry.val * radix) + t.val * radix := by
        rw [high, hh]
        ring
      _ = _ := by rw [low, hl, ht, hd]; ring
  simp only [kulisch.times_word, first, second, lift, bind_tc_ok, left, right, lower, add,
    upper, sum, spec_ok, eq, coefficient, three, cast, size, sign_product, Nat.cast_mul, true_and]
  ring


/-- The product integer at the binary point of the accumulator. -/
theorem pair_encoded (a b : U64) (weight : kulisch.Weight)
    (ha : exponent a < 2047) (hb : exponent b < 2047) :
    kulisch.pair a b weight ⦃ p =>
      -2149 ≤ p.exponent.val ∧ p.exponent.val ≤ 1942 ∧
      encoded p * 2 ^ discount weight = productUnits [a,b] ⦄ := by
  obtain ⟨p, run, lo, hi, exactPair⟩ := spec_imp_exists (pair_spec a b weight ha hb)
  rw [run, spec_ok]
  have discountLe : discount weight ≤ 1 := by cases weight <;> decide
  refine ⟨by omega, hi, ?_⟩
  simp only [productUnits, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.length_cons, List.length_nil, mul_one]
  rw [← exactPair, encoded, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  congr 2
  unfold position
  omega

theorem triple_spec (a b c : U64) (ha : exponent a < 2047) (hb : exponent b < 2047)
    (hc : exponent c < 2047) :
    kulisch.triple a b c ⦃ q =>
      -3222 ≤ q.exponent.val ∧ q.exponent.val ≤ 2913 ∧ encoded q = productUnits [a,b,c] ⦄ := by
  obtain ⟨m, e, unpack, _, lo, hi, val⟩ := unpack_spec c hc
  obtain ⟨p, run, low, high, pair⟩ := spec_imp_exists (pair_spec a b .Full ha hb)
  have precise : -2148 ≤ p.exponent.val := by simpa [discount] using low
  obtain ⟨s, sign, neg⟩ := sign_bit c
  obtain ⟨q, times, power, digits⟩ := spec_imp_exists
    (times_spec p m e (negative c) ⟨by omega, high⟩ ⟨by omega, by omega⟩)
  simp! only [kulisch.triple, unpack, run, sign, neg, times, bind_tc_ok, spec_ok]
  refine ⟨by omega, by omega, ?_⟩
  simp only [productUnits, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.length_cons, List.length_nil, mul_one]
  rw [← mul_assoc (signedWord a), ← pair, ← signed_factor c m e val,
    encoded, digits, show position q.exponent =
      (p.exponent.val + 2148 + (discount .Full : ℤ)).toNat + (e.val + 1074).toNat + 1130 by
      simp only [position, discount]; omega, pow_add, pow_add]
  ac_rfl


/-- The denominator is two only for the exact face average. -/
theorem pair_real (a b : U64) (weight : kulisch.Weight) (ha : exponent a < 2047)
    (hb : exponent b < 2047) :
    kulisch.pair a b weight ⦃ p =>
      (encoded p : ℝ) / 2 ^ 4352 = realValue a * realValue b / 2 ^ discount weight ⦄ := by
  obtain ⟨p, run, _, _, val⟩ := spec_imp_exists (pair_encoded a b weight ha hb)
  rw [run, spec_ok, eq_div_iff (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)),
    div_mul_eq_mul_div, ← Int.cast_ofNat (n := 2), ← Int.cast_pow, ← Int.cast_mul, val]
  have h := product_real [a,b] (by simp)
  simpa using h

theorem triple_real (a b c : U64) (ha : exponent a < 2047) (hb : exponent b < 2047)
    (hc : exponent c < 2047) :
    kulisch.triple a b c ⦃ p =>
      (encoded p : ℝ) / 2 ^ 4352 = realValue a * realValue b * realValue c ⦄ := by
  obtain ⟨p, run, _, _, val⟩ := spec_imp_exists (triple_spec a b c ha hb hc)
  rw [run, spec_ok, val, product_real _ (by simp)]
  simp [mul_assoc]

end
/-- info: 'Navier.ExactSumCapture.pair_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_encoded

/-- info: 'Navier.ExactSumCapture.times_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms times_spec

/-- info: 'Navier.ExactSumCapture.triple_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triple_spec

/-- info: 'Navier.ExactSumCapture.pair_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_real

/-- info: 'Navier.ExactSumCapture.triple_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triple_real

end Navier.ExactSumCapture
