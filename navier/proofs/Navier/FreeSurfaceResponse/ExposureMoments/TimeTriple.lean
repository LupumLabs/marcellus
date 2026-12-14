import Navier.FreeSurfaceResponse.ExposureMoments.TimeDecode

/-! `triple` and `amplitude` of `time.rs`. The two first significands multiply exactly, are cut
outward to 64 bits, and the product with `n` and the third significand is shifted to Q50 exactly
on the left and outward on the right; below `2⁻¹²¹` the enclosure is `[0, 1]`. So
`triple x y z n` encloses `n x y z` at Q50, and `amplitude` the sum `k0 (d · n) h` of its axis
terms. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

set_option autoImplicit false

noncomputable section

/-- The magnitude words of `triple`. -/
def magnitudeWords (bottom top : ℕ) (exponent : ℤ) : Option Interval :=
  if exponent ≥ 0 then
    if (bit_length top : ℤ) + exponent > TERM_BITS then none
    else some (((bottom <<< exponent.toNat : ℕ) : ℤ), ((top <<< exponent.toNat : ℕ) : ℤ))
  else if -exponent ≥ 121 then some (0, 1)
  else some (((bottom >>> (-exponent).toNat : ℕ) : ℤ),
    ((ceil_shift_unsigned top (-exponent).toNat : ℕ) : ℤ))

/-- The sign step of `triple`. -/
def signWords (negative : Bool) (magnitude : Option Interval) : Option Interval :=
  match magnitude with
  | some words => if negative then some (-words.2, -words.1) else some words
  | none => none

def pairExcess (x y : Binary64) : ℕ :=
  if bit_length (x.mantissa * y.mantissa) > 64 then bit_length (x.mantissa * y.mantissa) - 64 else 0

def pairLow (x y : Binary64) : ℕ := (x.mantissa * y.mantissa) >>> pairExcess x y

def pairHigh (x y : Binary64) : ℕ :=
  if pairLow x y <<< pairExcess x y = x.mantissa * y.mantissa then pairLow x y else pairLow x y + 1

theorem triple_eq (x y z : Binary64) (n : ℕ)
    (h0 : ¬(n = 0 ∨ x.mantissa = 0 ∨ y.mantissa = 0 ∨ z.mantissa = 0)) :
    triple x y z n = signWords (xor (xor x.negative y.negative) z.negative)
      (magnitudeWords (n * pairLow x y * z.mantissa) (n * pairHigh x y * z.mantissa)
        (x.exponent + y.exponent + z.exponent + pairExcess x y + AMPLITUDE_BITS)) := by
  simp only [triple, if_neg h0]
  rfl

theorem pair_bounds (x y : Binary64) (hx : x.mantissa < 2 ^ 53) (hy : y.mantissa < 2 ^ 53) :
    ((pairLow x y : ℝ) * 2 ^ pairExcess x y ≤ (x.mantissa * y.mantissa : ℕ)) ∧
      ((x.mantissa * y.mantissa : ℕ) : ℝ) ≤ (pairHigh x y : ℝ) * 2 ^ pairExcess x y ∧
      pairHigh x y ≤ 2 ^ 64 := by
  have hpair : x.mantissa * y.mantissa < 2 ^ 106 := by
    have := Nat.mul_lt_mul'' hx hy
    rwa [← pow_add] at this
  have hbl := lt_two_pow_bit_length (x := x.mantissa * y.mantissa) (by omega)
  have hlow : pairLow x y * 2 ^ pairExcess x y ≤ x.mantissa * y.mantissa := by
    simp only [pairLow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ _
  have hlt : x.mantissa * y.mantissa < (pairLow x y + 1) * 2 ^ pairExcess x y := by
    simp only [pairLow, Nat.shiftRight_eq_div_pow]
    have := Nat.lt_div_mul_add (a := x.mantissa * y.mantissa) (b := 2 ^ pairExcess x y) (by positivity)
    rw [add_mul, one_mul]
    exact this
  have hlow64 : pairLow x y < 2 ^ 64 := by
    simp only [pairLow, pairExcess, Nat.shiftRight_eq_div_pow]
    split_ifs with hb
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp only [pow_zero, Nat.div_one]
      exact lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨by exact_mod_cast hlow, ?_, ?_⟩
  · simp only [pairHigh]
    split_ifs with he
    · rw [Nat.shiftLeft_eq] at he
      have : ((pairLow x y * 2 ^ pairExcess x y : ℕ) : ℝ) = ((x.mantissa * y.mantissa : ℕ) : ℝ) := by
        exact_mod_cast he
      push_cast at this ⊢
      linarith
    · have : ((x.mantissa * y.mantissa : ℕ) : ℝ) < ((pairLow x y + 1) * 2 ^ pairExcess x y : ℕ) := by
        exact_mod_cast hlt
      push_cast at this ⊢
      linarith
  · simp only [pairHigh]
    split_ifs <;> omega

theorem ceil_shift_unsigned_ge (x s : ℕ) : (x : ℝ) / 2 ^ s ≤ ceil_shift_unsigned x s := by
  unfold ceil_shift_unsigned
  dsimp only
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_le_iff₀ hp]
  have h1 := Nat.lt_div_mul_add (a := x) (b := 2 ^ s) (by positivity)
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  split_ifs with h
  · have : ((x / 2 ^ s * 2 ^ s : ℕ) : ℝ) = x := by exact_mod_cast h
    push_cast at this ⊢
    linarith
  · have : (x : ℝ) < ((x / 2 ^ s : ℕ) : ℝ) * 2 ^ s + 2 ^ s := by exact_mod_cast h1
    push_cast
    linarith

theorem shiftRight_le (x s : ℕ) : ((x >>> s : ℕ) : ℝ) ≤ (x : ℝ) / 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self x (2 ^ s)

/-- The magnitude words bracket any `V` between `bottom 2^e` and `top 2^e`, `top < 2^121`. -/
theorem magnitude_sound {bottom top : ℕ} {e : ℤ} {V : ℝ} (h1 : (bottom : ℝ) * 2 ^ e ≤ V)
    (h2 : V ≤ (top : ℝ) * 2 ^ e) (htop : top < 2 ^ 121) {m : Interval}
    (h : magnitudeWords bottom top e = some m) : (m.1 : ℝ) ≤ V ∧ V ≤ m.2 := by
  unfold magnitudeWords at h
  split_ifs at h with e1 e2 e3 <;> simp only [Option.some.injEq] at h <;> subst h
  · have hk : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg e1
    have pw : (2 : ℝ) ^ e = 2 ^ e.toNat := by rw [← zpow_natCast, hk]
    rw [pw] at h1 h2
    have h1' : ((bottom <<< e.toNat : ℕ) : ℝ) ≤ V := by rw [Nat.shiftLeft_eq]; push_cast; exact h1
    have h2' : V ≤ ((top <<< e.toNat : ℕ) : ℝ) := by rw [Nat.shiftLeft_eq]; push_cast; exact h2
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  · have hk : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have pw : (2 : ℝ) ^ e = 1 / 2 ^ (-e).toNat := by
      rw [one_div, ← zpow_natCast, ← zpow_neg, hk, neg_neg]
    rw [pw] at h1 h2
    have hb : (0 : ℝ) ≤ bottom * (1 / 2 ^ (-e).toNat) := by positivity
    have ht : (top : ℝ) * (1 / 2 ^ (-e).toNat) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      have : (top : ℝ) < 2 ^ 121 := by exact_mod_cast htop
      calc (top : ℝ) < 2 ^ 121 := this
        _ ≤ 2 ^ (-e).toNat := pow_le_pow_right₀ (by norm_num) (by omega)
    constructor <;> push_cast <;> linarith
  · have hk : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    have pw : (2 : ℝ) ^ e = 1 / 2 ^ (-e).toNat := by
      rw [one_div, ← zpow_natCast, ← zpow_neg, hk, neg_neg]
    rw [pw, mul_one_div] at h1 h2
    refine ⟨?_, h2.trans (ceil_shift_unsigned_ge _ _)⟩
    exact (shiftRight_le _ _).trans h1

theorem signWords_sound {negative : Bool} {magnitude : Option Interval} {V : ℝ}
    (hm : ∀ m, magnitude = some m → (m.1 : ℝ) ≤ V ∧ V ≤ m.2) {w : Interval}
    (h : signWords negative magnitude = some w) :
    (w.1 : ℝ) ≤ (if negative then -1 else 1) * V ∧ (if negative then -1 else 1) * V ≤ w.2 := by
  unfold signWords at h
  cases hmag : magnitude with
  | none => rw [hmag] at h; simp at h
  | some m =>
    rw [hmag] at h
    obtain ⟨m1, m2⟩ := hm m hmag
    simp only at h
    split_ifs at h with hn <;> simp only [Option.some.injEq] at h <;> subst h
    · rw [if_pos hn]; push_cast; constructor <;> linarith
    · rw [if_neg hn, one_mul]; exact ⟨m1, m2⟩

theorem abs_value (v : Binary64) : |v.value| = v.mantissa * (2 : ℝ) ^ v.exponent := by
  simp only [Binary64.value]
  rw [abs_mul, abs_mul, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), Nat.abs_cast]
  cases v.negative <;> simp

theorem value_sign (v : Binary64) : v.value = (if v.negative then -1 else 1) * |v.value| := by
  rw [abs_value]
  simp only [Binary64.value]
  ring

/-- `triple x y z n` encloses `n x y z` at Q50 for `n ≤ 16` and decoded significands. -/
theorem triple_words {x y z : Binary64} {n : ℕ} (hn : n ≤ 16) (hx : x.mantissa < 2 ^ 53)
    (hy : y.mantissa < 2 ^ 53) (hz : z.mantissa < 2 ^ 53) {w : Interval} (h : triple x y z n = some w) :
    InWords 50 w (n * x.value * y.value * z.value) := by
  by_cases h0 : n = 0 ∨ x.mantissa = 0 ∨ y.mantissa = 0 ∨ z.mantissa = 0
  · simp only [triple, if_pos h0, Option.some.injEq] at h
    subst h
    rcases h0 with h0 | h0 | h0 | h0 <;> simp [Binary64.value, h0, zero_words]
  rw [triple_eq x y z n h0] at h
  obtain ⟨pl, ph, ph64⟩ := pair_bounds x y hx hy
  set excess := pairExcess x y
  set e := x.exponent + y.exponent + z.exponent + excess + AMPLITUDE_BITS
  set V : ℝ := n * |x.value| * |y.value| * |z.value| * 2 ^ 50
  have hV : V = (n * (x.mantissa * y.mantissa : ℕ) * z.mantissa : ℝ) * (2 : ℝ) ^ (e - excess) := by
    simp only [V, abs_value, e, AMPLITUDE_BITS]
    push_cast
    rw [show x.exponent + y.exponent + z.exponent + (excess : ℤ) + 50 - excess =
      x.exponent + y.exponent + z.exponent + 50 by ring, zpow_add₀ (by norm_num),
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hE : (2 : ℝ) ^ (e - excess) * 2 ^ excess = 2 ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    ring_nf
  have hk : (0 : ℝ) ≤ n * z.mantissa * 2 ^ (e - excess) := by positivity
  push_cast at pl ph
  have b1 : ((n * pairLow x y * z.mantissa : ℕ) : ℝ) * 2 ^ e ≤ V := by
    rw [hV, ← hE]
    push_cast
    calc (n : ℝ) * pairLow x y * z.mantissa * (2 ^ (e - excess) * 2 ^ excess) =
        (n * z.mantissa * 2 ^ (e - excess)) * (pairLow x y * 2 ^ excess) := by ring
      _ ≤ (n * z.mantissa * 2 ^ (e - excess)) * (x.mantissa * y.mantissa) :=
        mul_le_mul_of_nonneg_left pl hk
      _ = _ := by ring
  have b2 : V ≤ ((n * pairHigh x y * z.mantissa : ℕ) : ℝ) * 2 ^ e := by
    rw [hV, ← hE]
    push_cast
    calc (n : ℝ) * (x.mantissa * y.mantissa) * z.mantissa * 2 ^ (e - excess) =
        (n * z.mantissa * 2 ^ (e - excess)) * (x.mantissa * y.mantissa) := by ring
      _ ≤ (n * z.mantissa * 2 ^ (e - excess)) * (pairHigh x y * 2 ^ excess) :=
        mul_le_mul_of_nonneg_left ph hk
      _ = _ := by ring
  have htop : n * pairHigh x y * z.mantissa < 2 ^ 121 := by
    calc n * pairHigh x y * z.mantissa ≤ 16 * 2 ^ 64 * z.mantissa :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hn ph64)
      _ < 16 * 2 ^ 64 * 2 ^ 53 := Nat.mul_lt_mul_of_pos_left hz (by positivity)
      _ = 2 ^ 121 := by norm_num
  have sw := signWords_sound (fun m hm => magnitude_sound b1 b2 htop hm) h
  have hsign : (n : ℝ) * x.value * y.value * z.value =
      (if xor (xor x.negative y.negative) z.negative then -1 else 1) * V / 2 ^ 50 := by
    simp only [V]
    rw [value_sign x, value_sign y, value_sign z]
    field_simp
    cases x.negative <;> cases y.negative <;> cases z.negative <;> simp
  rw [hsign]
  exact ⟨div_le_div_of_nonneg_right sw.1 (by positivity),
    div_le_div_of_nonneg_right sw.2 (by positivity)⟩

/-- `k0 (d · WAVES[i])`. -/
def kValue (factors : Factors) (mode : Fin 3) : ℝ :=
  factors.k0.value * (factors.direction.1.value * (WAVES mode).1 +
    factors.direction.2.value * (WAVES mode).2)

/-- Decoded factors have significands below `2^53`. -/
structure Significands (factors : Factors) : Prop where
  k0 : factors.k0.mantissa < 2 ^ 53
  first : factors.direction.1.mantissa < 2 ^ 53
  second : factors.direction.2.mantissa < 2 ^ 53

theorem magnitude_le (c : ℤ) (h : |c| ≤ 16) : magnitude c ≤ 16 := by
  unfold magnitude
  split_ifs with hc <;> rw [abs_le] at h <;> omega

theorem waves_le (i : Fin 3) : |(WAVES i).1| ≤ 16 ∧ |(WAVES i).2| ≤ 16 := by
  fin_cases i <;> simp [WAVES]

theorem magnitude_signed (c : ℤ) : (if c < 0 then -1 else 1 : ℝ) * (magnitude c : ℝ) = c := by
  unfold magnitude
  split_ifs with hc
  · have : (0 : ℤ) ≤ -c := by omega
    rw [show (((-c).toNat : ℕ) : ℝ) = (((-c).toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg this]
    push_cast; ring
  · rw [show ((c.toNat : ℕ) : ℝ) = ((c.toNat : ℤ) : ℝ) by rfl, Int.toNat_of_nonneg (not_lt.mp hc)]
    ring

/-- One signed axis term of `amplitude`. -/
def axisTerm (factors : Factors) (height : Binary64) (component : ℤ) (direction : Binary64) :
    Option Interval :=
  match triple factors.k0 direction height (magnitude component) with
  | some term => some (if component < 0 then scaled term (-1) else term)
  | none => none

theorem amplitude_eq (factors : Factors) (mode : Fin 3) (height : Binary64) :
    amplitude factors mode height =
      match axisTerm factors height (WAVES mode).1 factors.direction.1,
        axisTerm factors height (WAVES mode).2 factors.direction.2 with
      | some first, some second =>
        let total := sum (sum (0, 0) first) second
        if -AMPLITUDE_LIMIT < total.1 ∧ total.2 < AMPLITUDE_LIMIT then some total else none
      | _, _ => none := by
  rfl

theorem axisTerm_words {factors : Factors} (hs : Significands factors) {height : Binary64}
    (hh : height.mantissa < 2 ^ 53) {component : ℤ} (hc : |component| ≤ 16) {direction : Binary64}
    (hd : direction.mantissa < 2 ^ 53) {t : Interval}
    (h : axisTerm factors height component direction = some t) :
    InWords 50 t (component * factors.k0.value * direction.value * height.value) := by
  unfold axisTerm at h
  cases ht : triple factors.k0 direction height (magnitude component) with
  | none => rw [ht] at h; simp at h
  | some u =>
    rw [ht] at h
    simp only [Option.some.injEq] at h
    subst h
    have tw := triple_words (magnitude_le component hc) hs.k0 hd hh ht
    have sgn := magnitude_signed component
    split_ifs with hneg
    · have := scaled_words tw (-1)
      rw [if_pos hneg] at sgn
      rw [← sgn]
      convert this using 1
      push_cast
      ring
    · rw [if_neg hneg, one_mul] at sgn
      rw [← sgn]
      exact tw

/-- `amplitude` encloses `k0 (d · WAVES[i]) h` at Q50. -/
theorem amplitude_words {factors : Factors} (hs : Significands factors) (mode : Fin 3)
    {height : Binary64} (hh : height.mantissa < 2 ^ 53) {w : Interval}
    (h : amplitude factors mode height = some w) :
    InWords 50 w (kValue factors mode * height.value) := by
  rw [amplitude_eq] at h
  cases h0 : axisTerm factors height (WAVES mode).1 factors.direction.1 with
  | none => rw [h0] at h; simp at h
  | some first =>
    cases h1 : axisTerm factors height (WAVES mode).2 factors.direction.2 with
    | none => rw [h0, h1] at h; simp at h
    | some second =>
      rw [h0, h1] at h
      simp only at h
      split_ifs at h
      simp only [Option.some.injEq] at h
      subst h
      have a := axisTerm_words hs hh (waves_le mode).1 hs.first h0
      have b := axisTerm_words hs hh (waves_le mode).2 hs.second h1
      have s := sum_words (sum_words (zero_words 50) a) b
      convert s using 1
      simp only [kValue]
      ring

/-- `amplitude` words are inside `(-2^62, 2^62)` and ordered. -/
theorem amplitude_range {factors : Factors} {mode : Fin 3} {height : Binary64} {w : Interval}
    (h : amplitude factors mode height = some w) : -AMPLITUDE_LIMIT < w.1 ∧ w.2 < AMPLITUDE_LIMIT := by
  rw [amplitude_eq] at h
  cases h0 : axisTerm factors height (WAVES mode).1 factors.direction.1 with
  | none => rw [h0] at h; simp at h
  | some first =>
    cases h1 : axisTerm factors height (WAVES mode).2 factors.direction.2 with
    | none => rw [h0, h1] at h; simp at h
    | some second =>
      rw [h0, h1] at h
      simp only at h
      split_ifs at h with hr
      simp only [Option.some.injEq] at h
      subst h
      exact hr

end

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.triple_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.triple_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.pair_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.pair_bounds

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ceil_shift_unsigned_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ceil_shift_unsigned_ge

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.shiftRight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.shiftRight_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.magnitude_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.magnitude_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.signWords_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.signWords_sound

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.abs_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.abs_value

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.value_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.value_sign

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.triple_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.triple_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.magnitude_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.magnitude_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.waves_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.waves_le

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.magnitude_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.magnitude_signed

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.amplitude_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.amplitude_eq

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.axisTerm_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.axisTerm_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.amplitude_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.amplitude_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.amplitude_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.amplitude_range
