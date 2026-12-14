import Navier.Stokes3DyadicAddMath.Alignment
import Mathlib.Data.Nat.Log

namespace Navier.Stokes3DyadicAddMath

set_option maxRecDepth 2048

/-- Bit length used by the zero high-limb branch. -/
def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log 2 n + 1

def droppedBits (n : ℕ) : ℕ := bitLength n - 120

def keptMagnitude (n : ℕ) : ℕ := n / 2 ^ droppedBits n

def lostBits (n : ℕ) (sticky : Bool) : Bool :=
  decide (n % 2 ^ droppedBits n ≠ 0) || sticky

def bumpsMagnitude (negative upward : Bool) (n : ℕ) (sticky : Bool) : Bool :=
  lostBits n sticky && (upward != negative)

def bumpedMagnitude (negative upward : Bool) (n : ℕ) (sticky : Bool) : ℕ :=
  keptMagnitude n + (bumpsMagnitude negative upward n sticky).toNat

def carryMagnitude (q : ℕ) : ℕ := if q = 2 ^ 120 then 2 ^ 119 else q

def carryBit (q : ℕ) : ℕ := if q = 2 ^ 120 then 1 else 0

def normalizeLift (q : ℕ) : ℕ := 120 - bitLength (carryMagnitude q)

def packedMantissa (q : ℕ) : ℕ := carryMagnitude q * 2 ^ normalizeLift q

def packedExponent (base : ℤ) (n q : ℕ) : ℤ :=
  base + (droppedBits n : ℤ) + (carryBit q : ℤ) - (normalizeLift q : ℤ)

def dyadicMantissa (negative : Bool) (n : ℕ) : ℤ :=
  if negative then -(n : ℤ) else (n : ℤ)

def directed (upward : Bool) (exact rounded : ℚ) : Prop :=
  if upward then exact ≤ rounded else rounded ≤ exact

private theorem bit_length_window (n : ℕ) (nz : n ≠ 0) :
    2 ^ (bitLength n - 1) ≤ n ∧ n < 2 ^ bitLength n := by
  rw [bitLength, if_neg nz, Nat.add_sub_cancel]
  exact ⟨Nat.pow_log_le_self _ nz, Nat.lt_pow_succ_log_self (by decide : 1 < 2) n⟩

private theorem bits_le {n k : ℕ} (bound : n < 2 ^ k) : bitLength n ≤ k := by
  by_cases h : n = 0
  · simp [bitLength, h]
  · have log := Nat.log_lt_of_lt_pow h bound
    rw [bitLength, if_neg h]
    omega

private theorem bits_pos {n : ℕ} (h : n ≠ 0) : 0 < bitLength n := by
  simp [bitLength, h]

private theorem kept_lt (n : ℕ) : keptMagnitude n < 2 ^ 120 := by
  unfold keptMagnitude droppedBits
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  by_cases h : bitLength n ≤ 120
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
    by_cases zero : n = 0
    · simp [zero]
    · exact (bit_length_window n zero).2.trans_le (Nat.pow_le_pow_right (by decide) h)
  · have eq : 120 + (bitLength n - 120) = bitLength n := by omega
    have nz : n ≠ 0 := by
      intro zero
      simp [bitLength, zero] at h
    rw [eq]
    exact (bit_length_window n nz).2

/-- Words below the signed high bit only need the low-limb shift. -/
theorem low_shift_window (n : ℕ) (hi : n < 2 ^ 127) : droppedBits n ≤ 7 := by
  have bw := bits_le hi
  unfold droppedBits
  omega

/-- The add-reachable input never uses the wide shift branch. -/
theorem add_shift_window (n : ℕ) (sticky : Bool) (hi : n < 2 ^ 127)
    (stickyLo : sticky = true → 2 ^ 124 ≤ n) :
    droppedBits n ≤ 7 ∧ (sticky = true → 5 ≤ droppedBits n) := by
  refine ⟨low_shift_window n hi, ?_⟩
  intro h
  have lo := stickyLo h
  have nz : n ≠ 0 := by norm_num at lo; omega
  have w := (bit_length_window _ nz).2
  unfold droppedBits
  by_contra! small
  have le124 : 2 ^ bitLength n ≤ (2 : ℕ) ^ 124 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (not_lt_of_ge lo) (w.trans_le le124)

private theorem rounded_le (n : ℕ) (negative upward sticky : Bool) :
    bumpedMagnitude negative upward n sticky ≤ 2 ^ 120 := by
  have b := kept_lt n
  unfold bumpedMagnitude
  cases (bumpsMagnitude negative upward n sticky)
  · change keptMagnitude n + 0 ≤ 2 ^ 120
    omega
  · change keptMagnitude n + 1 ≤ 2 ^ 120
    omega

theorem dropped_zero_exact {n : ℕ} (h : droppedBits n = 0) (sticky : Bool) :
    keptMagnitude n = n ∧ lostBits n sticky = sticky := by
  simp [keptMagnitude, lostBits, h, Nat.mod_one]

/-- Canonical zero reflects an empty low word when sticky implies nonzero. -/
theorem bumped_zero_nonzero_sticky (n : ℕ) (negative upward sticky : Bool)
    (stickyNZ : sticky = true → n ≠ 0) :
    bumpedMagnitude negative upward n sticky = 0 ↔ n = 0 := by
  by_cases z : n = 0
  · subst n
    have sticky0 : sticky = false := by
      cases sticky
      · rfl
      · exact False.elim (stickyNZ rfl rfl)
    simp [bumpedMagnitude, bumpsMagnitude, lostBits, keptMagnitude, droppedBits, bitLength, sticky0]
  · have keptPositive : 0 < keptMagnitude n := by
      have l := bits_pos z
      have le : droppedBits n ≤ bitLength n - 1 := by unfold droppedBits; omega
      rw [keptMagnitude, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (Nat.two_pow_pos _), Nat.one_mul]
      exact (Nat.pow_le_pow_right (by decide) le).trans (bit_length_window _ z).1
    exact iff_of_false (by unfold bumpedMagnitude; omega) z

theorem bumped_zero (n : ℕ) (negative upward sticky : Bool)
    (stickyLo : sticky = true → 2 ^ 124 ≤ n) :
    bumpedMagnitude negative upward n sticky = 0 ↔ n = 0 := by
  apply bumped_zero_nonzero_sticky
  intro stickyTrue empty
  have fit := stickyLo stickyTrue
  simp [empty] at fit

private theorem carry_fits (q : ℕ) (nz : q ≠ 0) (h : q ≤ 2 ^ 120) :
    carryMagnitude q ≠ 0 ∧ carryMagnitude q < 2 ^ 120 := by
  unfold carryMagnitude
  split_ifs with t
  · exact ⟨by decide, by decide⟩
  · exact ⟨nz, lt_of_le_of_ne h t⟩

private theorem normalize_range (q : ℕ) (nz : q ≠ 0) (h : q ≤ 2 ^ 120) :
    0 < bitLength (carryMagnitude q) ∧ bitLength (carryMagnitude q) ≤ 120 ∧
      normalizeLift q ≤ 119 ∧ 2 ^ 119 ≤ packedMantissa q ∧ packedMantissa q < 2 ^ 120 := by
  obtain ⟨uPos, uHi⟩ := carry_fits q nz h
  have upper := bits_le uHi
  have positive := bits_pos uPos
  obtain ⟨absLo, absHi⟩ := bit_length_window _ uPos
  have lEq : bitLength (carryMagnitude q) - 1 + normalizeLift q = 119 := by
    unfold normalizeLift
    omega
  have hEq : bitLength (carryMagnitude q) + normalizeLift q = 120 := by
    unfold normalizeLift
    omega
  refine ⟨positive, upper, by unfold normalizeLift; omega, ?_, ?_⟩
  · rw [packedMantissa, ← lEq, Nat.pow_add]
    exact Nat.mul_le_mul_right _ absLo
  · rw [packedMantissa, ← hEq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right absHi (Nat.two_pow_pos _)

/-- Nonzero rounding gives normalized mantissa and a safe I64 exponent prefix. -/
theorem low_pack_bounds (base : ℤ) (n : ℕ) (negative upward sticky : Bool)
    (lo : -(2 ^ 31) ≤ base) (hi : base < 2 ^ 31) (cap : n < 2 ^ 127)
    (nz : n ≠ 0) (stickyNZ : sticky = true → n ≠ 0) :
    let q := bumpedMagnitude negative upward n sticky
    normalizeLift q ≤ 119 ∧ 2 ^ 119 ≤ packedMantissa q ∧ packedMantissa q < 2 ^ 120 ∧
      -(2 ^ 32) ≤ packedExponent base n q ∧ packedExponent base n q < 2 ^ 32 := by
  dsimp only
  have cut := low_shift_window n cap
  let q := bumpedMagnitude negative upward n sticky
  have qNZ : q ≠ 0 := fun h => nz ((bumped_zero_nonzero_sticky _ _ _ _ stickyNZ).mp h)
  obtain ⟨_, _, lift, low, high⟩ := normalize_range q qNZ (rounded_le _ _ _ _)
  refine ⟨lift, low, high, ?_⟩
  have c : carryBit q ≤ 1 := by unfold carryBit; split <;> decide
  change -(2 ^ 32) ≤ packedExponent base n q ∧ packedExponent base n q < 2 ^ 32
  rw [packedExponent]
  norm_num at lo hi ⊢
  omega

theorem add_pack_bounds (base : ℤ) (n : ℕ) (negative upward sticky : Bool)
    (lo : -(2 ^ 31) ≤ base) (hi : base < 2 ^ 31) (cap : n < 2 ^ 127)
    (nz : n ≠ 0) (stickyLo : sticky = true → 2 ^ 124 ≤ n) :
    let q := bumpedMagnitude negative upward n sticky
    normalizeLift q ≤ 119 ∧ 2 ^ 119 ≤ packedMantissa q ∧ packedMantissa q < 2 ^ 120 ∧
      -(2 ^ 32) ≤ packedExponent base n q ∧ packedExponent base n q < 2 ^ 32 := by
  apply low_pack_bounds base n negative upward sticky lo hi cap nz
  intro stickyTrue empty
  have fit := stickyLo stickyTrue
  simp [empty] at fit

/-- Renormalization and carry preserve exactly the signed rounded value. -/
theorem pack_value (negative : Bool) (base : ℤ) (n q : ℕ) :
    dyadicValue (dyadicMantissa negative (packedMantissa q)) (packedExponent base n q) =
      signed negative (q : ℚ) * (2 : ℚ) ^ (base + (droppedBits n : ℤ)) := by
  have twoNZ : (2 : ℚ) ≠ 0 := by decide
  have carryExact : (carryMagnitude q : ℚ) * (2 : ℚ) ^ (carryBit q : ℤ) = q := by
    unfold carryMagnitude carryBit
    by_cases h : q = 2 ^ 120
    · rw [if_pos h, if_pos h, h]
      norm_num
    · rw [if_neg h, if_neg h]
      simp
  have hp : (2 : ℚ)^normalizeLift q ≠ 0 := pow_ne_zero _ twoNZ
  have expEq : (2 : ℚ) ^ packedExponent base n q =
      ((2 : ℚ) ^ (base + (droppedBits n : ℤ)) * (2 : ℚ) ^ (carryBit q : ℤ)) /
        (2 : ℚ)^normalizeLift q := by
    rw [packedExponent, zpow_sub₀ twoNZ, zpow_add₀ twoNZ]
    have hp' : (2 : ℚ) ^ (normalizeLift q : ℤ) = (2 : ℚ) ^ normalizeLift q := zpow_natCast ..
    rw [hp']
  have hEq : ((carryMagnitude q : ℚ) * (2 : ℚ)^normalizeLift q) *
      (((2 : ℚ) ^ (base + (droppedBits n : ℤ)) * (2 : ℚ) ^ (carryBit q : ℤ)) /
        (2 : ℚ)^normalizeLift q) =
      (q : ℚ) * (2 : ℚ) ^ (base + (droppedBits n : ℤ)) := by
    calc
      _ = (carryMagnitude q : ℚ) * (((2 : ℚ) ^ (base + (droppedBits n : ℤ)) *
          (2 : ℚ) ^ (carryBit q : ℤ)) / (2 : ℚ)^normalizeLift q *
            (2 : ℚ)^normalizeLift q) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hp, ← carryExact]; ring
  rw [dyadicValue, expEq]
  cases negative
  · change ((packedMantissa q : ℕ) : ℚ) * _ = (q : ℚ) * _
    rw [packedMantissa, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hEq
  · change ((-(packedMantissa q : ℤ) : ℤ) : ℚ) * _ = -(q : ℚ) * _
    rw [Int.cast_neg, Int.cast_natCast, packedMantissa, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      neg_mul, neg_mul]
    exact congrArg Neg.neg hEq

private theorem remainder_zero_iff (n : ℕ) (sticky : Bool) (f : ℚ) (valid : Fractions sticky f) :
    lostBits n sticky = false ↔ ((n % 2 ^ droppedBits n : ℕ) : ℚ) + f = 0 := by
  have rNonneg : (0 : ℚ) ≤ (n % 2 ^ droppedBits n : ℕ) := by positivity
  have r0 : ((n % 2 ^ droppedBits n : ℕ) : ℚ) = 0 ↔ n % 2 ^ droppedBits n = 0 := by
    exact_mod_cast (Iff.rfl : n % 2 ^ droppedBits n = 0 ↔ n % 2 ^ droppedBits n = 0)
  have valid' := valid.2.2
  unfold lostBits
  cases sticky
  · have f0 : f = 0 := by
      apply le_antisymm _ valid.1
      exact le_of_not_gt (fun h => Bool.false_ne_true (valid'.mpr h))
    rw [f0, add_zero, r0]
    simp only [Bool.or_false, decide_eq_false_iff_not, not_not]
  · have positive := valid'.mp rfl
    have s := add_pos_of_nonneg_of_pos rNonneg positive
    simp [ne_of_gt s]

private theorem floor_and_ceil (n : ℕ) (sticky : Bool) (f : ℚ) (valid : Fractions sticky f) :
    let scale := (2 : ℚ)^droppedBits n
    (keptMagnitude n : ℚ) * scale ≤ (n : ℚ) + f ∧
      (n : ℚ) + f ≤ (keptMagnitude n + (lostBits n sticky).toNat : ℕ) * scale := by
  let den := 2 ^ droppedBits n
  let remainder := n % den
  let q := keptMagnitude n
  have denomPos : 0 < den := Nat.two_pow_pos _
  have rlt : remainder < den := Nat.mod_lt _ denomPos
  have rltQ' : ((remainder + 1 : ℕ) : ℚ) ≤ (den : ℚ) :=
    Nat.cast_le.mpr (Nat.succ_le_of_lt rlt)
  have rltQ : (remainder : ℚ) + 1 ≤ (den : ℚ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using rltQ'
  have remNonneg : (0 : ℚ) ≤ (remainder : ℚ) := Nat.cast_nonneg _
  have decomp : (n : ℚ) = (q : ℚ) * (den : ℚ) + (remainder : ℚ) := by
    have h : n = q * den + remainder := (Nat.div_add_mod' n den).symm
    rw [h, Nat.cast_add, Nat.cast_mul]
  have denEq : (den : ℚ) = (2 : ℚ)^droppedBits n := by
    change ((2 ^ droppedBits n : ℕ) : ℚ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat]
  change (q : ℚ) * (2 : ℚ)^droppedBits n ≤ (n : ℚ) + f ∧
      (n : ℚ) + f ≤ (q + (lostBits n sticky).toNat : ℕ) * (2 : ℚ)^droppedBits n
  rw [← denEq]
  constructor
  · rw [decomp]
    linarith [valid.1]
  · rw [Nat.cast_add, add_mul, decomp]
    rcases h : lostBits n sticky with _ | _
    · have v : (remainder : ℚ) + f = 0 := (remainder_zero_iff _ _ _ valid).mp h
      rw [show ((false.toNat : ℕ) : ℚ) = 0 by rfl, zero_mul, add_zero]
      linarith
    · rw [show ((true.toNat : ℕ) : ℚ) = 1 by rfl, one_mul]
      linarith [valid.2.1]

/-- The lost bit and the requested direction select a rigorous rounded endpoint. -/
theorem round_directed (base : ℤ) (n : ℕ) (negative upward sticky : Bool) (f : ℚ)
    (valid : Fractions sticky f) :
    let q := bumpedMagnitude negative upward n sticky
    directed upward (signed negative ((n : ℚ) + f) * (2 : ℚ)^base)
      (dyadicValue (dyadicMantissa negative (packedMantissa q)) (packedExponent base n q)) := by
  dsimp only
  rw [pack_value, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_natCast]
  have factor : 0 ≤ (2 : ℚ)^base := (zpow_pos (by decide) _).le
  have h := floor_and_ceil n sticky f valid
  have scaleEq (v : ℚ) : v * ((2 : ℚ)^base * (2 : ℚ)^droppedBits n) =
      (v * (2 : ℚ)^droppedBits n) * (2 : ℚ)^base := by ring
  rw [scaleEq]
  have down := mul_le_mul_of_nonneg_right h.1 factor
  have up := mul_le_mul_of_nonneg_right h.2 factor
  have same (b : Bool) :
      bumpedMagnitude b b n sticky = keptMagnitude n := by
    unfold bumpedMagnitude bumpsMagnitude
    cases b <;> simp
  have diff (b : Bool) : bumpedMagnitude b (!b) n sticky =
      keptMagnitude n + (lostBits n sticky).toNat := by
    unfold bumpedMagnitude bumpsMagnitude
    cases b <;> simp
  cases upward
  · cases negative
    · rw [same false]
      exact down
    · rw [show bumpedMagnitude true false n sticky = _ from diff true]
      simpa only [directed, signed, Bool.false_eq_true, if_false, if_true, neg_mul] using
        neg_le_neg up
  · cases negative
    · rw [show bumpedMagnitude false true n sticky = _ from diff false]
      exact up
    · rw [same true]
      simpa only [directed, signed, if_true, neg_mul] using neg_le_neg down

/-- The exact mathematical outcome of the add-reachable low-limb round. -/
def roundWords (base : ℤ) (n : ℕ) (negative upward sticky : Bool) : Option (ℤ × ℤ) :=
  let q := bumpedMagnitude negative upward n sticky
  if q = 0 then some (0, 0)
  else
    let e := packedExponent base n q
    if -(2 ^ 31) ≤ e ∧ e < 2 ^ 31 then
      some (dyadicMantissa negative (packedMantissa q), e)
    else none

/-- Carries and left normalization preserve word fit and the signed outward bound. -/
theorem round_words_spec_nonzero_sticky (base : ℤ) (n : ℕ) (negative upward sticky : Bool) (f : ℚ)
    (lo : -(2 ^ 31) ≤ base) (hi : base < 2 ^ 31) (cap : n < 2 ^ 127)
    (stickyNZ : sticky = true → n ≠ 0) (valid : Fractions sticky f) :
    match roundWords base n negative upward sticky with
    | .none =>
      n ≠ 0 ∧ ¬ (-(2 ^ 31) ≤ packedExponent base n (bumpedMagnitude negative upward n sticky) ∧
        packedExponent base n (bumpedMagnitude negative upward n sticky) < 2 ^ 31)
    | .some (m, e) =>
      (if m = 0 then e = 0 else NormalMantissa m) ∧
        -(2 ^ 31) ≤ e ∧ e < 2 ^ 31 ∧
        directed upward (signed negative ((n : ℚ) + f) * (2 : ℚ)^base) (dyadicValue m e) := by
  unfold roundWords
  dsimp only
  by_cases qZero : bumpedMagnitude negative upward n sticky = 0
  · rw [if_pos qZero]
    have nZero := (bumped_zero_nonzero_sticky n negative upward sticky stickyNZ).mp qZero
    have notPos : ¬ 0 < f := by
      intro h
      exact stickyNZ (valid.2.2.mpr h) nZero
    have f0 := le_antisymm (le_of_not_gt notPos) valid.1
    rw [nZero, f0]
    have loZero : -(2 ^ 31 : ℤ) ≤ 0 := by decide
    have hiZero : (0 : ℤ) < 2 ^ 31 := by decide
    refine ⟨rfl, loZero, hiZero, ?_⟩
    cases upward <;> cases negative <;> simp [dyadicValue, signed, directed]
  · rw [if_neg qZero]
    have nNZ := fun h => qZero ((bumped_zero_nonzero_sticky n negative upward sticky stickyNZ).mpr h)
    let q := bumpedMagnitude negative upward n sticky
    have s := low_pack_bounds base n negative upward sticky lo hi cap nNZ stickyNZ
    have words : 2 ^ 119 ≤ packedMantissa q ∧ packedMantissa q < 2 ^ 120 :=
      ⟨s.2.1, s.2.2.1⟩
    by_cases fits : -(2 ^ 31) ≤ packedExponent base n q ∧ packedExponent base n q < 2 ^ 31
    · rw [if_pos fits]
      refine ⟨?_, fits.1, fits.2, round_directed base n negative upward sticky f valid⟩
      have outNZ : dyadicMantissa negative (packedMantissa q) ≠ 0 := by
        have p : packedMantissa q ≠ 0 := fun p => by rw [p] at words; norm_num at words
        cases negative <;> simpa [dyadicMantissa] using p
      rw [if_neg outNZ]
      cases negative <;> simpa [NormalMantissa, dyadicMantissa] using words
    · rw [if_neg fits]
      exact ⟨nNZ, fits⟩

theorem round_words_spec (base : ℤ) (n : ℕ) (negative upward sticky : Bool) (f : ℚ)
    (lo : -(2 ^ 31) ≤ base) (hi : base < 2 ^ 31) (cap : n < 2 ^ 127)
    (stickyLo : sticky = true → 2 ^ 124 ≤ n) (valid : Fractions sticky f) :
    match roundWords base n negative upward sticky with
    | .none =>
      n ≠ 0 ∧ ¬ (-(2 ^ 31) ≤ packedExponent base n (bumpedMagnitude negative upward n sticky) ∧
        packedExponent base n (bumpedMagnitude negative upward n sticky) < 2 ^ 31)
    | .some (m, e) =>
      (if m = 0 then e = 0 else NormalMantissa m) ∧
        -(2 ^ 31) ≤ e ∧ e < 2 ^ 31 ∧
        directed upward (signed negative ((n : ℚ) + f) * (2 : ℚ)^base) (dyadicValue m e) := by
  apply round_words_spec_nonzero_sticky base n negative upward sticky f lo hi cap _ valid
  intro stickyTrue empty
  have fit := stickyLo stickyTrue
  simp [empty] at fit

/-- Closed mathematical specification for the actual add branch's word inputs. -/
theorem aligned_round_spec (big small eb es : ℤ) (upward : Bool)
    (bigNorm : NormalMantissa big) (smallNorm : NormalMantissa small) (ordered : es ≤ eb)
    (expLo : -(2 ^ 31) ≤ es) (expHi : eb < 2 ^ 31) :
    let n := roundedInput big small eb es
    let sticky := stickyInput small eb es
    let magnitude := roundMagnitude n sticky
    let negative := decide (n < 0)
    match roundWords (target eb es) magnitude negative upward sticky with
    | .none =>
      magnitude ≠ 0 ∧ ¬ (-(2 ^ 31) ≤ packedExponent (target eb es) magnitude
          (bumpedMagnitude negative upward magnitude sticky) ∧
        packedExponent (target eb es) magnitude (bumpedMagnitude negative upward magnitude sticky) < 2 ^ 31)
    | .some (m, e) =>
      (if m = 0 then e = 0 else NormalMantissa m) ∧
        -(2 ^ 31) ≤ e ∧ e < 2 ^ 31 ∧
        directed upward (dyadicValue big eb + dyadicValue small es) (dyadicValue m e) := by
  dsimp only
  obtain ⟨cap, stickyLo, f, valid, equation⟩ :=
    add_round_input big small eb es bigNorm smallNorm ordered
  obtain ⟨lo, hi, _, _, _, _⟩ := alignment_exponent_bounds eb es ordered expLo expHi
  rw [equation]
  exact round_words_spec _ _ _ _ _ f lo hi cap stickyLo valid

/-- info: 'Navier.Stokes3DyadicAddMath.add_shift_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_shift_window

/-- info: 'Navier.Stokes3DyadicAddMath.add_pack_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms add_pack_bounds

/-- info: 'Navier.Stokes3DyadicAddMath.round_words_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms round_words_spec

/-- info: 'Navier.Stokes3DyadicAddMath.aligned_round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aligned_round_spec

end Navier.Stokes3DyadicAddMath

/-- info: 'Navier.Stokes3DyadicAddMath.round_words_spec_nonzero_sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3DyadicAddMath.round_words_spec_nonzero_sticky
