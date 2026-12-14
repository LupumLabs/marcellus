import Max.Arithmetic.CompactBinary64

/-! Nearest-even binary64 rounding of integer magnitudes in units of `2^-1074`. -/

namespace Max.WideNearest

open Aeneas Aeneas.Std Max.CompactBinary64

set_option exponentiation.threshold 2200
set_option maxRecDepth 1024

/-- The midpoint between the largest finite value and the next value at its spacing. -/
def overflowMidpoint : Nat := (2 ^ 54 - 1) * 2 ^ 2044

private theorem overflowMidpoint_pos : 0 < overflowMidpoint :=
  Nat.mul_pos (by decide) (Nat.two_pow_pos _)

private theorem overflowMidpoint_le_next_binade : overflowMidpoint ≤ 2 ^ 2098 := calc
  overflowMidpoint ≤ 2 ^ 54 * 2 ^ 2044 := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  _ = 2 ^ 2098 := (Nat.pow_add 2 54 2044).symm

private theorem last_binade_le_overflowMidpoint : 2 ^ 2097 ≤ overflowMidpoint := calc
  2 ^ 2097 = 2 ^ 53 * 2 ^ 2044 := Nat.pow_add 2 53 2044
  _ ≤ overflowMidpoint := Nat.mul_le_mul_right _ (by decide)

/-- The largest finite magnitude plus half its spacing. -/
theorem overflowMidpoint_eq :
    overflowMidpoint = (2 ^ 53 - 1) * 2 ^ 2045 + 2 ^ 2044 := calc
  overflowMidpoint = ((2 ^ 53 - 1) * 2 + 1) * 2 ^ 2044 :=
    congrArg (· * 2 ^ 2044) (by decide)
  _ = (2 ^ 53 - 1) * (2 * 2 ^ 2044) + 2 ^ 2044 := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  _ = (2 ^ 53 - 1) * 2 ^ 2045 + 2 ^ 2044 :=
    congrArg ((2 ^ 53 - 1) * · + 2 ^ 2044) (Nat.pow_succ' (m := 2) (n := 2044)).symm

/-- The unsigned encoding obtained by choosing on the grid at the input's
binade. Advancing one encoding also accounts for a carry into the next binade. -/
def roundCode (m : Nat) : Option Nat :=
  let shift := m.log2 - 52
  let spacing := 2 ^ shift
  let q := m / spacing
  let r := m % spacing
  let code := shift * 2 ^ 52 + q +
    (if spacing < 2 * r ∨ (2 * r = spacing ∧ q % 2 = 1) then 1 else 0)
  if code < 2047 * 2 ^ 52 then some code else none

/-- Apply an accumulator sign to its magnitude. -/
def signedUnits (m : Nat) (negative : Bool) : Int :=
  if negative then -(m : Int) else m

/-- Distance is measured against every finite encoding. A tie with a distinct
numerical value is resolved using the least significant bit of the significand. -/
structure NearestEven (exact : Int) (word : U64) : Prop where
  finite : FiniteWord word
  nearest : ∀ candidate, FiniteWord candidate →
    |exact - valueUnits word| ≤ |exact - valueUnits candidate|
  evenAtTie : ∀ candidate, FiniteWord candidate → valueUnits candidate ≠ valueUnits word →
    |exact - valueUnits word| = |exact - valueUnits candidate| → magnitudeCode word % 2 = 0

/-- The parity used by `NearestEven` is the low bit of the fraction field. -/
theorem significand_parity (word : U64) :
    magnitudeCode word % 2 = (word.val % 2 ^ 52) % 2 := by
  rw [magnitudeCode_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 1 ≤ 63)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 1 ≤ 52))]

private theorem shift_zero {m : Nat} (small : m < 2 ^ 53) : m.log2 - 52 = 0 := by
  by_cases zero : m = 0
  · simp [zero]
  · have h := (Nat.log2_lt zero).mpr small
    omega

theorem roundCode_of_small {m : Nat} (small : m < 2 ^ 53) : roundCode m = some m := by
  have codeBound : m < 2047 * 2 ^ 52 := lt_trans small (by decide)
  unfold roundCode
  rw [shift_zero small]
  simp only [Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
    Nat.not_lt_zero, zero_ne_one, false_and, or_self, if_false, Nat.add_zero, if_pos codeBound]

theorem quotient_bounds {m : Nat} (shiftPositive : 0 < m.log2 - 52) :
    2 ^ 52 ≤ m / 2 ^ (m.log2 - 52) ∧ m / 2 ^ (m.log2 - 52) < 2 ^ 53 := by
  have mNonzero : m ≠ 0 := by
    rintro rfl
    simp at shiftPositive
  constructor
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show 52 + (m.log2 - 52) = m.log2 by omega]
    exact Nat.log2_self_le mNonzero
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show 53 + (m.log2 - 52) = m.log2 + 1 by omega]
    exact Nat.lt_log2_self

theorem roundCode_of_large_shift {m : Nat} (large : 2046 ≤ m.log2 - 52) :
    roundCode m = none := by
  have lower := (quotient_bounds (m := m) (by omega)).1
  unfold roundCode
  dsimp only
  rw [if_neg]
  omega

private def decodeCode (code : Nat) : Nat :=
  let exponent := code / 2 ^ 52
  let fraction := code % 2 ^ 52
  (if exponent = 0 then fraction else 2 ^ 52 + fraction) * 2 ^ (exponent - 1)

private theorem decode_magnitudeCode (word : U64) :
    decodeCode (magnitudeCode word) = (valueUnits word).natAbs := by
  rw [decodeCode, magnitudeCode_eq, natAbs_valueUnits_fields,
    show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide,
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem decode_normal {shift q : Nat} (lower : 2 ^ 52 ≤ q) (upper : q < 2 ^ 53) :
    decodeCode (shift * 2 ^ 52 + q) = q * 2 ^ shift := by
  have fractionBound : q - 2 ^ 52 < 2 ^ 52 := by omega
  have code : shift * 2 ^ 52 + q = 2 ^ 52 * (shift + 1) + (q - 2 ^ 52) := by omega
  rw [code, decodeCode, Nat.mul_add_div (Nat.two_pow_pos 52), Nat.mul_add_mod,
    Nat.div_eq_of_lt fractionBound, Nat.mod_eq_of_lt fractionBound]
  simp
  omega

private theorem decode_small {m : Nat} (small : m < 2 ^ 53) : decodeCode m = m := by
  by_cases subnormal : m < 2 ^ 52
  · rw [decodeCode, Nat.div_eq_of_lt subnormal, Nat.mod_eq_of_lt subnormal]
    simp
  · simpa using decode_normal (shift := 0) (Nat.le_of_not_gt subnormal) small

private theorem decode_normal_next {shift q : Nat} (lower : 2 ^ 52 ≤ q) (upper : q < 2 ^ 53) :
    decodeCode (shift * 2 ^ 52 + q + 1) = (q + 1) * 2 ^ shift := by
  rw [Nat.add_assoc]
  by_cases fits : q + 1 < 2 ^ 53
  · exact decode_normal (by omega) fits
  · have carry : q + 1 = 2 ^ 53 := by omega
    rw [carry, show shift * 2 ^ 52 + 2 ^ 53 = (shift + 1) * 2 ^ 52 + 2 ^ 52 by omega,
      decode_normal (by decide) (by decide), ← Nat.pow_add, ← Nat.pow_add,
      show 52 + (shift + 1) = 53 + shift by omega]

private theorem exists_word_code {code : Nat} (bound : code < 2 ^ 63) :
    ∃ word : U64, magnitudeCode word = code := by
  let word := U64.ofNatCore code (lt_trans bound (by decide))
  refine ⟨word, ?_⟩
  rw [magnitudeCode_eq, U64.ofNatCore_val_eq, Nat.mod_eq_of_lt bound]

private theorem magnitude_le_iff_code_le (a b : U64) :
    (valueUnits a).natAbs ≤ (valueUnits b).natAbs ↔ magnitudeCode a ≤ magnitudeCode b := by
  rw [← not_lt, ← not_lt, ← Int.ofNat_lt, ← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs,
    abs_lt_iff_code_lt]

private theorem checked_code {chosen code : Nat}
    (rounded : (if chosen < 2047 * 2 ^ 52 then some chosen else none) = some code) :
    code < 2047 * 2 ^ 52 ∧ chosen = code := by
  split at rounded
  · rename_i bound
    have same := Option.some.inj rounded
    exact ⟨same ▸ bound, same⟩
  · contradiction

/-- A returned code fits below the exponent reserved for infinity and NaNs. -/
theorem roundCode_lt {m code : Nat} (rounded : roundCode m = some code) :
    code < 2047 * 2 ^ 52 := by
  unfold roundCode at rounded
  exact (checked_code rounded).1

private theorem checked_none (chosen : Nat) :
    (if chosen < 2047 * 2 ^ 52 then some chosen else none) = none ↔
      2047 * 2 ^ 52 ≤ chosen := by
  by_cases fits : chosen < 2047 * 2 ^ 52
  · rw [if_pos fits]
    exact iff_of_false (by simp) (Nat.not_le_of_gt fits)
  · rw [if_neg fits]
    exact iff_of_true rfl (Nat.le_of_not_gt fits)

private theorem at_or_above_half (r half : Nat) :
    (2 * half < 2 * r ∨ 2 * r = 2 * half) ↔ half ≤ r := by omega

/-- Rounding overflows exactly at or above the midpoint on the upper side of
the largest finite magnitude. The midpoint ties to the next binade. -/
theorem roundCode_eq_none_iff (m : Nat) : roundCode m = none ↔ overflowMidpoint ≤ m := by
  by_cases zero : m = 0
  · subst m
    rw [roundCode_of_small (m := 0) (by decide)]
    exact iff_of_false (by simp) (Nat.not_le_of_gt overflowMidpoint_pos)
  let shift := m.log2 - 52
  by_cases large : 2046 ≤ shift
  · have logLarge : 2098 ≤ m.log2 := by dsimp only [shift] at large; omega
    have above : overflowMidpoint ≤ m :=
      overflowMidpoint_le_next_binade.trans ((Nat.le_log2 zero).mp logLarge)
    exact iff_of_true (roundCode_of_large_shift (m := m) large) above
  let spacing := 2 ^ shift
  let q := m / spacing
  let r := m % spacing
  let up := spacing < 2 * r ∨ (2 * r = spacing ∧ q % 2 = 1)
  have qUpper : q < 2 ^ 53 := by
    by_cases positive : 0 < shift
    · exact (quotient_bounds (m := m) positive).2
    · have shiftZero : shift = 0 := by omega
      have logBelow : m.log2 < 53 := by dsimp only [shift] at shiftZero; omega
      simpa [q, spacing, shiftZero] using (Nat.log2_lt zero).mp logBelow
  have qMax : q ≤ 2 ^ 53 - 1 := by omega
  have range : roundCode m = none ↔
      2047 * 2 ^ 52 ≤ shift * 2 ^ 52 + q + (if up then 1 else 0) := checked_none _
  by_cases finalBinade : shift = 2045
  · have overflowCode : roundCode m = none ↔ q = 2 ^ 53 - 1 ∧ up := by
      rw [range, finalBinade]
      by_cases chooseUpper : up
      · rw [if_pos chooseUpper]
        exact ⟨fun h => ⟨by omega, chooseUpper⟩, fun ⟨last, _⟩ => by omega⟩
      · rw [if_neg chooseUpper]
        exact iff_of_false (by omega) (fun h => chooseUpper h.2)
    have spacingEq : spacing = 2 ^ 2045 := congrArg (fun s : Nat => 2 ^ s) finalBinade
    have doubleHalf : spacing = 2 * 2 ^ 2044 :=
      spacingEq.trans (Nat.pow_succ' (m := 2) (n := 2044))
    have midpoint : overflowMidpoint = (2 ^ 53 - 1) * spacing + 2 ^ 2044 := by
      rw [spacingEq]
      exact overflowMidpoint_eq
    have upAtMax (last : q = 2 ^ 53 - 1) : up ↔ 2 ^ 2044 ≤ r := by
      have odd : q % 2 = 1 := by rw [last]; decide
      change (spacing < 2 * r ∨ 2 * r = spacing ∧ q % 2 = 1) ↔ _
      rw [doubleHalf, odd]
      simpa only [eq_self, and_true] using at_or_above_half r (2 ^ 2044)
    have decompose : m = q * spacing + r := by
      rw [Nat.mul_comm q spacing]
      exact (Nat.div_add_mod m spacing).symm
    have remainderBound : r < spacing := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [overflowCode]
    constructor
    · rintro ⟨last, chooseUpper⟩
      rw [midpoint, decompose]
      calc
        (2 ^ 53 - 1) * spacing + 2 ^ 2044 ≤ (2 ^ 53 - 1) * spacing + r :=
          Nat.add_le_add_left ((upAtMax last).mp chooseUpper) _
        _ = q * spacing + r := by rw [last]
    · intro above
      rw [midpoint] at above
      have last : q = 2 ^ 53 - 1 := by
        by_contra earlier
        have qEarlier : q + 1 ≤ 2 ^ 53 - 1 := Nat.succ_le_of_lt (lt_of_le_of_ne qMax earlier)
        have bound := Nat.mul_le_mul_right spacing qEarlier
        rw [Nat.add_mul, Nat.one_mul] at bound
        have below : m < (2 ^ 53 - 1) * spacing := calc
          m = q * spacing + r := decompose
          _ < q * spacing + spacing := Nat.add_lt_add_left remainderBound _
          _ ≤ _ := bound
        exact (Nat.not_le_of_gt below) ((Nat.le_add_right _ _).trans above)
      refine ⟨last, (upAtMax last).mpr ?_⟩
      rw [decompose, last] at above
      exact Nat.le_of_add_le_add_left above
  · have logBelow : m.log2 < 2097 := by dsimp only [shift] at large finalBinade; omega
    have below : m < overflowMidpoint :=
      ((Nat.log2_lt zero).mp logBelow).trans_le last_binade_le_overflowMidpoint
    rw [range]
    refine iff_of_false ?_ (Nat.not_le_of_gt below)
    split <;> omega

private abbrev distance (m value : Nat) : Int := |(m : Int) - (value : Int)|

private theorem nearest_grid {m lower upper candidate : Nat} (left : lower ≤ m) (right : m ≤ upper)
    (outside : candidate ≤ lower ∨ upper ≤ candidate) {up : Prop} [Decidable up]
    (chooseLower : ¬ up → 2 * m ≤ lower + upper) (chooseUpper : up → lower + upper ≤ 2 * m) :
    let chosen := if up then upper else lower
    distance m chosen ≤ distance m candidate ∧
      (candidate ≠ chosen → distance m chosen = distance m candidate → 2 * m = lower + upper) := by
  have leftNonneg : 0 ≤ (m : Int) - (lower : Int) := by omega
  have rightNonpos : (m : Int) - (upper : Int) ≤ 0 := by omega
  by_cases h : up
  · have prefer := chooseUpper h
    simp only [if_pos h, distance, abs_of_nonpos rightNonpos]
    rcases outside with below | above
    · rw [abs_of_nonneg (by omega : 0 ≤ (m : Int) - (candidate : Int))]
      omega
    · rw [abs_of_nonpos (by omega : (m : Int) - (candidate : Int) ≤ 0)]
      omega
  · have prefer := chooseLower h
    simp only [if_neg h, distance, abs_of_nonneg leftNonneg]
    rcases outside with below | above
    · rw [abs_of_nonneg (by omega : 0 ≤ (m : Int) - (candidate : Int))]
      omega
    · rw [abs_of_nonpos (by omega : (m : Int) - (candidate : Int) ≤ 0)]
      omega

private theorem magnitude_nearest {m : Nat} {word : U64}
    (rounded : roundCode m = some (magnitudeCode word)) (candidate : U64) :
    distance m (valueUnits word).natAbs ≤ distance m (valueUnits candidate).natAbs ∧
      ((valueUnits candidate).natAbs ≠ (valueUnits word).natAbs →
        distance m (valueUnits word).natAbs = distance m (valueUnits candidate).natAbs →
        magnitudeCode word % 2 = 0) := by
  by_cases small : m < 2 ^ 53
  · have exactCode := (Option.some.inj ((roundCode_of_small small).symm.trans rounded)).symm
    have exactValue : (valueUnits word).natAbs = m := by
      rw [← decode_magnitudeCode, exactCode, decode_small small]
    rw [exactValue]
    refine ⟨?_, ?_⟩
    · simp only [distance, sub_self, abs_zero]
      exact abs_nonneg _
    · intro different tie
      simp only [distance, sub_self, abs_zero, eq_comm (a := (0 : Int)), abs_eq_zero] at tie
      omega
  let shift := m.log2 - 52
  let spacing := 2 ^ shift
  let q := m / spacing
  let r := m % spacing
  let lowerCode := shift * 2 ^ 52 + q
  let up := spacing < 2 * r ∨ (2 * r = spacing ∧ q % 2 = 1)
  have shiftPositive : 0 < shift := by
    have nonzero : m ≠ 0 := by omega
    have logBound := (Nat.le_log2 nonzero).mpr (Nat.le_of_not_gt small)
    dsimp only [shift]
    omega
  have shiftBound : shift < 2046 := by
    by_contra! large
    rw [roundCode_of_large_shift (m := m) large] at rounded
    contradiction
  obtain ⟨qLower, qUpper⟩ := quotient_bounds (m := m) shiftPositive
  change 2 ^ 52 ≤ q at qLower
  change q < 2 ^ 53 at qUpper
  have upperBound : lowerCode + 1 < 2 ^ 63 := by
    dsimp only [lowerCode]
    omega
  obtain ⟨lowerWord, lowerWordCode⟩ := exists_word_code (lt_trans (Nat.lt_succ_self lowerCode) upperBound)
  obtain ⟨upperWord, upperWordCode⟩ := exists_word_code upperBound
  have lowerDecoded : (valueUnits lowerWord).natAbs = q * spacing := by
    rw [← decode_magnitudeCode, lowerWordCode]
    exact decode_normal qLower qUpper
  have upperDecoded : (valueUnits upperWord).natAbs = (q + 1) * spacing := by
    rw [← decode_magnitudeCode, upperWordCode]
    exact decode_normal_next qLower qUpper
  have outside : (valueUnits candidate).natAbs ≤ q * spacing ∨
      (q + 1) * spacing ≤ (valueUnits candidate).natAbs := by
    rcases le_or_gt (magnitudeCode candidate) lowerCode with below | above
    · left
      rw [← lowerDecoded, magnitude_le_iff_code_le, lowerWordCode]
      exact below
    · right
      rw [← upperDecoded, magnitude_le_iff_code_le, upperWordCode]
      omega
  have chosenCode : lowerCode + (if up then 1 else 0) = magnitudeCode word := by
    change (if lowerCode + (if up then 1 else 0) < 2047 * 2 ^ 52 then
      some (lowerCode + (if up then 1 else 0)) else none) = _ at rounded
    exact (checked_code rounded).2
  have chosenDecoded : (valueUnits word).natAbs =
      (if up then (q + 1) * spacing else q * spacing) := by
    rw [← decode_magnitudeCode, ← chosenCode]
    by_cases h : up
    · rw [if_pos h, if_pos h]
      exact decode_normal_next qLower qUpper
    · rw [if_neg h, if_neg h, Nat.add_zero]
      exact decode_normal qLower qUpper
  have decompose : m = q * spacing + r := by
    rw [Nat.mul_comm q spacing]
    exact (Nat.div_add_mod m spacing).symm
  have remainderBound : r < spacing := Nat.mod_lt _ (Nat.two_pow_pos _)
  have nextGrid : (q + 1) * spacing = q * spacing + spacing := by
    rw [Nat.add_mul, Nat.one_mul]
  have grid := nearest_grid (m := m) (up := up) (by omega) (by omega) outside
    (fun h => by dsimp only [up] at h; omega) (fun h => by dsimp only [up] at h; omega)
  rw [← chosenDecoded] at grid
  refine ⟨grid.1, fun different tie => ?_⟩
  have midpoint := grid.2 different tie
  have half : 2 * r = spacing := by omega
  have upIff : up ↔ q % 2 = 1 := by simp [up, half]
  rw [← chosenCode]
  by_cases odd : q % 2 = 1
  · rw [if_pos (upIff.mpr odd)]
    dsimp only [lowerCode]
    omega
  · rw [if_neg (mt upIff.mp odd)]
    dsimp only [lowerCode]
    omega

private theorem valueUnits_signed (word : U64) :
    valueUnits word = signedUnits (valueUnits word).natAbs (isNegative word) := by
  cases sign : isNegative word <;> simp [signedUnits, valueUnits, sign]

private theorem abs_signedUnits (m : Nat) (negative : Bool) :
    |signedUnits m negative| = (m : Int) := by
  cases negative <;> simp [signedUnits]

private theorem distance_signedUnits (m n : Nat) (negative : Bool) :
    |signedUnits m negative - signedUnits n negative| = distance m n := by
  cases negative with
  | false => rfl
  | true =>
    change |-(m : Int) - -(n : Int)| = distance m n
    rw [show -(m : Int) - -(n : Int) = -((m : Int) - (n : Int)) by omega, abs_neg]

/-- Applying the original sign to the selected code gives the globally nearest
finite binary64 word and resolves ties to even. -/
theorem roundCode_nearest_even {m : Nat} {negative : Bool} {word : U64}
    (rounded : roundCode m = some (magnitudeCode word))
    (sign : isNegative word = (negative && decide (m ≠ 0))) :
    NearestEven (signedUnits m negative) word := by
  have exactZero : m = 0 → valueUnits word = 0 := by
    intro zero
    have zeroCode : roundCode m = some 0 := by rw [zero, roundCode_of_small (m := 0) (by decide)]
    exact (valueUnits_zero_iff _).mpr (Option.some.inj (rounded.symm.trans zeroCode))
  have wordValue : valueUnits word = signedUnits (valueUnits word).natAbs negative := by
    by_cases nonzero : m ≠ 0
    · have signEq : isNegative word = negative := by simpa [nonzero] using sign
      conv_lhs => rw [valueUnits_signed word]
      rw [signEq]
    · rw [exactZero (not_not.mp nonzero)]
      cases negative <;> rfl
  have wordDistance : |signedUnits m negative - valueUnits word| =
      distance m (valueUnits word).natAbs := by
    conv_lhs => rw [wordValue]
    exact distance_signedUnits _ _ _
  have candidateDistance (candidate : U64) : distance m (valueUnits candidate).natAbs ≤
      |signedUnits m negative - valueUnits candidate| := by
    have lower := abs_abs_sub_abs_le_abs_sub (signedUnits m negative) (valueUnits candidate)
    rw [abs_signedUnits, Int.abs_eq_natAbs (valueUnits candidate)] at lower
    exact lower
  refine ⟨roundCode_lt rounded, ?_, ?_⟩
  · intro candidate _
    rw [wordDistance]
    exact (magnitude_nearest rounded candidate).1.trans (candidateDistance candidate)
  · intro candidate _ different tie
    have differentMagnitude : (valueUnits candidate).natAbs ≠ (valueUnits word).natAbs := by
      intro same
      apply different
      by_cases zero : m = 0
      · rw [exactZero zero] at same ⊢
        exact Int.natAbs_eq_zero.mp same
      · have nonzero : signedUnits m negative ≠ 0 := by
          cases negative <;> simp [signedUnits, zero]
        have sameAbs : |valueUnits candidate| = |valueUnits word| := by
          simp only [Int.abs_eq_natAbs, same]
        rcases abs_eq_abs.mp sameAbs with equal | opposite
        · exact equal
        · rcases abs_eq_abs.mp tie with equal | mirror <;> omega
    have near := magnitude_nearest rounded candidate
    exact near.2 differentMagnitude
      (le_antisymm near.1 ((candidateDistance candidate).trans_eq (tie.symm.trans wordDistance)))

/-- A zero magnitude with the rounding kernel's zero sign is encoded as `+0`. -/
theorem roundCode_positive_zero {word : U64}
    (rounded : roundCode 0 = some (magnitudeCode word)) (sign : isNegative word = false) :
    word = 0#u64 := by
  have below : word.val < 2 ^ 63 := by
    rw [isNegative, BitVec.msb_eq_decide] at sign
    exact Nat.lt_of_not_ge (of_decide_eq_false sign)
  rw [roundCode_of_small (m := 0) (by decide)] at rounded
  have codeZero := (Option.some.inj rounded).symm
  rw [magnitudeCode_eq, Nat.mod_eq_of_lt below] at codeZero
  exact UScalar.eq_of_val_eq codeZero

/-- The lower boundary is exact. The next binade includes ties in both
directions and a tie that carries into the following exponent. -/
theorem roundCode_controls :
    roundCode 0 = some 0 ∧
    roundCode (2 ^ 52 - 1) = some (2 ^ 52 - 1) ∧
    roundCode (2 ^ 52) = some (2 ^ 52) ∧
    roundCode (2 ^ 53 + 1) = some (2 ^ 53) ∧
    roundCode (2 ^ 53 + 3) = some (2 ^ 53 + 2) ∧
    roundCode (2 ^ 54 - 1) = some (3 * 2 ^ 52) ∧
    roundCode (2 ^ 54 + 3) = some (3 * 2 ^ 52 + 1) := by decide

/-- The last finite word is half of its own spacing below the cutoff. -/
theorem largest_finite_and_midpoint :
    FiniteWord 0x7fefffffffffffff#u64 ∧
    (valueUnits 0x7fefffffffffffff#u64).natAbs = (2 ^ 53 - 1) * 2 ^ 2045 ∧
    overflowMidpoint = (valueUnits 0x7fefffffffffffff#u64).natAbs + 2 ^ 2044 := by
  have code : magnitudeCode 0x7fefffffffffffff#u64 = 2045 * 2 ^ 52 + (2 ^ 53 - 1) := by decide
  have magnitude : (valueUnits 0x7fefffffffffffff#u64).natAbs = (2 ^ 53 - 1) * 2 ^ 2045 := by
    rw [← decode_magnitudeCode, code]
    exact decode_normal (by decide) (by decide)
  refine ⟨by unfold FiniteWord; decide, magnitude, ?_⟩
  rw [magnitude]
  exact overflowMidpoint_eq

/-- The unit immediately below the midpoint rounds finite, the midpoint
overflows, and the top bit of a 34-limb magnitude overflows. -/
theorem overflow_controls :
    roundCode (overflowMidpoint - 1) ≠ none ∧
    roundCode overflowMidpoint = none ∧
    roundCode (2 ^ (34 * 64 - 1)) = none := by
  refine ⟨?_, (roundCode_eq_none_iff _).mpr (Nat.le_refl _), ?_⟩
  · rw [ne_eq, roundCode_eq_none_iff]
    exact Nat.not_le_of_gt (Nat.sub_lt overflowMidpoint_pos (by decide))
  · exact (roundCode_eq_none_iff _).mpr
      (overflowMidpoint_le_next_binade.trans (Nat.pow_le_pow_right (by decide) (by decide)))

end Max.WideNearest

/-- info: 'Max.WideNearest.roundCode_nearest_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideNearest.roundCode_nearest_even

/-- info: 'Max.WideNearest.roundCode_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideNearest.roundCode_eq_none_iff

/-- info: 'Max.WideNearest.roundCode_positive_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideNearest.roundCode_positive_zero

/-- info: 'Max.WideNearest.roundCode_controls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Max.WideNearest.roundCode_controls

/-- info: 'Max.WideNearest.largest_finite_and_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideNearest.largest_finite_and_midpoint

/-- info: 'Max.WideNearest.overflow_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WideNearest.overflow_controls
