import Max.Arithmetic.WideNearest
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic

/-! Exact error recovery for ordered binary64 addition, in minimum-subnormal units. -/

namespace Max.FastTwoSum

open Aeneas Aeneas.Std Max.CompactBinary64

private abbrev radix : Nat := 2 ^ 52
private abbrev maxShift : Nat := 2045

private def exponent (word : U64) : Nat := magnitudeCode word / radix
private def scale (word : U64) : Nat := exponent word - 1
private def significand (word : U64) : Nat :=
  (if exponent word = 0 then 0 else radix) + magnitudeCode word % radix

private theorem magnitude (word : U64) :
    (valueUnits word).natAbs = significand word * 2 ^ scale word := by
  rw [natAbs_valueUnits_fields]
  have exponentField : word.val / 2 ^ 52 % 2 ^ 11 = exponent word := by
    rw [exponent, magnitudeCode_eq, show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide,
      Nat.mod_mul_right_div_self]
  have fractionField : word.val % 2 ^ 52 = magnitudeCode word % radix := by
    rw [magnitudeCode_eq, show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide,
      Nat.mod_mul_right_mod]
  rw [exponentField, fractionField]
  by_cases zero : exponent word = 0 <;> simp [significand, scale, zero, radix]

private theorem scale_bound {word : U64} (finite : FiniteWord word) : scale word ≤ maxShift := by
  have fieldBound : exponent word < 2047 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr finite
  change exponent word - 1 ≤ 2045
  omega

private theorem significand_bound (word : U64) : significand word < 2 * radix := by
  have fractionBound := Nat.mod_lt (magnitudeCode word) (by decide : 0 < radix)
  unfold significand
  split <;> omega

private theorem significand_normal {word : U64} (positive : 0 < scale word) :
    radix ≤ significand word := by
  have exponentPositive : exponent word ≠ 0 := by unfold scale at positive; omega
  simp [significand, exponentPositive]

private theorem scale_mono {left right : U64} (bound : |valueUnits left| ≤ |valueUnits right|) :
    scale left ≤ scale right := by
  have codeOrder : magnitudeCode left ≤ magnitudeCode right := by
    by_contra! oppositeOrder
    exact (not_lt_of_ge bound) ((abs_lt_iff_code_lt right left).mpr oppositeOrder)
  exact Nat.sub_le_sub_right (Nat.div_le_div_right codeOrder) 1

/-- Integers exactly encodable by a finite binary64 word. -/
def Representable (value : Int) : Prop :=
  ∃ word : U64, FiniteWord word ∧ valueUnits word = value

private theorem representable_neg {value : Int} (exact : Representable value) :
    Representable (-value) := by
  obtain ⟨word, finite, decoded⟩ := exact
  exact ⟨opposite word, (finite_opposite word).mpr finite, by rw [valueUnits_opposite, decoded]⟩

private def positiveWord (code : Nat) : U64 := ⟨BitVec.ofNat 64 code⟩

private theorem positiveWord_view {code : Nat} (codeBound : code < 2047 * radix) :
    magnitudeCode (positiveWord code) = code ∧ isNegative (positiveWord code) = false := by
  have val : (positiveWord code).val = code := by
    change (BitVec.ofNat 64 code).toNat = code
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (codeBound.trans (by decide))]
  constructor
  · rw [magnitudeCode_eq, val, Nat.mod_eq_of_lt (codeBound.trans (by decide))]
  · unfold isNegative
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    change 2 * (positiveWord code).val < 2 ^ 64
    rw [val]
    exact (Nat.mul_lt_mul_of_pos_left codeBound (by decide)).trans (by decide)

private theorem value_nonnegative {word : U64} (sign : isNegative word = false) :
    0 ≤ valueUnits word := by
  by_contra! negative
  simpa [sign] using ((valueUnits_neg_iff word).mp negative).2

/-- A finite coefficient times an admissible quantum is encodable. A short
coefficient can use a smaller quantum by shifting its bits up. -/
private theorem encode_coefficient (coefficient shift : Nat) (coefficientBound : coefficient < 2 * radix)
    (shiftBound : shift ≤ maxShift) :
    Representable ((coefficient * 2 ^ shift : Nat) : Int) := by
  if normal : radix ≤ coefficient then
    let code := (shift + 1) * radix + (coefficient - radix)
    have codeBound : code < 2047 * radix := by
      dsimp only [code, radix, maxShift] at *
      omega
    let word := positiveWord code
    obtain ⟨codeEq, sign⟩ := positiveWord_view codeBound
    change magnitudeCode word = code at codeEq
    change isNegative word = false at sign
    have codeForm : code = radix * (shift + 1) + (coefficient - radix) := by
      dsimp only [code]
      rw [Nat.mul_comm (shift + 1)]
    have fractionBound : coefficient - radix < radix := by omega
    have expEq : exponent word = shift + 1 := by
      rw [exponent, codeEq, codeForm, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt fractionBound, Nat.add_zero]
    have scaleEq : scale word = shift := by rw [scale, expEq]; omega
    have coeffEq : significand word = coefficient := by
      rw [significand, expEq, if_neg (by omega), codeEq, codeForm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt fractionBound]
      omega
    refine ⟨word, ?_, ?_⟩
    · change magnitudeCode word < 2047 * radix
      rw [codeEq]
      exact codeBound
    · rw [← abs_of_nonneg (value_nonnegative sign), Int.abs_eq_natAbs, magnitude, coeffEq, scaleEq]
  else
    cases shift with
    | zero =>
      let word := positiveWord coefficient
      have codeBound : coefficient < 2047 * radix := coefficientBound.trans (by decide)
      obtain ⟨codeEq, sign⟩ := positiveWord_view codeBound
      change magnitudeCode word = coefficient at codeEq
      change isNegative word = false at sign
      have exponentZero : exponent word = 0 := by
        rw [exponent, codeEq, Nat.div_eq_of_lt (by omega : coefficient < radix)]
      refine ⟨word, ?_, ?_⟩
      · change magnitudeCode word < 2047 * radix
        rw [codeEq]
        exact codeBound
      · rw [← abs_of_nonneg (value_nonnegative sign), Int.abs_eq_natAbs, magnitude, significand, scale,
          exponentZero, if_pos rfl, codeEq, Nat.mod_eq_of_lt (by omega : coefficient < radix)]
        simp
    | succ shift =>
      have shifted := encode_coefficient (coefficient * 2) shift (by omega) (by omega)
      simpa only [Nat.pow_succ', Nat.mul_assoc] using shifted
termination_by shift

private theorem power_divides {word : U64} {shift : Nat} (lower : shift ≤ scale word) :
    (2 : Int) ^ shift ∣ valueUnits word := by
  have absolute : (2 : Nat) ^ shift ∣ (valueUnits word).natAbs := by
    rw [magnitude]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 lower) _
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  exact absolute

private theorem representable_of_dvd_bound {value : Int} {shift coefficient : Nat}
    (shiftBound : shift ≤ maxShift) (coefficientBound : coefficient < 2 * radix)
    (divisible : (2 : Int) ^ shift ∣ value) (bound : |value| ≤ (coefficient * 2 ^ shift : Nat)) :
    Representable value := by
  have natDivides : (2 : Nat) ^ shift ∣ value.natAbs := by
    simpa only [Int.natAbs_pow, show (2 : Int).natAbs = 2 by rfl] using
      Int.natAbs_dvd_natAbs.mpr divisible
  obtain ⟨factor, factorEq⟩ := natDivides
  have magnitudeBound : value.natAbs ≤ coefficient * 2 ^ shift := by
    rwa [Int.abs_eq_natAbs, Int.ofNat_le] at bound
  have factorBound : factor ≤ coefficient := by
    have productBound : factor * 2 ^ shift ≤ coefficient * 2 ^ shift := by
      simpa only [factorEq, Nat.mul_comm (2 ^ shift) factor] using magnitudeBound
    exact Nat.le_of_mul_le_mul_right productBound (Nat.two_pow_pos _)
  have encodable := encode_coefficient factor (shift := shift) (factorBound.trans_lt coefficientBound) shiftBound
  rw [Nat.mul_comm, ← factorEq] at encodable
  by_cases nonnegative : 0 ≤ value
  · rwa [← Int.abs_eq_natAbs, abs_of_nonneg nonnegative] at encodable
  · rw [← Int.abs_eq_natAbs, abs_of_neg (by omega : value < 0)] at encodable
    simpa only [neg_neg] using representable_neg encodable

private def IsNearest (exact : Int) (word : U64) : Prop :=
  FiniteWord word ∧ ∀ candidate, FiniteWord candidate →
    |exact - valueUnits word| ≤ |exact - valueUnits candidate|

private theorem nearest_exact {exact : Int} {word : U64} (nearest : IsNearest exact word)
    (encodable : Representable exact) : valueUnits word = exact := by
  obtain ⟨candidate, finite, decoded⟩ := encodable
  have distance := nearest.2 candidate finite
  rw [decoded, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at distance
  exact distance.symm

private theorem nearest_lower {exact lower : Int} {word : U64} (nearest : IsNearest exact word)
    (encodable : Representable lower) (below : lower ≤ exact) : lower ≤ valueUnits word := by
  obtain ⟨candidate, finite, decoded⟩ := encodable
  have distance := nearest.2 candidate finite
  rw [decoded, abs_of_nonneg (sub_nonneg.mpr below)] at distance
  have difference := le_abs_self (exact - valueUnits word)
  omega

private theorem nearest_upper {exact upper : Int} {word : U64} (nearest : IsNearest exact word)
    (encodable : Representable upper) (above : exact ≤ upper) : valueUnits word ≤ upper := by
  obtain ⟨candidate, finite, decoded⟩ := encodable
  have distance := nearest.2 candidate finite
  rw [decoded, abs_of_nonpos (sub_nonpos.mpr above)] at distance
  have difference := neg_le_abs (exact - valueUnits word)
  omega

private theorem nearest_neg {exact : Int} {word : U64} (nearest : IsNearest exact word) :
    IsNearest (-exact) (opposite word) := by
  refine ⟨(finite_opposite word).mpr nearest.1, ?_⟩
  intro candidate finite
  have distance := nearest.2 (opposite candidate) ((finite_opposite candidate).mpr finite)
  rw [valueUnits_opposite] at distance
  simpa only [valueUnits_opposite, show -exact - -valueUnits word = -(exact - valueUnits word)
    by omega, show -exact - valueUnits candidate = -(exact - -valueUnits candidate) by omega,
    abs_neg] using distance

/-- Two nonnegative binary64 words within a factor of two have an exact
difference. The smaller operand's quantum divides both operands. -/
private theorem sterbenz {left right : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (leftNonnegative : 0 ≤ valueUnits left)
    (rightNonnegative : 0 ≤ valueUnits right) (leftClose : valueUnits left ≤ 2 * valueUnits right)
    (rightClose : valueUnits right ≤ 2 * valueUnits left) :
    Representable (valueUnits left - valueUnits right) := by
  if order : valueUnits right ≤ valueUnits left then
    have scaleOrder : scale right ≤ scale left := by
      apply scale_mono
      rwa [abs_of_nonneg leftNonnegative, abs_of_nonneg rightNonnegative]
    refine representable_of_dvd_bound (scale_bound rightFinite) (significand_bound right)
      (dvd_sub (power_divides scaleOrder) (power_divides le_rfl)) ?_
    rw [← magnitude, ← Int.abs_eq_natAbs, abs_of_nonneg rightNonnegative,
      abs_of_nonneg (sub_nonneg.mpr order)]
    omega
  else
    have scaleOrder : scale left ≤ scale right := by
      apply scale_mono
      rw [abs_of_nonneg leftNonnegative, abs_of_nonneg rightNonnegative]
      omega
    refine representable_of_dvd_bound (scale_bound leftFinite) (significand_bound left)
      (dvd_sub (power_divides le_rfl) (power_divides scaleOrder)) ?_
    rw [← magnitude, ← Int.abs_eq_natAbs, abs_of_nonneg leftNonnegative,
      abs_of_nonpos (by omega : valueUnits left - valueUnits right ≤ 0)]
    omega

private theorem zero_encodable : Representable 0 := by
  simpa using encode_coefficient 0 0 (by decide) (by decide)

private theorem half_ceiling {word : U64} (finite : FiniteWord word)
    (nonnegative : 0 ≤ valueUnits word) :
    Representable ((valueUnits word + 1) / 2) := by
  rw [← Int.natAbs_of_nonneg nonnegative, magnitude]
  generalize shiftEq : scale word = shift
  cases shift with
  | zero =>
    let coefficient := (significand word + 1) / 2
    have fit : coefficient < 2 * radix := by
      have bound := significand_bound word
      unfold coefficient
      omega
    have encodable := encode_coefficient coefficient 0 fit (by decide)
    convert encodable using 1
    simp only [pow_zero, Nat.mul_one]
    unfold coefficient
    omega
  | succ shift =>
    have shiftFits : shift ≤ maxShift := by
      have bound := scale_bound finite
      omega
    have encodable := encode_coefficient (significand word) shift (significand_bound word) shiftFits
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.cast_mul]
    change Representable ((((significand word * 2 ^ shift : Nat) : Int) * 2 + 1) / 2)
    have exactHalf : (((significand word * 2 ^ shift : Nat) : Int) * 2 + 1) / 2 =
        ((significand word * 2 ^ shift : Nat) : Int) := by omega
    rw [exactHalf]
    exact encodable

private theorem nearest_at_most_double {word leading : U64} (finite : FiniteWord word)
    (nonnegative : 0 ≤ valueUnits word) {exact : Int} (nearest : IsNearest exact leading)
    (bound : exact ≤ 2 * valueUnits word) : valueUnits leading ≤ 2 * valueUnits word := by
  if room : scale word < maxShift then
    apply nearest_upper nearest _ bound
    have encodable := encode_coefficient (significand word) (scale word + 1)
      (significand_bound word) room
    rw [← Int.natAbs_of_nonneg nonnegative, magnitude, Nat.pow_succ, ← Nat.mul_assoc] at *
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using encodable
  else
    have atLimit : scale word = maxShift := by
      have fits := scale_bound finite
      omega
    have canon := significand_normal (word := word) (by rw [atLimit]; decide)
    have largest : (valueUnits leading).natAbs ≤ (2 * radix) * 2 ^ maxShift := by
      rw [magnitude]
      exact Nat.mul_le_mul (significand_bound leading).le
        (Nat.pow_le_pow_right (by decide) (scale_bound nearest.1))
    have doubled : (2 * radix) * 2 ^ maxShift ≤ 2 * (valueUnits word).natAbs := by
      rw [magnitude, atLimit, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ canon)
    have least := le_abs_self (valueUnits leading)
    rw [Int.abs_eq_natAbs] at least
    have input := Int.natAbs_of_nonneg nonnegative
    have limit := Int.ofNat_le.mpr (largest.trans doubled)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at limit
    omega

private theorem intermediate_nonnegative {left right leading : U64}
    (leftFinite : FiniteWord left) (rightFinite : FiniteWord right)
    (nonnegative : 0 ≤ valueUnits left) (ordered : |valueUnits right| ≤ valueUnits left)
    (nearest : IsNearest (valueUnits left + valueUnits right) leading) :
    Representable (valueUnits left - valueUnits leading) := by
  have rightUpper := le_abs_self (valueUnits right)
  have rightLower := neg_le_abs (valueUnits right)
  if close : valueUnits left ≤ 2 * (valueUnits left + valueUnits right) then
    have halfBelow : (valueUnits left + 1) / 2 ≤ valueUnits left + valueUnits right := by omega
    have lower := nearest_lower nearest (half_ceiling leftFinite nonnegative) halfBelow
    have upper := nearest_at_most_double leftFinite nonnegative nearest (by omega)
    exact sterbenz leftFinite nearest.1 nonnegative (by omega) (by omega) upper
  else
    have rightNegative : valueUnits right ≤ 0 := by omega
    have exactOpposite := sterbenz leftFinite ((finite_opposite right).mpr rightFinite)
      nonnegative (by rw [valueUnits_opposite]; omega)
      (by rw [valueUnits_opposite]; omega) (by rw [valueUnits_opposite]; omega)
    rw [valueUnits_opposite, sub_neg_eq_add] at exactOpposite
    rw [nearest_exact nearest exactOpposite, show valueUnits left - (valueUnits left + valueUnits right)
      = -valueUnits right by omega]
    exact representable_neg ⟨right, rightFinite, rfl⟩

/-- The subtraction following the rounded sum is exact. -/
private theorem intermediate {left right leading : U64}
    (leftFinite : FiniteWord left) (rightFinite : FiniteWord right)
    (ordered : |valueUnits right| ≤ |valueUnits left|)
    (nearest : IsNearest (valueUnits left + valueUnits right) leading) :
    Representable (valueUnits left - valueUnits leading) := by
  by_cases nonnegative : 0 ≤ valueUnits left
  · exact intermediate_nonnegative leftFinite rightFinite nonnegative
      (by rwa [abs_of_nonneg nonnegative] at ordered) nearest
  · have reflected : IsNearest (valueUnits (opposite left) + valueUnits (opposite right))
        (opposite leading) := by
      simpa only [valueUnits_opposite, neg_add_rev, add_comm] using nearest_neg nearest
    have reflectedOrder : |valueUnits (opposite right)| ≤ valueUnits (opposite left) := by
      rw [valueUnits_opposite right, valueUnits_opposite left, abs_neg]
      simpa only [abs_of_neg (lt_of_not_ge nonnegative)] using ordered
    have exactOpposite := intermediate_nonnegative ((finite_opposite left).mpr leftFinite)
      ((finite_opposite right).mpr rightFinite) (by rw [valueUnits_opposite]; omega)
      reflectedOrder reflected
    have encodable := representable_neg exactOpposite
    rw [valueUnits_opposite, valueUnits_opposite,
      show -(-valueUnits left - -valueUnits leading) = valueUnits left - valueUnits leading
        by omega] at encodable
    exact encodable

/-- The residual of the first rounding is also exactly representable. -/
private theorem residual {left right leading : U64}
    (rightFinite : FiniteWord right) (leftFinite : FiniteWord left)
    (ordered : |valueUnits right| ≤ |valueUnits left|)
    (nearest : IsNearest (valueUnits left + valueUnits right) leading) :
    Representable (valueUnits left + valueUnits right - valueUnits leading) := by
  let exact := valueUnits left + valueUnits right
  have scaleOrder := scale_mono ordered
  have divisible : (2 : Int) ^ scale right ∣ exact :=
    dvd_add (power_divides scaleOrder) (power_divides le_rfl)
  if coarse : scale right ≤ scale leading then
    have distance := nearest.2 left leftFinite
    rw [show valueUnits left + valueUnits right - valueUnits left = valueUnits right by omega] at distance
    rw [Int.abs_eq_natAbs (valueUnits right), magnitude] at distance
    exact representable_of_dvd_bound (scale_bound rightFinite) (significand_bound right)
      (dvd_sub divisible (power_divides coarse)) distance
  else
    let threshold : Int := (radix * 2 ^ scale right : Nat)
    have small : |valueUnits leading| < threshold := by
      rw [Int.abs_eq_natAbs, magnitude, Int.ofNat_lt]
      have strictlyBelow := Nat.mul_lt_mul_of_pos_right (significand_bound leading)
        (Nat.two_pow_pos (scale leading))
      refine strictlyBelow.trans_le ?_
      rw [Nat.mul_comm 2 radix, Nat.mul_assoc, ← Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have thresholdEncodable := encode_coefficient radix (scale right) (by decide) (scale_bound rightFinite)
    have belowThreshold : |exact| < threshold := by
      by_contra! above
      rcases le_or_gt 0 exact with nonnegative | negative
      · rw [abs_of_nonneg nonnegative] at above
        have lower := nearest_lower nearest thresholdEncodable above
        have distance := le_abs_self (valueUnits leading)
        omega
      · rw [abs_of_neg negative] at above
        have upper := nearest_upper nearest (representable_neg thresholdEncodable) (by omega)
        have distance := neg_le_abs (valueUnits leading)
        omega
    have exactEncodable := representable_of_dvd_bound (scale_bound rightFinite)
      (by decide : radix < 2 * radix) divisible belowThreshold.le
    have decoded := nearest_exact nearest exactEncodable
    change Representable (exact - valueUnits leading)
    rw [decoded, sub_self]
    exact zero_encodable

open Max.WideNearest (NearestEven overflowMidpoint roundCode signedUnits)

private theorem nearest_spec {exact : Int} {word : U64} (nearest : NearestEven exact word) :
    IsNearest exact word := ⟨nearest.finite, nearest.nearest⟩

set_option exponentiation.threshold 2200 in
private theorem finite_magnitude_below_overflow {word : U64} (finite : FiniteWord word) :
    (valueUnits word).natAbs < overflowMidpoint := by
  rw [magnitude]
  have maxCoefficient : significand word ≤ 2 ^ 53 - 1 := by
    have coefficientBound := significand_bound word
    change significand word < 2 ^ 53 at coefficientBound
    omega
  calc
    significand word * 2 ^ scale word ≤ (2 ^ 53 - 1) * 2 ^ maxShift :=
      Nat.mul_le_mul maxCoefficient (Nat.pow_le_pow_right (by decide) (scale_bound finite))
    _ < (2 ^ 53 - 1) * 2 ^ 2045 + 2 ^ 2044 :=
      Nat.lt_add_of_pos_right (Nat.two_pow_pos 2044)
    _ = overflowMidpoint := WideNearest.overflowMidpoint_eq.symm

/-- Interpret the correctly rounded binary64 primitive in the shared integer
rounding model. An exact zero preserves the sign only when requested by the
operation. A nonzero exact integer cannot round to zero in these units. -/
def roundUnits (value : Int) (zeroNegative : Bool) : Option U64 :=
  (roundCode value.natAbs).map fun code =>
    let word := positiveWord code
    if value < 0 ∨ (value = 0 ∧ zeroNegative = true) then opposite word else word

theorem roundUnits_none_iff {value : Int} {zeroNegative : Bool} :
    roundUnits value zeroNegative = none ↔ overflowMidpoint ≤ value.natAbs := by
  unfold roundUnits
  exact Option.map_eq_none_iff.trans (WideNearest.roundCode_eq_none_iff value.natAbs)

theorem roundUnits_nearest {value : Int} {zeroNegative : Bool} {word : U64}
    (returned : roundUnits value zeroNegative = some word) :
    NearestEven value word := by
  unfold roundUnits at returned
  cases rounding : roundCode value.natAbs with
  | none => simp [rounding] at returned
  | some code =>
    have codeBound : code < 2047 * radix := WideNearest.roundCode_lt rounding
    obtain ⟨codeEq, posSign⟩ := positiveWord_view codeBound
    let pos := positiveWord code
    change magnitudeCode pos = code at codeEq
    change isNegative pos = false at posSign
    simp only [rounding, Option.map_some, Option.some.injEq] at returned
    subst word
    change NearestEven value
      (if value < 0 ∨ (value = 0 ∧ zeroNegative = true) then opposite pos else pos)
    by_cases negative : value < 0
    · have exact : signedUnits value.natAbs true = value := by
        change -(value.natAbs : Int) = value
        rw [← Int.abs_eq_natAbs, abs_of_neg negative, neg_neg]
      rw [if_pos (Or.inl negative), ← exact]
      apply WideNearest.roundCode_nearest_even (by rwa [magnitudeCode_opposite, codeEq])
      have nonzero : value.natAbs ≠ 0 := fun zero => (ne_of_lt negative) (Int.natAbs_eq_zero.mp zero)
      simp [isNegative_opposite, posSign, nonzero]
    · have exact : signedUnits value.natAbs false = value := by
        simp [signedUnits, Int.natAbs_of_nonneg (Int.le_of_not_gt negative)]
      have positiveNearest := WideNearest.roundCode_nearest_even (negative := false)
        (word := pos) (by rwa [codeEq]) (by simp [posSign])
      rw [exact] at positiveNearest
      by_cases negativeZero : value = 0 ∧ zeroNegative = true
      · rw [if_pos (Or.inr negativeZero)]
        have encodedZero : code = 0 := by
          have zeroRounding : roundCode value.natAbs = some 0 := by
            rw [negativeZero.1]
            exact WideNearest.roundCode_of_small (by decide)
          exact Option.some.inj (rounding.symm.trans zeroRounding)
        have decodedZero : valueUnits pos = 0 := (valueUnits_zero_iff _).mpr (codeEq.trans encodedZero)
        have sameValue : valueUnits (opposite pos) = valueUnits pos := by
          simp [valueUnits_opposite, decodedZero]
        refine ⟨(finite_opposite pos).mpr positiveNearest.finite, ?_, ?_⟩
        · simpa only [sameValue] using positiveNearest.nearest
        · simpa only [sameValue, magnitudeCode_opposite] using positiveNearest.evenAtTie
      · simpa only [negative, negativeZero, or_self, if_false] using positiveNearest

private theorem roundUnits_exact {value : Int} (exact : Representable value) (zeroNegative : Bool) :
    ∃ word, roundUnits value zeroNegative = some word ∧ valueUnits word = value := by
  cases rounded : roundUnits value zeroNegative with
  | none =>
    obtain ⟨word, finite, decoded⟩ := exact
    have inRange := finite_magnitude_below_overflow finite
    rw [decoded] at inRange
    exact False.elim (not_le_of_gt inRange (roundUnits_none_iff.mp rounded))
  | some word =>
    exact ⟨word, rfl, nearest_exact (nearest_spec (roundUnits_nearest rounded)) exact⟩

/-- Below 2^53, any whole multiple of a finite binary64 spacing is exact. -/
theorem roundUnits_multiple {k : Int} {s : Nat} (hk : k.natAbs < 2 ^ 53)
    (hs : s ≤ 2045) (neg : Bool) :
    ∃ w, roundUnits (k * 2 ^ s) neg = some w ∧ valueUnits w = k * 2 ^ s := by
  apply roundUnits_exact
  apply representable_of_dvd_bound hs hk (dvd_mul_left _ _)
  rw [abs_mul, abs_of_pos (by positivity : (0 : Int) < 2^s), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Int.abs_eq_natAbs]

/-- On a positive binade, the grid spacing and tie bit are fixed. -/
theorem binade_index {w : U64} {s : Nat}
    (lower : (2 : Int)^52 * 2^s ≤ valueUnits w)
    (upper : valueUnits w < (2 : Int)^53 * 2^s) :
    ∃ k : Int, valueUnits w = k * 2^s ∧ (magnitudeCode w % 2 = 0 → k % 2 = 0) := by
  have pos : 0 < valueUnits w := lt_of_lt_of_le (by positivity) lower
  have mag : valueUnits w = ((significand w * 2 ^ scale w : Nat) : Int) := by
    rw [← magnitude, ← Int.abs_eq_natAbs, abs_of_pos pos]
  rw [mag] at lower upper
  have lo : 2^52 * 2^s ≤ significand w * 2 ^ scale w := by exact_mod_cast lower
  have hi : significand w * 2 ^ scale w < 2^53 * 2^s := by exact_mod_cast upper
  have step (n : Nat) : 2^52 * 2^(n+1) = 2^53 * 2^n := by
    rw [pow_succ' 2 n, ← mul_assoc, ← pow_succ]
  have same : scale w = s := by
    rcases lt_trichotomy (scale w) s with lt | eq | gt
    · have tooSmall : significand w * 2 ^ scale w < 2^52 * 2^s := by
        calc
          _ < 2^53 * 2^scale w := Nat.mul_lt_mul_of_pos_right
            (significand_bound w) (Nat.two_pow_pos _)
          _ = _ := (step _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lt)
      exact (not_lt_of_ge lo tooSmall).elim
    · exact eq
    · have tooLarge : 2^53 * 2^s ≤ significand w * 2 ^ scale w := by
        rw [← step]
        exact Nat.mul_le_mul (significand_normal (Nat.zero_lt_of_lt gt))
          (Nat.pow_le_pow_right (by decide) gt)
      exact (not_lt_of_ge tooLarge hi).elim
  refine ⟨significand w, by simpa only [same, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using mag, ?_⟩
  intro even
  unfold significand radix
  split <;> omega

/-- Binary64 addition with round-to-nearest, ties-to-even, on finite operands.
The absent result represents an infinite rounded value. -/
def roundedAdd (left right : U64) : Option U64 :=
  roundUnits (valueUnits left + valueUnits right) (isNegative left && isNegative right)

/-- The mathematically equivalent subtraction primitive on finite operands. -/
def roundedSub (left right : U64) : Option U64 := roundedAdd left (opposite right)

/-- Ordered FastTwoSum with the same intermediate rounding as the Rust code. -/
def twoSumOrdered (left right : U64) : Option (U64 × U64) :=
  (roundedAdd left right).bind fun high =>
    (roundedSub left high).bind fun difference =>
      (roundedAdd difference right).map fun low => (high, low)

def twoSum (left right : U64) : Option (U64 × U64) :=
  if magnitudeCode left < magnitudeCode right then twoSumOrdered right left
  else twoSumOrdered left right

/-- The returned high word is nearest-even to the original exact sum and the
returned low word recovers the entire rounding error. -/
structure ExactPair (value : Int) (high low : U64) : Prop where
  nearest : NearestEven value high
  lowFinite : FiniteWord low
  decoded : valueUnits high + valueUnits low = value
  belowMidpoint : value.natAbs < overflowMidpoint

/-- Finite operands and a finite first sum suffice for both remaining native
operations to be exact and finite. This exposes their rounded results to the
source proof, where only the first addition has a runtime finite check. -/
theorem twoSumOrdered_steps {left right high : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (ordered : |valueUnits right| ≤ |valueUnits left|)
    (highStep : roundedAdd left right = some high) :
    ∃ difference low, roundedSub left high = some difference ∧
      roundedAdd difference right = some low ∧
      ExactPair (valueUnits left + valueUnits right) high low := by
  have nearest := roundUnits_nearest highStep
  have diffExact := intermediate leftFinite rightFinite ordered (nearest_spec nearest)
  rw [sub_eq_add_neg, ← valueUnits_opposite] at diffExact
  obtain ⟨difference, diffStep, diffValue⟩ :=
    roundUnits_exact diffExact (isNegative left && isNegative (opposite high))
  change roundedSub left high = some difference at diffStep
  have diffEquation : valueUnits difference = valueUnits left - valueUnits high := by
    rw [diffValue, valueUnits_opposite, ← sub_eq_add_neg]
  have lowExact := residual rightFinite leftFinite ordered (nearest_spec nearest)
  have reorder : valueUnits difference + valueUnits right =
      valueUnits left + valueUnits right - valueUnits high := by omega
  rw [← reorder] at lowExact
  obtain ⟨low, lowStep, lowValue⟩ :=
    roundUnits_exact lowExact (isNegative difference && isNegative right)
  change roundedAdd difference right = some low at lowStep
  have lowNearest := roundUnits_nearest lowStep
  have decoded : valueUnits high + valueUnits low = valueUnits left + valueUnits right := by
    omega
  have inRange : (valueUnits left + valueUnits right).natAbs < overflowMidpoint := by
    apply Nat.lt_of_not_ge
    intro outOfRange
    have refused : roundedAdd left right = none := roundUnits_none_iff.mpr outOfRange
    have impossible : some high = none := highStep.symm.trans refused
    cases impossible
  exact ⟨difference, low, diffStep, lowStep, nearest, lowNearest.finite, decoded, inRange⟩

private theorem twoSumOrdered_refused {left right : U64}
    (highStep : roundedAdd left right = none) : twoSumOrdered left right = none := by
  unfold twoSumOrdered
  rewrite [highStep]
  rfl

private theorem option_steps {α β γ : Type} {first : Option α} {middle : α → Option β}
    {last : β → Option γ} {a : α} {b : β} {c : γ}
    (firstStep : first = some a) (midStep : middle a = some b) (lastStep : last b = some c) :
    (first.bind fun x => (middle x).bind fun y => (last y).map fun z => (x, z)) = some (a, c) := by
  rw [firstStep, Option.bind_some, midStep, Option.bind_some, lastStep, Option.map_some]

private theorem twoSumOrdered_returned {left right high difference low : U64}
    (highStep : roundedAdd left right = some high)
    (diffStep : roundedSub left high = some difference)
    (lowStep : roundedAdd difference right = some low) :
    twoSumOrdered left right = some (high, low) :=
  option_steps (first := roundedAdd left right) (middle := roundedSub left)
    (last := fun word => roundedAdd word right) highStep diffStep lowStep

private theorem twoSumOrdered_spec {left right high low : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (ordered : |valueUnits right| ≤ |valueUnits left|)
    (returned : twoSumOrdered left right = some (high, low)) :
    ExactPair (valueUnits left + valueUnits right) high low := by
  cases highStep : roundedAdd left right with
  | none =>
    have impossible : some (high, low) = none := returned.symm.trans (twoSumOrdered_refused highStep)
    cases impossible
  | some leading =>
    obtain ⟨difference, residual, diffStep, lowStep, spec⟩ :=
      twoSumOrdered_steps leftFinite rightFinite ordered highStep
    have ran := twoSumOrdered_returned highStep diffStep lowStep
    have pair := Option.some.inj (returned.symm.trans ran)
    have highEq : high = leading := congrArg Prod.fst pair
    have lowEq : low = residual := congrArg Prod.snd pair
    subst high
    subst low
    exact spec

theorem twoSum_spec {left right high low : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (returned : twoSum left right = some (high, low)) :
    ExactPair (valueUnits left + valueUnits right) high low := by
  unfold twoSum at returned
  split at returned
  · rename_i swapped
    have order := ((abs_lt_iff_code_lt left right).mpr swapped).le
    exact (add_comm (valueUnits right) (valueUnits left)) ▸
      twoSumOrdered_spec rightFinite leftFinite order returned
  · rename_i stayed
    have order : |valueUnits right| ≤ |valueUnits left| :=
      not_lt.mp (mt (abs_lt_iff_code_lt left right).mp stayed)
    exact twoSumOrdered_spec leftFinite rightFinite order returned

private theorem twoSumOrdered_none_iff {left right : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) (ordered : |valueUnits right| ≤ |valueUnits left|) :
    twoSumOrdered left right = none ↔ roundedAdd left right = none := by
  cases highStep : roundedAdd left right with
  | none => exact iff_of_true (twoSumOrdered_refused highStep) rfl
  | some high =>
    obtain ⟨difference, low, diffStep, lowStep, _⟩ :=
      twoSumOrdered_steps leftFinite rightFinite ordered highStep
    have ran := twoSumOrdered_returned highStep diffStep lowStep
    constructor
    · intro absent
      have impossible : some (high, low) = none := ran.symm.trans absent
      cases impossible
    · intro impossible
      cases impossible

/-- Both residual operations are finite whenever the first sum rounds finite. -/
theorem twoSum_none_iff {left right : U64} (leftFinite : FiniteWord left)
    (rightFinite : FiniteWord right) :
    twoSum left right = none ↔ overflowMidpoint ≤ (valueUnits left + valueUnits right).natAbs := by
  unfold twoSum
  split
  · rename_i swapped
    have order := ((abs_lt_iff_code_lt left right).mpr swapped).le
    rw [add_comm (valueUnits left) (valueUnits right)]
    exact (twoSumOrdered_none_iff rightFinite leftFinite order).trans roundUnits_none_iff
  · rename_i stayed
    have order : |valueUnits right| ≤ |valueUnits left| :=
      not_lt.mp (mt (abs_lt_iff_code_lt left right).mp stayed)
    exact (twoSumOrdered_none_iff leftFinite rightFinite order).trans roundUnits_none_iff

/-- The sequence of three FastTwoSum calls used by the compact update. -/
def addCompact (high low value : U64) : Option (U64 × U64) := do
  let (raised, carry) ← twoSum high value
  if magnitudeCode low = 0 then return (raised, carry)
  let (lowered, extra) ← twoSum low carry
  if magnitudeCode extra ≠ 0 then none else twoSum raised lowered

theorem addCompact_spec {high low value newHigh newLow : U64} (highFinite : FiniteWord high)
    (lowFinite : FiniteWord low) (valueFinite : FiniteWord value)
    (returned : addCompact high low value = some (newHigh, newLow)) :
    ExactPair (valueUnits high + valueUnits low + valueUnits value) newHigh newLow := by
  unfold addCompact at returned
  cases first : twoSum high value with
  | none => simp [first] at returned
  | some firstPair =>
    obtain ⟨raised, carry⟩ := firstPair
    have firstSpec := twoSum_spec highFinite valueFinite first
    rw [first] at returned
    change (if magnitudeCode low = 0 then some (raised, carry) else
      (twoSum low carry).bind (fun (lowered, extra) =>
        if magnitudeCode extra ≠ 0 then none else twoSum raised lowered)) =
      some (newHigh, newLow) at returned
    by_cases lowZero : magnitudeCode low = 0
    · have lowValue := (valueUnits_zero_iff _).mpr lowZero
      simp [lowZero] at returned
      obtain ⟨rfl, rfl⟩ := returned
      simpa only [lowValue, add_zero] using firstSpec
    · simp only [lowZero, if_false] at returned
      cases middle : twoSum low carry with
      | none => simp [middle] at returned
      | some middlePair =>
        obtain ⟨lowered, extra⟩ := middlePair
        have middleSpec := twoSum_spec lowFinite firstSpec.lowFinite middle
        rw [middle, Option.bind_some] at returned
        change (if magnitudeCode extra ≠ 0 then none else twoSum raised lowered) =
          some (newHigh, newLow) at returned
        by_cases extraNonzero : magnitudeCode extra ≠ 0
        · simp [extraNonzero] at returned
        · have extraZero := (valueUnits_zero_iff _).mpr (not_not.mp extraNonzero)
          simp only [extraNonzero, if_false] at returned
          have lastSpec := twoSum_spec firstSpec.nearest.finite middleSpec.nearest.finite returned
          have total : valueUnits raised + valueUnits lowered =
              valueUnits high + valueUnits low + valueUnits value := by
            have firstSum := firstSpec.decoded
            have middleSum := middleSpec.decoded
            omega
          simpa only [total] using lastSpec

end Max.FastTwoSum

/-- info: 'Max.FastTwoSum.roundUnits_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FastTwoSum.roundUnits_nearest

/-- info: 'Max.FastTwoSum.twoSumOrdered_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FastTwoSum.twoSumOrdered_steps

/-- info: 'Max.FastTwoSum.twoSum_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FastTwoSum.twoSum_none_iff

/-- info: 'Max.FastTwoSum.addCompact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.FastTwoSum.addCompact_spec
