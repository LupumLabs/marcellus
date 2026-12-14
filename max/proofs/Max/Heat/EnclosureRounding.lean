import Max.Generated.EnclosureArithmeticSource.Funs
import Max.Arithmetic.RootOrder
import Max.Arithmetic.WideNearest

/-! The directed export moves a nearest word one step toward the exact value.
An endpoint is published only when both selected words are finite. -/

namespace Max.EnclosureArithmetic

open Aeneas Aeneas.Std Result Max.CompactBinary64 Max.RootOrder
open MaxEnclosureArithmeticSource.heat.enclosure
open scoped max.binary64

set_option autoImplicit false

/-- Decode an exact integer sum measured in minimum-subnormal units. -/
noncomputable def unitsValue (exact : Int) : ℝ := (exact : ℝ) / 2 ^ 1074

theorem unitsValue_strictMono : StrictMono unitsValue := by
  intro a b ordered
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (Int.cast_lt.mpr ordered)

theorem unitsValue_word (word : U64) : unitsValue (valueUnits word) = wordValue word := rfl

@[simp] theorem wordValue_zero : wordValue 0#u64 = 0 := by
  have zero : valueUnits 0#u64 = 0 := rfl
  simp [wordValue, zero]

theorem wordValue_opposite (word : U64) : wordValue (opposite word) = -wordValue word := by
  simp [wordValue, valueUnits_opposite, neg_div]

theorem wordValue_nonneg_of_sign {word : U64} (sign : isNegative word = false) :
    0 ≤ wordValue word := by
  have nonneg : 0 ≤ valueUnits word := by
    apply le_of_not_gt
    intro negative
    exact Bool.noConfusion (sign.symm.trans ((valueUnits_neg_iff word).mp negative).2)
  have decoded := unitsValue_strictMono.monotone nonneg
  rw [unitsValue_word, show unitsValue 0 = 0 by simp [unitsValue]] at decoded
  exact decoded

theorem wordValue_nonpos_of_sign {word : U64} (sign : isNegative word = true) :
    wordValue word ≤ 0 := by
  have oppositeSign : isNegative (opposite word) = false := by
    simp [isNegative_opposite, sign]
  simpa [wordValue_opposite] using wordValue_nonneg_of_sign oppositeSign

theorem wordValue_nonzero {word : U64} (nonzero : magnitudeCode word ≠ 0) :
    wordValue word ≠ 0 := by
  intro zero
  exact nonzero ((valueUnits_zero_iff word).mp (by
    simpa [wordValue, div_eq_zero_iff] using zero))

private theorem abs_word_lt (a b : U64) :
    |wordValue a| < |wordValue b| ↔ magnitudeCode a < magnitudeCode b := by
  have scale : 0 < (2 : ℝ) ^ 1074 := by positivity
  simp only [wordValue, abs_div, abs_of_pos scale, div_lt_div_iff_of_pos_right scale,
    ← Int.cast_abs, Int.cast_lt, abs_lt_iff_code_lt]

private theorem bits_val {bits : Nat} (fits : bits < 2 ^ 64) :
    (max.binary64.fromWordBits bits).val = bits := by
  change bits % 2 ^ 64 = bits
  exact Nat.mod_eq_of_lt fits

private theorem positive_bits {word : U64} (sign : isNegative word = false) :
    word.val < 2 ^ 63 :=
  BitVec.toNat_lt_of_msb_false sign

private theorem negative_bits {word : U64} (sign : isNegative word = true) :
    2 ^ 63 ≤ word.val :=
  BitVec.toNat_ge_of_msb_true sign

private theorem sign_of_positive_bits {word : U64} (bound : word.val < 2 ^ 63) :
    isNegative word = false := by
  cases sign : isNegative word
  · rfl
  · exact False.elim ((Nat.not_le_of_gt bound) (negative_bits sign))

private theorem sign_of_negative_bits {word : U64} (bound : 2 ^ 63 ≤ word.val) :
    isNegative word = true := by
  cases sign : isNegative word
  · exact False.elim ((Nat.not_le_of_gt (positive_bits sign)) bound)
  · rfl

private theorem code_positive {word : U64} (sign : isNegative word = false) :
    magnitudeCode word = word.val := by
  rw [magnitudeCode_eq, Nat.mod_eq_of_lt (positive_bits sign)]

private theorem code_negative {word : U64} (sign : isNegative word = true) :
    magnitudeCode word = word.val - 2 ^ 63 := by
  have fits : word.val < 2 ^ 64 := word.bv.isLt
  have lower := negative_bits sign
  rw [magnitudeCode_eq, Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega)]

private theorem next_up_increases {word : U64} (finite : FiniteWord word) :
    wordValue word < wordValue (max.binary64.nextUpWord word) := by
  have belowInf : magnitudeCode word < max.binary64.infCode := finite
  have notInf : word ≠ 0x7ff0000000000000#u64 := by
    intro eq
    exact (Nat.lt_irrefl _ (eq ▸ belowInf))
  unfold max.binary64.nextUpWord
  simp only [show ¬ magnitudeCode word > max.binary64.infCode by omega,
    decide_false, beq_eq_false_iff_ne.mpr notInf, Bool.false_or, Bool.false_eq_true, if_false]
  by_cases zero : magnitudeCode word = 0
  · rw [if_pos zero, ← unitsValue_word word, (valueUnits_zero_iff word).mpr zero]
    have tiny : 0 < valueUnits (1#u64 : U64) := by decide
    exact unitsValue_strictMono tiny
  · rw [if_neg zero]
    cases sign : isNegative word with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      let next := max.binary64.fromWordBits (word.val + 1)
      have code := code_positive sign
      have fits : word.val + 1 < 2 ^ 63 := by
        unfold max.binary64.infCode at belowInf
        omega
      have bits : next.val = word.val + 1 := bits_val (by omega)
      have nextSign : isNegative next = false :=
        sign_of_positive_bits (by rwa [bits])
      have nextCode := code_positive nextSign
      change wordValue word < wordValue next
      have ordered := (abs_word_lt word next).mpr (by omega)
      simpa only [abs_of_nonneg (wordValue_nonneg_of_sign sign),
        abs_of_nonneg (wordValue_nonneg_of_sign nextSign)] using ordered
    | true =>
      simp only [if_true]
      let next := max.binary64.fromWordBits (word.val - 1)
      have code := code_negative sign
      have fits : word.val < 2 ^ 64 := word.bv.isLt
      have bits : next.val = word.val - 1 := bits_val (by omega)
      have nextSign : isNegative next = true :=
        sign_of_negative_bits (by rw [bits]; omega)
      have nextCode := code_negative nextSign
      change wordValue word < wordValue next
      have ordered := (abs_word_lt next word).mpr (by omega)
      simpa only [abs_of_nonpos (wordValue_nonpos_of_sign sign),
        abs_of_nonpos (wordValue_nonpos_of_sign nextSign), neg_lt_neg_iff] using ordered

private theorem next_down_decreases {word : U64} (finite : FiniteWord word) :
    wordValue (max.binary64.nextDownWord word) < wordValue word := by
  have above := next_up_increases ((finite_opposite word).2 finite)
  rw [wordValue_opposite] at above
  unfold max.binary64.nextDownWord
  rw [wordValue_opposite]
  linarith

/-- The condition on a finite nearest result of the IEEE operation. Distance is
measured in the reals, including fractions of a subnormal unit. -/
def Nearest (exact : ℝ) (word : U64) : Prop :=
  ∀ candidate : U64, FiniteWord candidate → |exact - wordValue word| ≤ |exact - wordValue candidate|

theorem nearest_units {exact : Int} {word : U64}
    (rounded : Max.WideNearest.NearestEven exact word) : Nearest (unitsValue exact) word := by
  intro candidate candidateFinite
  have scale : 0 < (2 : ℝ) ^ 1074 := by positivity
  simp only [unitsValue, wordValue, ← sub_div, abs_div, abs_of_pos scale,
    div_le_div_iff_of_pos_right scale, ← Int.cast_sub, ← Int.cast_abs, Int.cast_le]
  exact rounded.nearest candidate candidateFinite

theorem nearest_nonneg {exact : ℝ} {word : U64} (nearest : Nearest exact word)
    (nonneg : 0 ≤ exact) : 0 ≤ wordValue word := by
  apply le_of_not_gt
  intro wrong
  have close := nearest 0#u64 (by decide)
  rw [wordValue_zero, sub_zero, abs_of_nonneg nonneg,
    abs_of_nonneg (sub_nonneg.mpr (wrong.le.trans nonneg))] at close
  linarith

theorem nearest_nonpos {exact : ℝ} {word : U64} (nearest : Nearest exact word)
    (nonpos : exact ≤ 0) : wordValue word ≤ 0 := by
  apply le_of_not_gt
  intro wrong
  have close := nearest 0#u64 (by decide)
  rw [wordValue_zero, sub_zero, abs_of_nonpos nonpos,
    abs_of_nonpos (sub_nonpos.mpr (nonpos.trans wrong.le))] at close
  linarith

/-- A returned pair contains exactly decoded finite endpoints. -/
structure Contains (bounds : Bounds) (value : ℝ) : Prop where
  lowerFinite : FiniteWord bounds.lower
  upperFinite : FiniteWord bounds.upper
  lower_le : wordValue bounds.lower ≤ value
  le_upper : value ≤ wordValue bounds.upper

private def selected (word : U64) : Ordering → Bounds
  | .lt => ⟨max.binary64.nextDownWord word, word⟩
  | .eq => ⟨word, word⟩
  | .gt => ⟨word, max.binary64.nextUpWord word⟩

private theorem directed_bounds_execution (word : U64) (direction : Ordering) :
    directed_bounds word direction =
      if FiniteWord (selected word direction).lower ∧ FiniteWord (selected word direction).upper
      then ok (some (selected word direction)) else ok none := by
  cases direction <;>
    by_cases wordFinite : FiniteWord word <;>
    by_cases lowerFinite : FiniteWord (max.binary64.nextDownWord word) <;>
    by_cases upperFinite : FiniteWord (max.binary64.nextUpWord word) <;>
    simp [directed_bounds, selected, max.binary64.next_down, max.binary64.next_up,
      max.binary64.is_finite, wordFinite, lowerFinite, upperFinite]

private theorem directed_success {word : U64} {direction : Ordering} {bounds : Bounds}
    (ran : directed_bounds word direction = ok (some bounds)) :
    selected word direction = bounds ∧ FiniteWord bounds.lower ∧ FiniteWord bounds.upper := by
  rw [directed_bounds_execution] at ran
  split at ran
  next finite =>
    obtain rfl : selected word direction = bounds := by simpa using ran
    exact ⟨rfl, finite⟩
  next => cases ran

theorem directed_bounds_finite {word : U64} {direction : Ordering} {bounds : Bounds}
    (ran : directed_bounds word direction = ok (some bounds)) :
    FiniteWord bounds.lower ∧ FiniteWord bounds.upper :=
  (directed_success ran).2

/-- The finite pair selected by the captured Rust export encloses the exact
value when the supplied comparison describes its position relative to the
nearest word. -/
theorem directed_bounds_sound {exact : ℝ} {rounded : U64} {bounds : Bounds}
    (nearest : Nearest exact rounded)
    (ran : directed_bounds rounded (compare exact (wordValue rounded)) = ok (some bounds)) :
    Contains bounds exact := by
  obtain ⟨shape, lo, hi⟩ := directed_success ran
  rcases lt_trichotomy exact (wordValue rounded) with below | equal | above
  · rw [compare_lt_iff_lt.mpr below, selected] at shape
    subst bounds
    refine ⟨lo, hi, le_of_not_gt ?_, below.le⟩
    intro miss
    have steps := next_down_decreases hi
    have close := nearest (max.binary64.nextDownWord rounded) lo
    rw [abs_of_nonpos (sub_nonpos.mpr below.le), abs_of_nonpos (sub_nonpos.mpr miss.le)] at close
    linarith
  · rw [compare_eq_iff_eq.mpr equal, selected] at shape
    subst bounds
    exact ⟨lo, hi, equal.ge, equal.le⟩
  · rw [compare_gt_iff_gt.mpr above, selected] at shape
    subst bounds
    refine ⟨lo, hi, above.le, le_of_not_gt ?_⟩
    intro miss
    have steps := next_up_increases lo
    have close := nearest (max.binary64.nextUpWord rounded) hi
    rw [abs_of_nonneg (sub_nonneg.mpr above.le), abs_of_nonneg (sub_nonneg.mpr miss.le)] at close
    linarith

end Max.EnclosureArithmetic
