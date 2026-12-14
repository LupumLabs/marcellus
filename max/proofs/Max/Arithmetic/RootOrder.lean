import Max.Arithmetic.ProductOrder
import Mathlib.Analysis.Real.Sqrt

/-!
# Square-root checks on exact binary64 words

The `sqrt_bounds` routine in `src/heat/enclosure.rs` uses the existing extracted
integer comparison on `(root_bits, root_bits, value_bits)`. Reversing its result
gives the direction of the exact root from the proposed word. The endpoint
checks can then validate the enclosure independently of how those words were chosen.
-/

namespace Max.RootOrder

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Max.CompactBinary64 (valueUnits)
open MaxProductOrderSource.heat.enclosure.product (brackets_square_root compare_magnitudes)

/-- The decoded real value of a finite binary64 word, in units of `2^-1074`. -/
noncomputable def wordValue (word : U64) : ℝ := (valueUnits word : ℝ) / 2 ^ 1074

private theorem magnitudeUnits_eq (word : U64) :
    ((valueUnits word).natAbs : ℝ) = |wordValue word| * (2 : ℝ) ^ 1074 := by
  have hScale : 0 < (2 : ℝ) ^ 1074 := pow_pos zero_lt_two _
  rw [wordValue, abs_div, abs_of_pos hScale, div_mul_cancel₀ _ hScale.ne',
    Nat.cast_natAbs, Int.cast_abs]

private theorem compare_of_le_iff {α β : Type} [LinearOrder α] [LinearOrder β]
    {a b : α} {x y : β} (hxy : a ≤ b ↔ x ≤ y) (hyx : b ≤ a ↔ y ≤ x) :
    compare a b = compare x y := by
  simp only [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, lt_iff_le_not_ge,
    le_antisymm_iff, hxy, hyx]

set_option exponentiation.threshold 2048 in
/-- Exact comparison of a finite proposed root magnitude to the square root of the
nonnegative radicand. Strict comparisons and equality use the same extracted call. -/
theorem compare_square_root_exact (root radicand : U64) (hRadicand : 0 ≤ wordValue radicand) :
    compare_magnitudes root root radicand =
      ok (compare |wordValue root| (Real.sqrt (wordValue radicand))) := by
  rw [Max.ProductOrder.compare_magnitudes_exact]
  apply congrArg ok
  let a := (valueUnits root).natAbs
  let b := (valueUnits radicand).natAbs
  let d : ℝ := 2 ^ 1074
  have hd : 0 < d := pow_pos zero_lt_two _
  have ha : (a : ℝ) = |wordValue root| * d := magnitudeUnits_eq root
  have hb : (b : ℝ) = wordValue radicand * d := by
    simpa only [abs_of_nonneg hRadicand] using magnitudeUnits_eq radicand
  have hLeft : ((a * a : Nat) : ℝ) = |wordValue root| ^ 2 * d ^ 2 := by
    rw [Nat.cast_mul, ha]
    ring
  have hRight : ((b * 2 ^ 1074 : Nat) : ℝ) = wordValue radicand * d ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hb]
    change wordValue radicand * d * d = _
    ring
  change compare (a * a) (b * 2 ^ 1074) = _
  refine compare_of_le_iff ?_ ?_
  · rw [← Nat.cast_le (α := ℝ), hLeft, hRight, mul_le_mul_iff_of_pos_right (pow_pos hd _),
      Real.le_sqrt (abs_nonneg _) hRadicand]
  · rw [← Nat.cast_le (α := ℝ), hLeft, hRight, mul_le_mul_iff_of_pos_right (pow_pos hd _),
      Real.sqrt_le_left (abs_nonneg _)]

/-- The Rust `.reverse()` gives the direction from the rounded word to the true root. -/
theorem square_root_direction (root radicand : U64)
    (hRoot : 0 ≤ wordValue root) (hRadicand : 0 ≤ wordValue radicand) :
    (do
      let order ← compare_magnitudes root root radicand
      ok order.swap) = ok (compare (Real.sqrt (wordValue radicand)) (wordValue root)) := by
  rw [compare_square_root_exact _ _ hRadicand, abs_of_nonneg hRoot, bind_tc_ok]
  apply congrArg ok
  exact ((compare_iff _ _).mpr (((compare_iff _ _).mp rfl).swap)).symm

/-- The two final `sqrt_bounds` comparisons enclose the mathematical root. An upper
endpoint selected from a nonnegative rounded root by retaining it or stepping up
is nonnegative. The lower endpoint can be interpreted with either sign. -/
theorem checked_square_root_enclosure {lower upper radicand : U64}
    (hUpperSign : 0 ≤ wordValue upper) (hRadicand : 0 ≤ wordValue radicand)
    (hLower : compare_magnitudes lower lower radicand ≠ ok .gt)
    (hUpper : compare_magnitudes upper upper radicand ≠ ok .lt) :
    wordValue lower ≤ Real.sqrt (wordValue radicand) ∧
      Real.sqrt (wordValue radicand) ≤ wordValue upper := by
  rw [compare_square_root_exact _ _ hRadicand] at hLower hUpper
  rw [abs_of_nonneg hUpperSign] at hUpper
  exact ⟨(le_abs_self _).trans (compare_le_iff_le.mp (fun h => hLower (congrArg ok h))),
    compare_ge_iff_ge.mp (fun h => hUpper (congrArg ok h))⟩

/-- Both signs and the tie are checked by reducing the extracted integer kernel. -/
theorem square_word_controls :
    compare_magnitudes 4607182418800017408#u64 4607182418800017408#u64 4611686018427387904#u64 = ok .lt ∧
    compare_magnitudes 4611686018427387904#u64 4611686018427387904#u64 4611686018427387904#u64 = ok .gt ∧
    compare_magnitudes 4611686018427387904#u64 4611686018427387904#u64 4616189618054758400#u64 = ok .eq :=
  ⟨rfl, rfl, rfl⟩

private theorem negative_zero_bits :
    brackets_square_root.NEGATIVE_ZERO_BITS = ok 9223372036854775808#u64 := by
  unfold brackets_square_root.NEGATIVE_ZERO_BITS
  rfl

private theorem wordValue_nonneg_of_bits_le_negative_zero (word : U64)
    (h : word.val ≤ 2 ^ 63) :
    0 ≤ wordValue word := by
  apply div_nonneg _ (by positivity)
  apply Int.cast_nonneg
  rw [← not_lt]
  intro hNegative
  obtain ⟨hMagnitude, hSign⟩ := (Max.CompactBinary64.valueUnits_neg_iff word).mp hNegative
  have hSignValue : 2 ^ 63 ≤ word.val := BitVec.toNat_ge_of_msb_true hSign
  exact hMagnitude (by rw [Max.CompactBinary64.magnitudeCode_eq,
    le_antisymm h hSignValue, Nat.mod_self])

/-- Acceptance by the extracted `sqrt_bounds` predicate encloses the exact root of a
nonnegative radicand. `sqrt_bounds` uses finite binary64 words for all three arguments. -/
theorem extracted_square_root_enclosure {lower upper radicand : U64}
    (hRadicand : 0 ≤ wordValue radicand)
    (hAccepted : brackets_square_root lower upper radicand = ok true) :
    wordValue lower ≤ Real.sqrt (wordValue radicand) ∧
      Real.sqrt (wordValue radicand) ≤ wordValue upper := by
  rw [brackets_square_root, negative_zero_bits, bind_tc_ok] at hAccepted
  have hGuard : ¬ upper > 9223372036854775808#u64 := by
    intro hNegative
    simp [hNegative] at hAccepted
  have hUpperSign := wordValue_nonneg_of_bits_le_negative_zero upper (Nat.le_of_not_gt hGuard)
  rw [if_neg hGuard] at hAccepted
  refine checked_square_root_enclosure hUpperSign hRadicand ?_ ?_
  · intro hLower
    simp [hLower, bind_tc_ok] at hAccepted
  · intro hUpper
    rw [Max.ProductOrder.compare_magnitudes_exact lower lower radicand, bind_tc_ok] at hAccepted
    split at hAccepted <;> simp [hUpper, bind_tc_ok] at hAccepted

/-- The proposed lower endpoint exceeds `√2`. The upper bound condition holds. -/
theorem square_root_bracket_rejects_lower :
    brackets_square_root 4611686018427387904#u64 4611686018427387904#u64
      4611686018427387904#u64 = ok false := by
  rw [brackets_square_root, negative_zero_bits]
  rfl

/-- The proposed upper endpoint is below `√2`. The lower bound condition holds. -/
theorem square_root_bracket_rejects_upper :
    brackets_square_root 4607182418800017408#u64 4607182418800017408#u64
      4611686018427387904#u64 = ok false := by
  rw [brackets_square_root, negative_zero_bits]
  rfl

/-- Both endpoint squares are exactly the radicand. -/
theorem square_root_bracket_accepts_tie :
    brackets_square_root 4611686018427387904#u64 4611686018427387904#u64
      4616189618054758400#u64 = ok true := by
  rw [brackets_square_root, negative_zero_bits]
  rfl

theorem square_root_bracket_accepts_negative_zero :
    brackets_square_root 9223372036854775808#u64 9223372036854775808#u64
      9223372036854775808#u64 = ok true := by
  rw [brackets_square_root, negative_zero_bits]
  rfl

theorem square_root_bracket_rejects_negative_upper :
    brackets_square_root 0#u64 13830554455654793216#u64 4607182418800017408#u64 = ok false := by
  rw [brackets_square_root, negative_zero_bits]
  rfl

end Max.RootOrder

/-- info: 'Max.RootOrder.square_root_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RootOrder.square_root_direction

/-- info: 'Max.RootOrder.checked_square_root_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RootOrder.checked_square_root_enclosure

/-- info: 'Max.RootOrder.extracted_square_root_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.RootOrder.extracted_square_root_enclosure
