import Navier.Arithmetic.UpperBoundWrappers

/-! Physical rational enclosures from the actual least-upper arithmetic contracts.
The predecessor equation is explicit; native predecessor correspondence is separate. -/

namespace Navier.SourceProofs.Arithmetic.UpperBoundEnclosure

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Handoff.Rounding

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def value (word : Std.U64) : ℚ := (Word.magnitude word : ℚ) / 2 ^ 1074

def productValue (number : Nat) : ℚ := (number : ℚ) / 2 ^ 2148

theorem value_zero : value (0#u64) = 0 := by
  norm_num [value, Word.magnitude, Word.exponent, Word.fraction]

theorem value_nonnegative (word : Std.U64) : 0 ≤ value word := by
  unfold value
  exact div_nonneg (by exact_mod_cast Nat.zero_le (Word.magnitude word))
    (pow_nonneg (by decide) _)

theorem productValue_nonnegative (number : Nat) : 0 ≤ productValue number := by
  unfold productValue
  exact div_nonneg (by exact_mod_cast Nat.zero_le number) (pow_nonneg (by decide) _)

theorem productValue_word (word : Std.U64) : productValue (productUnits word) = value word := by
  unfold productValue productUnits value
  push_cast
  norm_num
  ring

theorem productValue_add (left right : Nat) :
    productValue (left + right) = productValue left + productValue right := by
  unfold productValue
  push_cast
  ring

theorem productValue_multiply (left right : Std.U64) :
    productValue (Word.magnitude left * Word.magnitude right) = value left * value right := by
  unfold productValue value
  push_cast
  norm_num
  ring

theorem productValue_difference (left right : Nat) :
    productValue ((left - right) + (right - left)) =
      |productValue left - productValue right| := by
  rcases Nat.le_total left right with ordered | ordered
  · have cast_ordered : (left : ℚ) ≤ right := by exact_mod_cast ordered
    unfold productValue
    simp only [Nat.sub_eq_zero_of_le ordered, Nat.zero_add, Nat.cast_sub ordered]
    rw [abs_of_nonpos (sub_nonpos.mpr
      (div_le_div_of_nonneg_right cast_ordered (by positivity)))]
    ring
  · have cast_ordered : (right : ℚ) ≤ left := by exact_mod_cast ordered
    unfold productValue
    simp only [Nat.sub_eq_zero_of_le ordered, Nat.add_zero, Nat.cast_sub ordered]
    rw [abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_right cast_ordered (by positivity)))]
    ring

theorem least_upper {number : Nat} {word : Std.U64} (least : LeastUpper number word) :
    productValue number ≤ value word := by
  rw [← productValue_word]
  exact div_le_div_of_nonneg_right (by exact_mod_cast least.2.1) (by positivity)

/-- Saturating at zero is valid even when the least ceiling is the first subnormal. -/
theorem least_predecessor_lower {number : Nat} {word predecessor : Std.U64}
    (least : LeastUpper number word) (previous : predecessor.val = word.val - 1) :
    FiniteWord predecessor ∧ value predecessor ≤ productValue number := by
  have finite : FiniteWord predecessor := by
    have word_finite := least.1
    unfold FiniteWord at word_finite ⊢
    omega
  refine ⟨finite, ?_⟩
  by_cases zero : word.val = 0
  · have previous_zero : predecessor = 0#u64 := by
      apply UScalar.eq_of_val_eq
      simp only [previous, zero, Nat.zero_sub]
      rfl
    rw [previous_zero, value_zero]
    exact productValue_nonnegative number
  · have below : predecessor.val < word.val := by omega
    have strict := least.2.2 predecessor finite below
    rw [← productValue_word]
    exact div_le_div_of_nonneg_right (by exact_mod_cast strict.le) (by positivity)

theorem add_enclosure (left right returned : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.add left right = ok (.Ok returned)) :
    FiniteWord returned.bits ∧ value left.bits + value right.bits ≤ value returned.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.add_spec left right finite_left finite_right)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change LeastUpper (productUnits left.bits + productUnits right.bits) returned.bits at contract
  refine ⟨contract.1, ?_⟩
  have upper := least_upper contract
  simpa only [productValue_add, productValue_word] using upper

theorem multiply_enclosure (left right returned : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.multiply left right = ok (.Ok returned)) :
    FiniteWord returned.bits ∧ value left.bits * value right.bits ≤ value returned.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.multiply_spec left right finite_left finite_right)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change LeastUpper (Word.magnitude left.bits * Word.magnitude right.bits) returned.bits at contract
  exact ⟨contract.1, by simpa only [productValue_multiply] using least_upper contract⟩

theorem abs_difference_enclosure (left right returned : reference.observation.upper.UpperBound)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.abs_difference left right = ok (.Ok returned)) :
    FiniteWord returned.bits ∧ |value left.bits - value right.bits| ≤ value returned.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.abs_difference_spec left right finite_left finite_right)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change LeastUpper (UpperBoundWrappers.differenceUnits left right) returned.bits at contract
  refine ⟨contract.1, ?_⟩
  have upper := least_upper contract
  simpa only [UpperBoundWrappers.differenceUnits, productValue_difference, productValue_word] using upper

theorem value_mono (left right : Std.U64) (finite_left : FiniteWord left)
    (finite_right : FiniteWord right) (ordered : left.val ≤ right.val) : value left ≤ value right := by
  unfold value
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast magnitude_mono left right finite_left finite_right ordered) (by positivity)

/-- A stored rate can be compared with an entire nominal interval using its endpoints. -/
theorem interval_distance (rate lower upper nominal : ℚ) (below : lower ≤ nominal)
    (above : nominal ≤ upper) :
    |rate - nominal| ≤ max |rate - lower| |rate - upper| := by
  apply abs_le.mpr
  constructor
  · have endpoint := neg_le_abs (rate - upper)
    have ceiling := le_max_right |rate - lower| |rate - upper|
    linarith
  · have endpoint := le_abs_self (rate - lower)
    have ceiling := le_max_left |rate - lower| |rate - upper|
    linarith

theorem add_predecessor_lower (left right returned : reference.observation.upper.UpperBound)
    (predecessor : Std.U64)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.add left right = ok (.Ok returned))
    (previous : predecessor.val = returned.bits.val - 1) :
    FiniteWord predecessor ∧ value predecessor ≤ value left.bits + value right.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.add_spec left right finite_left finite_right)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change LeastUpper (productUnits left.bits + productUnits right.bits) returned.bits at contract
  simpa only [productValue_add, productValue_word] using least_predecessor_lower contract previous

theorem multiply_predecessor_lower (left right returned : reference.observation.upper.UpperBound)
    (predecessor : Std.U64)
    (finite_left : FiniteWord left.bits) (finite_right : FiniteWord right.bits)
    (actual : reference.observation.upper.UpperBound.multiply left right = ok (.Ok returned))
    (previous : predecessor.val = returned.bits.val - 1) :
    FiniteWord predecessor ∧ value predecessor ≤ value left.bits * value right.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundWrappers.multiply_spec left right finite_left finite_right)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change LeastUpper (Word.magnitude left.bits * Word.magnitude right.bits) returned.bits at contract
  simpa only [productValue_multiply] using least_predecessor_lower contract previous

theorem magnitude_positive (word : Std.U64) (finite : FiniteWord word) (nonzero : word ≠ 0#u64) :
    0 < Word.magnitude word := by
  have positive : (0 : Nat) < word.val := by
    by_contra failed
    have same : word = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change word.val = 0
      omega
    exact nonzero same
  have strict := magnitude_strict_mono (0#u64) word (by norm_num [FiniteWord]) finite positive
  norm_num [Word.magnitude, Word.exponent, Word.fraction] at strict
  exact strict

theorem quotient_value (numerator denominator : Std.U64) :
    value numerator / value denominator =
      (Word.magnitude numerator : ℚ) / Word.magnitude denominator := by
  unfold value
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (by decide)) _ _

theorem divide_enclosure (numerator denominator returned : reference.observation.upper.UpperBound)
    (finite_numerator : FiniteWord numerator.bits) (finite_denominator : FiniteWord denominator.bits)
    (actual : reference.observation.upper.UpperBound.divide numerator denominator = ok (.Ok returned)) :
    denominator.bits ≠ 0#u64 ∧ FiniteWord returned.bits ∧
      value numerator.bits / value denominator.bits ≤ value returned.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundSearch.divide_spec numerator denominator finite_numerator finite_denominator)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change denominator.bits ≠ 0#u64 ∧
    UpperBoundSearch.LeastAt (fun word => Word.magnitude word * Word.magnitude denominator.bits)
      (productUnits numerator.bits) returned.bits at contract
  refine ⟨contract.1, contract.2.1, ?_⟩
  rw [quotient_value]
  unfold value
  apply (div_le_div_iff₀ (by exact_mod_cast magnitude_positive denominator.bits finite_denominator contract.1)
    (by positivity : (0 : ℚ) < 2 ^ 1074)).2
  exact_mod_cast contract.2.2.1

theorem divide_predecessor_lower (numerator denominator returned : reference.observation.upper.UpperBound)
    (predecessor : Std.U64)
    (finite_numerator : FiniteWord numerator.bits) (finite_denominator : FiniteWord denominator.bits)
    (actual : reference.observation.upper.UpperBound.divide numerator denominator = ok (.Ok returned))
    (previous : predecessor.val = returned.bits.val - 1) :
    FiniteWord predecessor ∧ value predecessor ≤ value numerator.bits / value denominator.bits := by
  obtain ⟨reply, called, contract⟩ := spec_imp_exists
    (UpperBoundSearch.divide_spec numerator denominator finite_numerator finite_denominator)
  have same := Result.ok.inj (called.symm.trans actual)
  rw [same] at contract
  change denominator.bits ≠ 0#u64 ∧
    UpperBoundSearch.LeastAt (fun word => Word.magnitude word * Word.magnitude denominator.bits)
      (productUnits numerator.bits) returned.bits at contract
  have finite : FiniteWord predecessor := by
    have returned_finite := contract.2.1
    unfold FiniteWord at returned_finite ⊢
    omega
  refine ⟨finite, ?_⟩
  by_cases zero : returned.bits.val = 0
  · have previous_zero : predecessor = 0#u64 := by
      apply UScalar.eq_of_val_eq
      change predecessor.val = 0
      omega
    rw [previous_zero, value_zero]
    exact div_nonneg (value_nonnegative numerator.bits) (value_nonnegative denominator.bits)
  · have below : predecessor.val < returned.bits.val := by omega
    have strict := contract.2.2.2 predecessor finite below
    rw [quotient_value]
    unfold value
    apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ 1074)
      (by exact_mod_cast magnitude_positive denominator.bits finite_denominator contract.1)).2
    exact_mod_cast strict.le

end Navier.SourceProofs.Arithmetic.UpperBoundEnclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.least_predecessor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.least_predecessor_lower

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.add_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.add_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.multiply_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.multiply_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.abs_difference_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.abs_difference_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.interval_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.interval_distance

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.add_predecessor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.add_predecessor_lower

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.multiply_predecessor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.multiply_predecessor_lower

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.divide_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.divide_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.divide_predecessor_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundEnclosure.divide_predecessor_lower
