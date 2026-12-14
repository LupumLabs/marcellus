import Max.Arithmetic.WidePacking
import Max.Heat.SteadyRow

/-! Exact comparison of the extracted wide accumulator magnitude. -/

namespace Max.WideMagnitude

open Aeneas Aeneas.Std Result ControlFlow WP Max.CompactBinary64
open MaxWideMagnitudeSource.sum (greater_magnitude greater_magnitude_loop wide_exceeds)

private theorem limbValue_append (left right : List U64) :
    limbValue (left ++ right) = limbValue left + (2 ^ 64) ^ left.length * limbValue right := by
  induction left with
  | nil => simp [limbValue]
  | cons word words ih =>
    simp only [List.cons_append, List.length_cons, limbValue, ih, Nat.mul_add, Nat.add_assoc]
    rw [Nat.pow_succ' (m := 2 ^ 64) (n := words.length), Nat.mul_assoc]

private theorem limbValue_lt (words : List U64) : limbValue words < (2 ^ 64) ^ words.length := by
  induction words with
  | nil => decide
  | cons word words ih =>
    have wordBound : word.val < 2 ^ 64 := word.hmax
    have upper := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at upper
    simp only [List.length_cons, limbValue]
    rw [Nat.pow_succ' (m := 2 ^ 64) (n := words.length)]
    omega

private theorem limbValue_take_succ (words : List U64) (index : Nat) (bound : index < words.length) :
    limbValue (words.take (index + 1)) = limbValue (words.take index) +
      (2 ^ 64) ^ index * words[index].val := by
  rw [List.take_succ_eq_append_getElem bound, limbValue_append, List.length_take,
    Nat.min_eq_left bound.le]
  simp [limbValue]

private theorem last_limb_dominates {factor lower higher lower' higher' : Nat}
    (lowerBound : lower < factor) (higherLt : higher < higher') :
    lower + factor * higher < lower' + factor * higher' := by
  have leading := Nat.mul_le_mul_left factor (Nat.succ_le_of_lt higherLt)
  rw [Nat.mul_succ] at leading
  omega

private theorem compare_prefix (left right : List U64) (index : Nat)
    (leftBound : index < left.length) (rightBound : index < right.length) :
    limbValue (right.take (index + 1)) < limbValue (left.take (index + 1)) ↔
      right[index] < left[index] ∨ (left[index] = right[index] ∧
        limbValue (right.take index) < limbValue (left.take index)) := by
  have lowLeft : limbValue (left.take index) < (2 ^ 64) ^ index := by
    simpa only [List.length_take, Nat.min_eq_left leftBound.le] using limbValue_lt (left.take index)
  have lowRight : limbValue (right.take index) < (2 ^ 64) ^ index := by
    simpa only [List.length_take, Nat.min_eq_left rightBound.le] using limbValue_lt (right.take index)
  rw [limbValue_take_succ left index leftBound, limbValue_take_succ right index rightBound]
  rcases lt_trichotomy (left[index].val) (right[index].val) with below | equal | above
  · have reversed := last_limb_dominates (lower' := limbValue (right.take index)) lowLeft below
    have distinct : left[index] ≠ right[index] := mt UScalar.val_eq_of_eq (Nat.ne_of_lt below)
    simp only [UScalar.lt_equiv, not_lt_of_gt reversed, not_lt_of_gt below, distinct,
      false_and, or_false]
  · have tie : left[index] = right[index] := UScalar.eq_of_val_eq equal
    simp [tie]
  · exact iff_of_true (last_limb_dominates lowRight above) (Or.inl above)

private theorem greater_magnitude_prefix (left right : Slice U64) (count : Usize)
    (leftBound : count.val ≤ left.val.length) (rightBound : count.val ≤ right.val.length) :
    greater_magnitude_loop left right count =
      ok (decide (limbValue (right.val.take count.val) < limbValue (left.val.take count.val))) := by
  by_cases positive : 0#usize < count
  · have countPositive : 0 < count.val := (UScalar.lt_equiv _ _).mp positive
    have subBound : (1#usize : Usize).val ≤ count.val := Nat.succ_le_of_lt countPositive
    obtain ⟨index, sub, indexVal, _⟩ := spec_imp_exists (Usize.sub_spec subBound)
    change index.val = count.val - 1 at indexVal
    have leftIndex : index.val < left.val.length := by omega
    have rightIndex : index.val < right.val.length := by omega
    obtain ⟨_, leftAt, rfl⟩ := spec_imp_exists (Slice.index_usize_spec left index leftIndex)
    obtain ⟨_, rightAt, rfl⟩ := spec_imp_exists (Slice.index_usize_spec right index rightIndex)
    have order := compare_prefix left.val right.val index.val leftIndex rightIndex
    rw [show index.val + 1 = count.val by omega] at order
    change loop _ count = _
    rw [loop.eq_1]
    simp only [greater_magnitude_loop.body, positive, if_true, sub, leftAt, rightAt, bind_tc_ok]
    by_cases tie : left.val[index.val] = right.val[index.val]
    · have sameLimb : (left.val[index.val] != right.val[index.val]) = false := by simp [tie]
      simp only [sameLimb, Bool.false_eq_true, if_false]
      change greater_magnitude_loop left right index = _
      simpa [order, tie] using greater_magnitude_prefix left right index leftIndex.le rightIndex.le
    · simp [order, tie]
  · have notPositive : ¬ 0 < count.val := positive
    have zero : count.val = 0 := by omega
    change loop _ count = _
    rw [loop.eq_1]
    simp [greater_magnitude_loop.body, positive, zero, limbValue]
termination_by count.val
decreasing_by omega

/-- The extracted comparison orders the values of equal-length limb slices. -/
theorem greater_magnitude_execution (left right : Slice U64) (same : left.length = right.length) :
    greater_magnitude left right = ok (decide (limbValue right.val < limbValue left.val)) := by
  unfold greater_magnitude
  rw [greater_magnitude_prefix left right (Slice.len left) (by simp)
    (by simpa only [Slice.len_val, Slice.length] using same.le)]
  simp only [Slice.len_val, Slice.length, List.take_length]
  rw [List.take_of_length_le same.ge]

/-- The extracted wide predicate compares the stored magnitude with the absolute
value of any finite binary64 encoding, in units of the minimum subnormal. -/
theorem comparison (words : Slice U64) (size : words.length = 34) (threshold : U64)
    (finite : FiniteWord threshold) :
    wide_exceeds words threshold =
      ok (decide ((valueUnits threshold).natAbs < limbValue words.val)) := by
  obtain ⟨packed, ran, value⟩ := magnitude_words_execution threshold finite
  have same : words.length = packed.to_slice.length := by
    rw [size, Array.length_to_slice]
    rfl
  simp only [wide_exceeds, ran, lift, bind_tc_ok, greater_magnitude_execution _ _ same,
    Array.val_to_slice, value]

/-- If the wide magnitude represents the exact row and the returned word is
finite and nearest, the actual flag supplies the scan contract for either sign. -/
theorem produces_row (words : Slice U64) (size : words.length = 34) (exact : Int) (word : U64)
    (magnitude : limbValue words.val = exact.natAbs) (finite : FiniteWord word)
    (nearest : ∀ candidate, FiniteWord candidate →
      |exact - valueUnits word| ≤ |exact - valueUnits candidate|) :
    wide_exceeds words (SteadyRow.absoluteWord word) ⦃ bit => SteadyRow.ProducedRow exact word bit ⦄ := by
  have thresholdFinite : FiniteWord (SteadyRow.absoluteWord word) := by
    unfold SteadyRow.absoluteWord
    split
    · exact (finite_opposite word).mpr finite
    · exact finite
  have thresholdMagnitude : (valueUnits (SteadyRow.absoluteWord word)).natAbs =
      (valueUnits word).natAbs := by
    unfold SteadyRow.absoluteWord
    split
    · rw [valueUnits_opposite, Int.natAbs_neg]
    · rfl
  rw [comparison words size _ thresholdFinite, spec_ok, thresholdMagnitude, magnitude]
  refine ⟨finite, nearest, ?_⟩
  rw [decide_eq_true_eq, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_lt]

end Max.WideMagnitude

/-- info: 'Max.WideMagnitude.greater_magnitude_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideMagnitude.greater_magnitude_execution

/-- info: 'Max.WideMagnitude.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideMagnitude.comparison

/-- info: 'Max.WideMagnitude.produces_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.WideMagnitude.produces_row
