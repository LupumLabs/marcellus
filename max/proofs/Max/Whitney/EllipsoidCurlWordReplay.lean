import Max.Generated.EllipsoidCurlSource
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Successful operations in the extracted rational kernel have exact rational semantics. -/

namespace Max.EllipsoidCurlWordReplay

open Aeneas Aeneas.Std Result WP
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel

set_option autoImplicit false

def Valid (word : Rational) : Prop := 0 < word.denominator.val

def value (word : Rational) : ℚ := (word.numerator.val : ℚ) / (word.denominator.val : ℚ)

private theorem checked_mul_value {a b c : I128} (run : I128.checked_mul a b = some c) :
    c.val = a.val * b.val := by
  have spec := I128.checked_mul_bv_spec a b
  change core.num.checked_mul_IScalar a b = some c at run
  rw [run] at spec
  exact spec.2.2.1

private theorem checked_add_value {a b c : I128} (run : I128.checked_add a b = some c) :
    c.val = a.val + b.val := by
  have spec := I128.checked_add_bv_spec a b
  change core.num.checked_add_IScalar a b = some c at run
  rw [run] at spec
  exact spec.2.2.1

private theorem checked_sub_value {a b c : I128} (run : I128.checked_sub a b = some c) :
    c.val = a.val - b.val := by
  have spec := I128.checked_sub_bv_spec a b
  change core.num.checked_sub_IScalar a b = some c at run
  rw [run] at spec
  exact spec.2.2.1

theorem scale_words_sound {word out : Rational} {factor : I128}
    (run : scale_words word factor = ok (some out)) :
    Valid out ∧ value out = value word := by
  by_cases wordBad : word.denominator ≤ 0#i128
  · simp [scale_words, wordBad] at run
  by_cases factorBad : factor ≤ 0#i128
  · simp [scale_words, wordBad, factorBad] at run
  cases hn : I128.checked_mul word.numerator factor with
  | none => simp [scale_words, wordBad, factorBad, lift, hn] at run
  | some numerator =>
    cases hd : I128.checked_mul word.denominator factor with
    | none => simp [scale_words, wordBad, factorBad, lift, hn, hd] at run
    | some denominator =>
      simp only [scale_words, wordBad, factorBad, if_false, lift, hn, hd, bind_tc_ok] at run
      cases run
      have hp : 0 < word.denominator.val := lt_of_not_ge wordBad
      have hf : 0 < factor.val := lt_of_not_ge factorBad
      refine ⟨?_, ?_⟩
      · change 0 < denominator.val
        rw [checked_mul_value hd]
        exact mul_pos hp hf
      · change (numerator.val : ℚ) / (denominator.val : ℚ) = value word
        rw [checked_mul_value hn, checked_mul_value hd]
        simp only [value, Int.cast_mul]
        exact mul_div_mul_right _ _ (by exact_mod_cast hf.ne')

theorem multiply_words_sound {left right out : Rational}
    (run : multiply_words left right = ok (some out)) :
    Valid out ∧ value out = value left * value right := by
  by_cases leftBad : left.denominator ≤ 0#i128
  · simp [multiply_words, leftBad] at run
  by_cases rightBad : right.denominator ≤ 0#i128
  · simp [multiply_words, leftBad, rightBad] at run
  cases hn : I128.checked_mul left.numerator right.numerator with
  | none => simp [multiply_words, leftBad, rightBad, lift, hn] at run
  | some numerator =>
    cases hd : I128.checked_mul left.denominator right.denominator with
    | none => simp [multiply_words, leftBad, rightBad, lift, hn, hd] at run
    | some denominator =>
      simp only [multiply_words, leftBad, rightBad, if_false, lift, hn, hd, bind_tc_ok] at run
      cases run
      refine ⟨?_, ?_⟩
      · change 0 < denominator.val
        rw [checked_mul_value hd]
        exact mul_pos (lt_of_not_ge leftBad) (lt_of_not_ge rightBad)
      · change (numerator.val : ℚ) / (denominator.val : ℚ) = value left * value right
        rw [checked_mul_value hn, checked_mul_value hd]
        simp only [value, Int.cast_mul, div_mul_div_comm]

theorem combine_words_sound {left right out : Rational} {subtract : Bool}
    (run : combine_words left right subtract = ok (some out)) :
    Valid out ∧ value out =
      if subtract then value left - value right else value left + value right := by
  by_cases leftBad : left.denominator ≤ 0#i128
  · simp [combine_words, leftBad] at run
  by_cases aligned : left.denominator = right.denominator
  · have hp : Valid left := lt_of_not_ge leftBad
    cases subtract
    · cases hn : I128.checked_add left.numerator right.numerator with
      | none => simp [combine_words, leftBad, ← aligned, hn] at run
      | some numerator =>
        simp [combine_words, leftBad, ← aligned, hn] at run
        subst out
        refine ⟨hp, ?_⟩
        simp only [Bool.false_eq_true, if_false, value, checked_add_value hn, Int.cast_add,
          ← aligned, add_div]
    · cases hn : I128.checked_sub left.numerator right.numerator with
      | none => simp [combine_words, leftBad, ← aligned, hn] at run
      | some numerator =>
        simp [combine_words, leftBad, ← aligned, hn] at run
        subst out
        refine ⟨hp, ?_⟩
        simp only [if_true, value, checked_sub_value hn, Int.cast_sub, ← aligned, sub_div]
  · simp [combine_words, leftBad, aligned] at run

theorem reduce_words_sound {word out : Rational} {factor : I128}
    (run : reduce_words word factor = ok (some out)) :
    Valid out ∧ value out = value word := by
  by_cases wordBad : word.denominator ≤ 0#i128
  · simp [reduce_words, wordBad] at run
  by_cases factorBad : factor ≤ 0#i128
  · simp [reduce_words, wordBad, factorBad] at run
  have hp : 0 < word.denominator.val := lt_of_not_ge wordBad
  have hf : 0 < factor.val := lt_of_not_ge factorBad
  obtain ⟨rn, hnr, rnv⟩ := spec_imp_exists (I128.rem_spec word.numerator hf.ne')
  obtain ⟨rd, hdr, rdv⟩ := spec_imp_exists (I128.rem_spec word.denominator hf.ne')
  by_cases hn : rn = 0#i128
  · by_cases hd : rd = 0#i128
    · obtain ⟨n, hnq, nv⟩ := spec_imp_exists
        (I128.div_spec (x := word.numerator) hf.ne' (by omega))
      obtain ⟨d, hdq, dv⟩ := spec_imp_exists
        (I128.div_spec (x := word.denominator) hf.ne' (by omega))
      simp [reduce_words, wordBad, factorBad, hnr, hdr, hn, hd, hnq, hdq] at run
      subst out
      have num : n.val * factor.val = word.numerator.val := by
        rw [nv]
        apply Int.tdiv_mul_cancel_of_dvd
        rw [Int.dvd_iff_tmod_eq_zero, ← rnv, hn]
        rfl
      have den : d.val * factor.val = word.denominator.val := by
        rw [dv]
        apply Int.tdiv_mul_cancel_of_dvd
        rw [Int.dvd_iff_tmod_eq_zero, ← rdv, hd]
        rfl
      have hdp : 0 < d.val := by
        by_contra! no
        exact (not_le_of_gt hp) (den ▸ mul_nonpos_of_nonpos_of_nonneg no hf.le)
      refine ⟨hdp, ?_⟩
      change (n.val : ℚ) / (d.val : ℚ) = value word
      simp only [value, ← num, ← den, Int.cast_mul]
      exact (mul_div_mul_right _ _ (by exact_mod_cast hf.ne')).symm
    · have nonzero : rd.val ≠ 0 := by simpa [IScalar.eq_equiv] using hd
      simp [reduce_words, wordBad, factorBad, hnr, hdr, hn, nonzero] at run
  · have nonzero : rn.val ≠ 0 := by simpa [IScalar.eq_equiv] using hn
    simp [reduce_words, wordBad, factorBad, hnr, nonzero] at run

def ComparisonHolds (order : Ordering) (left right : ℚ) : Prop :=
  match order with
  | .lt => left < right
  | .eq => left = right
  | .gt => right < left

theorem compare_words_sound {left right : Rational} {order : Ordering}
    (run : compare_words left right = ok (some order)) :
    ComparisonHolds order (value left) (value right) := by
  by_cases leftBad : left.denominator ≤ 0#i128
  · simp [compare_words, leftBad] at run
  by_cases aligned : left.denominator = right.denominator
  · have positive : 0 < (left.denominator.val : ℚ) := by exact_mod_cast
      (show 0 < left.denominator.val from lt_of_not_ge leftBad)
    by_cases smaller : left.numerator < right.numerator
    · simp [compare_words, leftBad, ← aligned, smaller] at run
      subst order
      simp only [ComparisonHolds, value, ← aligned, div_lt_div_iff_of_pos_right positive]
      exact_mod_cast (show left.numerator.val < right.numerator.val from smaller)
    · by_cases greater : right.numerator < left.numerator
      · simp [compare_words, leftBad, ← aligned, smaller, greater] at run
        subst order
        simp only [ComparisonHolds, value, ← aligned, div_lt_div_iff_of_pos_right positive]
        exact_mod_cast (show right.numerator.val < left.numerator.val from greater)
      · simp [compare_words, leftBad, ← aligned, smaller, greater] at run
        subst order
        have equal := le_antisymm (le_of_not_gt greater) (le_of_not_gt smaller)
        simp only [ComparisonHolds, value, ← aligned, equal]
  · simp [compare_words, leftBad, aligned] at run

end Max.EllipsoidCurlWordReplay
