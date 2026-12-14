import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Rational comparisons for the finite step's quadratic and mixed curl terms. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

set_option autoImplicit false
set_option warningAsError true

/-- The native exact comparison of the two rational terms. -/
def enstrophySign (quadratic mixed : ℚ) : Ordering :=
  let a := compare quadratic 0
  let b := compare mixed 0
  if a = .eq then b
  else if b = .eq ∨ a = b then a
  else match compare (2 * quadratic ^ 2) (mixed ^ 2) with
    | .gt => a
    | .lt => b
    | .eq => .eq

private def nonnegativeQuadraticSign (quadratic mixed : ℚ) : Ordering :=
  if mixed < 0 then compare (2 * quadratic ^ 2) (mixed ^ 2)
  else if 0 < mixed then .gt
  else compare quadratic 0

private theorem enstrophySign_of_quadratic_nonnegative (quadratic mixed : ℚ) (h : 0 ≤ quadratic) :
    enstrophySign quadratic mixed = nonnegativeQuadraticSign quadratic mixed := by
  rcases eq_or_lt_of_le h with hz | hp
  · subst quadratic
    rcases lt_trichotomy mixed 0 with negative | rfl | positive
    · have squarePositive : 0 < mixed ^ 2 := sq_pos_of_ne_zero negative.ne
      have compareSquare : compare 0 (mixed ^ 2) = .lt := compare_lt_iff_lt.mpr squarePositive
      simp [enstrophySign, nonnegativeQuadraticSign, negative, compare_lt_iff_lt.mpr negative, compareSquare]
    · simp [enstrophySign, nonnegativeQuadraticSign]
    · simp [enstrophySign, nonnegativeQuadraticSign, positive, positive.not_gt,
        compare_gt_iff_gt.mpr positive]
  · have a : compare quadratic 0 = .gt := compare_gt_iff_gt.mpr hp
    rcases lt_trichotomy mixed 0 with negative | rfl | positive
    · simp only [enstrophySign, nonnegativeQuadraticSign, a, compare_lt_iff_lt.mpr negative, if_pos negative,
        reduceCtorEq, false_or, ↓reduceIte]
      cases compare (2 * quadratic ^ 2) (mixed ^ 2) <;> rfl
    · simp [enstrophySign, nonnegativeQuadraticSign, hp.ne']
    · simp [enstrophySign, nonnegativeQuadraticSign, a, positive, positive.not_gt,
        compare_gt_iff_gt.mpr positive]

theorem enstrophySign_eq_compare (quadratic mixed : ℚ) (nonnegative : 0 ≤ quadratic) :
    enstrophySign quadratic mixed = compare ((quadratic : ℝ) + (mixed : ℝ) / Real.sqrt 2) 0 := by
  rw [enstrophySign_of_quadratic_nonnegative quadratic mixed nonnegative]
  have root : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have squareRoot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have quadraticNonnegative : 0 ≤ (quadratic : ℝ) := by exact_mod_cast nonnegative
  rcases lt_trichotomy mixed 0 with negative | rfl | positive
  · rw [nonnegativeQuadraticSign, if_pos negative]
    have aNonnegative : 0 ≤ (quadratic : ℝ) * Real.sqrt 2 :=
      mul_nonneg quadraticNonnegative root.le
    have bNonnegative : 0 ≤ -(mixed : ℝ) := by exact_mod_cast neg_nonneg.mpr negative.le
    have scale : ((quadratic : ℝ) + (mixed : ℝ) / Real.sqrt 2) * Real.sqrt 2 =
        (quadratic : ℝ) * Real.sqrt 2 + (mixed : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ root.ne']
    have scaleSquare : ((quadratic : ℝ) * Real.sqrt 2) ^ 2 = (2 : ℝ) * (quadratic : ℝ) ^ 2 := by
      rw [mul_pow, squareRoot, mul_comm]
    cases h : compare (2 * quadratic ^ 2) (mixed ^ 2) with
    | lt =>
      symm
      apply compare_lt_iff_lt.mpr
      apply (mul_lt_mul_iff_of_pos_right root).mp
      rw [scale, zero_mul]
      have less : (quadratic : ℝ) * Real.sqrt 2 < -(mixed : ℝ) := by
        apply (sq_lt_sq₀ aNonnegative bNonnegative).mp
        rw [scaleSquare, neg_sq]
        exact_mod_cast compare_lt_iff_lt.mp h
      linarith
    | eq =>
      symm
      apply compare_eq_iff_eq.mpr
      have equal : (quadratic : ℝ) * Real.sqrt 2 = -(mixed : ℝ) := by
        apply (sq_eq_sq₀ aNonnegative bNonnegative).mp
        rw [scaleSquare, neg_sq]
        exact_mod_cast compare_eq_iff_eq.mp h
      exact (mul_eq_zero.mp (scale.trans (by rw [equal, neg_add_cancel]))).resolve_right root.ne'
    | gt =>
      symm
      apply compare_gt_iff_gt.mpr
      apply (mul_pos_iff_of_pos_right root).mp
      rw [scale]
      have less : -(mixed : ℝ) < (quadratic : ℝ) * Real.sqrt 2 := by
        apply (sq_lt_sq₀ bNonnegative aNonnegative).mp
        rw [scaleSquare, neg_sq]
        exact_mod_cast compare_gt_iff_gt.mp h
      linarith
  · simp only [nonnegativeQuadraticSign, lt_irrefl, ↓reduceIte, Rat.cast_zero, zero_div, add_zero]
    rcases eq_or_lt_of_le nonnegative with equal | positive
    · simp [← equal]
    · rw [compare_gt_iff_gt.mpr positive, compare_gt_iff_gt.mpr (by exact_mod_cast positive)]
  · rw [nonnegativeQuadraticSign, if_neg (not_lt_of_gt positive), if_pos positive]
    symm
    apply compare_gt_iff_gt.mpr
    exact add_pos_of_nonneg_of_pos quadraticNonnegative (div_pos (by exact_mod_cast positive) root)

end Navier.FreeSurfaceResponseCurl.Projection
