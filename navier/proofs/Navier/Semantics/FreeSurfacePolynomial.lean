import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Navier.Semantics.FreeSurfaceVertical
import Mathlib.Tactic

/-! Exact denotation of the four stored Q48 words for powers two through five.

The words are parameters here. The source bridge must obtain them from the
generated chart accessor; this module does not assert source correspondence.
-/

namespace Navier.Semantics.FreeSurfacePolynomial

open Polynomial Finset MeasureTheory

noncomputable section

abbrev Words := Fin 4 → ℤ

def storedPolynomial (words : Words) : Polynomial ℚ :=
  ∑ i, monomial (i.val + 2) ((words i : ℚ) / 2 ^ 48)

def realPolynomial (words : Words) : Polynomial ℝ :=
  (storedPolynomial words).map (algebraMap ℚ ℝ)

def value (words : Words) (y : ℝ) : ℝ := (realPolynomial words).eval y

def slope (words : Words) (y : ℝ) : ℝ := (realPolynomial words).derivative.eval y

def curvature (words : Words) (y : ℝ) : ℝ :=
  (realPolynomial words).derivative.derivative.eval y

theorem value_hasDerivAt (words : Words) (y : ℝ) :
    HasDerivAt (value words) (slope words y) y :=
  (realPolynomial words).hasDerivAt y

theorem slope_hasDerivAt (words : Words) (y : ℝ) :
    HasDerivAt (slope words) (curvature words y) y :=
  (realPolynomial words).derivative.hasDerivAt y

theorem bottom_value (words : Words) : value words 0 = 0 := by
  simp [value, realPolynomial, storedPolynomial]

theorem bottom_slope (words : Words) : slope words 0 = 0 := by
  simp [slope, realPolynomial, storedPolynomial]

def cubicWords : Words := ![59939059067282, -26107962246151, 0, 0]

def quinticWords : Words :=
  ![64193253237371, -37439189723354, 9968134676579, -2863337990938]

/-- The integral of a rational polynomial on the entire unit interval. -/
def moment (p : Polynomial ℚ) : ℚ := p.sum fun n a => a / (n + 1)

theorem moment_add (p q : Polynomial ℚ) : moment (p + q) = moment p + moment q := by
  exact Polynomial.sum_add_index p q _ (by simp) (by intros; simp [add_div])

theorem integral_eval (p : Polynomial ℚ) :
    (∫ y in (0 : ℝ)..1, (p.map (algebraMap ℚ ℝ)).eval y) = (moment p : ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.map_add, Polynomial.eval_add, moment_add, Rat.cast_add]
      rw [intervalIntegral.integral_add, hp, hq]
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  | monomial n a =>
      simp [moment, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]

def beta (words : Words) : ℚ := (storedPolynomial words).eval 1

def massSquare (words : Words) : ℚ :=
  moment (storedPolynomial words ^ 2 + (storedPolynomial words).derivative ^ 2)

def formSquare (words : Words) : ℚ :=
  moment (4 * (storedPolynomial words).derivative ^ 2 +
    ((storedPolynomial words).derivative.derivative + storedPolynomial words) ^ 2)

/-- Rational endpoints used with Mathlib's proved twenty-digit exponential bound. -/
def expOneUpper : ℚ := 363916618873 / 133877442384 + 1 / 10 ^ 20

def expOneLower : ℚ := 363916618873 / 133877442384 - 1 / 10 ^ 20

def rationalMobility (x : ℚ) : ℚ :=
  (x ^ 2 - 4 * x - 1) / (2 * (x ^ 2 + 6 * x + 1))

def mobilityUpper : ℚ := rationalMobility (expOneUpper ^ 2)

def mobilityLower : ℚ := rationalMobility (expOneLower ^ 2)

def cubicStaticCap : ℚ := 2795546015273 / 2 ^ 48

def quinticStaticCap : ℚ := 19524317753 / 2 ^ 48

theorem beta_value (words : Words) : value words 1 = (beta words : ℝ) := by
  simp [value, realPolynomial, beta, Polynomial.eval_map]

theorem massSquare_integral (words : Words) :
    (∫ y in (0 : ℝ)..1, value words y ^ 2 + slope words y ^ 2) =
      (massSquare words : ℝ) := by
  convert integral_eval (storedPolynomial words ^ 2 +
    (storedPolynomial words).derivative ^ 2) using 1 <;>
    simp [value, slope, realPolynomial, massSquare, Polynomial.derivative_map]

theorem formSquare_integral (words : Words) :
    (∫ y in (0 : ℝ)..1, 4 * slope words y ^ 2 +
      (curvature words y + value words y) ^ 2) = (formSquare words : ℝ) := by
  convert integral_eval (4 * (storedPolynomial words).derivative ^ 2 +
    ((storedPolynomial words).derivative.derivative + storedPolynomial words) ^ 2) using 1 <;>
    simp [value, slope, curvature, realPolynomial, formSquare, Polynomial.derivative_map]

theorem cubic_beta : beta cubicWords = 33831096821131 / 281474976710656 := by
  norm_num [beta, storedPolynomial, cubicWords, Fin.sum_univ_succ]

theorem quintic_beta : beta quinticWords = 33858860199658 / 281474976710656 := by
  norm_num [beta, storedPolynomial, quinticWords, Fin.sum_univ_succ]

private theorem smooth_eval (p : Polynomial ℝ) : ContDiff ℝ 1 (fun y => p.eval y) := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) 1

/-- The actual polynomial is inserted into the full clamped continuum carrier. -/
def profile (words : Words) : FreeSurfaceVertical.Profile where
  value := value words
  slope := slope words
  second := curvature words
  value_ac := (smooth_eval (realPolynomial words)).contDiffOn.absolutelyContinuousOnInterval
  slope_ac := (smooth_eval (realPolynomial words).derivative).contDiffOn.absolutelyContinuousOnInterval
  value_derivative := Filter.Eventually.of_forall (value_hasDerivAt words)
  slope_derivative := Filter.Eventually.of_forall (slope_hasDerivAt words)
  value_memLp := FreeSurfaceVertical.continuous_memLp (smooth_eval _).continuous
  slope_memLp := FreeSurfaceVertical.continuous_memLp (smooth_eval _).continuous
  second_memLp := FreeSurfaceVertical.continuous_memLp (smooth_eval _).continuous
  bottom_value := bottom_value words
  bottom_slope := bottom_slope words

theorem profile_top (words : Words) : (profile words).top = (beta words : ℝ) :=
  beta_value words

theorem profile_formSquare (words : Words) :
    (profile words).form (profile words) = (formSquare words : ℝ) := by
  rw [FreeSurfaceVertical.Profile.form_integral, ← formSquare_integral]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
  · simp only [profile, pow_two]
  all_goals exact Continuous.intervalIntegrable (by dsimp [value, slope, curvature]; fun_prop) _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cubic_scalar_defect_cap :
    (120290840592 / 1000000000000 : ℚ) - 2 * beta cubicWords + formSquare cubicWords
      ≤ (1 / 100 : ℚ) ^ 2 := by
  norm_num [beta, formSquare, storedPolynomial, cubicWords, Fin.sum_univ_succ]
  rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem quintic_scalar_defect_cap :
    (120290840592 / 1000000000000 : ℚ) - 2 * beta quinticWords + formSquare quinticWords
      ≤ (7 / 100000 : ℚ) ^ 2 := by
  norm_num [beta, formSquare, storedPolynomial, quinticWords, Fin.sum_univ_succ]
  rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cubic_q48_scalar_defect_cap :
    mobilityUpper - 2 * beta cubicWords + formSquare cubicWords ≤ cubicStaticCap ^ 2 := by
  norm_num [mobilityUpper, rationalMobility, expOneUpper, cubicStaticCap,
    beta, formSquare, storedPolynomial, cubicWords, Fin.sum_univ_succ]
  rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem quintic_q48_scalar_defect_cap :
    mobilityUpper - 2 * beta quinticWords + formSquare quinticWords ≤ quinticStaticCap ^ 2 := by
  norm_num [mobilityUpper, rationalMobility, expOneUpper, quinticStaticCap,
    beta, formSquare, storedPolynomial, quinticWords, Fin.sum_univ_succ]
  rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

end
end Navier.Semantics.FreeSurfacePolynomial
