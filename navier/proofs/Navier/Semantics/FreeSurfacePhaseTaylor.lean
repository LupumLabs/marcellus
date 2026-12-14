import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Analytic error bounds for the exact integer Q48 phase kernel. -/

namespace Navier.Semantics.FreeSurfacePhaseTaylor

noncomputable section

def scale : ℝ := 281474976710656

theorem scale_pos : 0 < scale := by norm_num [scale]

def cosinePolynomial (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * z ^ (2 * j) / (Nat.factorial (2 * j) : ℝ)

def sinePolynomial (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 9,
    (-1 : ℝ) ^ j * z ^ (2 * j + 1) / (Nat.factorial (2 * j + 1) : ℝ)

theorem pi_q48_bounds :
    884279719003555 / scale < Real.pi ∧ Real.pi < 884279719003556 / scale := by
  constructor
  · exact lt_trans (by norm_num [scale]) Real.pi_gt_d20
  · exact lt_trans Real.pi_lt_d20 (by norm_num [scale])

theorem sqrt_two_q48_bounds :
    398065729532860 / scale < Real.sqrt 2 ∧
      Real.sqrt 2 < 398065729532861 / scale := by
  have nonnegative := Real.sqrt_nonneg (2 : ℝ)
  have square : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := by norm_num
  constructor <;> norm_num [scale] <;> nlinarith

private theorem cosinePolynomial_eq_taylor (z : ℝ) :
    cosinePolynomial z = taylorWithinEval Real.cos 17 (Set.Icc 0 1) 0 z := by
  rw [taylor_within_apply]
  have within (n : ℕ) :
      iteratedDerivWithin n Real.cos (Set.Icc (0 : ℝ) 1) 0 =
        iteratedDeriv n Real.cos 0 :=
    Real.iteratedDerivWithin_cos_Icc n (by norm_num) (by simp)
  simp_rw [within]
  norm_num [cosinePolynomial, Finset.sum_range_succ, Real.iteratedDeriv_add_one_cos,
    Real.iteratedDeriv_add_one_sin]
  ring

private theorem sinePolynomial_eq_taylor (z : ℝ) :
    sinePolynomial z = taylorWithinEval Real.sin 17 (Set.Icc 0 1) 0 z := by
  rw [taylor_within_apply]
  have within (n : ℕ) :
      iteratedDerivWithin n Real.sin (Set.Icc (0 : ℝ) 1) 0 =
        iteratedDeriv n Real.sin 0 :=
    Real.iteratedDerivWithin_sin_Icc n (by norm_num) (by simp)
  simp_rw [within]
  norm_num [sinePolynomial, Finset.sum_range_succ, Real.iteratedDeriv_add_one_cos,
    Real.iteratedDeriv_add_one_sin]
  ring

theorem cosinePolynomial_error_le {z : ℝ} (nonnegative : 0 ≤ z) (upper : z ≤ 1) :
    |cosinePolynomial z - Real.cos z| ≤ z ^ 18 / (Nat.factorial 17 : ℝ) := by
  have remainder := taylor_mean_remainder_bound (f := Real.cos) (a := 0) (b := 1)
    (C := 1) (x := z) (n := 17) (by norm_num) Real.contDiff_cos.contDiffOn
    ⟨nonnegative, upper⟩ (by
      intro y membership
      rw [Real.iteratedDerivWithin_cos_Icc 18 (by norm_num) membership]
      simpa only [Real.norm_eq_abs] using Real.abs_iteratedDeriv_cos_le_one 18 y)
  simpa only [Real.norm_eq_abs, sub_zero, one_mul, ← cosinePolynomial_eq_taylor,
    abs_sub_comm] using remainder

theorem sinePolynomial_error_le {z : ℝ} (nonnegative : 0 ≤ z) (upper : z ≤ 1) :
    |sinePolynomial z - Real.sin z| ≤ z ^ 18 / (Nat.factorial 17 : ℝ) := by
  have remainder := taylor_mean_remainder_bound (f := Real.sin) (a := 0) (b := 1)
    (C := 1) (x := z) (n := 17) (by norm_num) Real.contDiff_sin.contDiffOn
    ⟨nonnegative, upper⟩ (by
      intro y membership
      rw [Real.iteratedDerivWithin_sin_Icc 18 (by norm_num) membership]
      simpa only [Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one 18 y)
  simpa only [Real.norm_eq_abs, sub_zero, one_mul, ← sinePolynomial_eq_taylor,
    abs_sub_comm] using remainder

theorem abs_cosinePolynomial_sub_cos {z : ℝ} (nonnegative : 0 ≤ z) (upper : z ≤ 1) :
    |cosinePolynomial z - Real.cos z| < 1 / scale := by
  calc
    |cosinePolynomial z - Real.cos z| ≤ z ^ 18 / (Nat.factorial 17 : ℝ) :=
      cosinePolynomial_error_le nonnegative upper
    _ ≤ 1 / (Nat.factorial 17 : ℝ) := by
      gcongr
      exact pow_le_one₀ nonnegative upper
    _ < 1 / scale := by norm_num [scale]

theorem abs_sinePolynomial_sub_sin {z : ℝ} (nonnegative : 0 ≤ z) (upper : z ≤ 1) :
    |sinePolynomial z - Real.sin z| < 1 / scale := by
  calc
    |sinePolynomial z - Real.sin z| ≤ z ^ 18 / (Nat.factorial 17 : ℝ) :=
      sinePolynomial_error_le nonnegative upper
    _ ≤ 1 / (Nat.factorial 17 : ℝ) := by
      gcongr
      exact pow_le_one₀ nonnegative upper
    _ < 1 / scale := by norm_num [scale]

theorem normalization_error_lt {w f center : ℝ}
    (approximation : |w - f| < (105 / 4 : ℝ) / scale)
    (rounding : |center - (398065729532860 / scale) * w| < 1 / scale)
    (bounded : |f| ≤ 1) :
    |center - Real.sqrt 2 * f| < (331 / 8 : ℝ) / scale := by
  have coefficient_nonnegative : 0 ≤ (398065729532860 : ℝ) / scale := by norm_num [scale]
  have coefficient_upper : (398065729532860 : ℝ) / scale < 3 / 2 := by norm_num [scale]
  have coefficient_error : |(398065729532860 : ℝ) / scale - Real.sqrt 2| < 1 / scale := by
    rw [abs_of_neg (sub_neg.mpr sqrt_two_q48_bounds.1)]
    have upper := sqrt_two_q48_bounds.2
    norm_num [scale] at upper ⊢
    linarith
  have approximation_error :
      |((398065729532860 : ℝ) / scale) * (w - f)| < (315 / 8 : ℝ) / scale := by
    rw [abs_mul, abs_of_nonneg coefficient_nonnegative]
    calc
      ((398065729532860 : ℝ) / scale) * |w - f| ≤ (3 / 2 : ℝ) * |w - f| :=
        mul_le_mul_of_nonneg_right coefficient_upper.le (abs_nonneg _)
      _ < (3 / 2 : ℝ) * ((105 / 4 : ℝ) / scale) :=
        mul_lt_mul_of_pos_left approximation (by norm_num)
      _ = (315 / 8 : ℝ) / scale := by ring
  have normalization_error :
      |((398065729532860 : ℝ) / scale - Real.sqrt 2) * f| < 1 / scale := by
    rw [abs_mul]
    calc
      |(398065729532860 : ℝ) / scale - Real.sqrt 2| * |f| ≤
          |(398065729532860 : ℝ) / scale - Real.sqrt 2| * 1 :=
        mul_le_mul_of_nonneg_left bounded (abs_nonneg _)
      _ = |(398065729532860 : ℝ) / scale - Real.sqrt 2| := mul_one _
      _ < 1 / scale := coefficient_error
  have decomposition : center - Real.sqrt 2 * f =
      (center - (398065729532860 / scale) * w) +
        (398065729532860 / scale) * (w - f) +
          (398065729532860 / scale - Real.sqrt 2) * f := by ring
  rw [decomposition]
  calc
    _ ≤ |center - (398065729532860 / scale) * w| +
        |(398065729532860 / scale) * (w - f)| +
          |(398065729532860 / scale - Real.sqrt 2) * f| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < 1 / scale + (315 / 8 : ℝ) / scale + 1 / scale :=
      add_lt_add (add_lt_add rounding approximation_error) normalization_error
    _ = (331 / 8 : ℝ) / scale := by ring

theorem normalization_budget {w f center : ℝ}
    (approximation : |w - f| < (105 / 4 : ℝ) / scale)
    (rounding : |center - (398065729532860 / scale) * w| < 1 / scale)
    (bounded : |f| ≤ 1) :
    |center - Real.sqrt 2 * f| < 64 / scale :=
  (normalization_error_lt approximation rounding bounded).trans (by norm_num [scale])

end

end Navier.Semantics.FreeSurfacePhaseTaylor
