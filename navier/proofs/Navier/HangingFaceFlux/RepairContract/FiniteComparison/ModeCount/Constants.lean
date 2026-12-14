import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arithmetic only: exact evaluation of the universal constants in `n` and `s`, with no forms.
The count constant `235 n / s` uses the dimension branch for `s ≤ 11` and the integer margin
`3 (187 · 121)² - (272 · 144)² = 1811163` for `s ≥ 12`; the trace constant `357 n / s` splits at
`s ≤ 17`. The statements about forms are in `ModeCount.Detector`: the count bound holds for
every pair on a finite-dimensional space whose dimension bound and threshold family are supplied
as premises, and the trace bound needs in addition coordinates in which the reference is the
Euclidean sum of squares and the base is diagonal with nonnegative weights. Instantiating those
premises for the physical five-cell pair needs the order-`k` assembly, which the repository does
not have. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount

noncomputable section

/-- Arithmetic: the degree ratio `a = n² / ((n - 1)(s - 1))`. -/
def degreeRatio (n s : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / (((n : ℝ) - 1) * ((s : ℝ) - 1))

/-- Arithmetic: the threshold-family codimension bound `48 + 136 a / √δ`. -/
def thresholdBound (n s : ℕ) (δ : ℝ) : ℝ :=
  48 + 136 * degreeRatio n s / Real.sqrt δ

/-- Arithmetic: the reduced dimension `21 n - 31` as a real number. -/
def reducedDim (n : ℕ) : ℝ :=
  21 * (n : ℝ) - 31

/-- Arithmetic: the integer margin of the count constant. -/
theorem count_margin : 3 * (187 * 121 : ℤ) ^ 2 - (272 * 144) ^ 2 = 1811163 := by
  norm_num

/-- Arithmetic: the integer margin of the trace constant. -/
theorem trace_margin : (357 * 17 ^ 2 : ℤ) - 48 * 17 ^ 2 - 272 * 18 ^ 2 = 1173 := by
  norm_num

/-- Arithmetic: at `δ = 3/4` the threshold bound is `48 + 272 a / √3`. -/
theorem thresholdBound_three_quarters (n s : ℕ) :
    thresholdBound n s (3 / 4) = 48 + 272 * degreeRatio n s / Real.sqrt 3 := by
  have h : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [thresholdBound, h]
  field_simp
  ring

private theorem ratio_mul_le {n s : ℕ} {m : ℝ} (hm : 2 ≤ m) (hs : m ≤ s) (hsn : s ≤ n) :
    degreeRatio n s * s ≤ (m / (m - 1)) ^ 2 * n := by
  have hn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  have hs1 : (0 : ℝ) < s - 1 := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  rw [degreeRatio, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hn1 hs1), div_pow,
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm1 2)]
  have hns : (m - 1) * (n : ℝ) ≤ m * (n - 1) := by nlinarith
  have hss : (m - 1) * (s : ℝ) ≤ m * (s - 1) := by nlinarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hprod : ((m - 1) * (n : ℝ)) * ((m - 1) * s) ≤ (m * (n - 1)) * (m * (s - 1)) :=
    mul_le_mul hns hss (by nlinarith) (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hprod hn0]

/-- Arithmetic: for `12 ≤ s ≤ n`, `48 + 272 a / √3 ≤ 235 n / s`. -/
theorem count_bound_arith_large {n s : ℕ} (hs : 12 ≤ s) (hsn : s ≤ n) :
    48 + 272 * degreeRatio n s / Real.sqrt 3 ≤ 235 * n / s := by
  have hs' : (12 : ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  have hq : degreeRatio n s * s ≤ 144 / 121 * n := by
    have h := ratio_mul_le (m := 12) (by norm_num) hs' hsn
    norm_num at h
    linarith
  have h3 : (39168 / 22627 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  have hn0 : (0 : ℝ) ≤ 187 * n := by positivity
  have hroot : 187 * n * (39168 / 22627) ≤ 187 * n * Real.sqrt 3 :=
    mul_le_mul_of_nonneg_left h3.le hn0
  have h2 : 272 * degreeRatio n s / Real.sqrt 3 * s ≤ 187 * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsqrt]
    linarith
  rw [le_div_iff₀ (by linarith), add_mul]
  linarith

/-- Arithmetic: for `0 < s ≤ 11`, `21 n - 31 ≤ 235 n / s`. -/
theorem count_bound_arith_small {n s : ℕ} (hs : 0 < s) (hs11 : s ≤ 11) :
    reducedDim n ≤ 235 * n / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hs11' : (s : ℝ) ≤ 11 := by exact_mod_cast hs11
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [reducedDim, le_div_iff₀ hs']
  nlinarith

/-- Arithmetic: `min (21 n - 31) (48 + 272 a / √3) ≤ 235 n / s` for `2 ≤ s ≤ n`. -/
theorem count_bound_arith_235 {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    min (reducedDim n) (48 + 272 * degreeRatio n s / Real.sqrt 3) ≤ 235 * n / s := by
  rcases le_or_gt s 11 with h | h
  · exact (min_le_left _ _).trans (count_bound_arith_small (by omega) h)
  · exact (min_le_right _ _).trans (count_bound_arith_large (by omega) hsn)

/-- Arithmetic: the same constant for the threshold bound at `δ = 3/4`. -/
theorem count_bound_arith_235_threshold {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    min (reducedDim n) (thresholdBound n s (3 / 4)) ≤ 235 * n / s := by
  rw [thresholdBound_three_quarters]
  exact count_bound_arith_235 hs hsn

/-- Arithmetic: `min (21 n - 31) (48 + 272 a) ≤ 357 n / s` for `2 ≤ s ≤ n`. -/
theorem trace_bound_arith_357 {n s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    min (reducedDim n) (48 + 272 * degreeRatio n s) ≤ 357 * n / s := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
  rcases le_or_gt s 17 with h | h
  · refine (min_le_left _ _).trans ?_
    have h' : (s : ℝ) ≤ 17 := by exact_mod_cast h
    rw [reducedDim, le_div_iff₀ (by linarith)]
    nlinarith
  · refine (min_le_right _ _).trans ?_
    have h18 : (18 : ℝ) ≤ s := by exact_mod_cast h
    have hq := ratio_mul_le (m := 18) (by norm_num) h18 hsn
    norm_num at hq
    rw [le_div_iff₀ (by linarith), add_mul]
    nlinarith

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ModeCount
