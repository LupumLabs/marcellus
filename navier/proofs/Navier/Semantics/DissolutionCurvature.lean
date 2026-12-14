import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Rate curvature on positive stocks with nonnegative undersaturation. -/

namespace Navier.Semantics.DissolutionCurvature

noncomputable section

def rate (K saturation : ℝ) (stock concentration : ℝ → ℝ) (t : ℝ) : ℝ :=
  K * stock t ^ (1 / 3 : ℝ) * (saturation - concentration t)

def first (K saturation : ℝ) (stock concentration rho c' : ℝ → ℝ) (t : ℝ) : ℝ :=
  K * (-(1 / 3 : ℝ) * stock t ^ (-(2 / 3) : ℝ) * rho t * (saturation - concentration t) -
    stock t ^ (1 / 3 : ℝ) * c' t)

def second (K saturation : ℝ) (stock concentration rho rho' c' c'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  K * (-(2 / 9 : ℝ) * stock t ^ (-(5 / 3) : ℝ) * (rho t) ^ 2 *
      (saturation - concentration t) -
    (1 / 3 : ℝ) * stock t ^ (-(2 / 3) : ℝ) * rho' t * (saturation - concentration t) +
    (2 / 3 : ℝ) * stock t ^ (-(2 / 3) : ℝ) * rho t * c' t -
    stock t ^ (1 / 3 : ℝ) * c'' t)

theorem derivative {stock concentration rho : ℝ → ℝ} {t cp : ℝ}
    (K saturation : ℝ) (positive : 0 < stock t)
    (ds : HasDerivAt stock (-rho t) t) (dc : HasDerivAt concentration cp t) :
    HasDerivAt (rate K saturation stock concentration)
      (first K saturation stock concentration rho (fun _ => cp) t) t := by
  have root := ds.rpow_const (p := (1 / 3 : ℝ)) (Or.inl positive.ne')
  convert! (root.const_mul K).mul (dc.const_sub saturation) using 1
  norm_num [first]
  ring

theorem derivative_second {stock concentration rho rho' c' c'' : ℝ → ℝ} {t : ℝ}
    (K saturation : ℝ) (positive : 0 < stock t)
    (ds : HasDerivAt stock (-rho t) t) (dc : HasDerivAt concentration (c' t) t)
    (dr : HasDerivAt rho (rho' t) t) (dcc : HasDerivAt c' (c'' t) t) :
    HasDerivAt (first K saturation stock concentration rho c')
      (second K saturation stock concentration rho rho' c' c'' t) t := by
  have inverse := ds.rpow_const (p := (-(2 / 3) : ℝ)) (Or.inl positive.ne')
  have root := ds.rpow_const (p := (1 / 3 : ℝ)) (Or.inl positive.ne')
  have derivative := ((((inverse.const_mul (-(1 / 3 : ℝ))).mul dr).mul
    (dc.const_sub saturation)).sub (root.mul dcc)).const_mul K
  convert! derivative using 1
  norm_num [second, Pi.mul_apply]
  ring_nf
  simp

/-- The normalized undersaturation lies in `[0,1]`; all other bounds retain physical units. -/
theorem second_bound {stock concentration rho rho' c' c'' : ℝ → ℝ} {t K saturation : ℝ}
    {floor upper R R' C' C'' : ℝ}
    (coefficient : 0 ≤ K) (positive : 0 < floor)
    (stock_bound : floor ≤ stock t ∧ stock t ≤ upper)
    (gap : 0 ≤ saturation - concentration t ∧ saturation - concentration t ≤ 1)
    (rho_bound : |rho t| ≤ R) (slope_bound : |rho' t| ≤ R')
    (first_bound : |c' t| ≤ C') (second_bound : |c'' t| ≤ C'') :
    |second K saturation stock concentration rho rho' c' c'' t| ≤
      K * ((2 / 9 : ℝ) * floor ^ (-(5 / 3) : ℝ) * R ^ 2 +
        (1 / 3 : ℝ) * floor ^ (-(2 / 3) : ℝ) * R' +
        (2 / 3 : ℝ) * floor ^ (-(2 / 3) : ℝ) * R * C' +
        upper ^ (1 / 3 : ℝ) * C'') := by
  have s_positive := positive.trans_le stock_bound.1
  have upper_positive := s_positive.trans_le stock_bound.2
  have R_nonneg := (abs_nonneg _).trans rho_bound
  have R'_nonneg := (abs_nonneg _).trans slope_bound
  have C'_nonneg := (abs_nonneg _).trans first_bound
  have C''_nonneg := (abs_nonneg _).trans second_bound
  have fifth := Real.rpow_le_rpow_of_nonpos positive stock_bound.1 (by norm_num : (-(5 / 3) : ℝ) ≤ 0)
  have two := Real.rpow_le_rpow_of_nonpos positive stock_bound.1 (by norm_num : (-(2 / 3) : ℝ) ≤ 0)
  have root := Real.rpow_le_rpow s_positive.le stock_bound.2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have square : (rho t) ^ 2 ≤ R ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (rho t)) rho_bound 2
  have a : |-(2 / 9 : ℝ) * stock t ^ (-(5 / 3) : ℝ) * (rho t) ^ 2 *
      (saturation - concentration t)| ≤ (2 / 9 : ℝ) * floor ^ (-(5 / 3) : ℝ) * R ^ 2 := by
    simp only [abs_mul, abs_pow, sq_abs, abs_of_nonneg gap.1,
      abs_of_nonneg (Real.rpow_nonneg s_positive.le _)]
    norm_num
    exact (mul_le_of_le_one_right (by positivity) gap.2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left fifth (by norm_num)) square (sq_nonneg _) (by positivity))
  have b : |(1 / 3 : ℝ) * stock t ^ (-(2 / 3) : ℝ) * rho' t *
      (saturation - concentration t)| ≤ (1 / 3 : ℝ) * floor ^ (-(2 / 3) : ℝ) * R' := by
    rw [abs_mul, abs_of_nonneg gap.1, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg s_positive.le _)]
    norm_num
    exact (mul_le_of_le_one_right (by positivity) gap.2).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left two (by norm_num)) slope_bound (abs_nonneg _) (by positivity))
  have c : |(2 / 3 : ℝ) * stock t ^ (-(2 / 3) : ℝ) * rho t * c' t| ≤
      (2 / 3 : ℝ) * floor ^ (-(2 / 3) : ℝ) * R * C' := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg s_positive.le _)]
    norm_num
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left two (by norm_num)) rho_bound (abs_nonneg _) (by positivity))
      first_bound (abs_nonneg _) (by positivity)
  have d : |stock t ^ (1 / 3 : ℝ) * c'' t| ≤ upper ^ (1 / 3 : ℝ) * C'' := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg s_positive.le _)]
    exact mul_le_mul root second_bound (abs_nonneg _) (by positivity)
  unfold second
  rw [abs_mul, abs_of_nonneg coefficient]
  apply mul_le_mul_of_nonneg_left _ coefficient
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add a b)) c)) d))

end
end Navier.Semantics.DissolutionCurvature

/-- info: 'Navier.Semantics.DissolutionCurvature.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionCurvature.derivative

/-- info: 'Navier.Semantics.DissolutionCurvature.derivative_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionCurvature.derivative_second

/-- info: 'Navier.Semantics.DissolutionCurvature.second_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.DissolutionCurvature.second_bound
