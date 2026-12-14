import Max.Arithmetic.DyadicJetCornerValuation
import Mathlib.RingTheory.PowerSeries.Binomial

/-!. Formal binomial factors at t = 64/9 + X. -/

namespace Max.Arithmetic.DyadicJetBinomial

open PowerSeries DyadicJetCornerValuation
open DyadicJetVandermonde (weight)

set_option autoImplicit false

noncomputable section

private def series (a r : ℚ) : PowerSeries ℚ :=
  rescale a⁻¹ (binomialSeries ℚ r)

def f₀ (k : ℕ) : PowerSeries ℚ :=
  C (9/80 * (64/9 : ℚ)⁻¹ ^ k) * series (64/9) (-(k + 1/2))

def perturb (r : ℚ) : PowerSeries ℚ := series (64/9+4) r

def F (k : ℕ) : PowerSeries ℚ := perturb (-(1/2)) * f₀ k

def t : PowerSeries ℚ := C (64/9 : ℚ) + X

private lemma series_add (a r s : ℚ) :
    series a r * series a s = series a (r+s) := by
  rw [series, series, series, binomialSeries_add, map_mul]

private lemma series_nat (a : ℚ) (ha : a ≠ 0) (k : ℕ) :
    (C a + X)^k = C (a^k) * series a k := by
  rw [series, binomialSeries_nat, map_pow, map_pow, ← mul_pow, map_add, map_one, rescale_X,
    mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]

private lemma linear (a : ℚ) (ha : a ≠ 0) :
    C a + X = C a * series a 1 := by simpa using series_nat a ha 1

private lemma choose_neg (r : ℚ) (m : ℕ) :
    Ring.choose (-r) m = (-1 : ℚ)^m * weight r m := by
  have hw : Ring.multichoose r m = weight r m := by
    rw [weight, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_comm,
      ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
  rw [Ring.choose_neg', hw, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma series_coeff (a r : ℚ) (m : ℕ) :
    coeff m (series a (-r)) = (-a⁻¹)^m * weight r m := by
  rw [series, coeff_rescale, binomialSeries_coeff, smul_eq_mul, mul_one, choose_neg,
    ← mul_assoc, ← mul_pow, mul_neg_one]

theorem coeff_f₀ (k m : ℕ) : coeff m (f₀ k) = base k m := by
  rw [f₀, coeff_C_mul, series_coeff, ← mul_assoc]
  rfl

theorem perturb_zero (r : ℚ) : coeff 0 (perturb r) = 1 := by
  simp [perturb, series, coeff_rescale]

private lemma t_add_four : t+4 = C (64/9+4 : ℚ) + X := by
  rw [t, map_add, map_ofNat]
  ring

theorem other (k : ℕ) :
    (t+4)*F k = C (64/9+4 : ℚ) * (perturb (1/2) * f₀ k) := by
  rw [t_add_four, linear _ (by norm_num), F, perturb, perturb, mul_assoc, ← mul_assoc
    (series _ 1), series_add, show (1 : ℚ) + -(1/2) = 1/2 by norm_num]

private lemma strip (k : ℕ) :
    t^k * F k = C (9/80 : ℚ) * series (64/9) (-(1/2)) * perturb (-(1/2)) := by
  have hc : (64/9 : ℚ) ≠ 0 := by norm_num
  rw [t, series_nat _ hc, F, f₀]
  calc
    _ = C ((64/9 : ℚ)^k) * C (9/80 * (64/9 : ℚ)⁻¹ ^ k) *
        (series (64/9) k * series (64/9) (-(k + 1/2))) * perturb (-(1/2)) := by ring
    _ = _ := by
      rw [series_add, show (k : ℚ) + -(k + 1/2) = -(1/2) by ring,
        ← map_mul, mul_left_comm ((64/9 : ℚ)^k), ← mul_pow, mul_inv_cancel₀ hc, one_pow,
        mul_one]

private lemma square_cancel (a : ℚ) (ha : a ≠ 0) :
    series a (-(1/2)) ^ 2 * (C a + X) = C a := by
  rw [linear a ha, sq, mul_left_comm, series_add, series_add,
    show (-(1/2) : ℚ) + -(1/2) + 1 = 0 by norm_num]
  simp [series]

/-- The square root with positive constant coefficient. -/
theorem branch (k : ℕ) : (t^k * F k)^2 * t * (t+4) = 1 := by
  rw [strip, t_add_four, perturb, t]
  calc
    _ = C (9/80 : ℚ)^2 * (series (64/9) (-(1/2))^2 * (C (64/9) + X)) *
        (series (64/9+4) (-(1/2))^2 * (C (64/9+4) + X)) := by ring
    _ = 1 := by
      rw [square_cancel _ (by norm_num), square_cancel _ (by norm_num),
        ← map_pow, ← map_mul, ← map_mul, show (9/80 : ℚ)^2 * (64/9) * (64/9+4) = 1 by norm_num,
        map_one]

theorem branch_zero (k : ℕ) : coeff 0 (t^k * F k) = 9/80 := by
  rw [strip, coeff_zero_eq_constantCoeff_apply]
  rw [map_mul, map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, perturb_zero, series_coeff]
  simp [weight]

private lemma step_depth : padicValRat 2 (-(64/9+4 : ℚ)⁻¹) = -2 := by
  have h : padicValNat 2 100 = 2 := DyadicJetEndpoint.valuation_eq (by decide) (by decide)
  have g : padicValNat 2 9 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [padicValRat.neg, padicValRat.inv, show (64/9+4 : ℚ) = (↑(100 : ℕ) : ℚ) / ↑(9 : ℕ)
    by norm_num, padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat,
    padicValRat.of_nat, h, g]
  norm_num

theorem perturb_depth {r : ℚ} (hr : r = 1/2 ∨ r = -(1/2)) (m : ℕ) :
    coeff m (perturb r) ≠ 0 ∧
    padicValRat 2 (coeff m (perturb r)) = -3*(m : ℤ) - padicValNat 2 m.factorial := by
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, r = -((z : ℚ) + 1/2) := by
    rcases hr with rfl | rfl
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨hw, hv⟩ := half_weight_depth z m
  have ha : (-(64/9+4 : ℚ)⁻¹)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [perturb, series_coeff]
  refine ⟨mul_ne_zero ha hw, ?_⟩
  rw [padicValRat.mul ha hw, padicValRat.pow, step_depth, hv]
  ring

theorem perturb_bound {r : ℚ} (hr : r = 1/2 ∨ r = -(1/2)) (m : ℕ) :
    -4*(m : ℤ) ≤ padicValRat 2 (coeff m (perturb r)) := by
  rw [(perturb_depth hr m).2]
  have := padicValNat_factorial_le 2 m
  omega

end
end Max.Arithmetic.DyadicJetBinomial
