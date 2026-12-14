import Max.Arithmetic.DyadicJetSlow

/-! §4.2. Selecting degrees zero and two destroys the
full-determinant invariance. -/

namespace Max.Arithmetic.DyadicJetSlow

open Matrix PowerSeries Finset DyadicJetIntegral

set_option autoImplicit false

noncomputable section

private lemma low (a : ℚ) :
    Ring.choose a 1 = a ∧ Ring.choose a 2 = a * (a - 1) / 2 := by
  norm_num [Ring.choose_eq_smul, show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Nat.factorial]
  ring

def skipped (s : PowerSeries ℚ) : ℚ :=
  ((matrix (m := 0) (r := 4) Fin.elim0 ![-2,-1,0,1] s).submatrix
    (![1,3] : Fin 2 → Fin 4) (![0,2] : Fin 2 → Fin 4)).det

private lemma expand (s : PowerSeries ℚ) :
    skipped s = 2 * coeff 0 s * coeff 1 s := by
  have h (y : R) : coeff 2 (s * half y) = coeff 0 s * (((y : ℚ)+1/2)*((y : ℚ)+1/2-1)/2) +
      coeff 1 s * ((y : ℚ)+1/2) + coeff 2 s := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ, half, -binomialSeries_add, (low _).1, (low _).2]
  have z (y : R) : coeff 0 (s * half y) = coeff 0 s := by
    simp [coeff_zero_eq_constantCoeff_apply, half]
  have eq : skipped s = coeff 0 (s * half (-1)) * coeff 2 (s * half 1) -
      coeff 2 (s * half (-1)) * coeff 0 (s * half 1) := by
    rw [skipped, det_fin_two]
    rfl
  rw [eq, h, h, z, z]
  norm_num
  ring

theorem skipped_change : skipped 1 = 0 ∧ skipped (slow (-(1/2))) = -16/25 := by
  rw [expand, expand, slow_eq, coeff_rescale, coeff_rescale]
  norm_num [(low _).1]

/-- Opposite signs on two moving columns need not preserve even the
full determinant. The arguments differ by 16. -/
def separate (s t : PowerSeries ℚ) : ℚ :=
  (Matrix.of (![jet 2 (s * half 0), jet 2 (t * half 16)] : Fin 2 → Fin 2 → ℚ)).det

private lemma separate_eq (s t : PowerSeries ℚ) (hs : coeff 0 s = 1) (ht : coeff 0 t = 1) :
    separate s t = 16 + coeff 1 t - coeff 1 s := by
  have first (u : PowerSeries ℚ) (y : R) (h : coeff 0 u = 1) :
      coeff 1 (u * half y) = (y : ℚ)+1/2 + coeff 1 u := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ, half, -binomialSeries_add, (low _).1, h]
  have zero (u : PowerSeries ℚ) (y : R) : coeff 0 (u * half y) = coeff 0 u := by
    simp [coeff_zero_eq_constantCoeff_apply, half]
  have eq : separate s t = coeff 0 (s * half 0) * coeff 1 (t * half 16) -
      coeff 1 (s * half 0) * coeff 0 (t * half 16) := by
    rw [separate, det_fin_two]
    rfl
  rw [eq, first _ _ ht, first _ _ hs, zero, zero, hs, ht, show ((16 : R) : ℚ) = 16 by rfl]
  norm_num
  ring

theorem separate_change :
    separate 1 1 = 16 ∧ separate (slow (-(1/2))) (slow (1/2)) = 416/25 ∧
    padicValRat 2 (separate 1 1) = 4 ∧
    padicValRat 2 (separate (slow (-(1/2))) (slow (1/2))) = 5 := by
  have h (e : ℚ) : coeff 0 (slow e) = 1 := by simp [slow_eq, coeff_rescale]
  have eq : separate (slow (-(1/2))) (slow (1/2)) = 416/25 := by
    rw [separate_eq _ _ (h _) (h _), slow_eq, slow_eq, coeff_rescale, coeff_rescale]
    norm_num [(low _).1]
  rw [separate_eq 1 1 (by simp) (by simp), eq]
  norm_num
  have a : padicValNat 2 16 = 4 := DyadicJetEndpoint.valuation_eq (by decide) (by decide)
  have b : padicValNat 2 416 = 5 := DyadicJetEndpoint.valuation_eq (by decide) (by decide)
  have c : padicValNat 2 25 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [show (416/25 : ℚ) = (↑(416 : ℕ) : ℚ) / ↑(25 : ℕ) by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
    show (16 : ℚ) = ↑(16 : ℕ) by norm_num, padicValRat.of_nat, a,b,c]
  norm_num

end
end Max.Arithmetic.DyadicJetSlow
