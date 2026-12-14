import Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions
import Navier.Semantics.FreeSurfaceExposureCovarianceRegressions

/-! Trigonometric regressions use window means over the half period
`[-π/2, π/2]` to test the low hole, odd/even sign, energy-only budget, and
static zero against histories. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions

open Set MeasureTheory FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
  FreeSurfaceExposureCovariance FreeSurfaceExposureCovarianceWaveRegressions
  FreeSurfaceExposureCovarianceCrossRegressions FreeSurfaceExposureCovarianceRegressions
open scoped BigOperators

set_option autoImplicit false

noncomputable section

local notation "π" => Real.pi

/-! ### Window values on the half period -/

theorem half_window : -(π / 2) < π / 2 := by linarith [Real.pi_pos]

/-- `cosWindow (2c+1) = 2 (-1)^c / ((2c+1) π)` on the half period. -/
theorem half_cos_odd (c : ℤ) :
    cosWindow (2 * c + 1) (-(π / 2)) (π / 2) = 2 * (-1 : ℝ) ^ c / ((2 * c + 1) * π) := by
  have hn : (2 * c + 1 : ℤ) ≠ 0 := by omega
  have hr : (2 * (c : ℝ) + 1) ≠ 0 := by exact_mod_cast hn
  rw [cosWindow_nonzero _ hn]
  have h : ((2 * c + 1 : ℤ) : ℝ) * (π / 2) = π / 2 + (c : ℝ) * π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_add_int_mul_pi, Real.sin_pi_div_two]
  push_cast
  field_simp

/-- `cosWindow (2k) = 0` on the half period for `k ≠ 0`. -/
theorem half_cos_even {k : ℤ} (hk : k ≠ 0) : cosWindow (2 * k) (-(π / 2)) (π / 2) = 0 := by
  rw [cosWindow_nonzero _ (by omega)]
  have h : ((2 * k : ℤ) : ℝ) * (π / 2) = (k : ℝ) * π := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_int_mul_pi]
  simp

/-- A positive floor along even cutoffs excludes every `C/M` decay. -/
theorem no_inverse_decay {f : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf : ∀ c : ℕ, 1 ≤ c → δ ≤ f (2 * c)) :
    ¬ ∃ C : ℝ, ∀ c : ℕ, 1 ≤ c → f (2 * c) ≤ C / (2 * c) := by
  rintro ⟨C, hC⟩
  set c : ℕ := ⌈C / δ⌉₊ + 1
  have hc1 : 1 ≤ c := by omega
  have hceil : C / δ ≤ (⌈C / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hcR : (c : ℝ) = (⌈C / δ⌉₊ : ℝ) + 1 := by simp [c]
  have hpos : (0 : ℝ) < 2 * c := by positivity
  have h1 := hC c hc1
  have h2 := hf c hc1
  have hlt : C < δ * (2 * c) := by
    have hCδ : C ≤ δ * (⌈C / δ⌉₊ : ℝ) := by
      rw [div_le_iff₀ hδ] at hceil
      linarith
    nlinarith
  have h3 : δ ≤ C / (2 * c) := h2.trans (by exact_mod_cast h1)
  rw [le_div_iff₀ hpos] at h3
  linarith

/-! ### H22: a low hole moved into the omitted band keeps `m` of order one -/

/-- H22: `r = √2 sin X`, `s = sin 2X` on the half period: `m = 4√2/(3π)`. The pair has unit
budgets (`1 · (√2)² / 2 = 1`, `2 · 1² / 2 = 1`) for every cutoff `M ≥ 2` with the hole `2` in `S`. -/
theorem low_hole_cross :
    lineCov (-(π / 2)) (π / 2) (sinProfile (Real.sqrt 2) 1) (sinProfile 1 2) =
      4 * Real.sqrt 2 / (3 * π) := by
  rw [lineCov_sinProfile half_window, sinWindow_symm, sinWindow_symm,
    show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) + 2 = 3 by norm_num, cosWindow_neg,
    half_cos_one, half_cos_three]
  field_simp
  ring

theorem low_hole_budgets : modeBudget (Real.sqrt 2) 1 = 1 ∧ modeBudget 1 2 = 1 := by
  simp only [modeBudget, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- H22: the low hole is not `O(1/M)`: its `m` does not depend on the cutoff. -/
theorem low_hole_is_not_order_inverse_cutoff :
    ¬ ∃ C : ℝ, ∀ c : ℕ, 1 ≤ c →
      lineCov (-(π / 2)) (π / 2) (sinProfile (Real.sqrt 2) 1) (sinProfile 1 2) ≤ C / (2 * c) := by
  have hpos : 0 < 4 * Real.sqrt 2 / (3 * π) := by
    have := Real.pi_pos
    positivity
  have h := no_inverse_decay (f := fun _ => 4 * Real.sqrt 2 / (3 * π)) hpos (fun _ _ => le_rfl)
  simpa only [low_hole_cross] using h

/-! ### H23: odd `n`, even `p` pair with one sign -/

/-- H23: `E_F[sin nX sin pX] = (-1)^(a+b) 2p/(π(n² - p²))` for `n = 2a+1`, `p = 2b`; both window
terms carry the same sign. -/
theorem odd_even_pair (a b : ℤ) :
    lineCov (-(π / 2)) (π / 2) (sinProfile 1 (2 * a + 1)) (sinProfile 1 (2 * b)) =
      (-1 : ℝ) ^ (a + b) *
        (2 * (2 * (b : ℝ)) / (π * ((2 * (a : ℝ) + 1) ^ 2 - (2 * (b : ℝ)) ^ 2))) := by
  rw [lineCov_sinProfile half_window, sinWindow_symm, sinWindow_symm,
    show (2 * a + 1) - 2 * b = 2 * (a - b) + 1 by ring,
    show (2 * a + 1) + 2 * b = 2 * (a + b) + 1 by ring, half_cos_odd, half_cos_odd]
  have hs : (-1 : ℝ) ^ (a - b) = (-1) ^ (a + b) := by
    rw [show a + b = (a - b) + 2 * b by ring, zpow_add₀ (by norm_num),
      (even_two_mul b).neg_one_zpow, mul_one]
  rw [hs]
  have h1 : (2 * ((a - b : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * (a - b) + 1 ≠ 0)
  have h2 : (2 * ((a + b : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * (a + b) + 1 ≠ 0)
  have hpi := Real.pi_ne_zero
  have hprod : ((2 * (a : ℝ) + 1) ^ 2 - (2 * (b : ℝ)) ^ 2) =
      (2 * ((a - b : ℤ) : ℝ) + 1) * (2 * ((a + b : ℤ) : ℝ) + 1) := by push_cast; ring
  rw [hprod]
  field_simp
  push_cast
  ring

/-- H23, sharp instance `n = 1`, `p = 2`: `4/(3π)`, the half-period cross of `half_cross`. -/
theorem odd_even_pair_sharp :
    lineCov (-(π / 2)) (π / 2) (sinProfile 1 (2 * 0 + 1)) (sinProfile 1 (2 * 1)) =
      windowCov halfPeriod (retainedWave 1) (omittedWave 1 1) := by
  rw [odd_even_pair, half_cross]
  have hpi := Real.pi_ne_zero
  field_simp
  norm_num

/-! ### H27: an energy-only budget gives no decay -/

/-- H27: for even `M = 2c`, `r = √2 cos MX`, `s = √2 cos (M+1)X` on the half period have
`m = 4(M+1)/((2M+1)π) > 2/π`. -/
theorem energy_only_cross {c : ℤ} (hc : c ≠ 0) :
    lineCov (-(π / 2)) (π / 2) (cosProfile (Real.sqrt 2) (2 * c))
        (cosProfile (Real.sqrt 2) (2 * c + 1)) =
      4 * (2 * (c : ℝ) + 1) / ((4 * (c : ℝ) + 1) * π) := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi := Real.pi_ne_zero
  have hd : (4 * (c : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : 4 * c + 1 ≠ 0)
  have w1 : cosWindow (2 * c - (2 * c + 1)) (-(π / 2)) (π / 2) = 2 / π := by
    rw [show 2 * c - (2 * c + 1) = -1 by ring, cosWindow_neg, half_cos_one, div_eq_mul_inv]
  have w2 : cosWindow (2 * c + (2 * c + 1)) (-(π / 2)) (π / 2) = 2 / ((4 * (c : ℝ) + 1) * π) := by
    rw [show 2 * c + (2 * c + 1) = 2 * (2 * c) + 1 by ring, half_cos_odd,
      (even_two_mul c).neg_one_zpow]
    push_cast
    ring
  rw [lineCov_cosProfile half_window, w1, w2, half_cos_even hc, h2]
  field_simp
  ring

/-- H27: window energies are one: `E_F[r²] = E_F[s²] = 1`. -/
theorem energy_only_energies {c : ℤ} (hc : c ≠ 0) :
    lineMean (-(π / 2)) (π / 2)
        (fun u => cosProfile (Real.sqrt 2) (2 * c) u * cosProfile (Real.sqrt 2) (2 * c) u) = 1 ∧
      lineMean (-(π / 2)) (π / 2) (fun u => cosProfile (Real.sqrt 2) (2 * c + 1) u *
        cosProfile (Real.sqrt 2) (2 * c + 1) u) = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : cosWindow 0 (-(π / 2)) (π / 2) = 1 := cosWindow_zero half_window
  rw [lineMean_cosProfile_mul half_window, lineMean_cosProfile_mul half_window, h2, sub_self,
    sub_self, h0, show 2 * c + 2 * c = 2 * (2 * c) by ring,
    show 2 * c + 1 + (2 * c + 1) = 2 * (2 * c + 1) by ring, half_cos_even (by omega),
    half_cos_even (by omega)]
  constructor <;> norm_num

theorem energy_only_floor {c : ℤ} (hc : 1 ≤ c) :
    2 / π < lineCov (-(π / 2)) (π / 2) (cosProfile (Real.sqrt 2) (2 * c))
      (cosProfile (Real.sqrt 2) (2 * c + 1)) := by
  rw [energy_only_cross (by omega)]
  have hpi := Real.pi_pos
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rw [div_lt_div_iff₀ hpi (by positivity)]
  nlinarith

/-- H27: an energy-only budget gives no `C/M` decay along even cutoffs. -/
theorem energy_only_is_not_decay :
    ¬ ∃ C : ℝ, ∀ c : ℕ, 1 ≤ c →
      lineCov (-(π / 2)) (π / 2) (cosProfile (Real.sqrt 2) (2 * (c : ℤ)))
        (cosProfile (Real.sqrt 2) (2 * (c : ℤ) + 1)) ≤ C / (2 * c) := by
  have hδ : 0 < 2 / π := div_pos two_pos Real.pi_pos
  have h := no_inverse_decay (δ := 2 / π)
    (f := fun M => lineCov (-(π / 2)) (π / 2) (cosProfile (Real.sqrt 2) ((M : ℕ) : ℤ))
      (cosProfile (Real.sqrt 2) ((M : ℕ) + 1 : ℤ))) hδ (fun c hc => by
        have := energy_only_floor (c := (c : ℤ)) (by exact_mod_cast hc)
        simpa [Nat.cast_mul] using this.le)
  simpa [Nat.cast_mul] using h

/-! ### H29: a static centered zero is not an all-history zero -/

/-- Means of product fields on a rectangle factor into line means. -/
theorem mean_product (R : Rectangle) (f g : ℝ → ℝ) :
    R.mean (fun x => f (x 0) * g (x 1)) =
      lineMean (R.lower 0) (R.upper 0) f * lineMean (R.lower 1) (R.upper 1) g := by
  simp only [Rectangle.mean, lineMean, Matrix.cons_val_zero, Matrix.cons_val_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring

theorem lineMean_one {a b : ℝ} (hab : a < b) : lineMean a b (fun _ => 1) = 1 := by
  simp only [lineMean, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (sub_pos.mpr hab).ne'

theorem lineMean_cos_one (a b : ℝ) : lineMean a b Real.cos = cosWindow 1 a b := by
  simp only [lineMean, cosWindow, Int.cast_one, one_mul]

theorem half_square_means :
    halfPeriod.mean (fun x => Real.cos (x 0)) = 2 * π⁻¹ ∧
      halfPeriod.mean (fun x => Real.cos (x 1)) = 2 * π⁻¹ ∧
      halfPeriod.mean (fun x => Real.cos (x 0) * Real.cos (x 1)) = 2 * π⁻¹ * (2 * π⁻¹) := by
  have lo0 : halfPeriod.lower 0 = -(π / 2) := rfl
  have hi0 : halfPeriod.upper 0 = π / 2 := rfl
  have lo1 : halfPeriod.lower 1 = -(π / 2) := rfl
  have hi1 : halfPeriod.upper 1 = π / 2 := rfl
  have h0 : halfPeriod.mean (fun x => Real.cos (x 0)) = 2 * π⁻¹ := by
    have h : halfPeriod.mean (fun x => Real.cos (x 0)) =
        lineMean (halfPeriod.lower 0) (halfPeriod.upper 0) Real.cos := mean_lift halfPeriod Real.cos
    rw [h, lo0, hi0, lineMean_cos_one, half_cos_one]
  have h1 : halfPeriod.mean (fun x => Real.cos (x 1)) = 2 * π⁻¹ := by
    have h := mean_product halfPeriod (fun _ => 1) Real.cos
    simp only [one_mul] at h
    rw [h, lo0, hi0, lo1, hi1, lineMean_one half_window, lineMean_cos_one, half_cos_one, one_mul]
  refine ⟨h0, h1, ?_⟩
  rw [mean_product, lo0, hi0, lo1, hi1, lineMean_cos_one, half_cos_one]

theorem mean_neg (R : Rectangle) (f : Horizontal → ℝ) : R.mean (fun x => -f x) = -R.mean f := by
  have h := R.mean_smul (-1) f
  have e : ((-1 : ℝ) • f) = fun x => -f x := by
    funext x
    simp
  rw [e] at h
  rw [h]
  ring

/-- Space-time covariance over two equally weighted times. -/
def historyCov (R : Rectangle) (f g : Fin 2 → Horizontal → ℝ) : ℝ :=
  U2.mean (fun τ => R.mean (fun x => f τ x * g τ x)) -
    U2.mean (fun τ => R.mean (f τ)) * U2.mean (fun τ => R.mean (g τ))

/-- A zero-mean unit history. -/
def unitHistory : Fin 2 → ℝ := ![1, -1]

/-- H29: on the half-period square `cos X₁` and `cos X₂` have static centered covariance `0`,
but the zero-mean unit history `a(τ) = ±1` multiplying both gives `m = 4/π²`. -/
theorem static_zero_is_not_history_zero :
    windowCov halfPeriod (fun x => Real.cos (x 0)) (fun x => Real.cos (x 1)) = 0 ∧
      U2.mean unitHistory = 0 ∧ U2.mean (fun τ => unitHistory τ ^ 2) = 1 ∧
      historyCov halfPeriod (fun τ x => unitHistory τ * Real.cos (x 0))
        (fun τ x => unitHistory τ * Real.cos (x 1)) = 4 / π ^ 2 := by
  obtain ⟨h0, h1, h01⟩ := half_square_means
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [windowCov, h01, h0, h1]
    ring
  · rw [U2_mean]
    simp [unitHistory]
  · rw [U2_mean]
    simp [unitHistory]
  · unfold historyCov
    rw [U2_mean, U2_mean, U2_mean]
    simp only [unitHistory, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul,
      neg_mul_neg, mean_neg]
    rw [h01, h0, h1]
    have hpi := Real.pi_ne_zero
    field_simp
    ring

/-! ### H28: a smooth taper is not `o(1/M)` -/

theorem lineMean_cos_sum {a b : ℝ} (hab : a < b) (c0 : ℝ) {n : ℕ} (c : Fin n → ℝ) (k : Fin n → ℤ) :
    lineMean a b (fun x => c0 + ∑ i, c i * Real.cos ((k i : ℝ) * x)) =
      c0 + ∑ i, c i * cosWindow (k i) a b := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      IntervalIntegrable (fun x => c i * Real.cos ((k i : ℝ) * x)) volume a b :=
    fun i _ => (by fun_prop : Continuous fun x => c i * Real.cos ((k i : ℝ) * x)).intervalIntegrable _ _
  have hsum : IntervalIntegrable (fun x => ∑ i, c i * Real.cos ((k i : ℝ) * x)) volume a b :=
    (by fun_prop : Continuous fun x => ∑ i, c i * Real.cos ((k i : ℝ) * x)).intervalIntegrable _ _
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [lineMean, cosWindow]
  rw [intervalIntegral.integral_add intervalIntegrable_const hsum,
    intervalIntegral.integral_finsetSum hint, intervalIntegral.integral_const, smul_eq_mul]
  simp only [intervalIntegral.integral_const_mul, mul_add, Finset.mul_sum]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Taper mean with `ψ = 1 + cos X` on the full period. -/
def taperMean (f : ℝ → ℝ) : ℝ := lineMean 0 (2 * π) (fun x => (1 + Real.cos x) * f x)

def taperCov (f g : ℝ → ℝ) : ℝ := taperMean (fun x => f x * g x) - taperMean f * taperMean g

theorem full_window : (0 : ℝ) < 2 * π := by linarith [Real.pi_pos]

theorem taperMean_one : taperMean (fun _ => 1) = 1 := by
  have h : (fun x => (1 + Real.cos x) * (fun _ : ℝ => (1 : ℝ)) x) =
      fun x => 1 + ∑ i : Fin 1, (fun _ => (1 : ℝ)) i * Real.cos (((fun _ => (1 : ℤ)) i : ℝ) * x) := by
    funext x
    simp
  rw [taperMean, h, lineMean_cos_sum full_window]
  simp [cosWindow_period 1 (by norm_num)]

theorem taperMean_cos (a : ℝ) {M : ℤ} (hM : 2 ≤ M) : taperMean (cosProfile a M) = 0 := by
  have h : (fun x => (1 + Real.cos x) * cosProfile a M x) =
      fun x => 0 + ∑ i : Fin 3, ![a, a / 2, a / 2] i * Real.cos (((![M, M - 1, M + 1] i : ℤ) : ℝ) * x) := by
    funext x
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, cosProfile]
    rw [show ((M - 1 : ℤ) : ℝ) * x = (M : ℝ) * x - x by push_cast; ring,
      show ((M + 1 : ℤ) : ℝ) * x = (M : ℝ) * x + x by push_cast; ring, Real.cos_sub, Real.cos_add]
    ring
  rw [taperMean, h, lineMean_cos_sum full_window]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [cosWindow_period _ (by omega), cosWindow_period _ (by omega), cosWindow_period _ (by omega)]
  ring

theorem taperMean_cross (a b : ℝ) {M : ℤ} (hM : 1 ≤ M) :
    taperMean (fun x => cosProfile a M x * cosProfile b (M + 1) x) = a * b / 4 := by
  have h : (fun x => (1 + Real.cos x) * (cosProfile a M x * cosProfile b (M + 1) x)) =
      fun x => a * b / 4 + ∑ i : Fin 5,
        ![a * b / 2, a * b / 2, a * b / 4, a * b / 4, a * b / 4] i *
          Real.cos (((![1, 2 * M + 1, 2, 2 * M, 2 * M + 2] i : ℤ) : ℝ) * x) := by
    funext x
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, cosProfile]
    rw [show ((M + 1 : ℤ) : ℝ) * x = (M : ℝ) * x + x by push_cast; ring,
      show ((1 : ℤ) : ℝ) * x = x by push_cast; ring,
      show ((2 * M + 1 : ℤ) : ℝ) * x = 2 * ((M : ℝ) * x) + x by push_cast; ring,
      show ((2 : ℤ) : ℝ) * x = 2 * x by push_cast; ring,
      show ((2 * M : ℤ) : ℝ) * x = 2 * ((M : ℝ) * x) by push_cast; ring,
      show ((2 * M + 2 : ℤ) : ℝ) * x = 2 * ((M : ℝ) * x) + 2 * x by push_cast; ring]
    simp only [Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    ring
  rw [taperMean, h, lineMean_cos_sum full_window]
  simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
  rw [cosWindow_period _ (by omega), cosWindow_period _ (by omega), cosWindow_period _ (by omega),
    cosWindow_period _ (by omega), cosWindow_period _ (by omega)]
  ring

/-- H28: with `ψ = 1 + cos X` (`E ψ = 1`) and unit budgets at `M`, `M + 1`
(`r = √(2/M) cos MX`, `s = √(2/(M+1)) cos (M+1)X`), `m² = 1/(4 M (M+1))`. -/
theorem taper_cross {M : ℕ} (hM : 2 ≤ M) :
    taperCov (cosProfile (Real.sqrt (2 / M)) M) (cosProfile (Real.sqrt (2 / (M + 1))) (M + 1)) ^ 2 =
      1 / (4 * M * (M + 1)) := by
  have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by positivity
  rw [taperCov, taperMean_cross _ _ (by omega), taperMean_cos _ hM', taperMean_cos _ (by omega)]
  rw [mul_zero, sub_zero, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- H28: the taper is not `o(1/M)`: `M² m² = M/(4(M+1)) ≥ 1/6` for every `M ≥ 2`. -/
theorem taper_is_not_little_o {M : ℕ} (hM : 2 ≤ M) :
    1 / 6 ≤ (M : ℝ) ^ 2 * taperCov (cosProfile (Real.sqrt (2 / M)) M)
      (cosProfile (Real.sqrt (2 / (M + 1))) (M + 1)) ^ 2 := by
  rw [taper_cross hM]
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  rw [show (M : ℝ) ^ 2 * (1 / (4 * M * (M + 1))) = M / (4 * (M + 1)) by field_simp,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem taper_budgets {M : ℕ} (hM : 2 ≤ M) :
    modeBudget (Real.sqrt (2 / M)) M = 1 ∧ modeBudget (Real.sqrt (2 / (M + 1))) (M + 1) = 1 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  simp only [modeBudget, Real.sq_sqrt (show (0 : ℝ) ≤ 2 / M by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 / (M + 1) by positivity)]
  push_cast
  rw [abs_of_pos hM0, abs_of_pos (by positivity : (0 : ℝ) < M + 1)]
  constructor <;> field_simp

/-! ### H24: the odd/even family does not attain `K_M` at `M = 4` -/

theorem lineMean_add_continuous {a b : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    lineMean a b (fun u => f u + g u) = lineMean a b f + lineMean a b g := by
  simp only [lineMean]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_add]

theorem lineCov_add_right {a b : ℝ} {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) :
    lineCov a b f (fun u => g u + h u) = lineCov a b f g + lineCov a b f h := by
  have e : (fun u => f u * (g u + h u)) = fun u => f u * g u + f u * h u := by
    funext u
    ring
  simp only [lineCov]
  rw [e, lineMean_add_continuous (f := fun u => f u * g u) (g := fun u => f u * h u) (hf.mul hg)
    (hf.mul hh), lineMean_add_continuous hg hh]
  ring

theorem lineCov_sinProfile_scale {a b : ℝ} (hab : a < b) (c d : ℝ) (j k : ℤ) :
    lineCov a b (sinProfile c j) (sinProfile d k) =
      c * d * lineCov a b (sinProfile 1 j) (sinProfile 1 k) := by
  rw [lineCov_sinProfile hab, lineCov_sinProfile hab]
  ring

/-- The odd/even family at `M = 4`: retained odd modes `n ≤ M/2`, here `n = 1`, omitted even
modes `p ∈ (4, 8]`, here `p = 6, 8`. -/
def oddEvenOmitted (β₆ β₈ : ℝ) : ℝ → ℝ := fun u => sinProfile β₆ 6 u + sinProfile β₈ 8 u

/-- The family's cross moment from the window integrals (`odd_even_pair` at `(n, p) = (1, 6)` and
`(1, 8)`): `m = α (12 β₆/35 - 16 β₈/63) / π`. -/
theorem odd_even_family_cross (α β₆ β₈ : ℝ) :
    lineCov (-(π / 2)) (π / 2) (sinProfile α 1) (oddEvenOmitted β₆ β₈) =
      α * (12 / 35 * β₆ - 16 / 63 * β₈) * π⁻¹ := by
  have h6 := odd_even_pair 0 3
  have h8 := odd_even_pair 0 4
  norm_num at h6 h8
  unfold oddEvenOmitted
  rw [lineCov_add_right (sinProfile_continuous _ _) (sinProfile_continuous _ _)
    (sinProfile_continuous _ _), lineCov_sinProfile_scale half_window α β₆ 1 6,
    lineCov_sinProfile_scale half_window α β₈ 1 8, h6, h8]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

/-- H24, the family: for every coefficient choice, `π² m² ≤ (224/2025) H(r)² H(s)²`
(Cauchy-Schwarz with the kernel `(12/35, -16/63)`). -/
theorem odd_even_family_bound (α β₆ β₈ : ℝ) :
    π ^ 2 * lineCov (-(π / 2)) (π / 2) (sinProfile α 1) (oddEvenOmitted β₆ β₈) ^ 2 ≤
      224 / 2025 * modeBudget α 1 * (modeBudget β₆ 6 + modeBudget β₈ 8) := by
  rw [odd_even_family_cross]
  have hpi := Real.pi_ne_zero
  have e : π ^ 2 * (α * (12 / 35 * β₆ - 16 / 63 * β₈) * π⁻¹) ^ 2 =
      α ^ 2 * (12 / 35 * β₆ - 16 / 63 * β₈) ^ 2 := by
    field_simp
  rw [e]
  simp only [modeBudget]
  norm_num
  have hcs : (12 / 35 * β₆ - 16 / 63 * β₈) ^ 2 ≤ 112 / 2025 * (3 * β₆ ^ 2 + 4 * β₈ ^ 2) := by
    nlinarith [sq_nonneg (5 * β₆ + 9 * β₈)]
  nlinarith [sq_nonneg α, mul_le_mul_of_nonneg_left hcs (sq_nonneg α)]

/-- The family bound is attained at `(α, β₆, β₈) = (1, 4/35, -4/63)`. -/
theorem odd_even_family_bound_attained :
    π ^ 2 * lineCov (-(π / 2)) (π / 2) (sinProfile 1 1) (oddEvenOmitted (4 / 35) (-4 / 63)) ^ 2 =
      224 / 2025 * modeBudget 1 1 * (modeBudget (4 / 35) 6 + modeBudget (-4 / 63) 8) := by
  rw [odd_even_family_cross]
  have hpi := Real.pi_ne_zero
  simp only [modeBudget]
  field_simp
  norm_num

/-- The intake's odd/even witness at `M = 4`: `α = 1`, `β_p = ±1/p` (`r = sin X`,
`s = sin 6X/6 - sin 8X/8`), with `π² m² = (512/4725) H(r)² H(s)²`, below the family bound. -/
theorem odd_even_witness_value :
    π ^ 2 * lineCov (-(π / 2)) (π / 2) (sinProfile 1 1) (oddEvenOmitted (1 / 6) (-1 / 8)) ^ 2 =
      512 / 4725 * (modeBudget 1 1 * (modeBudget (1 / 6) 6 + modeBudget (-1 / 8) 8)) := by
  rw [odd_even_family_cross]
  have hpi := Real.pi_ne_zero
  simp only [modeBudget]
  field_simp
  norm_num

/-- H24: the cosine pair `r = √(1/2) cos 4X`, `s = √(2/5) cos 5X` (retained `4 ≤ M = 4`, omitted
`5 > 4`, unit budgets) has `π² m² = 20/81`, above the supremum `224/2025` of the whole odd/even
family under unit budgets; the family does not attain `K_M`. -/
theorem odd_even_family_is_not_extremal :
    modeBudget (Real.sqrt (1 / 2)) 4 = 1 ∧ modeBudget (Real.sqrt (2 / 5)) 5 = 1 ∧
      π ^ 2 * lineCov (-(π / 2)) (π / 2) (cosProfile (Real.sqrt (1 / 2)) 4)
          (cosProfile (Real.sqrt (2 / 5)) 5) ^ 2 = 20 / 81 ∧
      (∀ α β₆ β₈ : ℝ, modeBudget α 1 = 1 → modeBudget β₆ 6 + modeBudget β₈ 8 = 1 →
        π ^ 2 * lineCov (-(π / 2)) (π / 2) (sinProfile α 1) (oddEvenOmitted β₆ β₈) ^ 2 ≤
          224 / 2025) ∧
      (224 / 2025 : ℝ) < 20 / 81 := by
  have hc : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hd : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hpi := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, fun α β₆ β₈ hr hs => ?_, by norm_num⟩
  · simp only [modeBudget, hc]
    norm_num
  · simp only [modeBudget, hd]
    norm_num
  · rw [h24_pair_cross]
    have e : π ^ 2 * (10 / 9 * Real.sqrt (1 / 2) * Real.sqrt (2 / 5) * π⁻¹) ^ 2 =
        100 / 81 * (Real.sqrt (1 / 2) ^ 2 * Real.sqrt (2 / 5) ^ 2) := by
      field_simp
      norm_num
    rw [e, hc, hd]
    norm_num
  · have h := odd_even_family_bound α β₆ β₈
    rw [hr, hs] at h
    linarith

end
end Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_window

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_cos_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_cos_odd

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_cos_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_cos_even

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.no_inverse_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.no_inverse_decay

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.low_hole_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.low_hole_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.low_hole_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.low_hole_budgets

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.low_hole_is_not_order_inverse_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.low_hole_is_not_order_inverse_cutoff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_pair

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_pair_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_pair_sharp

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_energies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_energies

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_floor

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_is_not_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.energy_only_is_not_decay

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.mean_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.mean_product

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_one

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_cos_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_cos_one

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_square_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.half_square_means

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.mean_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.mean_neg

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.static_zero_is_not_history_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.static_zero_is_not_history_zero

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_cos_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_cos_sum

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.full_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.full_window

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taperMean_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taperMean_one

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taperMean_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taperMean_cos

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taperMean_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taperMean_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taper_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taper_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taper_is_not_little_o' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taper_is_not_little_o

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taper_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.taper_budgets

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_add_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineMean_add_continuous

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineCov_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineCov_add_right

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineCov_sinProfile_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.lineCov_sinProfile_scale

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_bound_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_bound_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_witness_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_witness_value

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_is_not_extremal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossWaveRegressions.odd_even_family_is_not_extremal
