import Navier.Stokes3Analytic.FiniteAmplitude.EnergyComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! An exact real two-mode control for the even-to-odd return. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude.EnergyControls

open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

private def forward (a t : ℝ) : ℝ := Real.exp (a * t)
private def backward (a t : ℝ) : ℝ := Real.exp (-a * t)

private theorem denominator_pos (a t : ℝ) : 0 < forward a t + backward a t :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem product_eq_one (a t : ℝ) : forward a t * backward a t = 1 := by
  simp [forward, backward, ← Real.exp_add, neg_mul]

/-- Odd component of the solution of `x' = -x*y`, `y' = x²`. -/
def transferOdd (a t : ℝ) : ℝ := 2 * a / (forward a t + backward a t)

/-- Even component of the solution of `x' = -x*y`, `y' = x²`. -/
def transferEven (a t : ℝ) : ℝ := a * (forward a t - backward a t) / (forward a t + backward a t)

theorem transfer_initial (a : ℝ) : transferOdd a 0 = a ∧ transferEven a 0 = 0 := by
  norm_num [transferOdd, transferEven, forward, backward]

theorem transfer_parity (a t : ℝ) :
    transferOdd (-a) t = -transferOdd a t ∧ transferEven (-a) t = transferEven a t := by
  simp only [transferOdd, transferEven, forward, backward, neg_neg]
  constructor
  · rw [mul_neg, neg_div, add_comm]
  · congr 1 <;> ring

/-- Both parity equations keep the quadratic energy exchange. -/
theorem transfer_dynamics (a t : ℝ) :
    HasDerivAt (transferOdd a) (-(transferOdd a t * transferEven a t)) t ∧
      HasDerivAt (transferEven a) (transferOdd a t ^ 2) t := by
  have hf : HasDerivAt (forward a) (forward a t * a) t := by
    change HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * t) * a) t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul a).exp
  have hb : HasDerivAt (backward a) (backward a t * -a) t := by
    change HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * t) * -a) t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-a)).exp
  have hd := hf.fun_add hb
  have hn := (hf.fun_sub hb).const_mul a
  have hden := (denominator_pos a t).ne'
  constructor
  · refine ((hasDerivAt_const t (2 * a)).fun_div hd hden).congr_deriv ?_
    dsimp only [transferOdd, transferEven]
    field_simp [hden]
    ring
  · refine (hn.fun_div hd hden).congr_deriv ?_
    dsimp only [transferOdd, transferEven]
    field_simp [hden]
    linear_combination 4 * a ^ 2 * product_eq_one a t

theorem transfer_energy (a t : ℝ) : transferOdd a t ^ 2 + transferEven a t ^ 2 = a ^ 2 := by
  unfold transferOdd transferEven
  field_simp [(denominator_pos a t).ne']
  linear_combination -4 * a ^ 2 * product_eq_one a t

theorem transferEven_ne_zero {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    transferEven a t ≠ 0 := by
  refine div_ne_zero (mul_ne_zero ha ?_) (denominator_pos a t).ne'
  intro heq
  have harg := Real.exp_injective (sub_eq_zero.mp heq)
  change a * t = -a * t at harg
  exact (mul_ne_zero ha ht.ne') (by linarith only [harg, neg_mul a t])

/-- The two coordinates in the real Euclidean energy space. -/
def twoModeState (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private theorem gain_coordinates (a x y : ℝ) :
    normalizedGain a (twoModeState x y) = (x ^ 2 + y ^ 2) / a ^ 2 := by
  simp [normalizedGain, twoModeState, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Retaining the generated even energy while replacing the odd component by
its unforced value (a) gives a false strict gain in this real system. -/
theorem transfer_gain_control {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    normalizedGain a (twoModeState (transferOdd a t) (transferEven a t)) = 1 ∧
    1 < normalizedGain a (twoModeState a (transferEven a t)) := by
  simp only [gain_coordinates, transfer_energy, div_self (pow_ne_zero 2 ha), true_and]
  apply (lt_div_iff₀ (sq_pos_of_ne_zero ha)).2
  rw [one_mul]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (transferEven_ne_zero ha ht))

end

end Navier.Stokes3Analytic.FiniteAmplitude.EnergyControls
