import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform explicit Euler approximation in a real Banach algebra. -/

namespace Navier.Analysis

open Filter NormedSpace Topology

set_option autoImplicit false

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- Removing the first two terms leaves a tail dominated by the scalar exponential. -/
private theorem euler_local (x : E) :
    ‖exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ := by
  have hx := (hasSum_nat_add_iff' 2).mpr (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, zero_add] at hx
  rw [Real.exp_eq_exp_ℝ]
  apply hx.norm_le_of_bounded ((exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_left (‖x‖ ^ 2 / 2))
  intro n
  have hfac : 2 * (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
    exact_mod_cast (show 2 * n.factorial ≤ (n + 2).factorial by
      rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  calc
    _ ≤ (2 * (n.factorial : ℝ))⁻¹ * ‖x‖ ^ (n + 2) :=
      mul_le_mul (inv_anti₀ (by positivity) hfac) (norm_pow_le' x (by omega))
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add, mul_inv_rev]; ring

/-- The constant coefficient acts by the identity even when its norm is greater than one. -/
private theorem exp_mul_bound (x v : E) : ‖exp x * v‖ ≤ Real.exp ‖x‖ * ‖v‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply ((exp_series_hasSum_exp' (𝕂 := ℝ) x).mul_right v).norm_le_of_bounded
    ((exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).mul_right ‖v‖)
  intro n
  cases n with
  | zero => simp
  | succ n =>
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)

private theorem exp_nsmul_real (k : ℕ) (x : E) : exp (k • x) = exp x ^ k := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ E
  exact exp_nsmul k x

private theorem euler_steps (x : E) (k : ℕ) :
    ‖exp x ^ k - (1 + x) ^ k‖ ≤ k * (‖x‖ ^ 2 / 2) * Real.exp ‖x‖ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let d := exp x ^ k - (1 + x) ^ k
    have growth : ‖d * (1 + x)‖ ≤ ‖d‖ * Real.exp ‖x‖ := by
      rw [mul_add, mul_one]
      refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_mul_le _ _)).trans ?_)
      rw [← mul_one ‖d‖, mul_assoc, one_mul, ← mul_add, mul_one]
      exact mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (Real.add_one_le_exp _))
        (norm_nonneg _)
    have localError : ‖exp x ^ k * (exp x - (1 + x))‖ ≤
        Real.exp ‖x‖ ^ k * (‖x‖ ^ 2 / 2 * Real.exp ‖x‖) := by
      rw [← exp_nsmul_real]
      refine (exp_mul_bound _ _).trans (mul_le_mul ?_ (euler_local x) (norm_nonneg _) (by positivity))
      rw [← Real.exp_nat_mul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_of_nonneg
        (Nat.cast_nonneg _)]
    rw [pow_succ, pow_succ (1 + x), show exp x ^ k * exp x - (1 + x) ^ k * (1 + x) =
      d * (1 + x) + exp x ^ k * (exp x - (1 + x)) by
        unfold d; rw [sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add
      (growth.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)) localError).trans_eq ?_)
    rw [Nat.cast_succ, pow_succ]
    ring

/-- A common error bound for every prefix of the Euler trajectory. -/
theorem euler_powers_bound (A : E) (T : ℝ) (hT : 0 ≤ T) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    ‖(1 + (T / n) • A) ^ k - exp ((k * (T / n)) • A)‖ ≤
      ((T * ‖A‖) ^ 2 / 2 * Real.exp (T * ‖A‖)) / n := by
  rw [mul_smul, Nat.cast_smul_eq_nsmul, exp_nsmul_real, norm_sub_rev]
  refine (euler_steps _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ) * ((T / n * ‖A‖) ^ 2 / 2) * Real.exp (T / n * ‖A‖) ^ n := by
      gcongr
      exact Real.one_le_exp (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
      field_simp

private theorem mixed_powers_bound {R : Type*} [NormedRing R] (X Y : R) {P Q : ℝ}
    (hP : 0 ≤ P) (k : ℕ) (left : ∀ i < k, ‖X ^ i‖ ≤ P) (right : ∀ i < k, ‖Y ^ i‖ ≤ Q) :
    ‖Y ^ k - X ^ k‖ ≤ k * (P * ‖X - Y‖ * Q) := by
  let u (i : ℕ) := X ^ (k - i) * Y ^ i
  have tel : Y ^ k - X ^ k = ∑ i ∈ Finset.range k, (u (i + 1) - u i) := by
    rw [Finset.sum_range_sub]
    simp [u]
  rw [tel]
  calc
    _ ≤ ∑ _ ∈ Finset.range k, P * ‖X - Y‖ * Q := by
      apply norm_sum_le_of_le
      intro i hi
      have lt := Finset.mem_range.mp hi
      have diff : u (i + 1) - u i = X ^ (k - (i + 1)) * (Y - X) * Y ^ i := by
        unfold u
        rw [show k - i = k - (i + 1) + 1 by omega, pow_succ X, pow_succ' Y,
          mul_sub, sub_mul, mul_assoc, mul_assoc]
      rw [diff, norm_sub_rev X Y]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ (right i lt) (norm_nonneg _)
        (mul_nonneg hP (norm_nonneg _)))
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (left _ (by omega)) (norm_nonneg _))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A bound on the exact evolution at the mesh points keeps the exponential
factor in the error estimate local to one step. Each earlier Euler prefix
then has norm at most `P + ε` by induction. -/
theorem euler_powers_of_bounded (A : E) (T : ℝ) (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n)
    {P ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (bound : ∀ i : ℕ, i ≤ n → ‖exp ((i * (T / n)) • A)‖ ≤ P)
    (budget : P * (P + ε) * ((T * ‖A‖) ^ 2 / 2 * Real.exp (T / n * ‖A‖)) / n ≤ ε)
    {k : ℕ} (hk : k ≤ n) :
    ‖(1 + (T / n) • A) ^ k - exp ((k * (T / n)) • A)‖ ≤ ε := by
  simp only [mul_smul, Nat.cast_smul_eq_nsmul, exp_nsmul_real] at bound ⊢
  let x := (T / n) • A
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have earlier (i : ℕ) (hi : i < k) : ‖(1 + x) ^ i‖ ≤ P + ε := by
      have le := hi.le.trans hk
      rw [add_comm P ε]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add (ih i hi le) (bound i le))
    refine (mixed_powers_bound (exp x) (1 + x) hP k
      (fun i hi => bound i (hi.le.trans hk)) earlier).trans ?_
    calc
      _ ≤ (n : ℝ) * (P * (‖x‖ ^ 2 / 2 * Real.exp ‖x‖) * (P + ε)) := by
        gcongr
        exact euler_local x
      _ = P * (P + ε) * ((T * ‖A‖) ^ 2 / 2 * Real.exp (T / n * ‖A‖)) / n := by
        unfold x
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      _ ≤ ε := budget

/-- All mesh points converge uniformly on the fixed time interval. -/
theorem euler_powers_uniform (A : E) (T : ℝ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n →
      ‖(1 + (T / n) • A) ^ k - exp ((k * (T / n)) • A)‖ < ε := by
  have h := tendsto_const_div_atTop_nhds_zero_nat ((T * ‖A‖) ^ 2 / 2 * Real.exp (T * ‖A‖))
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const hε] with n hn he k hk
  exact (euler_powers_bound A T hT.le hn hk).trans_lt he

/-- Euler's limit formula in a possibly noncommutative real Banach algebra. -/
theorem tendsto_euler_powers (A : E) :
    Tendsto (fun n : ℕ => (1 + (1 / (n : ℝ)) • A) ^ n) atTop (𝓝 (exp A)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0, euler_powers_uniform A 1 one_pos hε] with n hn h
  rw [dist_eq_norm]
  simpa only [one_div, mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul] using h n le_rfl

/-- Contractivity of one forward Euler step for a continuous seminorm implies
contractivity of the entire positive-time semigroup for that seminorm. -/
theorem contract_exp_of_euler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : E → ℝ) (cont : Continuous p)
    (add : ∀ x y, p (x + y) ≤ p x + p y) (smul : ∀ c : ℝ, ∀ x, p (c • x) = |c| * p x)
    (A : E →L[ℝ] E) {h : ℝ} (hh : 0 < h)
    (step : ∀ x, p ((1 + h • A : E →L[ℝ] E) x) ≤ p x)
    (t : ℝ) (ht : 0 ≤ t) (x : E) : p (exp (t • A) x) ≤ p x := by
  have small {s : ℝ} (hs : 0 ≤ s) (sh : s ≤ h) (y : E) :
      p ((1 + s • A : E →L[ℝ] E) y) ≤ p y := by
    have mix : (1 + s • A : E →L[ℝ] E) y =
        (1 - s / h) • y + (s / h) • ((1 + h • A : E →L[ℝ] E) y) := by
      change y + s • A y = (1 - s / h) • y + (s / h) • (y + h • A y)
      rw [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel,
        ← mul_smul, div_mul_cancel₀ _ hh.ne']
    rw [mix]
    refine (add _ _).trans ?_
    rw [smul, smul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hh).mpr sh)),
      abs_of_nonneg (div_nonneg hs hh.le)]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (step y) (div_nonneg hs hh.le))).trans_eq ?_
    ring
  have observe := cont.comp (ContinuousLinearMap.apply ℝ E x).continuous
  refine le_of_tendsto ((observe.tendsto _).comp (tendsto_euler_powers (t • A))) ?_
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat t).eventually_lt_const hh] with n hn
  change p (((1 + (1 / (n : ℝ)) • (t • A)) ^ n) x) ≤ p x
  rw [← mul_smul, one_div_mul_eq_div]
  suffices ∀ k : ℕ, p (((1 + (t / n) • A) ^ k) x) ≤ p x from this n
  intro k
  induction k with
  | zero => rw [pow_zero]; exact le_rfl
  | succ k ih =>
    rw [pow_succ']
    exact (small (by positivity) hn.le _).trans ih

end Navier.Analysis

/-- info: 'Navier.Analysis.euler_powers_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.euler_powers_bound

/-- info: 'Navier.Analysis.euler_powers_of_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.euler_powers_of_bounded

/-- info: 'Navier.Analysis.euler_powers_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.euler_powers_uniform

/-- info: 'Navier.Analysis.tendsto_euler_powers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.tendsto_euler_powers

/-- info: 'Navier.Analysis.contract_exp_of_euler' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.contract_exp_of_euler
