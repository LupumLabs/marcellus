import Max.BackwardEuler.ImplicitEulerLossRelative
import Mathlib.Analysis.Convex.Combination

/-! # A growing lower bound for consecutive backward Euler rates

The consecutive rates `ε, 2 * ε, ..., m * ε` have power moments in the base
`exp (-t * ε)`. The ratio of the last two moments of one minus that base
bounds the greatest time required by any finite mixture.
-/

namespace Max.LossRelative

open Set
open scoped Matrix NNReal

set_option autoImplicit false
noncomputable section

/-- Consecutive resolvent power moments determine all mixed moments of `x` and
`1 - x` through the same degree. The zeroth power moment is normalization. -/
theorem sum_weighted_complement_power_of_consecutive_moments {J : Type*} [Fintype J]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (node weight : J → ℝ)
    (moment : ∀ d : ℕ, d ≤ m → ∑ j, weight j * node j ^ d = (1 + (d : ℝ) * ε)⁻¹)
    {d k : ℕ} (hdk : d + k ≤ m) :
    ∑ j, weight j * node j ^ d * (1 - node j) ^ k =
      (k.factorial : ℝ) * ε ^ k / ∏ j ∈ Finset.range (k + 1), (1 + ((d : ℝ) + j) * ε) := by
  induction k generalizing d with
  | zero =>
      simpa [one_div] using moment d (by simpa using hdk)
  | succ k ih =>
      have expand (j : J) : weight j * node j ^ d * (1 - node j) ^ (k + 1) =
          weight j * node j ^ d * (1 - node j) ^ k -
            weight j * node j ^ (d + 1) * (1 - node j) ^ k := by
        rw [pow_succ (1 - node j), pow_succ (node j)]
        ring
      simp_rw [expand, Finset.sum_sub_distrib]
      rw [ih (d := d) (by omega), ih (d := d + 1) (by omega)]
      let factor (j : ℕ) : ℝ := 1 + ((d : ℝ) + j) * ε
      have shift (j : ℕ) : 1 + ((↑(d + 1) : ℝ) + j) * ε = factor (j + 1) := by
        simp only [factor, Nat.cast_add, Nat.cast_one]
        ring
      have factor_pos (j : ℕ) : 0 < factor j := by dsimp [factor]; positivity
      let middle : ℝ := ∏ j ∈ Finset.range k, factor (j + 1)
      have middle_pos : 0 < middle := Finset.prod_pos fun j _ => factor_pos (j + 1)
      have first : (∏ j ∈ Finset.range (k + 1), factor j) = middle * factor 0 :=
        Finset.prod_range_succ' factor k
      have last : (∏ j ∈ Finset.range (k + 1), factor (j + 1)) = middle * factor (k + 1) :=
        Finset.prod_range_succ (fun j => factor (j + 1)) k
      simp_rw [shift]
      change (k.factorial : ℝ) * ε ^ k / (∏ j ∈ Finset.range (k + 1), factor j) -
        (k.factorial : ℝ) * ε ^ k / (∏ j ∈ Finset.range (k + 1), factor (j + 1)) =
        ((k + 1).factorial : ℝ) * ε ^ (k + 1) / ∏ j ∈ Finset.range (k + 1 + 1), factor j
      rw [Finset.prod_range_succ factor (k + 1), first, last, Nat.factorial_succ, Nat.cast_mul,
        pow_succ]
      field_simp [middle_pos.ne', (factor_pos 0).ne', (factor_pos (k + 1)).ne']
      simp only [factor, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      ring

/-- A normalized nonnegative mixture matching the backward Euler multipliers
at the first `m` consecutive positive rates requires time at least
`m / (1 + m * ε)`. Times and rates here are dimensionless. -/
theorem consecutive_window_lower_bound {J : Type*} [Fintype J] {ε : ℝ}
    (hε : 0 < ε) {m : ℕ} (hm : 0 < m) (T : ℝ≥0) (time : J → ℝ≥0) (weight : J → ℝ)
    (bounded : ∀ j, time j ≤ T) (nonneg : ∀ j, 0 ≤ weight j) (normalized : ∑ j, weight j = 1)
    (moment : ∀ d : ℕ, 0 < d → d ≤ m →
      ∑ j, weight j * Real.exp (-((time j : ℝ) * ((d : ℝ) * ε))) = (1 + (d : ℝ) * ε)⁻¹) :
    (m : ℝ) / (1 + (m : ℝ) * ε) ≤ (T : ℝ) := by
  let node (j : J) := Real.exp (-((time j : ℝ) * ε))
  have power (j : J) (d : ℕ) : node j ^ d = Real.exp (-((time j : ℝ) * ((d : ℝ) * ε))) := by
    rw [show -((time j : ℝ) * ((d : ℝ) * ε)) = (d : ℝ) * (-((time j : ℝ) * ε)) by ring,
      Real.exp_nat_mul]
  have powerMoment (d : ℕ) (hd : d ≤ m) :
      ∑ j, weight j * node j ^ d = (1 + (d : ℝ) * ε)⁻¹ := by
    cases d with
    | zero => simpa using normalized
    | succ d => simpa only [power] using moment (d + 1) (Nat.succ_pos d) hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have base_le (j : J) : node j ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (time j).coe_nonneg hε.le))
  have complement_le (j : J) : 1 - node j ≤ (T : ℝ) * ε := by
    have hexp := Real.add_one_le_exp (-((time j : ℝ) * ε))
    calc
      1 - node j ≤ (time j : ℝ) * ε := by dsimp [node]; linarith only [hexp]
      _ ≤ (T : ℝ) * ε := mul_le_mul_of_nonneg_right (bounded j) hε.le
  have upper : (∑ j, weight j * (1 - node j) ^ (k + 1)) ≤
      (T : ℝ) * ε * ∑ j, weight j * (1 - node j) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [pow_succ, ← mul_assoc]
    calc
      _ ≤ (weight j * (1 - node j) ^ k) * ((T : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left (complement_le j)
          (mul_nonneg (nonneg j) (pow_nonneg (sub_nonneg.mpr (base_le j)) _))
      _ = _ := mul_comm _ _
  let denominator : ℝ := ∏ j ∈ Finset.range (k + 1), (1 + (j : ℝ) * ε)
  let lowerMoment := (k.factorial : ℝ) * ε ^ k / denominator
  have lower_pos : 0 < lowerMoment :=
    div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hε k))
      (Finset.prod_pos fun j _ => by positivity)
  have lower_eq : (∑ j, weight j * (1 - node j) ^ k) = lowerMoment := by
    simpa only [lowerMoment, denominator, pow_zero, mul_one, Nat.cast_zero, zero_add] using
      sum_weighted_complement_power_of_consecutive_moments hε node weight powerMoment
        (d := 0) (k := k) (by omega)
  have higher_eq : (∑ j, weight j * (1 - node j) ^ (k + 1)) =
      ((k.succ : ℝ) / (1 + (k.succ : ℝ) * ε)) * ε * lowerMoment := by
    have higher := sum_weighted_complement_power_of_consecutive_moments hε node weight powerMoment
      (d := 0) (k := k + 1) (by omega)
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add] at higher
    rw [higher, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    simp only [lowerMoment, denominator, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [higher_eq, lower_eq] at upper
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right upper lower_pos) hε

/-- Positive rational spacings already give required windows of unbounded
length as the number of consecutive rates grows. -/
theorem exists_rational_consecutive_window_lower_bound (T : ℝ≥0) :
    ∃ (m : ℕ) (ε : ℚ), 0 < m ∧ 0 < ε ∧
      (T : ℝ) < (m : ℝ) / (1 + (m : ℝ) * (ε : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (T : ℝ))
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos n
  have hmReal : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ε : ℚ := (m : ℚ)⁻¹
  refine ⟨m, ε, hm, inv_pos.mpr (Nat.cast_pos.mpr hm), ?_⟩
  have hlarge : 2 * (T : ℝ) < (m : ℝ) := hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  rw [show (ε : ℝ) = (m : ℝ)⁻¹ by simp [ε], mul_inv_cancel₀ hmReal.ne']
  linarith only [hlarge]

/-- The diagonal generator with the first `m` consecutive rates of spacing `ε`. -/
def consecutiveRateGenerator (m : ℕ) (ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i => (i.val.succ : ℝ) * ε

theorem consecutiveRateGenerator_psd {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (consecutiveRateGenerator m ε).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => mul_nonneg (Nat.cast_nonneg i.val.succ) hε

/-- A unit backward Euler step for the diagonal consecutive generator can be
in the closed-window exact-flow hull only if the window reaches the scalar
moment lower bound. -/
theorem consecutiveRateGenerator_window_lower_bound {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (T : ℝ≥0) (hull : implicitEuler (consecutiveRateGenerator m ε) 1 ∈
      convexHull ℝ (exactFlow (consecutiveRateGenerator m ε) '' Iic T)) :
    (m : ℝ) / (1 + (m : ℝ) * ε) ≤ (T : ℝ) := by
  obtain ⟨J, inst, weight, flow, nonneg, normalized, listed, combined⟩ :=
    mem_convexHull_iff_exists_fintype.mp hull
  letI := inst
  change ∀ j, ∃ t : ℝ≥0, t ≤ T ∧ exactFlow (consecutiveRateGenerator m ε) t = flow j at listed
  choose time bounded hflow using listed
  have same : (∑ j, weight j • exactFlow (consecutiveRateGenerator m ε) (time j)) =
      implicitEuler (consecutiveRateGenerator m ε) 1 := by
    simpa only [hflow] using combined
  apply consecutive_window_lower_bound hε hm T time weight bounded nonneg normalized
  intro d hd hdle
  let i : Fin m := ⟨d - 1, by omega⟩
  let v := EuclideanSpace.single i (1 : ℝ)
  have eigen : (consecutiveRateGenerator m ε).toEuclideanLin v = ((d : ℝ) * ε) • v := by
    apply WithLp.ofLp_injective 2
    change Matrix.diagonal (fun j : Fin m => (j.val.succ : ℝ) * ε) *ᵥ v.ofLp =
      ((d : ℝ) * ε) • v.ofLp
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · subst j
      have hi : i.val.succ = d := by dsimp [i]; omega
      rw [hi]
      simp [v, smul_eq_mul]
    · simp [v, hj, smul_eq_mul]
  let coordinate : Module.End ℝ (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] ℝ :=
    (PiLp.projₗ 2 (fun _ : Fin m => ℝ) i).comp (LinearMap.applyₗ (R := ℝ) v)
  have at_flow (j : J) : coordinate (exactFlow (consecutiveRateGenerator m ε) (time j)) =
      Real.exp (-((time j : ℝ) * ((d : ℝ) * ε))) := by
    change (exactFlow (consecutiveRateGenerator m ε) (time j) v).ofLp i = _
    rw [exactFlow_apply_of_eigen _ eigen]
    simp [v, smul_eq_mul]
  have at_euler : coordinate (implicitEuler (consecutiveRateGenerator m ε) 1) =
      (1 + (d : ℝ) * ε)⁻¹ := by
    change (implicitEuler (consecutiveRateGenerator m ε) 1 v).ofLp i = _
    rw [implicitEuler_apply_of_eigen (consecutiveRateGenerator_psd hε.le) 1
      (mul_nonneg (Nat.cast_nonneg d) hε.le) eigen]
    simp [v, smul_eq_mul]
  simpa only [map_sum, map_smul, smul_eq_mul, at_flow, at_euler] using congrArg coordinate same

/-- Every dimensionless deadline misses a unit backward Euler step for some
positive rational diagonal spectrum. -/
theorem exists_rational_consecutive_generator_no_window (T : ℝ≥0) :
    ∃ (m : ℕ) (ε : ℚ), 0 < m ∧ 0 < ε ∧
      implicitEuler (consecutiveRateGenerator m (ε : ℝ)) 1 ∉ convexHull ℝ
        (exactFlow (consecutiveRateGenerator m (ε : ℝ)) '' Iic T) := by
  obtain ⟨m, ε, hm, hε, tooSmall⟩ := exists_rational_consecutive_window_lower_bound T
  refine ⟨m, ε, hm, hε, fun hull => (not_le_of_gt tooSmall) ?_⟩
  exact consecutiveRateGenerator_window_lower_bound hm (by exact_mod_cast hε) T hull

end

/-- info: 'Max.LossRelative.sum_weighted_complement_power_of_consecutive_moments' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_weighted_complement_power_of_consecutive_moments

/-- info: 'Max.LossRelative.consecutive_window_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_window_lower_bound

/-- info: 'Max.LossRelative.exists_rational_consecutive_window_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rational_consecutive_window_lower_bound

/-- info: 'Max.LossRelative.consecutiveRateGenerator_window_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consecutiveRateGenerator_window_lower_bound

/-- info: 'Max.LossRelative.exists_rational_consecutive_generator_no_window' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rational_consecutive_generator_no_window

end Max.LossRelative
