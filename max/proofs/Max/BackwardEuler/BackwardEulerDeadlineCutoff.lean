import Max.BackwardEuler.BackwardEulerCoupledMoments
import Max.BackwardEuler.BackwardEulerTransformedCutoff
import Max.BackwardEuler.BackwardEulerWindowMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-! # One-sided exponential evidence for backward Euler deadlines -/

namespace Max.LossRelative

set_option autoImplicit false
noncomputable section

/-- The Taylor sum through degree `N`, including the constant term. -/
def taylorLower (N : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), z ^ i / (i.factorial : ℝ)

/-- The Taylor sum with a geometric majorant for the omitted terms. -/
def taylorUpper (N : ℕ) (z : ℝ) : ℝ :=
  taylorLower N z + z ^ (N + 1) / (((N + 1).factorial : ℝ) * (1 - z / ((N : ℝ) + 2)))

/-- For `z < N+2`, the omitted terms are bounded by a geometric series
starting at the first omitted term, with ratio `z / (N+2)`. -/
theorem exp_le_taylorUpper (N : ℕ) {z : ℝ} (hz : 0 ≤ z) (hN : z < (N : ℝ) + 2) :
    Real.exp z ≤ taylorUpper N z := by
  let term (i : ℕ) := z ^ i / (i.factorial : ℝ)
  let ratio := z / ((N : ℝ) + 2)
  have divisor_pos : 0 < (N : ℝ) + 2 := by positivity
  have ratio_nonneg : 0 ≤ ratio := div_nonneg hz divisor_pos.le
  have ratio_lt_one : ratio < 1 := (div_lt_one divisor_pos).mpr hN
  have factorial_pos : 0 < ((N + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (N + 1)
  have bound (i : ℕ) : term (i + (N + 1)) ≤ term (N + 1) * ratio ^ i := by
    have factorial_bound : ((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ i ≤
        ((i + (N + 1)).factorial : ℝ) := by
      exact_mod_cast (show (N + 1).factorial * (N + 2) ^ i ≤ (i + (N + 1)).factorial from by
        rw [Nat.add_comm i (N + 1)]
        exact Nat.factorial_mul_pow_le_factorial)
    calc
      _ ≤ z ^ (i + (N + 1)) / (((N + 1).factorial : ℝ) * ((N : ℝ) + 2) ^ i) :=
        div_le_div_of_nonneg_left (pow_nonneg hz _) (mul_pos factorial_pos (pow_pos divisor_pos i))
          factorial_bound
      _ = _ := by
        change _ = (z ^ (N + 1) / ((N + 1).factorial : ℝ)) * (z / ((N : ℝ) + 2)) ^ i
        rw [Nat.add_comm i (N + 1), pow_add, div_pow, div_mul_div_comm]
  have summable : Summable term := Real.summable_pow_div_factorial z
  have tail : Summable (fun i => term (i + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr summable
  have majorant : HasSum (fun i : ℕ => term (N + 1) * ratio ^ i)
      (term (N + 1) * (1 - ratio)⁻¹) :=
    (hasSum_geometric_of_lt_one ratio_nonneg ratio_lt_one).mul_left (term (N + 1))
  calc
    Real.exp z = taylorLower N z + ∑' i, term (i + (N + 1)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (summable.sum_add_tsum_nat_add (N + 1)).symm
    _ ≤ taylorLower N z + term (N + 1) * (1 - ratio)⁻¹ := by
      rw [← majorant.tsum_eq]
      exact add_le_add (le_refl _) (tail.tsum_le_tsum bound majorant.summable)
    _ = taylorUpper N z := by
      unfold taylorUpper
      dsimp [term, ratio]
      rw [← div_eq_mul_inv, div_div]

/-- An upper exponential certificate validates a lower bound on the true base cutoff. -/
theorem le_exp_neg_of_taylor_upper {z c : ℝ} {N : ℕ} (hz : 0 ≤ z) (hN : z < (N : ℝ) + 2)
    (hc : 0 ≤ c) (upper : c * taylorUpper N z ≤ 1) : c ≤ Real.exp (-z) := by
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos z)]
  exact (mul_le_mul_of_nonneg_left (exp_le_taylorUpper N hz hN) hc).trans upper

/-- At the sharp quadratic cutoff, degree two fails the lower Taylor test and
degree three proves the required containment for the same cutoff. -/
theorem six_fifths_taylor_control :
    (1 / 3 : ℝ) * taylorLower 2 (6 / 5) = 73 / 75 ∧
    (1 / 3 : ℝ) * taylorLower 3 (6 / 5) = 401 / 375 ∧
    Real.exp (-(6 / 5 : ℝ)) ≤ 1 / 3 := by
  have square : (1 / 3 : ℝ) * taylorLower 2 (6 / 5) = 73 / 75 := by
    norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  have cube : (1 / 3 : ℝ) * taylorLower 3 (6 / 5) = 401 / 375 := by
    norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  refine ⟨square, cube, exp_neg_le_of_taylor_lower (terms := 4) (by norm_num) (by norm_num) ?_⟩
  change 1 ≤ (1 / 3 : ℝ) * taylorLower 3 (6 / 5)
  rw [cube]
  norm_num

/-- Degree two fails at every cutoff up to the sharp quadratic cutoff. -/
theorem six_fifths_degree_two_fails {c : ℝ} (hc : c ≤ 1 / 3) :
    c * taylorLower 2 (6 / 5) < 1 := by
  have nonneg : 0 ≤ taylorLower 2 (6 / 5) := by
    norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  exact (mul_le_mul_of_nonneg_right hc nonneg).trans_lt (by rw [six_fifths_taylor_control.1]; norm_num)

/-- The degree-two upper evidence used for quadratic exclusion at time one. -/
theorem unit_time_taylor_control :
    taylorUpper 2 1 = 49 / 18 ∧
    (7 / 20 : ℝ) * taylorUpper 2 1 = 343 / 360 ∧
    (7 / 20 : ℝ) ≤ Real.exp (-1) := by
  have upper : taylorUpper 2 1 = 49 / 18 := by
    norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]
  have product : (7 / 20 : ℝ) * taylorUpper 2 1 = 343 / 360 := by rw [upper]; norm_num
  refine ⟨upper, product, le_exp_neg_of_taylor_upper (N := 2) (by norm_num) (by norm_num)
    (by norm_num) ?_⟩
  rw [product]
  norm_num

/-- The second-order upper series test puts the half-time base above the mean target. -/
theorem half_time_taylor_control :
    taylorUpper 2 (1 / 2) = 277 / 168 ∧
    (3 / 5 : ℝ) * taylorUpper 2 (1 / 2) = 277 / 280 ∧
    (3 / 5 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  have upper : taylorUpper 2 (1 / 2) = 277 / 168 := by
    norm_num [taylorUpper, taylorLower, Finset.sum_range_succ, Nat.factorial]
  have product : (3 / 5 : ℝ) * taylorUpper 2 (1 / 2) = 277 / 280 := by rw [upper]; norm_num
  refine ⟨upper, product, ?_⟩
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ (3 / 5 : ℝ) * taylorUpper 2 (1 / 2) :=
      mul_le_mul_of_nonneg_left (exp_le_taylorUpper 2 (by norm_num) (by norm_num)) (by norm_num)
    _ < 1 := by rw [product]; norm_num

/-- The rational cutoff used for rates `1,n` at unit spacing. -/
def unitDegreeCutoff (n : ℕ) : ℝ := ((n : ℝ) - 1) / (2 * (n : ℝ))

private theorem unit_degree_cutoff_bounds {n : ℕ} (hn : 4 ≤ n) :
    0 < unitDegreeCutoff n ∧ unitDegreeCutoff n < 1 / 2 ∧ 1 ≤ unitDegreeCutoff n * taylorLower 3 1 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have denominator_pos : 0 < 2 * (n : ℝ) := by linarith only [hn']
  have pos : 0 < unitDegreeCutoff n := div_pos (by linarith only [hn']) denominator_pos
  have less : unitDegreeCutoff n < 1 / 2 := (div_lt_iff₀ denominator_pos).mpr (by linarith)
  have lower : (3 / 8 : ℝ) ≤ unitDegreeCutoff n :=
    (le_div_iff₀ denominator_pos).mpr (by linarith only [hn'])
  have cube : taylorLower 3 1 = 8 / 3 := by
    norm_num [taylorLower, Finset.sum_range_succ, Nat.factorial]
  refine ⟨pos, less, ?_⟩
  rw [cube]
  linarith only [lower]

private theorem unit_degree_cutoff_numerator {n : ℕ} (hn : 4 ≤ n) :
    (1 - (1 + (n : ℝ))⁻¹) * unitDegreeCutoff n + (1 + (n : ℝ))⁻¹ - 1 / 2 = 0 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have nonzero : (n : ℝ) ≠ 0 := by linarith only [hn']
  have succ_nonzero : 1 + (n : ℝ) ≠ 0 := by linarith only [hn']
  unfold unitDegreeCutoff
  field_simp [nonzero, succ_nonzero]
  ring

/-- Every admissible quadratic law forces its base cutoff at or below `1/3`. -/
theorem quadratic_cutoff_le_one_third {J : Type*} [Fintype J] {c : ℝ} {node weight : J → ℝ}
    (law : TransformedCutoffLaw 1 1 2 c node weight) : c ≤ 1 / 3 := by
  have lower (j : J) : c ≤ node j := by simpa only [pow_one] using (law.support j).2
  have dual := Max.BackwardEulerCoupled.scalar_support_dual weight node law.nonneg
    (fun j => (law.support j).1.2) lower
  have first := law.moment_k
  have second := law.moment_n
  norm_num [eulerPowerMoment] at first second
  rw [law.mass, first, second] at dual
  linarith only [dual]

/-- At `6/5` the sharp quadratic atoms pass the cubic Taylor deadline test. -/
theorem quadratic_six_fifths_admission :
    TransformedCutoffLaw 1 1 2 (Real.exp (-(6 / 5 : ℝ)))
      (![1 / 3, 1] : Fin 2 → ℝ) (![3 / 4, 1 / 4] : Fin 2 → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro j
    refine ⟨?_, six_fifths_taylor_control.2.2.trans ?_⟩
    · fin_cases j <;> norm_num [Set.mem_Ioc]
    · fin_cases j <;> norm_num
  · norm_num [eulerPowerMoment, Fin.sum_univ_two]
  · norm_num [eulerPowerMoment, Fin.sum_univ_two]

/-- At time one the quadratic support test excludes the two Euler moments. -/
theorem unit_time_quadratic_exclusion {J : Type*} [Fintype J] {node weight : J → ℝ} :
    ¬ TransformedCutoffLaw 1 1 2 (Real.exp (-1)) node weight := by
  intro law
  linarith only [quadratic_cutoff_le_one_third law, unit_time_taylor_control.2.2]

/-- At half time even the first moment of the rate-one mode is impossible. -/
theorem half_time_mean_obstruction {J : Type*} [Fintype J] {n : ℕ} {node weight : J → ℝ} :
    ¬ TransformedCutoffLaw 1 1 n (Real.exp (-(1 / 2 : ℝ))) node weight := by
  intro law
  have mean := law.cutoff_le_mean
  norm_num [eulerPowerMoment] at mean
  linarith only [mean, half_time_taylor_control.2.2]

/-- The cubic Taylor check and the vanishing cutoff expression certify
unit-time admission at every natural second rate of at least four. -/
theorem unit_degree_cutoff_evidence {n : ℕ} (hn : 4 ≤ n) :
    let c := unitDegreeCutoff n
    0 < c ∧ c < eulerPowerMoment 1 1 ∧ 1 ≤ c * taylorLower 3 1 ∧
      Real.exp (-1) ≤ c ∧ transformedCutoffR 1 1 n c = 0 := by
  dsimp only
  obtain ⟨pos, less, cubic⟩ := unit_degree_cutoff_bounds hn
  refine ⟨pos, ?_, cubic, exp_neg_le_of_taylor_lower (terms := 4) (by norm_num) pos.le cubic, ?_⟩
  · rw [show eulerPowerMoment 1 1 = (1 / 2 : ℝ) by norm_num [eulerPowerMoment]]
    exact less
  · have numerator : (1 - eulerPowerMoment 1 n) * unitDegreeCutoff n +
        eulerPowerMoment 1 n - eulerPowerMoment 1 1 = 0 := by
      simpa only [eulerPowerMoment, one_mul, Nat.cast_one,
        show (1 + 1 : ℝ)⁻¹ = 1 / 2 by norm_num] using unit_degree_cutoff_numerator hn
    simp only [transformedCutoffR, numerator, zero_div]

/-- The zero branch of the cutoff test yields an actual three-node law at time one. -/
theorem unit_degree_admission {n : ℕ} (hn : 4 ≤ n) :
    TransformedCutoffLaw 1 1 n (Real.exp (-1)) (transformedCutoffNodes 1 1 (unitDegreeCutoff n))
      (transformedCutoffWeights 1 1 n (unitDegreeCutoff n)) := by
  obtain ⟨pos, less, _cubic, contained, cancel⟩ := unit_degree_cutoff_evidence hn
  have law := transformedCutoffLaw_of_test (γ := 1) (k := 1) (n := n) (by norm_num) (by norm_num)
    (by omega) pos less (Or.inl cancel.le)
  exact ⟨law.nonneg, law.mass, fun j => ⟨(law.support j).1, contained.trans (law.support j).2⟩,
    law.moment_k, law.moment_n⟩

/-- The degree in the compact 61-bit example is covered by the same symbolic proof. -/
theorem degree_61_bit_admission :
    ∃ node weight : Fin 3 → ℝ, TransformedCutoffLaw 1 1 (2 ^ 61 - 2) (Real.exp (-1)) node weight :=
  ⟨_, _, unit_degree_admission (n := 2 ^ 61 - 2) (by norm_num)⟩

/-- info: 'Max.LossRelative.exp_le_taylorUpper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exp_le_taylorUpper

/-- info: 'Max.LossRelative.le_exp_neg_of_taylor_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_exp_neg_of_taylor_upper

/-- info: 'Max.LossRelative.half_time_mean_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms half_time_mean_obstruction

/-- info: 'Max.LossRelative.unit_degree_admission' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_degree_admission

end

end Max.LossRelative
