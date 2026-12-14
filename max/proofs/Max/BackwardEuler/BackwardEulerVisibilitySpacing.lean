import Max.BackwardEuler.BackwardEulerMissingPureMoments
import Max.BackwardEuler.BackwardEulerSpectralVisibilityFixtures

/-! # Physical spacing can restore Euler window additivity

The unit moment table with the first pure moment missing gives different
deadlines for equal spacings and for a second spacing of one quarter.
-/

namespace Max.BackwardEulerCoupled

open Set
open scoped NNReal

set_option autoImplicit false
noncomputable section

private def spacingBracket (x y : ℝ) : ℝ := 6 * x * y - x + 2 * y - 1

private def spacingTest (x y : ℝ) : ℝ := (1 - x) * (1 - y) * spacingBracket x y

private theorem spacingBracket_pos {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : 0 ≤ y)
    (short : (1 : ℝ) / 243 < x * y ^ 4) : 0 < spacingBracket x y := by
  have x_nonneg := hx.1
  have one_add_pos : 0 < 1 + x := by linarith only [x_nonneg]
  have linear_pos : 0 < 6 * x + 2 := by linarith only [x_nonneg]
  have cube : x ^ 3 ≤ x := by
    nlinarith only [mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
      one_add_pos.le]
  have factor : 0 ≤ 16 + 45 * x + 18 * x ^ 2 - 27 * x ^ 3 := by
    nlinarith only [hx.1, cube, sq_nonneg x]
  have fourth : 243 * x * (1 + x) ^ 4 ≤ (6 * x + 2) ^ 4 := by
    nlinarith only [mul_nonneg (sq_nonneg (3 * x - 1)) factor]
  have raised : (1 + x) ^ 4 < ((6 * x + 2) * y) ^ 4 := calc
    _ < (243 * x * (1 + x) ^ 4) * y ^ 4 := by
      have scale := mul_lt_mul_of_pos_right short (show 0 < 243 * (1 + x) ^ 4 by positivity)
      nlinarith only [scale]
    _ ≤ (6 * x + 2) ^ 4 * y ^ 4 := mul_le_mul_of_nonneg_right fourth (by positivity)
    _ = _ := by rw [mul_pow]
  have bound := lt_of_pow_lt_pow_left₀ 4 (mul_nonneg linear_pos.le hy) raised
  unfold spacingBracket
  linarith only [bound]

variable {K : Type*} [Fintype K]

private theorem spacingTest_mean (w x y : K → ℝ) (mass : ∑ k, w k = 1)
    (rows : matchesMissingPureUnitTable w x y) : ∑ k, w k * spacingTest (x k) (y k) = 0 := by
  have expansion : (∑ k, w k * spacingTest (x k) (y k)) =
      3 * moment w x y 0 1 + moment w x y 2 0 - 2 * moment w x y 0 2 +
        4 * moment w x y 1 1 - 7 * moment w x y 2 1 - 4 * moment w x y 1 2 +
        6 * moment w x y 2 2 - 1 := by
    rw [← mass]
    simp only [moment, pow_zero, pow_one, one_mul, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold spacingTest spacingBracket
    ring
  have m01 := rows 0 1 (by decide)
  have m02 := rows 0 2 (by decide)
  have m11 := rows 1 1 (by decide)
  have m12 := rows 1 2 (by decide)
  have m20 := rows 2 0 (by decide)
  have m21 := rows 2 1 (by decide)
  have m22 := rows 2 2 (by decide)
  norm_num [unitMoment] at m01 m02 m11 m12 m20 m21 m22
  rw [expansion, m01, m02, m11, m12, m20, m21, m22]
  norm_num

/-- The same table as the equal-spacing missing-pure example cannot improve
on the product cutoff in the physical domain `x * y^4 > 1/243`. -/
theorem missingPure_quarterSpacing_no_short_law {w x y : K → ℝ} (hw : ∀ k, 0 ≤ w k)
    (mass : ∑ k, w k = 1) (hx : ∀ k, x k ∈ Icc 0 1) (hy : ∀ k, y k ∈ Icc 0 1)
    (short : ∀ k, 0 < w k → (1 : ℝ) / 243 < x k * y k ^ 4) :
    ¬ matchesMissingPureUnitTable w x y := by
  intro rows
  have test_nonneg (k : K) : 0 ≤ w k * spacingTest (x k) (y k) := by
    rcases (hw k).eq_or_lt with zero | pos
    · rw [← zero, zero_mul]
    · exact mul_nonneg pos.le (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hx k).2) (sub_nonneg.mpr (hy k).2))
        (spacingBracket_pos (hx k) (hy k).1 (short k pos)).le)
  have test_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => test_nonneg k).mp
    (spacingTest_mean w x y mass rows)
  have edge (k : K) : w k * ((1 - x k) * (1 - y k)) = 0 := by
    rcases (hw k).eq_or_lt with zero | pos
    · rw [← zero, zero_mul]
    have bracket := spacingBracket_pos (hx k) (hy k).1 (short k pos)
    have gone := (mul_eq_zero.mp (test_zero k (Finset.mem_univ k))).resolve_left pos.ne'
    exact mul_eq_zero.mpr (Or.inr ((mul_eq_zero.mp gone).resolve_right bracket.ne'))
  have eMean : (∑ k, w k * ((1 - x k) * (1 - y k))) =
      1 - moment w x y 1 0 - moment w x y 0 1 + moment w x y 1 1 := by
    conv_rhs => rw [← mass]
    simp only [moment, pow_zero, pow_one, mul_one, one_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have m01 := rows 0 1 (by decide)
  have m11 := rows 1 1 (by decide)
  have m20 := rows 2 0 (by decide)
  norm_num [unitMoment] at m01 m11 m20
  have m10 : moment w x y 1 0 = 3 / 4 := by
    simp only [edge, Finset.sum_const_zero, m01, m11] at eMean
    linarith only [eMean]
  have varMean : (∑ k, w k * (x k - 3 / 4) ^ 2) =
      moment w x y 2 0 - (3 / 2) * moment w x y 1 0 + (9 / 16) * ∑ k, w k := by
    simp only [moment, pow_zero, pow_one, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have var := Finset.sum_nonneg (s := Finset.univ) fun k _ => mul_nonneg (hw k) (sq_nonneg (x k - 3 / 4))
  rw [varMean, mass, m10, m20] at var
  norm_num at var

/-- Physical times convert the observed table to the total lower bound
`5 * log 3` when the second spacing is one quarter. -/
theorem missingPure_quarterSpacing_time_le {w : K → ℝ} {t : K → ℝ≥0 × ℝ≥0} {H : ℝ}
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (support : ∀ k, 0 < w k → ((t k).1 : ℝ) + (t k).2 ≤ H)
    (rows : matchesMissingPureUnitTable w (fun k => decay (t k).1)
      (fun k => scaledDecay (1 / 4) (t k).2)) :
    5 * Real.log 3 ≤ H := by
  by_contra! short
  refine missingPure_quarterSpacing_no_short_law hw mass ?_ ?_ ?_ rows
  · exact fun k => ⟨(Real.exp_pos _).le, decay_le_one (t k).1⟩
  · intro k
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  · intro k pos
    calc
      (1 : ℝ) / 243 = Real.exp (-(5 * Real.log 3)) := by
        have exp5 : Real.exp (5 * Real.log 3) = 243 := by
          have power := Real.exp_nat_mul (Real.log 3) 5
          norm_num [Real.exp_log (show (0 : ℝ) < 3 by norm_num)] at power
          exact power
        rw [Real.exp_neg, exp5]
        norm_num
      _ < Real.exp (-((t k).1 + (t k).2 : ℝ)) := Real.exp_lt_exp.mpr (by linarith [support k pos])
      _ = _ := by
        rw [decay, scaledDecay, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring

private theorem quarterSpacing_product_rule :
    ∃ (w : Fin 2 × Fin 2 → ℝ) (t : Fin 2 × Fin 2 → ℝ≥0 × ℝ≥0),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
        (∀ k, ((t k).1 : ℝ) + (t k).2 ≤ 5 * Real.log 3) ∧
        matchesMissingPureUnitTable w (fun k => decay (t k).1)
          (fun k => scaledDecay (1 / 4) (t k).2) := by
  obtain ⟨w, t, hw, mass, support, rows⟩ := unitQuadratic_product_rule
  have stretch (u : ℝ≥0) : scaledDecay (1 / 4) (4 * u) = decay u := by
    unfold scaledDecay decay
    congr 1
    rw [NNReal.coe_mul]
    norm_num
    ring
  refine ⟨w, fun k => ((t k).1, 4 * (t k).2), hw, mass, fun k => ?_, ?_⟩
  · have first := (support k).1
    have second := (support k).2
    change ((t k).1 : ℝ) + ((4 * (t k).2 : ℝ≥0) : ℝ) ≤ 5 * Real.log 3
    rw [NNReal.coe_mul]
    norm_num
    linarith only [first, second]
  · intro i j _
    simp_rw [stretch]
    exact rows i j

open SpectralVisibility

/-- The same missing-pure overlap with the second generator scaled by a quarter. -/
def quarterSpacedGenerator : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • conjugateGenerator missingFirstPure

private theorem quarterSpacing_mixture_iff (w : K → ℝ) (t : K → ℝ≥0 × ℝ≥0) :
    (∑ k, w k • exactPair firstGenerator quarterSpacedGenerator (t k)) =
      eulerPair firstGenerator quarterSpacedGenerator (1, 4) ↔
    matchesMissingPureUnitTable w (fun k => decay (t k).1)
      (fun k => scaledDecay (1 / 4) (t k).2) := by
  have hβ : (0 : ℝ≥0) < 1 / 4 := by norm_num
  have inv : ((1 / 4 : ℝ≥0)⁻¹) = 4 := by norm_num
  have coe : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  simpa only [inv, coe, quarterSpacedGenerator, matchesMissingPureUnitTable, ne_eq, missingFirstPure_eq_zero_iff]
    using scaled_conjugate_mixture_iff_mixed_moments missingFirstPure missingFirstPure_orthogonal hβ w t

/-- The unit moment table with the same missing pure entry is additive for
the chronological Euler durations one and four at physical spacings one and a quarter. -/
theorem missingFirstPure_sharp_quarterSpacing_total_time (H : ℝ) :
    eulerPair firstGenerator quarterSpacedGenerator (1, 4) ∈
      totalTimeHull firstGenerator quarterSpacedGenerator H ↔ 5 * Real.log 3 ≤ H := by
  rw [mem_totalTimeHull_iff]
  constructor
  · rintro ⟨K, inst, w, t, hw, mass, ht, eq⟩
    exact missingPure_quarterSpacing_time_le hw mass (fun k _ => ht k)
      ((quarterSpacing_mixture_iff w t).1 eq)
  · intro h
    obtain ⟨w, t, hw, mass, ht, rows⟩ := quarterSpacing_product_rule
    exact ⟨Fin 2 × Fin 2, inferInstance, w, t, hw, mass, fun k => (ht k).trans h,
      (quarterSpacing_mixture_iff w t).2 rows⟩

/-- info: 'Max.BackwardEulerCoupled.missingFirstPure_sharp_quarterSpacing_total_time' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missingFirstPure_sharp_quarterSpacing_total_time

end

end Max.BackwardEulerCoupled
