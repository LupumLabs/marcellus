import Max.BackwardEuler.BackwardEulerPointwiseReflection

/-! # Rank-drop control for the reflected Euler pair

The zeroth output row becomes vacuous at the first coordinate axis. On a nearby
ray it still constrains the two marginal moments of the first base coordinate.
This surviving constraint gives a strict obstruction at a rational cutoff.
-/

namespace Max.BackwardEulerCoupled

open scoped NNReal

set_option autoImplicit false
noncomputable section

/-- A ray through the first coordinate axis, in the first spectral basis. -/
def rankDropState (t : ℝ) : Fin 3 → ℝ := ![1, (9 / 4) * t, -t]

/-- The first row carries a factor `t`. Cancelling it at nonzero `t` recovers
the extra equation that can be imposed at zero along with the two ordinary rows. -/
theorem rank_drop_rows_iff {K : Type*} [Fintype K] (w u v : K → ℝ) (t : ℝ)
    (mass : ∑ k, w k = 1) :
    let m := moment w u v
    reflectedMomentRows w u v (rankDropState t) ↔
      t * ((9 / 4) * m 1 0 - m 2 0 - 19 / 24) = 0 ∧
      m 0 1 - 1 / 2 = t * ((9 / 8) * (m 1 1 - 1 / 4) + (m 2 1 - 1 / 6)) ∧
      m 0 2 - 1 / 3 = t * (-(9 / 4) * (m 1 2 - 1 / 6) + -(1 / 2) * (m 2 2 - 1 / 9)) := by
  dsimp only
  have m00 : moment w u v 0 0 = 1 := by simpa [moment] using mass
  unfold reflectedMomentRows
  constructor
  · intro h
    have first := h 0
    have second := h 1
    have third := h 2
    norm_num [reflection, rankDropState, Fin.sum_univ_three, Matrix.cons_val_two, Fin.ext_iff,
      unitMoment, m00]
      at first second third
    exact ⟨by nlinarith only [first], by nlinarith only [second], by nlinarith only [third]⟩
  · rintro ⟨first, second, third⟩ j
    fin_cases j <;>
      norm_num [reflection, rankDropState, Fin.sum_univ_three, Matrix.cons_val_two, Fin.ext_iff,
        unitMoment, m00] <;>
      nlinarith only [first, second, third]

/-- At the first coordinate axis the two rational atoms `(1, 1/3)` and `(1, 1)`
with weights `3/4` and `1/4` match all the endpoint rows. -/
theorem rank_drop_axis_witness :
    let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let u : Fin 2 → ℝ := fun _ => 1
    let v : Fin 2 → ℝ := ![1 / 3, 1]
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k, u k ∈ Set.Ioc 0 1) ∧ (∀ k, v k ∈ Set.Ioc 0 1) ∧
      (∀ k, 1 / 3 ≤ u k * v k) ∧ reflectedMomentRows w u v (rankDropState 0) := by
  dsimp only
  have mass : ∑ k : Fin 2, (![3 / 4, 1 / 4] : Fin 2 → ℝ) k = 1 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨?_, mass, ?_, ?_, ?_, (rank_drop_rows_iff _ _ _ 0 mass).mpr ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k
    norm_num [Set.mem_Ioc]
  · intro k
    fin_cases k <;> norm_num [Set.mem_Ioc]
  · intro k
    fin_cases k <;> norm_num
  · norm_num [moment, Fin.sum_univ_two]

private def supportPolynomial (u v : ℝ) : ℝ :=
  (9 / 4) * (u + v - 1) + 1 / 2 - u ^ 2 - v ^ 2

private theorem supportPolynomial_nonneg {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hprod : 1 / 4 ≤ u * v) : 0 ≤ supportPolynomial u v := by
  have hsum : 1 ≤ u + v := by
    by_contra! hlt
    have pos : 0 < (1 - (u + v)) * (1 + (u + v)) := by
      exact mul_pos (sub_pos.mpr hlt) (by linarith only [hu.1, hv.1])
    nlinarith only [sq_nonneg (u - v), hprod, pos]
  unfold supportPolynomial
  by_cases hs : u + v ≤ 5 / 4
  · nlinarith only [hprod, mul_nonneg (sub_nonneg.mpr hsum) (sub_nonneg.mpr hs)]
  · have edge := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)
    have chord : 0 ≤ (u + v - 5 / 4) * (3 - (u + v)) :=
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (by linarith only [hu.2, hv.2])
    nlinarith only [edge, chord]

private theorem moment_bounds {K : Type*} [Fintype K] {w u v : K → ℝ}
    (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (hu : ∀ k, u k ∈ Set.Icc 0 1) (hv : ∀ k, v k ∈ Set.Icc 0 1) (i j : ℕ) :
    moment w u v i j ∈ Set.Icc 0 1 := by
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k)
      (mul_nonneg (pow_nonneg (hu k).1 _) (pow_nonneg (hv k).1 _))
  · unfold moment
    rw [← mass]
    exact Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (hw k)
      (mul_le_one₀ (pow_le_one₀ (hu k).1 (hu k).2) (pow_nonneg (hv k).1 _)
        (pow_le_one₀ (hv k).1 (hv k).2))

private theorem abs_linear_combo_le {t a b p r : ℝ} (ht : 0 ≤ t)
    (hp : |p| ≤ 1) (hr : |r| ≤ 1) : |t * (a * p + b * r)| ≤ (|a| + |b|) * t := by
  calc
    _ = t * |a * p + b * r| := by rw [abs_mul, abs_of_nonneg ht]
    _ ≤ t * (|a * p| + |b * r|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) ht
    _ ≤ t * (|a| + |b|) := by
      apply mul_le_mul_of_nonneg_left _ ht
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg a) hp)
        (mul_le_of_le_one_right (abs_nonneg b) hr)
    _ = _ := mul_comm _ _

private theorem supportPolynomial_mean {K : Type*} [Fintype K] (w u v : K → ℝ)
    (mass : ∑ k, w k = 1) :
    (∑ k, w k * supportPolynomial (u k) (v k)) =
      (9 / 4) * moment w u v 1 0 - moment w u v 2 0 +
        (9 / 4) * moment w u v 0 1 - moment w u v 0 2 - 7 / 4 := by
  rw [show (7 / 4 : ℝ) = (∑ k, w k) * (7 / 4) by rw [mass, one_mul]]
  simp only [moment, pow_zero, pow_one, one_mul, mul_one, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold supportPolynomial
  ring

/-- No finite law on the cutoff `1/4` matches all three rows for these nearby
states. Only nodes of positive weight need to meet the cutoff. -/
theorem rank_drop_nearby_no_rows {K : Type*} [Fintype K] {w u v : K → ℝ} {t : ℝ}
    (ht : 0 < t) (hle : t ≤ 1 / 64) (hw : ∀ k, 0 ≤ w k) (mass : ∑ k, w k = 1)
    (hu : ∀ k, u k ∈ Set.Icc 0 1) (hv : ∀ k, v k ∈ Set.Icc 0 1)
    (hprod : ∀ k, 0 < w k → 1 / 4 ≤ u k * v k) :
    ¬ reflectedMomentRows w u v (rankDropState t) := by
  intro rows
  let m := moment w u v
  obtain ⟨first, second, third⟩ := (rank_drop_rows_iff w u v t mass).mp rows
  have uMean : (9 / 4) * m 1 0 - m 2 0 = 19 / 24 :=
    sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left ht.ne')
  have deviation (i j : ℕ) {r : ℝ} (hr : r ∈ Set.Icc 0 1) : |m i j - r| ≤ 1 := by
    have hm := moment_bounds hw mass hu hv i j
    exact abs_le.mpr ⟨by linarith only [hm.1, hr.2], by linarith only [hm.2, hr.1]⟩
  have vMean : |m 0 1 - 1 / 2| ≤ (17 / 8) * t := by
    rw [second]
    have bound := abs_linear_combo_le (a := (9 / 8 : ℝ)) (b := 1) ht.le
      (deviation 1 1 (r := 1 / 4) (by norm_num [Set.mem_Icc]))
      (deviation 2 1 (r := 1 / 6) (by norm_num [Set.mem_Icc]))
    norm_num at bound ⊢
    exact bound
  have vSquareMean : |m 0 2 - 1 / 3| ≤ (11 / 4) * t := by
    rw [third]
    have bound := abs_linear_combo_le (a := -(9 / 4 : ℝ)) (b := -(1 / 2 : ℝ)) ht.le
      (deviation 1 2 (r := 1 / 6) (by norm_num [Set.mem_Icc]))
      (deviation 2 2 (r := 1 / 9) (by norm_num [Set.mem_Icc]))
    norm_num at bound ⊢
    exact bound
  have nonneg : 0 ≤ ∑ k, w k * supportPolynomial (u k) (v k) := by
    apply Finset.sum_nonneg
    intro k _
    rcases (hw k).eq_or_lt with zero | pos
    · rw [← zero, zero_mul]
    · exact mul_nonneg pos.le (supportPolynomial_nonneg (hu k) (hv k) (hprod k pos))
  have upper : (∑ k, w k * supportPolynomial (u k) (v k)) ≤ -1 / 6 + (241 / 32) * t := by
    rw [supportPolynomial_mean w u v mass]
    linarith only [uMean, (abs_le.mp vMean).2, (abs_le.mp vSquareMean).1]
  linarith only [nonneg, upper, hle]

/-- At the first axis the Euler endpoint is attained within the total window `log 3`. -/
theorem rank_drop_axis_pointwise :
    let x := WithLp.toLp 2 (rankDropState 0)
    unitEulerPair firstGenerator secondGenerator x ∈
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 3) := by
  dsimp only
  obtain ⟨hw, mass, hu, hv, support, rows⟩ := rank_drop_axis_witness
  have window : -Real.log (1 / 3 : ℝ) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  rw [← window]
  exact reflected_euler_mem_pointwiseTimeHull_of_rows (rankDropState 0) _ _ _ hu hv hw mass
    (by norm_num) (fun k _ => support k) ((reflectedMomentRows_iff _ _ _ _ mass).mp rows)

/-- Every positive perturbation up to `1/64` defeats even the longer total
window `log 4` for the same ordered pair of unit backward Euler steps. -/
theorem rank_drop_nearby_not_pointwise {t : ℝ} (ht : 0 < t) (hle : t ≤ 1 / 64) :
    let x := WithLp.toLp 2 (rankDropState t)
    unitEulerPair firstGenerator secondGenerator x ∉
      pointwiseTimeHull firstGenerator secondGenerator x (Real.log 4) := by
  dsimp only
  intro feasible
  obtain ⟨K, inst, w, τ, hw, mass, times, eq⟩ := mem_pointwiseTimeHull_iff.mp feasible
  have rows := (reflected_pointwise_mixture_iff_rows (rankDropState t) w τ mass).mp eq
  refine (rank_drop_nearby_no_rows ht hle hw mass ?_ ?_ ?_) rows
  · exact fun k => ⟨(Real.exp_pos _).le, decay_le_one (τ k).1⟩
  · exact fun k => ⟨(Real.exp_pos _).le, decay_le_one (τ k).2⟩
  · intro k _
    have product := total_time_le_iff.mp (times k)
    simpa only [Real.exp_neg, Real.exp_log (show (0 : ℝ) < 4 by norm_num), one_div] using product

/-- info: 'Max.BackwardEulerCoupled.rank_drop_axis_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_drop_axis_pointwise

/-- info: 'Max.BackwardEulerCoupled.rank_drop_nearby_not_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_drop_nearby_not_pointwise

end

end Max.BackwardEulerCoupled
