import Max.Hypotheses.PolyMax.Packing.Signed.Threshold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # From dyadic thresholds to arbitrary cancellation weights

The successive differences of min(κ^α, ρ^m), where ρ = 2^(-α), are
supported at κ ≥ 2^(-(m+1)). The remaining term tends to zero even
when the selection includes roots of complete cancellation.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Filter Finset Topology

set_option autoImplicit false
noncomputable section

private theorem layers {ι : Type*} (Z : Finset ι) (w k : ι → ℝ)
    (nn : ∀ x ∈ Z, 0 ≤ w x) (unit : ∀ x, k x ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hl : 0 ≤ L) (threshold : ∀ m : ℕ,
      (∑ x ∈ Z with ((2:ℝ)^m)⁻¹ ≤ k x, w x) ≤ L * (m + 3 : ℝ))
    {α : ℝ} (ha : 0 < α) :
    (∑ x ∈ Z, k x ^ α * w x) ≤ L * (3 + 1 / (1 - (1/2 : ℝ)^α)) := by
  let ρ := (1/2 : ℝ)^α
  have pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have lt : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have gap := sub_pos.mpr lt
  have powers (m : ℕ) : (((2:ℝ)^m)⁻¹)^α = ρ^m := by
    rw [← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
    simp only [ρ, one_div]
  let D (m : ℕ) := ∑ x ∈ Z, min (k x ^ α) (ρ^m) * w x
  let H (m : ℕ) := ρ^m * L * (m + 3 + 1 / (1 - ρ) : ℝ)
  have step (m : ℕ) : D m - H m ≤ D (m+1) - H (m+1) := by
    have dec : ρ^(m+1) ≤ ρ^m := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) lt.le
    have cost : H m - H (m+1) = (ρ^m - ρ^(m+1)) * (L * (↑(m+1) + 3 : ℝ)) := by
      unfold H
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    suffices D m - D (m+1) ≤ H m - H (m+1) by linarith only [this]
    rw [cost]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (threshold (m+1)) (sub_nonneg.mpr dec))
    unfold D
    rw [← sum_sub_distrib, sum_filter, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [← sub_mul]
    split_ifs with test
    · have low : ρ ^ (m+1) ≤ k x ^ α := by
        rw [← powers]
        exact Real.rpow_le_rpow (by positivity) test ha.le
      rw [min_eq_right low]
      exact mul_le_mul_of_nonneg_right (sub_le_sub (min_le_right _ _) (le_refl _)) (nn x hx)
    have high : k x ^ α ≤ ρ ^ (m+1) := by
      rw [← powers]
      exact Real.rpow_le_rpow (unit x).1 (le_of_not_ge test) ha.le
    rw [min_eq_left (high.trans dec), min_eq_left high, sub_self, zero_mul, mul_zero]
  have base (m : ℕ) : D 0 - H 0 ≤ D m - H m := by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (step m)
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).mul_const (∑ x ∈ Z, w x)
  rw [zero_mul] at limit
  have main : D 0 - H 0 ≤ 0 := by
    apply ge_of_tendsto' limit
    intro m
    refine (base m).trans ((sub_le_self _ (show 0 ≤ H m by unfold H; positivity)).trans ?_)
    rw [mul_sum]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (min_le_right _ _) (nn x hx)
  have low (x) : k x ^ α ≤ 1 := Real.rpow_le_one (unit x).1 (unit x).2 ha.le
  simpa only [D, H, pow_zero, one_mul, Nat.cast_zero, zero_add, min_eq_left (low _)] using
    sub_nonpos.mp main

variable {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {Z : Finset Space} {r : Space → ℝ} {C : ℝ}

private theorem factor_nonneg (b : LocalBound p q C) : 0 ≤ 320 * C * ((n : ℝ) - 1) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  exact mul_nonneg (mul_nonneg (by norm_num) b.nonneg) (sub_nonneg.mpr one)

/-- Sum over any selection, imposing a positive real threshold only inside the sum. -/
theorem Selection.log_of_local (sel : Selection p q Z r) (act : ∃ i, q i ≠ 0)
    (b : LocalBound p q C) {η : ℝ} (pos : 0 < η) (le : η ≤ 1) :
    (∑ x ∈ Z with η ≤ cancellation p q x, r x ^ 2 / lengthSq p |q| x) ≤
      320 * C * ((n:ℝ) - 1) * (Real.log (1/η) / Real.log 2 + 4) := by
  have two := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let u := Real.log (1/η) / Real.log 2
  have nonneg : 0 ≤ u := div_nonneg (Real.log_nonneg ((one_le_div pos).mpr le)) two.le
  have small : ((2:ℝ)^⌈u⌉₊)⁻¹ ≤ η := by
    rw [inv_le_comm₀ (by positivity) pos, ← one_div,
      ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact (div_le_iff₀ two).mp (Nat.le_ceil u)
  let W := Z.filter fun x => η ≤ cancellation p q x
  have t := (sel.mono (show W ⊆ Z from filter_subset _ _)).threshold_of_local act b ⌈u⌉₊
    (fun _ hx => small.trans (mem_filter.mp hx).2)
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (factor_nonneg b))
  change (⌈u⌉₊:ℝ) + 3 ≤ u + 4
  linarith only [Nat.ceil_lt_add_one nonneg]

/-- The total for every power κ^α, α > 0. Complete cancellation is allowed. -/
theorem Selection.power_of_local (sel : Selection p q Z r) (act : ∃ i, q i ≠ 0)
    (b : LocalBound p q C) {α : ℝ} (ha : 0 < α) :
    (∑ x ∈ Z, cancellation p q x ^ α * (r x ^ 2 / lengthSq p |q| x)) ≤
      320 * C * ((n:ℝ) - 1) * (3 + 1 / (1 - (1/2:ℝ)^α)) := by
  apply layers Z _ _ _ (cancellation_mem p q) (factor_nonneg b) _ ha
  · intro x hx
    have lower := lengthSq_abs_lower act (sel.root x hx).1
      (show (0:ℝ) ≤ 0 from le_rfl) (fun _ => dist_nonneg)
    exact div_nonneg (sq_nonneg _) ((sq_nonneg _).trans lower)
  intro m
  exact (sel.mono (filter_subset _ _)).threshold_of_local act b m
    (fun _ hx => (mem_filter.mp hx).2)

end
end Max.Hypotheses.PolyMax.Packing
