import Max.Hypotheses.Electrostatics.PolarProducts
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Lagrange

/-! # Interpolation on quadratically separated samples in [−1,1] -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false

open Polynomial Finset

variable {m : ℕ} {x : ℕ → ℝ} {A t δ : ℝ}

private theorem cardinal_bound (pos : 0 ≤ A)
    (sep : ∀ i j, i < j → j ≤ m → ((j-i:ℕ):ℝ)^2 ≤ A * (x j - x i))
    (inside : ∀ i ≤ m, |x i| ≤ 1) (ht : |t| ≤ 1) (i : ℕ) (hi : i ∈ range (m+1)) :
    (m.factorial : ℝ)^2 * |(Lagrange.basis (range (m+1)) x i).eval t| ≤
      (m.choose i : ℝ)^2 * (2*A)^m := by
  let s := (range (m+1)).erase i
  have num : ∏ j ∈ s, |t - x j| ≤ 2^m := by
    calc
      _ ≤ ∏ _j ∈ s, (2:ℝ) := by
        refine prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => ?_
        have hx := inside j (mem_range_succ_iff.mp (mem_erase.mp hj).2)
        exact (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
  have den := spaced_product pos sep i (mem_range_succ_iff.mp hi)
  have ne : (∏ j ∈ s, |x i - x j|) ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at den
    exact (not_lt.mpr den) (by have := Nat.factorial_pos m; positivity)
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
    eval_X, abs_prod, abs_mul, abs_inv, prod_mul_distrib, prod_inv_distrib]
  rw [← mul_assoc, ← div_eq_mul_inv]
  have le := (div_le_iff₀ (lt_of_le_of_ne (prod_nonneg fun _ _ => abs_nonneg _) (Ne.symm ne))).mpr den
  exact (mul_le_mul le num (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq (by
    rw [mul_pow]; ring)

/-- Summing the squared binomial weights keeps the central binomial coefficient.
The bound also covers a constant polynomial and one sample. -/
theorem interpolate_bound {W : ℝ[X]} (dw : W.natDegree ≤ m) (pos : 0 ≤ A)
    (sep : ∀ i j, i < j → j ≤ m → ((j-i:ℕ):ℝ)^2 ≤ A * (x j - x i))
    (inside : ∀ i ≤ m, |x i| ≤ 1) (small : ∀ i ≤ m, |W.eval (x i)| ≤ δ)
    (ht : |t| ≤ 1) :
    (m.factorial : ℝ)^2 * |W.eval t| ≤ ((2*m).choose m : ℝ) * (2*A)^m * δ := by
  have inc (i j : ℕ) (lt : i < j) (hj : j ≤ m) : x i < x j := by
    have diff := Nat.sub_pos_of_lt lt
    have h := lt_of_lt_of_le (by positivity : (0:ℝ) < ((j-i:ℕ):ℝ)^2) (sep i j lt hj)
    exact sub_pos.mp (pos_of_mul_pos_right h pos)
  have inj : Set.InjOn x ↑(range (m+1)) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact ((inc i j lt (mem_range_succ_iff.mp hj)).ne eq).elim
    · exact eq'
    · exact ((inc j i gt (mem_range_succ_iff.mp hi)).ne eq.symm).elim
  have deg : W.degree < ↑(range (m+1)).card := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dw)
  rw [Lagrange.eq_interpolate inj deg, Lagrange.interpolate_apply, eval_finsetSum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [← Nat.sum_range_choose_sq, Nat.cast_sum, sum_mul, sum_mul, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [eval_mul, eval_C, abs_mul, mul_comm |W.eval _|, ← mul_assoc, Nat.cast_pow]
  exact mul_le_mul (cardinal_bound pos sep inside ht i hi) (small i (mem_range_succ_iff.mp hi))
    (abs_nonneg _) (by positivity)

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
