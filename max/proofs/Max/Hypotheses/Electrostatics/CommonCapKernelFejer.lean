import Max.Hypotheses.Electrostatics.CommonCapLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! # A polynomial localized at the pole by the Fejér kernel -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Chebyshev

/-- The polynomial quotient `(1 - T n) / (1 - X)`, including the removable
singularity at the pole. -/
private def fejer : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * X * fejer (n+1) - fejer n + 2

private theorem fejer_degree (n : ℕ) : (fejer n).natDegree ≤ n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp [fejer]
  | more n ih jh =>
    rw [fejer]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_mul_le.trans ?_) (by omega))) ?_)
    · have le : ((2:ℝ[X]) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
      omega
    · simp

private theorem fejer_eq (n : ℕ) (x : ℝ) :
    (1-x) * (fejer n).eval x = 1 - (T ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp [fejer]
  | more n ih jh =>
    rw [fejer, Nat.cast_add, Nat.cast_ofNat, T_add_two]
    rw [Nat.cast_succ] at jh
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_ofNat]
    linear_combination 2 * x * jh - ih

private theorem fejer_diff (n : ℕ) (x : ℝ) :
    (fejer (n+2)).eval x - (fejer (n+1)).eval x =
      (fejer (n+1)).eval x - (fejer n).eval x + 2 * (T ℝ (n+1 : ℕ)).eval x := by
  rw [fejer]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_ofNat]
  linear_combination -2 * fejer_eq (n+1) x

private theorem fejer_upper {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    (fejer n).eval x ≤ (n:ℝ)^2 ∧
    (fejer (n+1)).eval x - (fejer n).eval x ≤ 2*(n:ℝ)+1 := by
  induction n with
  | zero => simp [fejer]
  | succ n ih =>
    rw [fejer_diff, Nat.cast_succ]
    constructor
    · linarith [ih.1, ih.2]
    · linarith [ih.2, (eval_T_real_mem_Icc (↑(n+1 : ℕ)) hx).2]

private theorem fejer_lower {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) (n : ℕ)
    (close : (1-x)*(n:ℝ)^2 ≤ 1/2) :
    (n:ℝ)^2 / 2 ≤ (fejer n).eval x ∧
    (n:ℝ)+1/2 ≤ (fejer (n+1)).eval x - (fejer n).eval x := by
  induction n with
  | zero => norm_num [fejer]
  | succ n ih =>
    have step : (1-x)*(n:ℝ)^2 ≤ 1/2 := by
      refine le_trans ?_ close
      gcongr
      exact sub_nonneg.mpr hx.2
      omega
    have bound := (mul_le_mul_of_nonneg_left (fejer_upper hx (n+1)).1
      (sub_nonneg.mpr hx.2)).trans close
    rw [fejer_eq] at bound
    rw [fejer_diff, Nat.cast_succ]
    constructor <;> linarith [(ih step).1, (ih step).2]

/-- A Fejér kernel of height one. Its tail decays inversely with the
distance from the pole and it stays above half height on a smaller cap. -/
theorem cap_kernel {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) :
    ∃ H : ℝ[X], (H.natDegree:ℝ) * Real.sqrt h ≤ 8 ∧
      (∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ H.eval x ∧ H.eval x ≤ 1 ∧ 32 * (1-x) * H.eval x ≤ h) ∧
      (∀ x ∈ Set.Icc (1-h/256) 1, 1/2 ≤ H.eval x) := by
  let n := ⌊8 / Real.sqrt h⌋₊ + 1
  have pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have lo : 8 ≤ (n:ℝ) * Real.sqrt h := by
    rw [← div_le_iff₀ pos, show (n:ℝ) = ↑⌊8 / Real.sqrt h⌋₊ + 1 by simp [n]]
    exact (Nat.lt_floor_add_one _).le
  have deg : ((n-1:ℕ):ℝ) * Real.sqrt h ≤ 8 := by
    simp only [n, Nat.add_sub_cancel]
    exact (le_div_iff₀ pos).mp (Nat.floor_le (by positivity))
  have hi : (n:ℝ) * Real.sqrt h ≤ 9 := by
    have s : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hu
    simp only [n, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at deg ⊢
    linarith
  have range : 64 ≤ (n:ℝ)^2 * h ∧ (n:ℝ)^2 * h ≤ 81 := by
    have a := pow_le_pow_left₀ (by norm_num) lo 2
    have b := pow_le_pow_left₀ (by positivity) hi 2
    rw [mul_pow, Real.sq_sqrt hh.le] at a b
    norm_num at a b
    exact ⟨a,b⟩
  have denom : 0 < (n:ℝ)^2 := by unfold n; positivity
  refine ⟨fejer n * C ((n:ℝ)^2)⁻¹, ?_, ?_, ?_⟩
  · refine le_trans ?_ deg
    apply mul_le_mul_of_nonneg_right _ pos.le
    exact_mod_cast (natDegree_mul_C_le _ _).trans (fejer_degree n)
  · intro x hx
    rw [eval_mul, eval_C, ← div_eq_mul_inv]
    refine ⟨div_nonneg ?_ denom.le, (div_le_one denom).mpr (fejer_upper hx n).1, ?_⟩
    · rcases hx.2.eq_or_lt with rfl | lt
      · exact le_trans (by positivity) (fejer_lower hx n (by norm_num)).1
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr lt)
      rw [fejer_eq]
      exact sub_nonneg.mpr (eval_T_real_mem_Icc _ hx).2
    · rw [← mul_div_assoc, mul_assoc, fejer_eq, div_le_iff₀ denom]
      linarith [range.1, (eval_T_real_mem_Icc (n:ℤ) hx).1]
  · intro x hx
    rw [eval_mul, eval_C, ← div_eq_mul_inv, le_div_iff₀ denom, one_div, inv_mul_eq_div]
    refine (fejer_lower ⟨by linarith [hx.1], hx.2⟩ n ?_).1
    have le : 1-x ≤ h/256 := by linarith [hx.1]
    linarith [mul_le_mul_of_nonneg_right le denom.le, range.2]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
