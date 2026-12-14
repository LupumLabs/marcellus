import Mathlib.Analysis.Calculus.Taylor

/-!
# Remainders for displacement and energy at a moving peak

Use the curvature at two intermediate points, one for the derivative and
one for the value. Completing the square in the reference quadratic makes
the remaining error from the displacement quadratic as well.
-/

namespace Navier.Shear.Nonlinear.Retiming

open Set

set_option autoImplicit false
noncomputable section

variable {F : ℝ → ℝ} {e k g T p A B D : ℝ}

private theorem taylor_pair (hs : ∀ s ∈ uIcc T p, ContDiffAt ℝ 2 F s) :
    (∃ s ∈ uIcc T p, deriv F p - deriv F T = iteratedDeriv 2 F s * (p - T)) ∧
    (∃ s ∈ uIcc T p, F p - F T = deriv F T * (p - T) + iteratedDeriv 2 F s * (p - T)^2 / 2) := by
  by_cases h : T = p
  · subst p
    exact ⟨⟨T, left_mem_uIcc, by simp⟩, ⟨T, left_mem_uIcc, by simp⟩⟩
  have hf : ContDiffOn ℝ 2 F (uIcc T p) := fun s h' => (hs s h').contDiffWithinAt
  have hd : ContDiffOn ℝ 1 (deriv F) (uIcc T p) :=
    fun s h' => ((hs s h').derivWithin (m := 1) le_rfl).contDiffWithinAt
  constructor
  · obtain ⟨s, h', eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 0) h hd
    refine ⟨s, uIoo_subset_uIcc_self h', ?_⟩
    rw [iteratedDeriv_succ' (n := 1)]
    simpa using eq
  · obtain ⟨s, h', eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h hf
    refine ⟨s, uIoo_subset_uIcc_self h', ?_⟩
    have hu : UniqueDiffOn ℝ (uIcc T p) := uniqueDiffOn_Icc (by grind)
    have hT : ContDiffAt ℝ 1 F T := (hs T left_mem_uIcc).of_le (by norm_num)
    rw [taylorWithinEval_succ, taylor_within_zero_eval, Nat.zero_add,
      iteratedDerivWithin_eq_iteratedDeriv hu hT left_mem_uIcc, iteratedDeriv_one] at eq
    norm_num [Nat.factorial, smul_eq_mul] at eq
    linarith only [eq]

/-- Here `e` is the squared amplitude, `k` is the first slope correction
and `g` is the reference curvature at the anchor `T`. -/
theorem peak_remainder (he : 0 ≤ e) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hp : deriv F p = 0) (hT : |deriv F T - e*k| ≤ A*e^2) (hg : g ∈ Icc (-10) (-8))
    (hdisp : |p-T| ≤ B*e)
    (hcurv : ∀ s ∈ uIcc T p, ContDiffAt ℝ 2 F s ∧ |iteratedDeriv 2 F s - g| ≤ D*e) :
    |p-T+e*k/g| ≤ (A+D*B)/8*e^2 ∧
    |e*(F p-F T)+e^3*k^2/(2*g)| ≤ (A*B+D*B^2/2+5*((A+D*B)/8)^2*e)*e^4 := by
  obtain ⟨⟨x, hx, dx⟩, ⟨y, hy, dy⟩⟩ := taylor_pair (fun s hs => (hcurv s hs).1)
  have gn : g < 0 := hg.2.trans_lt (by norm_num)
  have gl : 8 ≤ |g| := by rw [abs_of_neg gn]; linarith only [hg.2]
  have gu : |g| ≤ 10 := by rw [abs_of_neg gn]; linarith only [hg.1]
  have shift : |p-T+e*k/g| ≤ (A+D*B)/8*e^2 := by
    have eq : g * (p-T+e*k/g) = -((deriv F T - e*k) + (iteratedDeriv 2 F x - g)*(p-T)) := by
      rw [mul_add, mul_div_cancel₀ _ gn.ne]
      linarith only [dx, hp]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 8)
    refine (mul_le_mul_of_nonneg_right gl (abs_nonneg _)).trans ?_
    rw [← abs_mul, eq, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add hT (mul_le_mul (hcurv x hx).2 hdisp (abs_nonneg _)
      (mul_nonneg hD he))).trans ?_
    exact le_of_eq (by ring)
  refine ⟨shift, ?_⟩
  have eq : e*(F p-F T)+e^3*k^2/(2*g) =
      e*((deriv F T-e*k)*(p-T)+(iteratedDeriv 2 F y-g)*(p-T)^2/2+g/2*(p-T+e*k/g)^2) := by
    rw [dy]
    field_simp [gn.ne]
    ring
  rw [eq, abs_mul, abs_of_nonneg he]
  have h₁ : |(deriv F T-e*k)*(p-T)| ≤ A*e^2*(B*e) := by
    rw [abs_mul]
    exact mul_le_mul hT hdisp (abs_nonneg _) (by positivity)
  have h₂ : |(iteratedDeriv 2 F y-g)*(p-T)^2/2| ≤ D*e*(B*e)^2/2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (p-T)), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul (hcurv y hy).2
      (sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hB he)])) (sq_nonneg _)
      (by positivity)) (by norm_num)
  have h₃ : |g/2*(p-T+e*k/g)^2| ≤ 5*((A+D*B)/8*e^2)^2 := by
    rw [abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith only [gu]) (pow_le_pow_left₀ (abs_nonneg _) shift 2)
      (sq_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) he).trans ?_
  exact le_of_eq (by ring)

end
end Navier.Shear.Nonlinear.Retiming

/-- info: 'Navier.Shear.Nonlinear.Retiming.peak_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Retiming.peak_remainder
