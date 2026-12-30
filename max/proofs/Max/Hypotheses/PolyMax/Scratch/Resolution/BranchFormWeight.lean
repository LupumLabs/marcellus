import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormMass
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Gaussian cost of a polynomial of degree at most 2d

The bound is 2^d·d! times the sum of absolute coefficients. There is
no dependence on the number of variables.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormWeight

open MvPolynomial Finset BranchFormGaussian BranchFormMass

set_option autoImplicit false
noncomputable section

theorem scalar (n : ℕ) : |moment n| ≤ 2^(n/2) * ((n/2).factorial:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [moment]
    | 1 => simp [moment]
    | n+2 =>
      have prev := ih n (by omega)
      rw [moment,abs_mul,abs_of_pos (by positivity : (0:ℝ) < n+1),
        show (n+2)/2 = n/2+1 by omega,pow_succ,Nat.factorial_succ,Nat.cast_mul]
      have le : (n+1:ℝ) ≤ 2*↑(n/2+1:ℕ) := by exact_mod_cast (by omega : n+1 ≤ 2*(n/2+1))
      exact (mul_le_mul le prev (abs_nonneg _) (by positivity)).trans_eq (by ring)

variable {σ : Type} [Fintype σ] {d : ℕ} {P : Poly σ}

theorem coefficient {s : σ →₀ ℕ} (le : s.degree ≤ 2*d) :
    |weight s| ≤ 2^d * (d.factorial:ℝ) := by
  let t (i : σ) := s i / 2
  have small : ∑ i, t i ≤ d := by
    rw [Finsupp.degree_eq_sum] at le
    have h := sum_le_sum (s := univ) (fun i _ => show 2*t i ≤ s i by unfold t; omega)
    rw [← mul_sum] at h
    omega
  rw [weight,abs_prod]
  apply (prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => scalar (s i)).trans
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  have fac : (∏ i, (t i).factorial) ≤ d.factorial :=
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum univ t)).trans
      (Nat.factorial_le small)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) small)
    (by exact_mod_cast fac) (by positivity) (by positivity)

theorem cost (le : P.totalDegree ≤ 2*d) :
    |avg P| ≤ 2^d * (d.factorial:ℝ) * size P := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [size,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [term,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (coefficient ((le_totalDegree hs).trans le)) (abs_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormWeight
