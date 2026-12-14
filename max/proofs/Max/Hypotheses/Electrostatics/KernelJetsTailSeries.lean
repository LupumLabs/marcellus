import Max.Hypotheses.Electrostatics.KernelJetsTailSeriesBasic
import Mathlib.Algebra.Polynomial.Taylor

/-! # Finite series for the zeroth and fourth angular modes

Differentiate the Legendre equation at the pole and run the Taylor
polynomial backwards. From index thirteen all ratios lie in [0,1].
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open Polynomial Latitude.Circle.Legendre

variable {n m j : ℕ} {p : ℝ[X]} {r c : ℝ}

private theorem differentiated (hp : Eigen n p) (k : ℕ) :
    (1-X^2)*derivative (derivative (derivative^[k] p)) -
      2*((k:ℝ[X])+1)*X*derivative (derivative^[k] p) =
      ((k:ℝ[X])*((k:ℝ[X])+1) - (n:ℝ[X])*((n:ℝ[X])+1)) * (derivative^[k] p) := by
  induction k with
  | zero =>
    unfold Eigen flux at hp
    norm_num [derivative_mul, derivative_pow] at hp ⊢
    rw [map_ofNat] at hp
    linear_combination hp
  | succ k ih =>
    have h := congrArg derivative ih
    simp only [map_sub, map_add, derivative_mul, derivative_pow, derivative_natCast,
      derivative_one, derivative_ofNat, derivative_X, Nat.cast_succ,
      Function.iterate_succ_apply'] at h ⊢
    norm_num at h
    linear_combination h

private def D (p : ℝ[X]) (k : ℕ) : ℝ := (derivative^[k] p).eval 1

private theorem pole_step (hp : Eigen n p) (k : ℕ) :
    2*((k:ℝ)+1) * D p (k+1) = ((n:ℝ)*(n+1) - (k:ℝ)*(k+1)) * D p k := by
  have h := congrArg (eval 1) (differentiated hp k)
  simp at h
  unfold D
  rw [Function.iterate_succ_apply']
  linear_combination -h

/-- The pole value determines a polynomial solution, even at degree zero. -/
theorem pole_ne_zero (hp : Eigen n p) (ne : p ≠ 0) : p.eval 1 ≠ 0 := by
  intro zero
  have vanish (k : ℕ) : D p k = 0 := by
    induction k with
    | zero => exact zero
    | succ k ih =>
      have h := pole_step hp k
      rw [ih, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  apply ne
  refine eq_zero_of_hasseDeriv_eq_zero p 1 fun k => ?_
  have h := vanish k
  unfold D at h
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private def term (p : ℝ[X]) (m : ℕ) (r c : ℝ) (j : ℕ) :=
  D p (j+m) / j.factorial * (-c*r)^j

private theorem term_sum (deg : p.natDegree ≤ n) (m : ℕ) (r c : ℝ) :
    (derivative^[m] p).eval (1-c*r) =
      ∑ j ∈ Finset.range (n-m+1), term p m r c j := by
  have lt : (taylor 1 (derivative^[m] p)).natDegree < n-m+1 := by
    rw [natDegree_taylor]
    have := natDegree_iterate_derivative p m
    omega
  rw [show 1-c*r = -c*r+1 by ring, ← taylor_eval, eval_eq_sum_range' lt]
  apply Finset.sum_congr rfl
  intro i _
  unfold term D
  rw [taylor_coeff, Function.iterate_add_apply, ← factorial_smul_hasseDeriv (k := i),
    LinearMap.smul_apply, eval_smul, nsmul_eq_mul]
  field_simp

private theorem term_step (hp : Eigen n p)
    (hr : r = 1 / ((n:ℝ)*(n+1))) (hn : 0 < n) (m j : ℕ) (c : ℝ) :
    term p m r c (j+1) = -ratio m j r c * term p m r c j := by
  have eq := pole_step hp (j+m)
  push_cast at eq
  unfold term ratio
  rw [show j+1+m = j+m+1 by omega, Nat.factorial_succ, pow_succ, hr]
  push_cast
  field_simp
  linear_combination -c * (-c * (1 / ((n:ℝ)*(n+1))))^j * eq

private def horner (m : ℕ) (r c : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 1 - ratio m j r c * horner m r c (j+1) k

private def remainder (n m : ℕ) (r c : ℝ) (j : ℕ) := horner m r c j (n-m-j)

private theorem remainder_step (hj : j < n-m) (r c : ℝ) :
    remainder n m r c j = 1 - ratio m j r c * remainder n m r c (j+1) := by
  unfold remainder
  rw [show n-m-j = n-m-(j+1)+1 by omega, horner]

private theorem ratio_bounds (hj : 13 ≤ j) (hi : j < n-m)
    (hr : r = 1 / ((n:ℝ)*(n+1))) (hc : c ∈ Set.Icc (0:ℝ) (43/2)) :
    ratio m j r c ∈ Set.Icc (0:ℝ) 1 := by
  have hj' : (13:ℝ) ≤ j := by exact_mod_cast hj
  have hi' : (j:ℝ)+m < n := by exact_mod_cast (show j+m < n by omega)
  have pos : 0 < (n:ℝ)*(n+1) := by
    have : 0 < n := by omega
    positivity
  have le : ((j:ℝ)+m)*((j:ℝ)+m+1)*r ≤ 1 := by
    rw [hr, ← mul_div_assoc, mul_one, div_le_iff₀ pos, one_mul]
    gcongr
  have hr' : 0 ≤ r := hr.symm ▸ (div_pos one_pos pos).le
  have d : (43:ℝ)/4 ≤ ((j:ℝ)+1)*((j:ℝ)+m+1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (Nat.cast_nonneg (α := ℝ) m)]
  unfold ratio
  refine ⟨div_nonneg (mul_nonneg (div_nonneg hc.1 (by norm_num))
    (sub_nonneg.mpr le)) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  apply le_trans _ d
  have nonneg : 0 ≤ ((j:ℝ)+m)*((j:ℝ)+m+1)*r := by positivity
  linarith only [hc.2, mul_nonneg hc.1 nonneg]

private theorem remainder_series (hm : 13 ≤ n-m) (hr : r = 1 / ((n:ℝ)*(n+1)))
    (hc : c ∈ Set.Icc (0:ℝ) (43/2)) : Series m r c (remainder n m r c) := by
  refine ⟨fun j hj => remainder_step (hj.trans_le hm) r c, ?_⟩
  apply Nat.decreasingInduction' (P := fun i => remainder n m r c i ∈ Set.Icc (0:ℝ) 1) _ hm
  · simp [remainder, horner]
  · intro i hi hj ih
    rw [remainder_step hi]
    have hb := ratio_bounds hj hi hr hc
    exact ⟨sub_nonneg.mpr (mul_le_one₀ hb.2 ih.1 ih.2), sub_le_self _ (mul_nonneg hb.1 ih.1)⟩

private theorem evaluation (hp : Eigen n p) (deg : p.natDegree ≤ n)
    (hn : 0 < n) (hr : r = 1 / ((n:ℝ)*(n+1))) (m : ℕ) (c : ℝ) :
    (derivative^[m] p).eval (1-c*r) = D p m * remainder n m r c 0 := by
  let T := term p m r c
  let F := remainder n m r c
  have sum (i : ℕ) (hi : i ≤ n-m) :
      (∑ j ∈ Finset.range i, T j) + T i * F i = D p m * F 0 := by
    induction i with
    | zero => simp [T, term]
    | succ i ih =>
      have hs : T (i+1) = -ratio m i r c * T i := term_step hp hr hn m i c
      have hf : F i = 1 - ratio m i r c * F (i+1) := remainder_step hi r c
      rw [Finset.sum_range_succ, hs, ← ih (by omega), hf]
      ring
  have last := sum (n-m) le_rfl
  rw [show F (n-m) = 1 by simp [F, remainder, horner], mul_one] at last
  rw [term_sum deg, Finset.sum_range_succ]
  exact last

theorem series_zero (hn : 112 ≤ n) (hp : Eigen n p) (norm : p.eval 1 = 1)
    (deg : p.natDegree ≤ n) (hr : r = 1 / ((n:ℝ)*(n+1))) (hc : c ∈ Set.Icc (0:ℝ) (43/2)) :
    ∃ F, Series 0 r c F ∧ p.eval (1-c*r) = F 0 := by
  refine ⟨_, remainder_series (n := n) (by omega) hr hc, ?_⟩
  simpa [D, norm] using evaluation hp deg (by omega) hr 0 c

private theorem fourth_pole (hp : Eigen n p) (norm : p.eval 1 = 1) :
    D p 4 = (n:ℝ)*(n+1)*((n:ℝ)*(n+1)-2)*((n:ℝ)*(n+1)-6)*((n:ℝ)*(n+1)-12)/384 := by
  have h (k : ℕ) : D p (k+1) = ((n:ℝ)*(n+1) - (k:ℝ)*(k+1)) * D p k / (2*((k:ℝ)+1)) :=
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm, pole_step hp])
  rw [h 3, h 2, h 1, h 0, show D p 0 = 1 from norm]
  push_cast
  ring

theorem series_fourth (hn : 112 ≤ n) (hp : Eigen n p) (norm : p.eval 1 = 1)
    (deg : p.natDegree ≤ n) (hr : r = 1 / ((n:ℝ)*(n+1))) (hc : c ∈ Set.Icc (0:ℝ) (43/2)) :
    ∃ F, Series 4 r c F ∧ fourth n p (1-c*r) =
      c^2/96 * (1-c*r/2)^2 * (1-2*r) * (1-12*r) * F 0 := by
  refine ⟨_, remainder_series (n := n) (by omega) hr hc, ?_⟩
  have h : (derivative (derivative (derivative (derivative p)))).eval (1-c*r) =
      D p 4 * remainder n 4 r c 0 := evaluation hp deg (by omega) hr 4 c
  have hn' : (112:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)*(n+1)-6 := by nlinarith
  have h₀ : 0 < n := by omega
  rw [fourth, h, fourth_pole hp norm, hr]
  field_simp
  ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
