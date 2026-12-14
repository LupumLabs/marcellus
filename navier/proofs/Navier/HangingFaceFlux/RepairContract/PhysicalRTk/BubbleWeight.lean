import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Interval

/-! The bubble-weighted moment form on `[0,1]`. `bw i j = ∫₀¹ xⁱ x^(j+1)(1-x) dx` is the moment of
a monomial against an edge bubble. For every `n`, the `n × n` matrix `bw` is injective
(`bw_injective`), from `∫₀¹ x(1-x) p² > 0` for `p ≠ 0` (`weighted_moment_pos`), and so is the
tensor form in two variables (`bw2_injective`). -/

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk

open Polynomial Finset
open Navier.Semantics.FreeSurfacePolynomial (moment integral_eval)
open Navier.Semantics.FreeSurfacePolynomialDenotation (moment_sub moment_monomial)
open Navier.FreeSurface.PiecewisePolynomial (moment_sum)

/-- `∫₀¹ xⁱ x^(j+1)(1-x) dx = 1/(i+j+2) - 1/(i+j+3)`, for all `i, j`. -/
def bw (i j : ℕ) : ℚ := 1 / ((i : ℚ) + j + 2) - 1 / ((i : ℚ) + j + 3)

theorem bw_comm (i j : ℕ) : bw i j = bw j i := by
  simp only [bw]
  ring

private theorem eval_map_rat (p : ℚ[X]) (x : ℚ) :
    (p.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((p.eval x : ℚ) : ℝ) := by
  rw [eval_map, ← eq_ratCast (algebraMap ℚ ℝ), eval₂_at_apply]
  rfl

/-- A nonzero rational polynomial has a nonzero value at some rational point of `(0,1)`. -/
theorem exists_eval_ne_zero (p : ℚ[X]) (hp : p ≠ 0) : ∃ c : ℚ, 0 < c ∧ c < 1 ∧ p.eval c ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  apply hp
  apply eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ => 1 / ((n : ℚ) + 2)) := by
    intro a b h
    have ha : ((a : ℚ) + 2) ≠ 0 := by positivity
    have hb : ((b : ℚ) + 2) ≠ 0 := by positivity
    simp only [one_div, inv_inj] at h
    exact_mod_cast (add_right_cancel h)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro x ⟨n, rfl⟩
  have h2 : (0 : ℚ) < (n : ℚ) + 2 := by positivity
  exact hall _ (by positivity) (by rw [div_lt_one h2]; linarith)

/-- `∫₀¹ x(1-x) p(x)² dx > 0` for a nonzero rational polynomial `p`. -/
theorem weighted_moment_pos (p : ℚ[X]) (hp : p ≠ 0) : 0 < moment (X * (1 - X) * p * p) := by
  obtain ⟨c, hc0, hc1, hpc⟩ := exists_eval_ne_zero p hp
  have hval : ∀ x : ℝ, ((X * (1 - X) * p * p).map (algebraMap ℚ ℝ)).eval x =
      x * (1 - x) * ((p.map (algebraMap ℚ ℝ)).eval x) ^ 2 := by
    intro x
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      eval_mul, eval_sub, eval_X, eval_one]
    ring
  have hpos : (0 : ℝ) < ∫ x in (0 : ℝ)..1, ((X * (1 - X) * p * p).map (algebraMap ℚ ℝ)).eval x := by
    apply intervalIntegral.integral_pos (by norm_num)
    · exact (Polynomial.continuous _).continuousOn
    · intro x hx
      rw [hval]
      have h0 : 0 ≤ x := le_of_lt hx.1
      have h1 : 0 ≤ 1 - x := by linarith [hx.2]
      positivity
    · refine ⟨(c : ℝ), ⟨by exact_mod_cast hc0.le, by exact_mod_cast hc1.le⟩, ?_⟩
      rw [hval, eval_map_rat]
      have h0 : (0 : ℝ) < c := by exact_mod_cast hc0
      have hc1' : (c : ℝ) < 1 := by exact_mod_cast hc1
      have h1 : (0 : ℝ) < 1 - c := by linarith
      have h2 : ((p.eval c : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hpc
      exact mul_pos (mul_pos h0 h1) (sq_pos_of_ne_zero h2)
  rw [integral_eval] at hpos
  exact_mod_cast hpos

/-- The weighted form of a coefficient vector as a double sum of `bw`. -/
theorem moment_weighted_sum (n : ℕ) (y : ℕ → ℚ) :
    moment (X * (1 - X) * (∑ i ∈ range n, monomial i (y i)) * (∑ i ∈ range n, monomial i (y i))) =
      ∑ i ∈ range n, ∑ j ∈ range n, y i * y j * bw i j := by
  have hpp : (∑ i ∈ range n, monomial i (y i)) * (∑ i ∈ range n, monomial i (y i)) =
      ∑ i ∈ range n, ∑ j ∈ range n, monomial (i + j) (y i * y j) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => monomial_mul_monomial _ _ _ _
  rw [mul_assoc, hpp, show (X : ℚ[X]) * (1 - X) = X - X ^ 2 by ring, sub_mul, moment_sub, mul_sum,
    mul_sum, moment_sum, moment_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, moment_sum, moment_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [X_mul_monomial, X_pow_mul_monomial, moment_monomial, moment_monomial, bw]
  push_cast
  ring

/-- The `n × n` matrix `bw` is injective, for every `n`. -/
theorem bw_injective (n : ℕ) (y : ℕ → ℚ) (h : ∀ j < n, ∑ i ∈ range n, y i * bw i j = 0) :
    ∀ i < n, y i = 0 := by
  set p : ℚ[X] := ∑ i ∈ range n, monomial i (y i) with hp
  have h0 : moment (X * (1 - X) * p * p) = 0 := by
    rw [hp, moment_weighted_sum, sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [show ∑ i ∈ range n, y i * y j * bw i j = y j * ∑ i ∈ range n, y i * bw i j by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring, h j (mem_range.mp hj), mul_zero]
  have hp0 : p = 0 := by
    by_contra hne
    exact absurd h0 (ne_of_gt (weighted_moment_pos p hne))
  intro i hi
  have hc := congrArg (fun q : ℚ[X] => q.coeff i) hp0
  simp only [hp, finsetSum_coeff, coeff_monomial, coeff_zero] at hc
  rwa [sum_ite_eq', if_pos (mem_range.mpr hi)] at hc

/-- The tensor form `bw ⊗ bw` is injective, for every `n`. -/
theorem bw2_injective (n : ℕ) (Y : ℕ → ℕ → ℚ)
    (h : ∀ i' < n, ∀ j' < n, ∑ i ∈ range n, ∑ j ∈ range n, Y i j * (bw i i' * bw j j') = 0) :
    ∀ i < n, ∀ j < n, Y i j = 0 := by
  have hcol : ∀ i' < n, ∀ j < n, ∑ i ∈ range n, Y i j * bw i i' = 0 := by
    intro i' hi'
    refine bw_injective n (fun j => ∑ i ∈ range n, Y i j * bw i i') fun j' hj' => ?_
    rw [← h i' hi' j' hj', sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  intro i hi j hj
  exact bw_injective n (fun i => Y i j) (fun i' hi' => hcol i' hi' j hj) i hi

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk
