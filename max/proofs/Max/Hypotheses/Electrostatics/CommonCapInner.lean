import Max.Hypotheses.Electrostatics.CommonCapLocalization

/-! # Detecting the inner gap with a sum of Legendre kernels

The reproducing kernels at the pole are mutually orthogonal for the
weight `1-X`. Adding them keeps the weighted energy small while the
unweighted energy grows as the fourth power of the number of kernels.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Finset

private def poleKernel (n : ℕ) := density (leval 1) n

private theorem poleKernel_value (n : ℕ) : (poleKernel n).eval 1 = ((n:ℝ)+1)^2 := by
  rw [poleKernel, density, eval_finsetSum]
  simp only [mode_eval, leval_apply, (normalized_spec _).2, mul_one, sum_mode_weights, Nat.cast_succ]

private theorem reproduce {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    mean (p * poleKernel n) = p.eval 1 := by
  rw [mean_apply, poleKernel, ← density_exact _ _ _ hp, leval_apply]

private def weightedSquare (p : ℝ[X]) := mean ((1-X)*p^2)

private theorem weighted_bounds (p : ℝ[X]) :
    0 ≤ weightedSquare p ∧ weightedSquare p ≤ 2 * mean (p^2) := by
  constructor
  · rw [← map_zero mean]
    apply mean_mono
    intro x hx
    rw [eval_zero, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _)
  · rw [← smul_eq_mul, ← map_smul]
    apply mean_mono
    intro x hx
    rw [eval_mul, eval_sub, eval_one, eval_X, eval_pow, eval_smul, eval_pow, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.1]) (sq_nonneg _)

private theorem weighted_add {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) :
    weightedSquare (p + poleKernel n) = weightedSquare p + weightedSquare (poleKernel n) := by
  have deg : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have cross : mean ((1-X)*p*poleKernel n) = 0 := by
    rw [reproduce (natDegree_mul_le.trans (by omega))]
    simp
  unfold weightedSquare
  rw [show (1-X)*(p + poleKernel n)^2 =
    (1-X)*p^2 + (1-X)*(poleKernel n)^2 + ((1-X)*p*poleKernel n + (1-X)*p*poleKernel n)
    by ring, map_add, map_add, map_add, cross]
  ring

private theorem poleKernel_weight (n : ℕ) :
    weightedSquare (poleKernel n) ≤ 2 * (2*(n:ℝ)+1) := by
  have norm (j : ℕ) : mean ((poleKernel j)^2) = ((j:ℝ)+1)^2 := by
    rw [sq, reproduce (p := poleKernel j) (density_degree _ _), poleKernel_value]
  cases n with
  | zero =>
    have bound := (weighted_bounds (poleKernel 0)).2
    rw [norm] at bound
    norm_num at bound ⊢
    exact bound
  | succ n =>
    have deg : (poleKernel n).natDegree ≤ n := density_degree _ _
    have eq := weighted_add (n := n+1) (p := -poleKernel n) (by rw [natDegree_neg]; omega)
    have bound := (weighted_bounds (-poleKernel n + poleKernel (n+1))).2
    have expand : (-poleKernel n + poleKernel (n+1))^2 =
        (poleKernel n)^2 + (poleKernel (n+1))^2 -
        (poleKernel n * poleKernel (n+1) + poleKernel n * poleKernel (n+1)) := by ring
    rw [eq, expand, map_sub, map_add, map_add, norm, norm,
      reproduce (Nat.le_succ_of_le deg), poleKernel_value] at bound
    push_cast at bound ⊢
    linarith [(weighted_bounds (-poleKernel n)).1]

private def taper (n : ℕ) := ∑ j ∈ range n, poleKernel j

private theorem taper_degree {n : ℕ} (hn : 0 < n) : (taper n).natDegree < n := by
  apply Nat.lt_of_le_pred hn
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => (density_degree _ _).trans ?_
  simp only [mem_range] at hj
  exact Nat.le_pred_of_lt hj

private theorem taper_weight (n : ℕ) : weightedSquare (taper n) ≤ 2*(n:ℝ)^2 := by
  induction n with
  | zero => simp [taper, weightedSquare]
  | succ n ih =>
    have eq : taper (n+1) = taper n + poleKernel n := sum_range_succ _ _
    rw [eq, Nat.cast_succ]
    by_cases hn : n = 0
    · subst n
      simpa [taper] using poleKernel_weight 0
    rw [weighted_add (taper_degree (Nat.pos_of_ne_zero hn))]
    linarith [poleKernel_weight n]

private theorem taper_energy (n : ℕ) :
    (n:ℝ)^3 ≤ 3*(taper n).eval 1 ∧ (n:ℝ)^4 ≤ 6*mean ((taper n)^2) := by
  induction n with
  | zero => simp [taper]
  | succ n ih =>
    have deg : (taper n).natDegree ≤ n := by
      by_cases hn : n = 0
      · simp [hn, taper]
      exact (taper_degree (Nat.pos_of_ne_zero hn)).le
    have eq : taper (n+1) = taper n + poleKernel n := sum_range_succ _ _
    have expand : (taper n + poleKernel n)^2 =
        (taper n)^2 + (taper n * poleKernel n + taper n * poleKernel n) +
          poleKernel n * poleKernel n := by ring
    rw [eq, eval_add, expand, map_add, map_add, map_add, reproduce deg,
      reproduce (p := poleKernel n) (density_degree _ _), poleKernel_value, Nat.cast_succ]
    constructor
    · linarith [ih.1, Nat.cast_nonneg (α := ℝ) n]
    · linarith [ih.1, ih.2, Nat.cast_nonneg (α := ℝ) n]

variable {μ ν : ℝ[X] →ₗ[ℝ] ℝ} {D n : ℕ}

private theorem unitMean : mean 1 = 1 := by norm_num [mean_apply]

private theorem moment_bound {ε : ℝ}
    (small : ∀ x ∈ Set.Icc (-1:ℝ) 1, |(density μ D).eval x| ≤ ε)
    (d : ℕ) (hd : d ≤ D) : |μ (normalized d)| ≤ ε := by
  let p := normalized d * density μ D
  have eq : μ (normalized d) = mean p := by
    rw [mean_apply, density_exact μ D _ ((eigen_spec (normalized_spec d).1).1.trans hd)]
  have point (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : |p.eval x| ≤ ε := by
    unfold p
    rw [eval_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (normalized_le d hx)).trans (small x hx)
  have const (y : ℝ) : mean (C y) = y := by simp [mean_apply]; ring
  rw [eq, abs_le]
  constructor
  · rw [← const (-ε)]
    exact mean_mono fun x hx => by rw [eval_C]; exact (abs_le.mp (point x hx)).1
  · rw [← const ε]
    exact mean_mono fun x hx => by rw [eval_C]; exact (abs_le.mp (point x hx)).2

private theorem inner_row
    (mass : μ 1 + ν 1 = 1)
    (rows : ∀ d : ℕ, 0 < d → d ≤ D →
      μ (normalized d) + (1/2:ℝ)^d * ν (normalized d) = 0)
    (d : ℕ) (hd : d ≤ D) :
    (ν - mean) (normalized d) = -((2:ℝ)^d * μ (normalized d)) := by
  rw [LinearMap.sub_apply]
  by_cases h : d = 0
  · subst d
    rw [normalized_zero, unitMean, pow_zero, one_mul]
    linarith
  have hpos := Nat.pos_of_ne_zero h
  have zero : mean (normalized d) = 0 := by
    have ortho := (eigen_spec (normalized_spec d).1).2 1 (by simpa using hpos)
    rw [one_mul] at ortho
    rw [mean_apply, ortho, zero_div]
  rw [zero, sub_zero]
  have row := rows d hpos hd
  rw [one_div, inv_pow, ← div_eq_inv_mul] at row
  field_simp at row
  linarith

private theorem density_bound {L : ℝ[X] →ₗ[ℝ] ℝ} {ε : ℝ}
    (small : ∀ d : ℕ, d ≤ D → |L (normalized d)| ≤ ε)
    {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(density L D).eval x| ≤ ((D:ℝ)+1)^2 * ε := by
  rw [density, eval_finsetSum, ← Nat.cast_succ, ← sum_mode_weights, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mode_eval, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*(d:ℝ)+1)]
  refine (mul_le_of_le_one_right (by positivity) (normalized_le d hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (small d (Nat.le_of_lt_succ (mem_range.mp hd))) (by positivity)

private theorem inner_scale (hn : 4 ≤ n) :
    ((↑(2*n:ℕ):ℝ)+1)^2 * ((2:ℝ)^(2*n) * ((2:ℝ)^(8*n))⁻¹) ≤ 1/8 := by
  have a : (↑(2*n:ℕ):ℝ)+1 ≤ (2:ℝ)^(2*n) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := 2*n)))
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  calc
    _ ≤ ((2:ℝ)^(2*n))^2 * 2^(2*n) * 2^3 := by
      rw [show (2:ℝ)^3 = 8 by norm_num]
      gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem inner_close
    (hn : 4 ≤ n) (budget : 2*n ≤ D)
    (mass : μ 1 + ν 1 = 1)
    (rows : ∀ d : ℕ, 0 < d → d ≤ D →
      μ (normalized d) + (1/2:ℝ)^d * ν (normalized d) = 0)
    (small : ∀ x ∈ Set.Icc (-1:ℝ) 1, |(density μ D).eval x| ≤ ((2:ℝ)^(8*n))⁻¹)
    {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    |(density (ν - mean) (2*n)).eval x| ≤ 1/8 := by
  refine le_trans (density_bound ?_ hx) (inner_scale hn)
  intro d hd
  rw [inner_row mass rows d (hd.trans budget), abs_neg, abs_mul,
    abs_of_pos (by positivity : 0 < (2:ℝ)^d)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hd)
    (moment_bound small d (hd.trans budget)) (abs_nonneg _) (by positivity)

private theorem inner_compare
    (close : ∀ x ∈ Set.Icc (-1:ℝ) 1, |(density (ν - mean) D).eval x| ≤ 1/8)
    {p : ℝ[X]} (deg : p.natDegree ≤ D)
    (pos : ∀ x ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval x) :
    7/8 * mean p ≤ ν p ∧ ν p ≤ 9/8 * mean p := by
  have eq : ν p - mean p = mean (p * density (ν - mean) D) := by
    rw [mean_apply (p * _), ← density_exact _ _ _ deg, LinearMap.sub_apply]
  have lo : mean ((-1/8:ℝ) • p) ≤ mean (p * density (ν - mean) D) := by
    apply mean_mono
    intro x hx
    rw [eval_smul, smul_eq_mul, mul_comm, eval_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (close x hx)).1]) (pos x hx)
  have hi : mean (p * density (ν - mean) D) ≤ mean ((1/8:ℝ) • p) := by
    apply mean_mono
    intro x hx
    rw [eval_smul, smul_eq_mul, eval_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mp (close x hx)).2 (pos x hx)
  rw [map_smul, smul_eq_mul, ← eq] at lo hi
  constructor <;> linarith

/-- A missing interval of length at least `16/n²` on the inner shell
forces an outer density of size at least `2^(-8n)` somewhere. -/
theorem inner_gap {μ ν : ℝ[X] →ₗ[ℝ] ℝ} {D n : ℕ} {h : ℝ}
    (hh : 0 < h) (hu : h ≤ 1) (size : 16 ≤ (n:ℝ)^2*h) (hn : 4 ≤ n)
    (budget : 2*n ≤ D)
    (pos : ∀ p : ℝ[X], (∀ x ∈ Set.Icc (-1:ℝ) (1-h), 0 ≤ p.eval x) → 0 ≤ ν p)
    (mass : μ 1 + ν 1 = 1)
    (rows : ∀ d : ℕ, 0 < d → d ≤ D →
      μ (normalized d) + (1/2:ℝ)^d * ν (normalized d) = 0) :
    ∃ x ∈ Set.Icc (-1:ℝ) 1, 1 ≤ (2:ℝ)^(8*n) * |(density μ D).eval x| := by
  by_contra! small
  have close (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
      |(density (ν - mean) (2*n)).eval x| ≤ 1/8 := by
    apply inner_close hn budget mass rows _ hx
    intro y hy
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (small y hy).le
  let p := (taper n)^2
  have degree : p.natDegree < 2*n := by
    have lt := taper_degree (n := n) (by omega)
    exact lt_of_le_of_lt natDegree_pow_le (by omega)
  have degree' : ((1-X)*p).natDegree ≤ 2*n := by
    have dx : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans (by omega)
  have nonneg (x : ℝ) : 0 ≤ p.eval x := by
    unfold p
    rw [eval_pow]
    exact sq_nonneg _
  have lower := (inner_compare close degree.le (fun x _ => nonneg x)).1
  have upper := (inner_compare close degree' (by
    intro x hx
    rw [eval_mul, eval_sub, eval_one, eval_X]
    exact mul_nonneg (sub_nonneg.mpr hx.2) (nonneg x))).2
  have gap : 0 ≤ ν ((1-X)*p - h • p) := by
    apply pos
    intro x hx
    rw [eval_sub, eval_mul, eval_sub, eval_one, eval_X, eval_smul, smul_eq_mul, ← sub_mul]
    exact mul_nonneg (by linarith [hx.2]) (nonneg x)
  rw [map_sub, map_smul, smul_eq_mul] at gap
  have weight : mean ((1-X)*p) ≤ 2*(n:ℝ)^2 := taper_weight n
  have energy : (n:ℝ)^4 ≤ 6*mean p := (taper_energy n).2
  have nsq : 0 < (n:ℝ)^2 := by
    linarith only [size, mul_le_mul_of_nonneg_left hu (sq_nonneg (n:ℝ))]
  linarith only [upper, gap, weight, mul_le_mul_of_nonneg_left lower hh.le,
    mul_le_mul_of_nonneg_left energy hh.le, mul_le_mul_of_nonneg_left size nsq.le, nsq]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
