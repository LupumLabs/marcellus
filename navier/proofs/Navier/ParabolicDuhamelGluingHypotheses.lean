import Mathlib

/-!
# Parabolic Smoothing, Duhamel Contraction, and Global Slab-Gluing Hypotheses

Competing mathematical hypotheses and sharp falsifying counterexamples governing
parabolic smoothing, quadratic Banach contraction, multi-slab error propagation,
and conditional post-seam decay estimates for 3D periodic Navier-Stokes:

- **H1 (Heat Semigroup Smoothing & Gevrey Radius Gain vs. Sharp Blowup / Backward Ill-Posedness)**:
  Quantitative Sobolev gain `r^s * exp(-nu * t * r^2) <= (s / (2 * e * nu * t))^(s/2)` (attained
  via `rpow_mul_exp_neg_attained`), Gevrey-analytic exponential gain `exp(c * sqrt(nu * t) * r - nu * t * r^2) <= exp(c^2 / 4)`,
  sharp counterexample to uniform-in-time smoothing as `t -> 0+`, and Hadamard ill-posedness of
  backward heat flow on every Sobolev order `H^m`.
- **H2 (Scaling-Critical Lei-Lin Bilinear Algebra & Global Trapping Basin vs. Bochner Swap Divergence)**:
  Exact pointwise identity `1 <= (p / q + q / p) / 2` (constant `1`, independent of cutoff),
  global Lei-Lin invariance under `E(0) < nu` and exponential decay `E(t) <= E(0) * exp(-(nu - E(0)) * t)`
  under the additional Poincare premise `E(t) <= D(t)`, finite-time blowup counterexample for
  `E(0) > nu`, exact Fubini Duhamel time integral `<= 1 / nu`, and logarithmic divergence
  of the continuous-frequency pointwise-in-time Bochner upper envelope `1 / (e * nu * tau)`.
- **H3 (Quadratic Banach Fixed-Point Contraction vs. Saddle-Node Threshold `4 * K * r0 = 1`)**:
  Complete-ball `ContractingWith` existence and uniqueness for `Phi(u) = u0 + B(u, u)` when
  `4 * K * r0 < 1`, non-existence counterexample for `4 * K * r0 > 1`, and sharp `1 / (2 * K * (n + 1))`
  sub-geometric convergence lower bound at `4 * K * r0 = 1`.
- **H4 (Multi-Slab Telescoping Gluing & Conditional Lei-Lin Post-Seam Decay vs. Naive Additive Sum Refutation)**:
  Exact `M`-slab multiplicative-additive error propagation, uniform contractive-slab bound,
  conditional post-seam exponential decay for any supplied trajectory satisfying the Lei-Lin
  differential inequality beyond `t_M`, and 2-slab refutation of additive error summation.
- **H5 (Inductive Parabolic Regularity Bootstrap & Gronwall Uniqueness vs. Peano Non-Uniqueness)**:
  `N`-step nested sub-slab regularity lift, continuous Gronwall uniqueness across slab seams,
  and an everywhere-differentiable 1/2-Holder Peano non-uniqueness family `y_{t0}' = 2 * sqrt(y_{t0})`.
-/

namespace Navier.ParabolicDuhamelGluingHypotheses

open scoped BigOperators

/-! ## H1: Parabolic Heat Semigroup Smoothing, Gevrey Gain, and Counterexamples -/

/-- Sharp peak inequality for `x^a * exp(-x)` on `(0, infinity)` with optimal constant `(a / e)^a`. -/
theorem rpow_mul_exp_neg_le_optimal {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x ^ a * Real.exp (-x) ≤ (a / Real.exp 1) ^ a := by
  have hlog : Real.log (x / a) ≤ x / a - 1 := Real.log_le_sub_one_of_pos (div_pos hx ha)
  have hlog_div : Real.log (x / a) = Real.log x - Real.log a :=
    Real.log_div (ne_of_gt hx) (ne_of_gt ha)
  have hmul : a * (Real.log x - Real.log a) ≤ x - a := by
    have h1 := mul_le_mul_of_nonneg_left (hlog_div ▸ hlog) (le_of_lt ha)
    have h2 : a * (x / a - 1) = x - a := by field_simp
    linarith
  have hexp_le : Real.exp (a * Real.log x - x) ≤ Real.exp (a * (Real.log a - 1)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hlhs : x ^ a * Real.exp (-x) = Real.exp (a * Real.log x - x) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    congr 1
    ring
  have hrhs : (a / Real.exp 1) ^ a = Real.exp (a * (Real.log a - 1)) := by
    have hdiv_pos : 0 < a / Real.exp 1 := div_pos ha (Real.exp_pos 1)
    rw [Real.rpow_def_of_pos hdiv_pos, Real.log_div (ne_of_gt ha) (ne_of_gt (Real.exp_pos 1)),
      Real.log_exp]
    congr 1
    ring
  rw [hlhs, hrhs]
  exact hexp_le

/-- Exact attainment of the sharp peak inequality at `x = a`. -/
theorem rpow_mul_exp_neg_attained {a : ℝ} (ha : 0 < a) :
    a ^ a * Real.exp (-a) = (a / Real.exp 1) ^ a := by
  have hdiv_pos : 0 < a / Real.exp 1 := div_pos ha (Real.exp_pos 1)
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hdiv_pos,
    Real.log_div (ne_of_gt ha) (ne_of_gt (Real.exp_pos 1)), Real.log_exp, ← Real.exp_add]
  congr 1
  ring

/-- Quantitative Sobolev smoothing bound for the 3D periodic heat multiplier `r^s * exp(-nu * t * r^2)`. -/
theorem heat_semigroup_sobolev_gain {ν t s r : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hs : 0 < s) (hr : 0 < r) :
    r ^ s * Real.exp (-(ν * t * r ^ 2)) ≤ (s / (2 * Real.exp 1 * ν * t)) ^ (s / 2) := by
  have hνt : 0 < ν * t := mul_pos hν ht
  have hx : 0 < ν * t * r ^ 2 := mul_pos hνt (sq_pos_of_pos hr)
  have ha : 0 < s / 2 := half_pos hs
  have hpeak := rpow_mul_exp_neg_le_optimal ha hx
  have hpow_split : (ν * t * r ^ 2) ^ (s / 2) = (ν * t) ^ (s / 2) * r ^ s := by
    rw [Real.mul_rpow (le_of_lt hνt) (sq_nonneg r)]
    congr 1
    rw [show r ^ (2 : ℕ) = r ^ (2 : ℝ) from by norm_cast, ← Real.rpow_mul (le_of_lt hr)]
    congr 1
    ring
  have hνt_pow_pos : 0 < (ν * t) ^ (s / 2) := Real.rpow_pos_of_pos hνt (s / 2)
  have hdiv :
      r ^ s * Real.exp (-(ν * t * r ^ 2)) ≤
        ((s / 2) / Real.exp 1) ^ (s / 2) / (ν * t) ^ (s / 2) := by
    rw [le_div_iff₀ hνt_pow_pos]
    calc
      r ^ s * Real.exp (-(ν * t * r ^ 2)) * (ν * t) ^ (s / 2)
          = (ν * t * r ^ 2) ^ (s / 2) * Real.exp (-(ν * t * r ^ 2)) := by
            rw [hpow_split]; ring
      _ ≤ ((s / 2) / Real.exp 1) ^ (s / 2) := hpeak
  have hrew :
      ((s / 2) / Real.exp 1) ^ (s / 2) / (ν * t) ^ (s / 2) =
        (s / (2 * Real.exp 1 * ν * t)) ^ (s / 2) := by
    have hnum_nonneg : 0 ≤ (s / 2) / Real.exp 1 :=
      div_nonneg (le_of_lt ha) (le_of_lt (Real.exp_pos 1))
    rw [← Real.div_rpow hnum_nonneg (le_of_lt hνt)]
    congr 1
    field_simp
  rwa [hrew] at hdiv

/-- Gevrey-analytic exponential radius gain bound for `nu * t >= 0` over all real radii `r`.
For strictly positive `nu * t > 0`, equality is attained over real `r` at `r = c / (2 * sqrt(nu * t))`
(proved in `heat_semigroup_gevrey_analytic_attained`; on a discrete periodic frequency lattice,
exact attainment additionally requires that radius to occur in the lattice spectrum). -/
theorem heat_semigroup_gevrey_analytic_gain {ν t c r : ℝ} (hνt : 0 ≤ ν * t) :
    Real.exp (c * Real.sqrt (ν * t) * r) * Real.exp (-(ν * t * r ^ 2)) ≤ Real.exp (c ^ 2 / 4) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : Real.sqrt (ν * t) ^ 2 = ν * t := Real.sq_sqrt hνt
  have hnonneg : 0 ≤ (Real.sqrt (ν * t) * r - c / 2) ^ 2 := sq_nonneg _
  nlinarith [hsq, hnonneg]

/-- Exact attainment of the Gevrey exponential gain at `r = c / (2 * sqrt(nu * t))`. -/
theorem heat_semigroup_gevrey_analytic_attained {ν t c : ℝ} (hνt : 0 < ν * t) :
    let r := c / (2 * Real.sqrt (ν * t))
    Real.exp (c * Real.sqrt (ν * t) * r) * Real.exp (-(ν * t * r ^ 2)) = Real.exp (c ^ 2 / 4) := by
  dsimp only
  rw [← Real.exp_add]
  congr 1
  have hsqrt_ne : Real.sqrt (ν * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hνt)
  have hsq : Real.sqrt (ν * t) ^ 2 = ν * t := Real.sq_sqrt (le_of_lt hνt)
  field_simp [hsqrt_ne]
  nlinarith [hsq]

/-- Counterexample refuting uniform-in-time smoothing as `t -> 0+`: for any `C` and `s > 0`,
there exist a frequency `k >= 1` and time `t > 0` where `k^s * exp(-nu * t * k^2) > C`. -/
theorem heat_smoothing_cannot_be_uniform_in_time {ν s C : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ t : ℝ, 0 < t ∧
      C < (k : ℝ) ^ s * Real.exp (-(ν * t * (k : ℝ) ^ 2)) := by
  set B : ℝ := max 1 (Real.exp 1 * max C 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (B ^ (1 / s)))
  have hk1_real : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := le_of_lt hk1_real
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans zero_lt_one hk1_real
  have hks_gt : B < (k : ℝ) ^ s := by
    have hlt : B ^ (1 / s) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hB_pos) _) hlt hs
    have hcancel : (B ^ (1 / s)) ^ s = B := by
      rw [← Real.rpow_mul (le_of_lt hB_pos)]
      have hs_ne : s ≠ 0 := ne_of_gt hs
      simp [hs_ne]
    rwa [hcancel] at hpow
  refine ⟨k, hk1, 1 / (ν * (k : ℝ) ^ 2), by positivity, ?_⟩
  have hcancel : ν * (1 / (ν * (k : ℝ) ^ 2)) * (k : ℝ) ^ 2 = 1 := by
    have hν_ne : ν ≠ 0 := ne_of_gt hν
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hν_ne, hk_ne]
  rw [hcancel, Real.exp_neg]
  have hC_le : Real.exp 1 * C ≤ B := by
    have h1 : Real.exp 1 * C ≤ Real.exp 1 * max C 1 :=
      mul_le_mul_of_nonneg_left (le_max_left C 1) (le_of_lt (Real.exp_pos 1))
    exact le_trans h1 (le_max_right _ _)
  have hlt_exp : Real.exp 1 * C < (k : ℝ) ^ s := lt_of_le_of_lt hC_le hks_gt
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  calc
    C = (Real.exp 1 * C) * (Real.exp 1)⁻¹ := by field_simp [ne_of_gt he_pos]
    _ < (k : ℝ) ^ s * (Real.exp 1)⁻¹ :=
      mul_lt_mul_of_pos_right hlt_exp (inv_pos.mpr he_pos)

/-- Hadamard ill-posedness of backward heat evolution: for any `nu > 0`, `t > 0`, Sobolev order `m`,
tiny terminal tolerance `eps > 0`, and arbitrary blowup threshold `M`, there is a single-mode
terminal datum with BOTH inhomogeneous `H^m` norm `amp * (1 + k^2)^(m/2) <= eps` (proved via
`amp^2 * (1 + k^2)^m <= eps^2`) and homogeneous `dot{H}^m` norm `amp * k^m <= eps`, whose
backward-evolved `L^2` norm exceeds `M`. -/
theorem backward_heat_ill_posed_every_sobolev {ν t ε M : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hε : 0 < ε) (m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ amp : ℝ, 0 < amp ∧
      amp * (k : ℝ) ^ m ≤ ε ∧
      amp ^ 2 * (1 + (k : ℝ) ^ 2) ^ m ≤ ε ^ 2 ∧
      M < amp * Real.exp (ν * t * (k : ℝ) ^ 2) := by
  have hνt : 0 < ν * t := mul_pos hν ht
  set n : ℕ := m + 1
  set target : ℝ := max 1 ((max M 0 + 1) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ) / (ε * (ν * t) ^ n))
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 target)
  have hk1_real : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hk1 : 1 ≤ k := by exact_mod_cast le_of_lt hk1_real
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans zero_lt_one hk1_real
  have hk_gt_target : target < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  set amp : ℝ := ε / ((1 + (k : ℝ)) ^ m)
  have h1pk_pos : 0 < 1 + (k : ℝ) := by linarith
  have hamp_pos : 0 < amp := div_pos hε (pow_pos h1pk_pos m)
  refine ⟨k, hk1, amp, hamp_pos, ?_, ?_, ?_⟩
  · dsimp only [amp]
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos h1pk_pos m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hk_pos) (by linarith) m) (le_of_lt hε)
  · dsimp only [amp]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (pow_pos h1pk_pos m) 2)]
    have h1pk_sq : (1 + (k : ℝ) ^ 2) ^ m ≤ ((1 + (k : ℝ)) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
    exact mul_le_mul_of_nonneg_left h1pk_sq (sq_nonneg ε)
  · have hx_nonneg : 0 ≤ ν * t * (k : ℝ) ^ 2 := by positivity
    have hexp_ge : (ν * t * (k : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ) ≤
        Real.exp (ν * t * (k : ℝ) ^ 2) :=
      Real.pow_div_factorial_le_exp _ hx_nonneg n
    have hpow_ge : (k : ℝ) ^ (m + 1) ≤ (k : ℝ) ^ (2 * n) := by
      apply pow_le_pow_right₀ (le_of_lt hk1_real)
      omega
    have h1pk_le : (1 + (k : ℝ)) ^ m ≤ (2 * (k : ℝ)) ^ m :=
      pow_le_pow_left₀ (le_of_lt h1pk_pos) (by linarith) m
    have h2k_eq : (2 * (k : ℝ)) ^ m = (2 : ℝ) ^ m * (k : ℝ) ^ m := mul_pow 2 (k : ℝ) m
    have htarget_ge :
        (max M 0 + 1) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ) / (ε * (ν * t) ^ n) ≤ target :=
      le_max_right _ _
    have hk_gt :
        (max M 0 + 1) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ) / (ε * (ν * t) ^ n) < (k : ℝ) :=
      lt_of_le_of_lt htarget_ge hk_gt_target
    have hden_pos : 0 < ε * (ν * t) ^ n := mul_pos hε (pow_pos hνt n)
    have hmul_gt : (max M 0 + 1) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ) <
        (k : ℝ) * (ε * (ν * t) ^ n) :=
      (div_lt_iff₀ hden_pos).mp hk_gt
    have hstep :
        max M 0 + 1 < amp * ((ν * t * (k : ℝ) ^ 2) ^ n / (Nat.factorial n : ℝ)) := by
      dsimp only [amp]
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hden_all : 0 < (1 + (k : ℝ)) ^ m * (Nat.factorial n : ℝ) :=
        mul_pos (pow_pos h1pk_pos m) hfac_pos
      rw [div_mul_div_comm, lt_div_iff₀ hden_all]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hpow_split : (ν * t * (k : ℝ) ^ 2) ^ n = (ν * t) ^ n * (k : ℝ) ^ (2 * n) := by
        rw [mul_pow, ← pow_mul]
      rw [hpow_split]
      have h_lhs_le :
          (max M 0 + 1) * ((1 + (k : ℝ)) ^ m * (Nat.factorial n : ℝ)) ≤
            ((max M 0 + 1) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ)) * (k : ℝ) ^ m := by
        have h1 : (1 + (k : ℝ)) ^ m ≤ (2 : ℝ) ^ m * (k : ℝ) ^ m := by linarith [h1pk_le, h2k_eq]
        have hnn : 0 ≤ (max M 0 + 1) * (Nat.factorial n : ℝ) :=
          mul_nonneg (by linarith [le_max_right M 0]) (le_of_lt hfac_pos)
        have := mul_le_mul_of_nonneg_left h1 hnn
        linarith
      have h_mid_lt :
          ((max M 0 + 1) * (2 : ℝ) ^ m * (Nat.factorial n : ℝ)) * (k : ℝ) ^ m <
            ((k : ℝ) * (ε * (ν * t) ^ n)) * (k : ℝ) ^ m :=
        mul_lt_mul_of_pos_right hmul_gt (pow_pos hk_pos m)
      have h_rhs_ge :
          ((k : ℝ) * (ε * (ν * t) ^ n)) * (k : ℝ) ^ m ≤
            ε * ((ν * t) ^ n * (k : ℝ) ^ (2 * n)) := by
        have hkm1 : (k : ℝ) * (k : ℝ) ^ m = (k : ℝ) ^ (m + 1) := by rw [pow_succ']
        have h1 := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hden_pos)
        have h2 : ((k : ℝ) * (ε * (ν * t) ^ n)) * (k : ℝ) ^ m =
            (ε * (ν * t) ^ n) * (k : ℝ) ^ (m + 1) := by
          rw [← hkm1]; ring
        linarith
      linarith
    have hM_lt : M < max M 0 + 1 := by linarith [le_max_left M 0]
    exact lt_of_lt_of_le (lt_trans hM_lt hstep) (mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hamp_pos))

/-- Real-order corollary: Hadamard ill-posedness of backward heat evolution holds for EVERY real
Sobolev order `s : R` (positive, fractional, or negative), since `(1 + k^2)^s <= (1 + k^2)^m`
for `m = Nat.ceil (max s 0)`. -/
theorem backward_heat_ill_posed_every_real_sobolev {ν t ε M : ℝ}
    (hν : 0 < ν) (ht : 0 < t) (hε : 0 < ε) (s : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ amp : ℝ, 0 < amp ∧
      amp ^ 2 * (1 + (k : ℝ) ^ 2) ^ s ≤ ε ^ 2 ∧
      M < amp * Real.exp (ν * t * (k : ℝ) ^ 2) := by
  set m : ℕ := Nat.ceil (max s 0)
  obtain ⟨k, hk1, amp, hamp, _, hinhom, hblow⟩ :=
    backward_heat_ill_posed_every_sobolev (M := M) hν ht hε m
  refine ⟨k, hk1, amp, hamp, ?_, hblow⟩
  have hs_le_m : s ≤ (m : ℝ) := le_trans (le_max_left s 0) (Nat.le_ceil _)
  have hbase_ge1 : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by nlinarith
  have hrpow : (1 + (k : ℝ) ^ 2) ^ s ≤ (1 + (k : ℝ) ^ 2) ^ m := by
    calc (1 + (k : ℝ) ^ 2) ^ s
        ≤ (1 + (k : ℝ) ^ 2) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hs_le_m
      _ = (1 + (k : ℝ) ^ 2) ^ m := Real.rpow_natCast _ m
  exact le_trans (mul_le_mul_of_nonneg_left hrpow (sq_nonneg amp)) hinhom

/-! ## H2: Scaling-Critical Lei-Lin Bilinear Algebra, Global Trapping Basin, and Bochner Swap Trap -/

/-- Exact pointwise Lei-Lin weight inequality: `1 <= (p / q + q / p) / 2` for all `p, q > 0`,
with equality iff `p = q`. -/
theorem lei_lin_pointwise_weight {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 ≤ (p / q + q / p) / 2 := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hsq : 0 ≤ (p - q) ^ 2 := sq_nonneg (p - q)
  have hnum : 2 * (p * q) ≤ p ^ 2 + q ^ 2 := by nlinarith
  have hdiv : p / q + q / p = (p ^ 2 + q ^ 2) / (p * q) := by
    field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hdiv]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hpq]
  linarith

/-- Equality holds in the Lei-Lin weight inequality iff `p = q`. -/
theorem lei_lin_pointwise_weight_eq_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p / q + q / p) / 2 = 1 ↔ p = q := by
  have hpq : 0 < p * q := mul_pos hp hq
  have hdiv : p / q + q / p = (p ^ 2 + q ^ 2) / (p * q) := by
    field_simp [ne_of_gt hp, ne_of_gt hq]
  constructor
  · intro heq
    rw [hdiv] at heq
    have h1 : (p ^ 2 + q ^ 2) / (p * q) = 2 := by linarith
    have h2 : p ^ 2 + q ^ 2 = 2 * (p * q) := (div_eq_iff (ne_of_gt hpq)).mp h1
    have h3 : (p - q) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
  · intro h
    subst h
    have hne : p ≠ 0 := ne_of_gt hp
    field_simp [hne]
    ring

/-- Finite-mode scaling-critical Lei-Lin `chi^{-1}` norm `sum_{k in S} w(k)^{-1} * a(k)`. -/
noncomputable def chiNegNorm {ι : Type*} (S : Finset ι) (w a : ι → ℝ) : ℝ :=
  ∑ k ∈ S, (w k)⁻¹ * a k

/-- Finite-mode scaling-critical Lei-Lin `chi^1` norm `sum_{k in S} w(k) * a(k)`. -/
def chiPosNorm {ι : Type*} (S : Finset ι) (w a : ι → ℝ) : ℝ :=
  ∑ k ∈ S, w k * a k

/-- Sharp bilinear Lei-Lin convolution product bound with exact constant `1`, independent of
mode count or dimension: `sum_{p,q in S} a(p) * b(q) <= (||a||_{chi^1} ||b||_{chi^{-1}} + ||a||_{chi^{-1}} ||b||_{chi^1}) / 2`. -/
theorem lei_lin_bilinear_product_bound {ι : Type*} (S : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ k ∈ S, 0 < w k) (ha : ∀ k ∈ S, 0 ≤ a k) (hb : ∀ k ∈ S, 0 ≤ b k) :
    ∑ p ∈ S, ∑ q ∈ S, a p * b q ≤
      (chiPosNorm S w a * chiNegNorm S w b + chiNegNorm S w a * chiPosNorm S w b) / 2 := by
  have hterm : ∀ p ∈ S, ∀ q ∈ S,
      a p * b q ≤ ((w p * a p) * ((w q)⁻¹ * b q) + ((w p)⁻¹ * a p) * (w q * b q)) / 2 := by
    intro p hp q hq
    have hwp := hw p hp
    have hwq := hw q hq
    have hpt := lei_lin_pointwise_weight hwp hwq
    have hab : 0 ≤ a p * b q := mul_nonneg (ha p hp) (hb q hq)
    have hmul := mul_le_mul_of_nonneg_left hpt hab
    have hrew :
        a p * b q * ((w p / w q + w q / w p) / 2) =
          ((w p * a p) * ((w q)⁻¹ * b q) + ((w p)⁻¹ * a p) * (w q * b q)) / 2 := by
      simp only [div_eq_mul_inv]
      ring
    linarith
  calc
    ∑ p ∈ S, ∑ q ∈ S, a p * b q
        ≤ ∑ p ∈ S, ∑ q ∈ S,
            ((w p * a p) * ((w q)⁻¹ * b q) + ((w p)⁻¹ * a p) * (w q * b q)) / 2 := by
          apply Finset.sum_le_sum
          intro p hp
          apply Finset.sum_le_sum
          intro q hq
          exact hterm p hp q hq
    _ = ((∑ p ∈ S, ∑ q ∈ S, (w p * a p) * ((w q)⁻¹ * b q)) +
          (∑ p ∈ S, ∑ q ∈ S, ((w p)⁻¹ * a p) * (w q * b q))) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = (chiPosNorm S w a * chiNegNorm S w b + chiNegNorm S w a * chiPosNorm S w b) / 2 := by
          simp only [chiPosNorm, chiNegNorm, Finset.sum_mul, Finset.mul_sum]
          congr 1
          congr 1 <;> rw [Finset.sum_comm]

/-- Diagonal Lei-Lin bound: `(sum_{k in S} a(k))^2 <= ||a||_{chi^{-1}} * ||a||_{chi^1}`. -/
theorem lei_lin_diagonal_product_bound {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ k ∈ S, 0 < w k) (ha : ∀ k ∈ S, 0 ≤ a k) :
    (∑ k ∈ S, a k) ^ 2 ≤ chiNegNorm S w a * chiPosNorm S w a := by
  have h := lei_lin_bilinear_product_bound S w a a hw ha ha
  have hlhs : (∑ k ∈ S, a k) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, a p * a q := by
    rw [sq, Finset.sum_mul]
    congr 1
    ext p
    rw [Finset.mul_sum]
  linarith

/-- Global differential Lei-Lin trapping basin: if `E'(t) + nu * D(t) <= E(t) * D(t)` with
`D(t) >= 0` on `[0, infinity)` and initial datum `E(0) < nu`, then `E(t) <= E(0) < nu` holds
for all `t >= 0`. -/
theorem lei_lin_global_trapping_basin {E E' D : ℝ → ℝ} {ν : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ 0, E' t + ν * D t ≤ E t * D t)
    (hD_nonneg : ∀ t ≥ 0, 0 ≤ D t)
    (hinit : E 0 < ν) :
    ∀ t ≥ 0, E t ≤ E 0 := by
  intro T hT
  by_contra hgt
  push Not at hgt
  -- Pick a strict buffer `M` strictly between `E 0` and `min (E T) nu`.
  set M : ℝ := (E 0 + min (E T) ν) / 2
  have hE0_lt_M : E 0 < M := by
    dsimp only [M]
    have : E 0 < min (E T) ν := lt_min hgt hinit
    linarith
  have hM_lt_ET : M < E T := by
    dsimp only [M]
    have hmin_le : min (E T) ν ≤ E T := min_le_left _ _
    have hE0_lt_min : E 0 < min (E T) ν := lt_min hgt hinit
    linarith
  have hM_lt_ν : M < ν := by
    dsimp only [M]
    have hmin_le : min (E T) ν ≤ ν := min_le_right _ _
    have hE0_lt_min : E 0 < min (E T) ν := lt_min hgt hinit
    linarith
  -- Let `A = {t in [0, T] | M <= E t}`; `A` is closed, nonempty (`T in A`), and bounded below.
  let A : Set ℝ := Set.Icc 0 T ∩ E ⁻¹' Set.Ici M
  have hcont : ContinuousOn E (Set.Icc 0 T) := fun t ht =>
    (hderiv t ht.1).continuousAt.continuousWithinAt
  have hA_closed : IsClosed A :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hT_mem : T ∈ A := ⟨⟨hT, le_refl T⟩, le_of_lt hM_lt_ET⟩
  have hA_nonempty : A.Nonempty := ⟨T, hT_mem⟩
  have hA_bdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set tstar : ℝ := sInf A
  have htstar_mem : tstar ∈ A := hA_closed.csInf_mem hA_nonempty hA_bdd
  have htstar_nonneg : 0 ≤ tstar := htstar_mem.1.1
  have htstar_le_T : tstar ≤ T := htstar_mem.1.2
  have hEtstar_ge : M ≤ E tstar := htstar_mem.2
  have htstar_pos : 0 < tstar := by
    by_contra h0
    have h0' : tstar = 0 := le_antisymm (not_lt.mp h0) htstar_nonneg
    rw [h0'] at hEtstar_ge
    linarith
  -- On `[0, tstar)`, every `t` satisfies `E t < M < nu`, so `E' t <= 0`.
  have hE_lt_M : ∀ t ∈ Set.Ico 0 tstar, E t < M := by
    intro t ht
    by_contra hge
    push Not at hge
    have ht_mem : t ∈ A := ⟨⟨ht.1, le_trans (le_of_lt ht.2) htstar_le_T⟩, hge⟩
    have := csInf_le hA_bdd ht_mem
    linarith [ht.2]
  have hE'_nonpos : ∀ t ∈ Set.Ioo 0 tstar, E' t ≤ 0 := by
    intro t ht
    have hEt_lt_ν : E t < ν := lt_trans (hE_lt_M t ⟨le_of_lt ht.1, ht.2⟩) hM_lt_ν
    have hi := hineq t (le_of_lt ht.1)
    have hDn := hD_nonneg t (le_of_lt ht.1)
    nlinarith
  -- By the Mean Value Theorem on `[0, tstar]`, `E tstar <= E 0 < M`, contradicting `M <= E tstar`.
  have hcont_sub : ContinuousOn E (Set.Icc 0 tstar) :=
    hcont.mono (Set.Icc_subset_Icc_right htstar_le_T)
  have hderiv_open : ∀ t ∈ Set.Ioo 0 tstar, HasDerivAt E (E' t) t := fun t ht =>
    hderiv t (le_of_lt ht.1)
  obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope E E' htstar_pos hcont_sub hderiv_open
  have hEc_nonpos : E' c ≤ 0 := hE'_nonpos c hc_mem
  have hslope_nonpos : (E tstar - E 0) / (tstar - 0) ≤ 0 := hc_mvt ▸ hEc_nonpos
  have hdiff_nonpos : E tstar - E 0 ≤ 0 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg hslope_nonpos (le_of_lt htstar_pos)
    have h2 : (E tstar - E 0) / (tstar - 0) * tstar = E tstar - E 0 := by
      rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt htstar_pos)]
    linarith
  linarith

/-- Global exponential decay in the periodic Lei-Lin trapping basin: when Poincare `E(t) <= D(t)`
also holds (automatic on `T^3` for mean-zero fields since `|k| >= 1`), `E(t) <= E(0) * exp(-(nu - E(0)) * t)`. -/
theorem lei_lin_global_exponential_decay {E E' D : ℝ → ℝ} {ν : ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt E (E' t) t)
    (hineq : ∀ t ≥ 0, E' t + ν * D t ≤ E t * D t)
    (hD_nonneg : ∀ t ≥ 0, 0 ≤ D t)
    (hpoincare : ∀ t ≥ 0, E t ≤ D t)
    (hinit : E 0 < ν) :
    ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-((ν - E 0) * t)) := by
  have htrap := lei_lin_global_trapping_basin hderiv hineq hD_nonneg hinit
  set α : ℝ := ν - E 0
  have hα_pos : 0 < α := sub_pos.mpr hinit
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp
  let G : ℝ → ℝ := fun t => E t * Real.exp (α * t)
  let G' : ℝ → ℝ := fun t => (E' t + α * E t) * Real.exp (α * t)
  have hG_deriv : ∀ t ≥ 0, HasDerivAt G (G' t) t := by
    intro t ht
    have h1 := hderiv t ht
    have h2 : HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      have hlin : HasDerivAt (fun s => α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      simpa using hlin.exp
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [G']; ring)
  have hG'_nonpos : ∀ t ≥ 0, G' t ≤ 0 := by
    intro t ht
    have hEt_le : E t ≤ E 0 := htrap t ht
    have hi := hineq t ht
    have hP := hpoincare t ht
    have hdiff : E' t + α * E t ≤ 0 := by
      dsimp only [α]
      have h1 : (ν - E 0) * E t ≤ (ν - E 0) * D t :=
        mul_le_mul_of_nonneg_left hP (le_of_lt hα_pos)
      have h2 : (ν - E 0) * D t ≤ (ν - E t) * D t :=
        mul_le_mul_of_nonneg_right (by linarith) (hD_nonneg t ht)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hdiff (le_of_lt (Real.exp_pos _))
  have hcont : ContinuousOn G (Set.Icc 0 T) := fun t ht =>
    (hG_deriv t ht.1).continuousAt.continuousWithinAt
  have hd_open : ∀ t ∈ Set.Ioo 0 T, HasDerivAt G (G' t) t := fun t ht =>
    hG_deriv t (le_of_lt ht.1)
  obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope G G' hT_pos hcont hd_open
  have hslope : (G T - G 0) / (T - 0) ≤ 0 := hc_mvt ▸ hG'_nonpos c (le_of_lt hc_mem.1)
  have hGT_le : G T ≤ G 0 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hT_pos)
    have h2 : (G T - G 0) / (T - 0) * T = G T - G 0 := by
      rw [sub_zero, div_mul_cancel₀ _ (ne_of_gt hT_pos)]
    linarith
  have hG0 : G 0 = E 0 := by simp [G]
  rw [hG0] at hGT_le
  dsimp only [G] at hGT_le
  have hexp_pos : 0 < Real.exp (α * T) := Real.exp_pos _
  calc
    E T = (E T * Real.exp (α * T)) * Real.exp (-(α * T)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ E 0 * Real.exp (-(α * T)) :=
          mul_le_mul_of_nonneg_right hGT_le (le_of_lt (Real.exp_pos _))

/-- Exact supercritical Riccati blowup counterexample when `E(0) > nu`: the scalar solution
to `E' = (E - nu) * E` blows up at the finite time `Tstar = (1 / nu) * log(E0 / (E0 - nu))`. -/
theorem lei_lin_supercritical_riccati_blowup {ν E0 : ℝ} (hν : 0 < ν) (hgt : ν < E0) :
    let Tstar := (1 / ν) * Real.log (E0 / (E0 - ν))
    let E := fun t => ν * E0 / (E0 - (E0 - ν) * Real.exp (ν * t))
    0 < Tstar ∧
    E 0 = E0 ∧
    (∀ t ∈ Set.Ico 0 Tstar,
      HasDerivAt E ((E t - ν) * E t) t ∧ 0 < E t) ∧
    (∀ M : ℝ, ∃ t ∈ Set.Ico 0 Tstar, M < E t) := by
  dsimp only
  set Tstar : ℝ := (1 / ν) * Real.log (E0 / (E0 - ν))
  set E : ℝ → ℝ := fun t => ν * E0 / (E0 - (E0 - ν) * Real.exp (ν * t))
  have hE0_pos : 0 < E0 := lt_trans hν hgt
  have hdiff_pos : 0 < E0 - ν := sub_pos.mpr hgt
  have hratio_gt : 1 < E0 / (E0 - ν) := by
    rw [one_lt_div hdiff_pos]
    linarith
  have hTstar_pos : 0 < Tstar :=
    mul_pos (div_pos one_pos hν) (Real.log_pos hratio_gt)
  have hdenom_pos : ∀ t < Tstar, 0 < E0 - (E0 - ν) * Real.exp (ν * t) := by
    intro t ht
    have hνt_lt : ν * t < Real.log (E0 / (E0 - ν)) := by
      have h1 := mul_lt_mul_of_pos_left ht hν
      have h2 : ν * Tstar = Real.log (E0 / (E0 - ν)) := by
        dsimp only [Tstar]; field_simp [ne_of_gt hν]
      linarith
    have hexp_lt : Real.exp (ν * t) < E0 / (E0 - ν) := by
      have h := Real.exp_lt_exp.mpr hνt_lt
      rwa [Real.exp_log (div_pos hE0_pos hdiff_pos)] at h
    have hmul : (E0 - ν) * Real.exp (ν * t) < E0 := by
      have h := mul_lt_mul_of_pos_left hexp_lt hdiff_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hdiff_pos)] at h
    linarith
  refine ⟨hTstar_pos, ?_, ?_, ?_⟩
  · simp only [mul_zero, Real.exp_zero, mul_one]
    have h1 : E0 - (E0 - ν) = ν := by ring
    rw [h1]
    field_simp [ne_of_gt hν]
  · intro t ht
    have hd_pos : 0 < E0 - (E0 - ν) * Real.exp (ν * t) := hdenom_pos t ht.2
    have hd_ne : E0 - (E0 - ν) * Real.exp (ν * t) ≠ 0 := ne_of_gt hd_pos
    constructor
    · have hlin : HasDerivAt (fun s => ν * s) ν t := by
        simpa using (hasDerivAt_id t).const_mul ν
      have hexp : HasDerivAt (fun s => Real.exp (ν * s)) (Real.exp (ν * t) * ν) t := by
        simpa using hlin.exp
      have hden : HasDerivAt (fun s => E0 - (E0 - ν) * Real.exp (ν * s))
          (-((E0 - ν) * (Real.exp (ν * t) * ν))) t := by
        simpa using (hasDerivAt_const t E0).fun_sub (hexp.const_mul (E0 - ν))
      have hq := (hasDerivAt_const t (ν * E0)).fun_div hden hd_ne
      exact hq.congr_deriv (by field_simp [hd_ne]; ring)
    · exact div_pos (mul_pos hν hE0_pos) hd_pos
  · intro M
    -- Choose `t` close enough to `Tstar` so the denominator `D(t)` is smaller than `nu * E0 / (max M 1 + 1)`.
    set B : ℝ := max M 1 + 1
    have hB_pos : 0 < B := by dsimp only [B]; linarith [le_max_right M 1]
    have hM_lt_B : M < B := by dsimp only [B]; linarith [le_max_left M 1]
    set δ : ℝ := min (ν / 2) (ν * E0 / (2 * B))
    have hδ_pos : 0 < δ := lt_min (half_pos hν) (div_pos (mul_pos hν hE0_pos) (by positivity))
    have hδ_lt_ν : δ < ν := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hnum_gt : E0 - ν < E0 - δ := by linarith
    have hratio2_gt : 1 < (E0 - δ) / (E0 - ν) := by
      rw [one_lt_div hdiff_pos]
      exact hnum_gt
    set t : ℝ := (1 / ν) * Real.log ((E0 - δ) / (E0 - ν))
    have ht_nonneg : 0 ≤ t :=
      mul_nonneg (le_of_lt (div_pos one_pos hν)) (le_of_lt (Real.log_pos hratio2_gt))
    have ht_lt : t < Tstar := by
      apply mul_lt_mul_of_pos_left _ (div_pos one_pos hν)
      apply Real.log_lt_log (div_pos (by linarith) hdiff_pos)
      apply div_lt_div_of_pos_right _ hdiff_pos
      linarith
    refine ⟨t, ⟨ht_nonneg, ht_lt⟩, ?_⟩
    have hνt : ν * t = Real.log ((E0 - δ) / (E0 - ν)) := by
      dsimp only [t]; field_simp [ne_of_gt hν]
    have hexp_val : Real.exp (ν * t) = (E0 - δ) / (E0 - ν) := by
      rw [hνt, Real.exp_log (div_pos (by linarith) hdiff_pos)]
    have hden_val : E0 - (E0 - ν) * Real.exp (ν * t) = δ := by
      rw [hexp_val, mul_div_cancel₀ _ (ne_of_gt hdiff_pos)]
      ring
    have hEt : E t = ν * E0 / δ := by
      dsimp only [E]
      rw [hden_val]
    have hδ_le : δ ≤ ν * E0 / (2 * B) := min_le_right _ _
    have hB_lt_Et : B < E t := by
      rw [hEt, lt_div_iff₀ hδ_pos]
      have h1 : B * δ ≤ B * (ν * E0 / (2 * B)) :=
        mul_le_mul_of_nonneg_left hδ_le (le_of_lt hB_pos)
      have h2 : B * (ν * E0 / (2 * B)) = ν * E0 / 2 := by
        field_simp [ne_of_gt hB_pos]
      have h3 : ν * E0 / 2 < ν * E0 := by nlinarith [mul_pos hν hE0_pos]
      linarith
    exact lt_trans hM_lt_B hB_lt_Et

/-- Exact Fubini Duhamel time integral for any frequency magnitude `r` and `nu > 0`:
`integral_s^T r^2 * exp(-nu * (t - s) * r^2) dt = (1 - exp(-nu * (T - s) * r^2)) / nu <= 1 / nu`. -/
theorem duhamel_fubini_time_integral_exact {ν r s T : ℝ} (hν : 0 < ν) :
    (∫ t in s..T, r ^ 2 * Real.exp (-(ν * (t - s) * r ^ 2))) =
      (1 - Real.exp (-(ν * (T - s) * r ^ 2))) / ν ∧
    (∫ t in s..T, r ^ 2 * Real.exp (-(ν * (t - s) * r ^ 2))) ≤ 1 / ν := by
  let F : ℝ → ℝ := fun t => -(Real.exp (-(ν * (t - s) * r ^ 2))) / ν
  have hderiv : ∀ t ∈ Set.uIcc s T,
      HasDerivAt F (r ^ 2 * Real.exp (-(ν * (t - s) * r ^ 2))) t := by
    intro t _
    have hlin : HasDerivAt (fun u => -(ν * (u - s) * r ^ 2)) (-(ν * r ^ 2)) t := by
      have h1 : HasDerivAt (fun u => u - s) 1 t := (hasDerivAt_id t).sub_const s
      have h2 : HasDerivAt (fun u => ν * (u - s)) (ν * 1) t := h1.const_mul ν
      have h3 : HasDerivAt (fun u => ν * (u - s) * r ^ 2) (ν * 1 * r ^ 2) t := h2.mul_const (r ^ 2)
      simpa [mul_one] using h3.fun_neg
    have hexp : HasDerivAt (fun u => Real.exp (-(ν * (u - s) * r ^ 2)))
        (Real.exp (-(ν * (t - s) * r ^ 2)) * (-(ν * r ^ 2))) t := by
      simpa using hlin.exp
    have hq := (hexp.fun_neg).div_const ν
    exact hq.congr_deriv (by field_simp [ne_of_gt hν])
  have hcont : ContinuousOn (fun t => r ^ 2 * Real.exp (-(ν * (t - s) * r ^ 2))) (Set.uIcc s T) := by
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have heval : F T - F s = (1 - Real.exp (-(ν * (T - s) * r ^ 2))) / ν := by
    dsimp only [F]
    simp only [sub_self, mul_zero, zero_mul, neg_zero, Real.exp_zero]
    ring
  have hEq : (∫ t in s..T, r ^ 2 * Real.exp (-(ν * (t - s) * r ^ 2))) =
      (1 - Real.exp (-(ν * (T - s) * r ^ 2))) / ν := by
    rw [hint, heval]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hexp_pos : 0 < Real.exp (-(ν * (T - s) * r ^ 2)) := Real.exp_pos _
  have h1 : 1 - Real.exp (-(ν * (T - s) * r ^ 2)) ≤ 1 := by linarith
  exact div_le_div_of_nonneg_right h1 (le_of_lt hν)

/-- Counterexample for the continuous-frequency pointwise-in-time Bochner upper envelope:
replacing `r^2 * exp(-nu * tau * r^2)` by its continuous supremum over `r >= 0`, namely
`1 / (e * nu * tau)`, produces an integral `(1 / (e * nu)) * log(T / delta)` that diverges
arbitrarily large as `delta -> 0+` (showing why Fubini time-first integration is required
instead of integrating the continuous `r >= 0` smoothing envelope). -/
theorem naive_bochner_sup_swap_diverges_logarithmically {ν T M : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ < T ∧
      M < ∫ τ in δ..T, (1 / (Real.exp 1 * ν * τ)) := by
  set B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [le_max_right M 0]
  have hM_lt_B : M < B := by dsimp only [B]; linarith [le_max_left M 0]
  set δ : ℝ := T * Real.exp (-(Real.exp 1 * ν * B))
  have hδ_pos : 0 < δ := mul_pos hT (Real.exp_pos _)
  have harg_pos : 0 < Real.exp 1 * ν * B := mul_pos (mul_pos (Real.exp_pos 1) hν) hB_pos
  have hexp_lt_one : Real.exp (-(Real.exp 1 * ν * B)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hδ_lt_T : δ < T := by
    calc
      δ = T * Real.exp (-(Real.exp 1 * ν * B)) := rfl
      _ < T * 1 := mul_lt_mul_of_pos_left hexp_lt_one hT
      _ = T := mul_one T
  refine ⟨δ, hδ_pos, hδ_lt_T, ?_⟩
  have hrew : (∫ τ in δ..T, (1 / (Real.exp 1 * ν * τ))) =
      (1 / (Real.exp 1 * ν)) * ∫ τ in δ..T, τ⁻¹ := by
    have hfun : (fun τ : ℝ => 1 / (Real.exp 1 * ν * τ)) =
        (fun τ : ℝ => (1 / (Real.exp 1 * ν)) * τ⁻¹) := by
      ext τ
      simp only [div_eq_mul_inv, one_mul, mul_inv]
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hrew]
  have hzero_not_mem : (0 : ℝ) ∉ Set.uIcc δ T := by
    rw [Set.uIcc_of_le (le_of_lt hδ_lt_T)]
    intro hmem
    linarith [hmem.1]
  rw [integral_inv hzero_not_mem]
  have hratio : T / δ = Real.exp (Real.exp 1 * ν * B) := by
    dsimp only [δ]
    have hT_ne : T ≠ 0 := ne_of_gt hT
    rw [div_mul_eq_div_div, div_self hT_ne, one_div, Real.exp_neg, inv_inv]
  rw [hratio, Real.log_exp]
  have hcancel : (1 / (Real.exp 1 * ν)) * (Real.exp 1 * ν * B) = B := by
    have hne : Real.exp 1 * ν ≠ 0 := ne_of_gt (mul_pos (Real.exp_pos 1) hν)
    field_simp [hne]
  linarith

/-! ## H3: Quadratic Banach Fixed-Point Contraction vs. Saddle-Node Threshold `4 * K * r0 = 1` -/

/-- Quadratic Banach fixed-point theorem on the closed ball `closedBall 0 R`: if `||u0|| <= r0`,
`||B u v|| <= K * ||u|| * ||v||`, `||B u u - B v v|| <= K * (||u|| + ||v||) * ||u - v||`, and
`4 * K * r0 < 1`, then `Phi(u) = u0 + B u u` has a unique fixed point in `closedBall 0 R` with
`R = (1 - sqrt(1 - 4 * K * r0)) / (2 * K)` and contraction factor `q = 2 * K * R < 1`. -/
theorem quadratic_banach_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u0 : E} {B : E → E → E} {r0 K : ℝ}
    (hr0 : 0 ≤ r0) (hK : 0 < K) (hu0 : ‖u0‖ ≤ r0)
    (hB_bound : ∀ u v : E, ‖B u v‖ ≤ K * ‖u‖ * ‖v‖)
    (hB_lip : ∀ u v : E, ‖B u u - B v v‖ ≤ K * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hthresh : 4 * K * r0 < 1) :
    let R : ℝ := (1 - Real.sqrt (1 - 4 * K * r0)) / (2 * K)
    ∃! u : E, u ∈ Metric.closedBall (0 : E) R ∧ u0 + B u u = u := by
  dsimp only
  set disc : ℝ := 1 - 4 * K * r0
  have hdisc_pos : 0 < disc := sub_pos.mpr hthresh
  have hsqrt_pos : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_le_one : Real.sqrt disc ≤ 1 := by
    have hdisc_le_one : disc ≤ 1 := by
      dsimp only [disc]
      have : 0 ≤ 4 * K * r0 := by positivity
      linarith
    calc
      Real.sqrt disc ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdisc_le_one
      _ = 1 := Real.sqrt_one
  set R : ℝ := (1 - Real.sqrt disc) / (2 * K)
  have hR_nonneg : 0 ≤ R := div_nonneg (by linarith) (by positivity)
  have hR_eq : r0 + K * R ^ 2 = R := by
    dsimp only [R]
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hK_ne : K ≠ 0 := ne_of_gt hK
    field_simp [hK_ne]
    dsimp only [disc] at hsq
    nlinarith [hsq]
  set q : ℝ := 2 * K * R
  have hq_eq : q = 1 - Real.sqrt disc := by
    dsimp only [q, R]
    field_simp [ne_of_gt hK]
  have hq_nonneg : 0 ≤ q := by linarith
  have hq_lt_one : q < 1 := by linarith
  -- Restrict `Phi` to the complete closed ball subtype `Ball := Metric.closedBall (0 : E) R`.
  let Ball := Metric.closedBall (0 : E) R
  haveI : CompleteSpace Ball :=
    Metric.isClosed_closedBall.completeSpace_coe
  have hmaps : ∀ u ∈ Ball, u0 + B u u ∈ Ball := by
    intro u hu
    dsimp only [Ball] at hu ⊢
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    calc
      ‖u0 + B u u‖ ≤ ‖u0‖ + ‖B u u‖ := norm_add_le _ _
      _ ≤ r0 + K * ‖u‖ * ‖u‖ := add_le_add hu0 (hB_bound u u)
      _ ≤ r0 + K * R ^ 2 := by
            rw [sq]
            have h1 : K * ‖u‖ * ‖u‖ ≤ K * R * R := by
              have hnn : 0 ≤ ‖u‖ := norm_nonneg u
              have hsq : ‖u‖ * ‖u‖ ≤ R * R := mul_self_le_mul_self hnn hu
              have := mul_le_mul_of_nonneg_left hsq (le_of_lt hK)
              linarith
            linarith
      _ = R := hR_eq
  let Φ : Ball → Ball := fun x => ⟨u0 + B x.1 x.1, hmaps x.1 x.2⟩
  let qNN : NNReal := ⟨q, hq_nonneg⟩
  have hqNN_lt : qNN < 1 := by exact_mod_cast hq_lt_one
  have hcontract : ContractingWith qNN Φ := by
    refine ⟨hqNN_lt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (u0 + B x.1 x.1) (u0 + B y.1 y.1) ≤ q * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    have hx : ‖x.1‖ ≤ R := by
      have h := x.2
      dsimp only [Ball] at h
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    have hy : ‖y.1‖ ≤ R := by
      have h := y.2
      dsimp only [Ball] at h
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    calc
      ‖B x.1 x.1 - B y.1 y.1‖
          ≤ K * (‖x.1‖ + ‖y.1‖) * ‖x.1 - y.1‖ := hB_lip x.1 y.1
      _ ≤ K * (R + R) * ‖x.1 - y.1‖ := by
            have h1 : K * (‖x.1‖ + ‖y.1‖) ≤ K * (R + R) :=
              mul_le_mul_of_nonneg_left (add_le_add hx hy) (le_of_lt hK)
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = q * ‖x.1 - y.1‖ := by
            dsimp only [q]; ring
  have h0_mem : (0 : E) ∈ Ball := by
    simp [Ball, Metric.mem_closedBall, hR_nonneg]
  haveI : Nonempty Ball := ⟨⟨0, h0_mem⟩⟩
  have hfixed_ball := hcontract.fixedPoint_isFixedPt
  let ustar : Ball := hcontract.fixedPoint Φ
  refine ⟨ustar.1, ⟨ustar.2, ?_⟩, ?_⟩
  · exact congrArg Subtype.val hfixed_ball
  · intro v ⟨hv_mem, hv_eq⟩
    have hv_fixed : Function.IsFixedPt Φ ⟨v, hv_mem⟩ := Subtype.ext hv_eq
    have huniq := hcontract.fixedPoint_unique hv_fixed
    exact congrArg Subtype.val huniq

/-- Sharp non-existence counterexample above the quadratic threshold `4 * K * r0 > 1`:
the scalar equation `x = r0 + K * x^2` admits no real solution. -/
theorem quadratic_fixed_point_nonexistent_above_threshold {K r0 : ℝ}
    (habove : 1 < 4 * K * r0) :
    ∀ x : ℝ, r0 + K * x ^ 2 ≠ x := by
  intro x heq
  have hdisc : 4 * K * (r0 + K * x ^ 2 - x) = (2 * K * x - 1) ^ 2 + (4 * K * r0 - 1) := by ring
  have hpos : 0 < (2 * K * x - 1) ^ 2 + (4 * K * r0 - 1) := by
    have hsq : 0 ≤ (2 * K * x - 1) ^ 2 := sq_nonneg _
    linarith
  rw [heq, sub_self, mul_zero] at hdisc
  linarith

/-- Critical saddle-node Picard iterates at `4 * K * r0 = 1`: `x_{n+1} = 1/(4*K) + K * x_n^2`. -/
noncomputable def criticalPicard (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / (4 * K) + K * (criticalPicard K n) ^ 2

/-- Sharp sub-geometric convergence lower bound at the critical threshold `4 * K * r0 = 1`:
the fixed point `x* = 1 / (2 * K)` is approached no faster than `1 / (2 * K * (n + 1))`. -/
theorem critical_picard_subgeometric_lower_bound {K : ℝ} (hK : 0 < K) :
    ∀ n : ℕ, 1 / (2 * K * ((n : ℝ) + 1)) ≤ 1 / (2 * K) - criticalPicard K n := by
  intro n
  induction n with
  | zero =>
    simp [criticalPicard]
  | succ n ih =>
    have hK_ne : K ≠ 0 := ne_of_gt hK
    set e : ℝ := 1 / (2 * K) - criticalPicard K n
    have he_pos : 0 < e :=
      lt_of_lt_of_le (div_pos one_pos (by positivity)) ih
    have hstep : 1 / (2 * K) - criticalPicard K (n + 1) = e - K * e ^ 2 := by
      simp only [criticalPicard, e]
      field_simp [hK_ne]
      ring
    -- Also `e <= 1 / (2 * K)` since `criticalPicard K n >= 0`.
    have hpic_nonneg : ∀ m : ℕ, 0 ≤ criticalPicard K m := by
      intro m
      induction m with
      | zero => simp [criticalPicard]
      | succ m ihm =>
        simp only [criticalPicard]
        positivity
    have he_le : e ≤ 1 / (2 * K) := by
      dsimp only [e]
      linarith [hpic_nonneg n]
    -- On `[0, 1 / (2*K)]`, `t -> t - K * t^2` is monotone increasing.
    set lb : ℝ := 1 / (2 * K * ((n : ℝ) + 1))
    have hlb_pos : 0 < lb := div_pos one_pos (by positivity)
    have hmono : lb - K * lb ^ 2 ≤ e - K * e ^ 2 := by
      have hfac : (e - K * e ^ 2) - (lb - K * lb ^ 2) = (e - lb) * (1 - K * (e + lb)) := by ring
      have h1 : 0 ≤ e - lb := sub_nonneg.mpr ih
      have hlb_le : lb ≤ 1 / (2 * K) := by
        dsimp only [lb]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have h2 : 0 ≤ 1 - K * (e + lb) := by
        have hsum : e + lb ≤ 1 / K := by
          have : 1 / (2 * K) + 1 / (2 * K) = 1 / K := by field_simp [hK_ne]; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hK)
        rw [mul_one_div_cancel hK_ne] at hmul
        linarith
      nlinarith
    have halg : 1 / (2 * K * (((n + 1 : ℕ) : ℝ) + 1)) ≤ lb - K * lb ^ 2 := by
      dsimp only [lb]
      push_cast
      have hden1 : 0 < 2 * K * ((n : ℝ) + 1) := by positivity
      have hden2 : 0 < 2 * K * ((n : ℝ) + 1 + 1) := by positivity
      have hrew :
          (1 / (2 * K * ((n : ℝ) + 1)) - K * (1 / (2 * K * ((n : ℝ) + 1))) ^ 2) -
            1 / (2 * K * ((n : ℝ) + 1 + 1)) =
            (n : ℝ) / (4 * K * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
        field_simp [hK_ne, ne_of_gt hden1, ne_of_gt hden2]
        ring
      have hpos : 0 ≤ (n : ℝ) / (4 * K * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) := by
        positivity
      linarith
    rw [hstep]
    exact le_trans halg hmono

/-! ## H4: Multi-Slab Telescoping Gluing & Lei-Lin Handoff vs. Naive Additive Sum Refutation -/

/-- Exact `M`-slab multiplicative-additive error propagation bound for `e_{i+1} <= g_i * e_i + delta_i`. -/
theorem multi_slab_telescoping_error_bound :
    ∀ (M : ℕ) (g δ e : ℕ → ℝ),
      (∀ i < M, 0 ≤ g i) →
      (∀ i < M, e (i + 1) ≤ g i * e i + δ i) →
      e M ≤ (∏ i ∈ Finset.range M, g i) * e 0 +
        ∑ i ∈ Finset.range M, (∏ j ∈ Finset.Ico (i + 1) M, g j) * δ i := by
  intro M
  induction M with
  | zero =>
    intro g δ e _ _
    simp
  | succ M ih =>
    intro g δ e hg hstep
    have hprev := ih g δ e (fun i hi => hg i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hgM : 0 ≤ g M := hg M (Nat.lt_succ_self M)
    have hcur := hstep M (Nat.lt_succ_self M)
    have hmul := mul_le_mul_of_nonneg_left hprev hgM
    have hprod_succ : g M * (∏ i ∈ Finset.range M, g i) = ∏ i ∈ Finset.range (M + 1), g i := by
      rw [Finset.prod_range_succ, mul_comm]
    have hsum_succ :
        g M * (∑ i ∈ Finset.range M, (∏ j ∈ Finset.Ico (i + 1) M, g j) * δ i) + δ M =
          ∑ i ∈ Finset.range (M + 1), (∏ j ∈ Finset.Ico (i + 1) (M + 1), g j) * δ i := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hlast : (∏ j ∈ Finset.Ico (M + 1) (M + 1), g j) * δ M = δ M := by simp
      rw [hlast]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hiM : i + 1 ≤ M := Finset.mem_range.mp hi
      rw [Finset.prod_Ico_succ_top hiM]
      ring
    calc
      e (M + 1) ≤ g M * e M + δ M := hcur
      _ ≤ g M * ((∏ i ∈ Finset.range M, g i) * e 0 +
            ∑ i ∈ Finset.range M, (∏ j ∈ Finset.Ico (i + 1) M, g j) * δ i) + δ M := by
          linarith
      _ = (g M * (∏ i ∈ Finset.range M, g i)) * e 0 +
            (g M * (∑ i ∈ Finset.range M, (∏ j ∈ Finset.Ico (i + 1) M, g j) * δ i) + δ M) := by
          ring
      _ = (∏ i ∈ Finset.range (M + 1), g i) * e 0 +
            ∑ i ∈ Finset.range (M + 1), (∏ j ∈ Finset.Ico (i + 1) (M + 1), g j) * δ i := by
          rw [hprod_succ, hsum_succ]

/-- Uniform contractive-slab corridor bound: if every slab contracts by at most `rho in [0, 1)`
and has local defect `<= dbar`, then the global error stays bounded by `rho^M * e_0 + dbar / (1 - rho)`
uniformly in the slab count `M`. -/
theorem uniform_contractive_slab_bound {ρ dbar : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hd : 0 ≤ dbar)
    (M : ℕ) (e : ℕ → ℝ)
    (hstep : ∀ i < M, e (i + 1) ≤ ρ * e i + dbar) :
    e M ≤ ρ ^ M * e 0 + dbar / (1 - ρ) := by
  have hmain := multi_slab_telescoping_error_bound M (fun _ => ρ) (fun _ => dbar) e
    (fun _ _ => hρ0) hstep
  have hprod : (∏ _i ∈ Finset.range M, ρ) = ρ ^ M := by simp
  have hsum_eq :
      ∑ i ∈ Finset.range M, (∏ _j ∈ Finset.Ico (i + 1) M, ρ) * dbar =
        dbar * ∑ i ∈ Finset.range M, ρ ^ (M - 1 - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiM : i < M := Finset.mem_range.mp hi
    rw [Finset.prod_const, Nat.card_Ico]
    have hsub : M - (i + 1) = M - 1 - i := by omega
    rw [hsub, mul_comm]
  have hgeom_sum : ∑ i ∈ Finset.range M, ρ ^ (M - 1 - i) = ∑ k ∈ Finset.range M, ρ ^ k := by
    rw [← Finset.sum_range_reflect (fun k => ρ ^ k) M]
  have hgeom_le : ∑ k ∈ Finset.range M, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq (ne_of_lt hρ1)]
    have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
    have h2 : 0 ≤ ρ ^ M := pow_nonneg hρ0 M
    rw [show (ρ ^ M - 1) / (ρ - 1) = (1 - ρ ^ M) / (1 - ρ) by
      have hne : ρ - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hρ1)
      have hne2 : 1 - ρ ≠ 0 := ne_of_gt h1
      field_simp [hne, hne2]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1)
  have hbound_sum :
      dbar * ∑ i ∈ Finset.range M, ρ ^ (M - 1 - i) ≤ dbar / (1 - ρ) := by
    rw [hgeom_sum]
    have h1 := mul_le_mul_of_nonneg_left hgeom_le hd
    simpa [div_eq_mul_inv] using h1
  rw [hprod, hsum_eq] at hmain
  linarith

/-- Conditional post-seam Lei-Lin decay estimate from `M` certified slabs: if `M` slabs bound the
terminal error `e_M` by `B_M` with `w_M + B_M < nu`, then any supplied post-seam trajectory
`(E, D)` defined for all `tau >= 0` that matches `E(0) <= w_M + e_M` at the seam and satisfies
the Lei-Lin differential inequality `E'(tau) + nu * D(tau) <= E(tau) * D(tau)` with
`0 <= D(tau)` and `E(tau) <= D(tau)` decays exponentially for all `tau >= 0`. Existence of the
post-seam trajectory itself is a premise of this scalar estimate (not proved here). -/
theorem finite_slab_handoff_to_global_lei_lin
    {M : ℕ} {g δ e : ℕ → ℝ} {wM ν : ℝ} {E E' D : ℝ → ℝ}
    (hg : ∀ i < M, 0 ≤ g i)
    (hstep : ∀ i < M, e (i + 1) ≤ g i * e i + δ i)
    (hmatch : E 0 ≤ wM + e M)
    (hbasin :
      wM + ((∏ i ∈ Finset.range M, g i) * e 0 +
        ∑ i ∈ Finset.range M, (∏ j ∈ Finset.Ico (i + 1) M, g j) * δ i) < ν)
    (hderiv : ∀ τ ≥ 0, HasDerivAt E (E' τ) τ)
    (hineq : ∀ τ ≥ 0, E' τ + ν * D τ ≤ E τ * D τ)
    (hD_nonneg : ∀ τ ≥ 0, 0 ≤ D τ)
    (hpoincare : ∀ τ ≥ 0, E τ ≤ D τ) :
    ∀ τ ≥ 0, E τ ≤ E 0 * Real.exp (-((ν - E 0) * τ)) := by
  have heM := multi_slab_telescoping_error_bound M g δ e hg hstep
  have hinit : E 0 < ν := by linarith
  exact lei_lin_global_exponential_decay hderiv hineq hD_nonneg hpoincare hinit

/-- Sharp 2-slab counterexample refuting naive unweighted defect summation when `g_1 = 2 > 1`:
with zero initial error `e 0 = 0`, unit defect `δ 0 = 1`, `δ 1 = 0`, and gains `g 0 = 1`, `g 1 = 2`,
the exact propagated error reaches `e 2 = 2`, strictly exceeding the unweighted defect sum
`e 0 + δ 0 + δ 1 = 1`. -/
theorem naive_additive_slab_sum_refuted :
    ∃ (g δ e : ℕ → ℝ),
      e 0 = 0 ∧
      (∀ i < 2, 0 ≤ g i) ∧
      (∀ i < 2, e (i + 1) ≤ g i * e i + δ i) ∧
      e 0 + (∑ i ∈ Finset.range 2, δ i) < e 2 := by
  let g : ℕ → ℝ := fun i => if i = 0 then 1 else 2
  let δ : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  let e : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then 1 else 2
  refine ⟨g, δ, e, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> dsimp [g] <;> norm_num
  · intro i hi
    interval_cases i <;> dsimp [g, δ, e] <;> norm_num
  · dsimp [δ, e]
    norm_num [Finset.sum_range_succ]

/-! ## H5: Inductive Parabolic Regularity Bootstrap & Gronwall Uniqueness vs. Peano Non-Uniqueness -/

/-- Inductive `N`-step parabolic regularity bootstrap across `N` equal sub-slabs of `[0, T]`:
a single-step gain `S (k+1) b <= C k * (b - a)^(-theta) * S k a` on `[0, T]` (`0 <= a < b <= T`)
lifts regularity from level `0` at time `0` to arbitrary level `N >= 1` at time `T > 0` with an
explicit finite bound. -/
theorem parabolic_bootstrap_n_step {S : ℕ → ℝ → ℝ} {C : ℕ → ℝ} {θ T : ℝ}
    (hC : ∀ k, 0 ≤ C k) (hT : 0 < T)
    (hgain : ∀ (k : ℕ) (a b : ℝ), 0 ≤ a → a < b → b ≤ T →
      S (k + 1) b ≤ C k * (b - a) ^ (-θ) * S k a) :
    ∀ (N : ℕ), 1 ≤ N →
      S N T ≤ (∏ k ∈ Finset.range N, C k) * ((N : ℝ) / T) ^ ((N : ℝ) * θ) * S 0 0 := by
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  set h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT hN_pos
  have hinv_h : h ^ (-θ) = ((N : ℝ) / T) ^ θ := by
    dsimp only [h]
    rw [Real.rpow_neg (le_of_lt hh_pos), ← Real.inv_rpow (le_of_lt hh_pos), inv_div]
  have hind : ∀ k : ℕ, k ≤ N →
      S k ((k : ℝ) * h) ≤
        (∏ j ∈ Finset.range k, C j) * ((N : ℝ) / T) ^ ((k : ℝ) * θ) * S 0 0 := by
    intro k
    induction k with
    | zero =>
      intro _; simp
    | succ k ih =>
      intro hkN
      have ha : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hh_pos)
      have hstep_lt : (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h := by
        push_cast
        nlinarith
      have hb_le_T : ((k + 1 : ℕ) : ℝ) * h ≤ T := by
        have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        have hNT : (N : ℝ) * h = T := mul_div_cancel₀ T (ne_of_gt hN_pos)
        calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk_le (le_of_lt hh_pos)
          _ = T := hNT
      have hdiff : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by
        push_cast; ring
      have h1 := hgain k ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ha hstep_lt hb_le_T
      rw [hdiff, hinv_h] at h1
      have hfactor_nonneg : 0 ≤ C k * ((N : ℝ) / T) ^ θ :=
        mul_nonneg (hC k) (Real.rpow_nonneg (le_of_lt (div_pos hN_pos hT)) θ)
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hkN)) hfactor_nonneg
      have hpow_add :
          ((N : ℝ) / T) ^ θ * ((N : ℝ) / T) ^ ((k : ℝ) * θ) =
            ((N : ℝ) / T) ^ (((k + 1 : ℕ) : ℝ) * θ) := by
        rw [← Real.rpow_add (div_pos hN_pos hT)]
        congr 1
        push_cast
        ring
      calc
        S (k + 1) (((k + 1 : ℕ) : ℝ) * h)
            ≤ C k * ((N : ℝ) / T) ^ θ * S k ((k : ℝ) * h) := h1
        _ ≤ C k * ((N : ℝ) / T) ^ θ *
              ((∏ j ∈ Finset.range k, C j) * ((N : ℝ) / T) ^ ((k : ℝ) * θ) * S 0 0) := h2
        _ = (C k * (∏ j ∈ Finset.range k, C j)) *
              (((N : ℝ) / T) ^ θ * ((N : ℝ) / T) ^ ((k : ℝ) * θ)) * S 0 0 := by ring
        _ = (∏ j ∈ Finset.range (k + 1), C j) *
              ((N : ℝ) / T) ^ (((k + 1 : ℕ) : ℝ) * θ) * S 0 0 := by
              rw [Finset.prod_range_succ, mul_comm (C k), hpow_add]
  have hNT : (N : ℝ) * h = T := by
    dsimp only [h]
    exact mul_div_cancel₀ T (ne_of_gt hN_pos)
  simpa [hNT] using hind N le_rfl

/-- Continuous Gronwall uniqueness across a slab `[a, b]`: if `w >= 0` is continuous on `[a, b]`,
differentiable on the open interior `(a, b)` with `w'(t) <= L * w(t)` there, and `w(a) = 0`,
then `w(t) = 0` identically on `[a, b]`. Differentiability is not required at the seam endpoints
`a` and `b`. -/
theorem gronwall_slab_seam_uniqueness {w w' : ℝ → ℝ} {a b L : ℝ}
    (hcont_w : ContinuousOn w (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (w' t) t)
    (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hineq : ∀ t ∈ Set.Ioo a b, w' t ≤ L * w t)
    (hzero : w a = 0) :
    ∀ t ∈ Set.Icc a b, w t = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hzero
  let G : ℝ → ℝ := fun s => w s * Real.exp (-(L * s))
  let G' : ℝ → ℝ := fun s => (w' s - L * w s) * Real.exp (-(L * s))
  have hcont : ContinuousOn G (Set.Icc a t) := by
    have hw_sub : ContinuousOn w (Set.Icc a t) := hcont_w.mono (Set.Icc_subset_Icc_right ht.2)
    have hexp_cont : ContinuousOn (fun s => Real.exp (-(L * s))) (Set.Icc a t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    exact hw_sub.mul hexp_cont
  have hd_open : ∀ s ∈ Set.Ioo a t, HasDerivAt G (G' s) s := by
    intro s hs
    have hs_ab : s ∈ Set.Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have h1 := hderiv s hs_ab
    have hlin : HasDerivAt (fun u => -(L * u)) (-L) s := by
      have := (hasDerivAt_id s).const_mul L
      simpa using this.fun_neg
    have h2 : HasDerivAt (fun u => Real.exp (-(L * u))) (Real.exp (-(L * s)) * (-L)) s := by
      simpa using hlin.exp
    exact (h1.fun_mul h2).congr_deriv (by dsimp only [G']; ring)
  obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope G G' hat hcont hd_open
  have hGc_nonpos : G' c ≤ 0 := by
    have hc_ioo : c ∈ Set.Ioo a b := ⟨hc_mem.1, lt_of_lt_of_le hc_mem.2 ht.2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq c hc_ioo)) (le_of_lt (Real.exp_pos _))
  have hslope : (G t - G a) / (t - a) ≤ 0 := hc_mvt ▸ hGc_nonpos
  have hGt_le_Ga : G t ≤ G a := by
    have hta : 0 < t - a := sub_pos.mpr hat
    have h1 := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hta)
    rw [div_mul_cancel₀ _ (ne_of_gt hta)] at h1
    linarith
  have hGa : G a = 0 := by simp [G, hzero]
  rw [hGa] at hGt_le_Ga
  have hwt_le_zero : w t ≤ 0 := by
    have hexp_pos : 0 < Real.exp (-(L * t)) := Real.exp_pos _
    exact nonpos_of_mul_nonpos_left hGt_le_Ga hexp_pos
  exact le_antisymm hwt_le_zero (hnonneg t ht)

/-- Multi-slab seam propagation corollary: if `w >= 0` is continuous on every slab
`[part k, part (k + 1)]`, differentiable with `w'(t) <= L k * w(t)` on each open slab interior
`(part k, part (k + 1))` (with no differentiability required at the interior seams `part k`),
and `w (part 0) = 0`, then `w` vanishes identically across every slab and every seam endpoint. -/
theorem gronwall_multislab_seam_uniqueness {w w' : ℝ → ℝ} {part L : ℕ → ℝ} (m : ℕ)
    (hmono : ∀ k < m, part k ≤ part (k + 1))
    (hcont : ∀ k < m, ContinuousOn w (Set.Icc (part k) (part (k + 1))))
    (hderiv : ∀ k < m, ∀ t ∈ Set.Ioo (part k) (part (k + 1)), HasDerivAt w (w' t) t)
    (hnonneg : ∀ k < m, ∀ t ∈ Set.Icc (part k) (part (k + 1)), 0 ≤ w t)
    (hineq : ∀ k < m, ∀ t ∈ Set.Ioo (part k) (part (k + 1)), w' t ≤ L k * w t)
    (hzero : w (part 0) = 0) :
    (∀ k ≤ m, w (part k) = 0) ∧
      (∀ k < m, ∀ t ∈ Set.Icc (part k) (part (k + 1)), w t = 0) := by
  have hseam : ∀ k ≤ m, w (part k) = 0 := by
    intro k hk
    induction k with
    | zero => exact hzero
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      have hprev : w (part k) = 0 := ih (Nat.le_of_lt hk_lt)
      exact gronwall_slab_seam_uniqueness (hcont k hk_lt) (hderiv k hk_lt)
        (hnonneg k hk_lt) (hineq k hk_lt) hprev (part (k + 1)) ⟨hmono k hk_lt, le_refl _⟩
  refine ⟨hseam, ?_⟩
  intro k hk t ht
  exact gronwall_slab_seam_uniqueness (hcont k hk) (hderiv k hk)
    (hnonneg k hk) (hineq k hk) (hseam k (Nat.le_of_lt hk)) t ht

/-- Delayed Peano trajectory `y_{t0}(t) = if t <= t0 then 0 else (t - t0)^2`. -/
noncomputable def peanoDelayed (t0 t : ℝ) : ℝ :=
  if t ≤ t0 then 0 else (t - t0) ^ 2

/-- Every delayed Peano trajectory is everywhere differentiable and solves the 1/2-Holder ODE
`y'(t) = 2 * sqrt(y(t))` on all of `R`. -/
theorem peanoDelayed_hasDerivAt (t0 t : ℝ) :
    HasDerivAt (peanoDelayed t0) (2 * Real.sqrt (peanoDelayed t0 t)) t := by
  rcases lt_trichotomy t t0 with hlt | rfl | hgt
  · have hev : peanoDelayed t0 =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp [peanoDelayed, le_of_lt (Set.mem_Iio.mp hs)]
    have hval : 2 * Real.sqrt (peanoDelayed t0 t) = 0 := by
      simp [peanoDelayed, le_of_lt hlt]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : 2 * Real.sqrt (peanoDelayed t t) = 0 := by
      simp [peanoDelayed]
    rw [hval, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hlt_c : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
    simp only [peanoDelayed, le_refl, ↓reduceIte, sub_zero, smul_zero]
    by_cases hle : t + h ≤ t
    · rw [if_pos hle]
      simp only [norm_zero]
      positivity
    · rw [if_neg hle]
      have hrew : (t + h - t) ^ 2 = h ^ 2 := by ring
      rw [hrew, Real.norm_eq_abs, abs_sq]
      have hsq : h ^ 2 = ‖h‖ * ‖h‖ := by
        rw [Real.norm_eq_abs, ← sq, sq_abs]
      rw [hsq]
      nlinarith [norm_nonneg h]
  · have hev : peanoDelayed t0 =ᶠ[nhds t] (fun s => (s - t0) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp [peanoDelayed, not_le.mpr (Set.mem_Ioi.mp hs)]
    have hd : HasDerivAt (fun s => (s - t0) ^ 2) (2 * (t - t0)) t := by
      have h1 : HasDerivAt (fun s => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
      simpa [mul_one] using h1.fun_pow 2
    have hval : 2 * Real.sqrt (peanoDelayed t0 t) = 2 * (t - t0) := by
      simp only [peanoDelayed, not_le.mpr hgt, ↓reduceIte]
      rw [Real.sqrt_sq (le_of_lt (sub_pos.mpr hgt))]
    rw [hval]
    exact hd.congr_of_eventuallyEq hev

/-- Sharp counterexample refuting uniqueness without a Lipschitz/Osgood condition: infinitely
many distinct globally differentiable solutions to `y' = 2 * sqrt(y)` agree on `[0, t0]` yet
diverge immediately past the slab seam `t0`. -/
theorem holder_drift_refutes_slab_seam_uniqueness :
    ∃ (y1 y2 : ℝ → ℝ),
      y1 0 = 0 ∧ y2 0 = 0 ∧
      (∀ t, 0 ≤ y1 t ∧ 0 ≤ y2 t) ∧
      (∀ t, HasDerivAt y1 (2 * Real.sqrt (y1 t)) t) ∧
      (∀ t, HasDerivAt y2 (2 * Real.sqrt (y2 t)) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, y1 t = y2 t) ∧
      y1 2 ≠ y2 2 := by
  refine ⟨fun _ => 0, peanoDelayed 1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [peanoDelayed]
  · intro t
    refine ⟨le_refl 0, ?_⟩
    unfold peanoDelayed
    split_ifs
    · exact le_refl 0
    · exact sq_nonneg _
  · intro t
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t
    exact peanoDelayed_hasDerivAt 1 t
  · intro t ht
    simp [peanoDelayed, ht.2]
  · norm_num [peanoDelayed]

end Navier.ParabolicDuhamelGluingHypotheses
