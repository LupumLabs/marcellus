import Mathlib
import Navier.FourierClassicalSynthesisHypotheses

/-!
# Space-Time Wiener Algebras, Generalized Approximate-Shell Schur Certification, and Shooting Obstruction Hypotheses

Formalizes competing mathematical hypotheses and sharp counterexamples for:
1. Constant-1 spatial and temporal Wiener weight submultiplicativity on the unit torus `T_1^3`
   (`q = 2 * pi`) and rectangular-union Stokes-divergence smoothing vs. mixed-frequency
   derivative traps, critical `H^{7/2} \ A_2` dyadic shell obstructions, and Chebyshev endpoint
   derivative recurrence growth;
2. Generalized noncommutative approximate-shell block-LDU Schur certification (`E_D = I - Q D != 0`),
   block-shear injectivity, full 4-entry 2x2 comparison PSD bounds, weighted two-vector
   Schur-Perron streaming bounds, M-matrix triangular comparison witnesses, and exact `U256`
   ceiling-shift boundaries, tested against devastating counterexamples (spectral-vs-Wiener
   norm separation, 2x2 zero-pivot PSD failure, Fibonacci sparse-triangular blowup, and
   multiple-shooting bidiagonal exponential sensitivity).
-/

namespace Navier.SpaceTimeWienerAndGeneralSchurHypotheses

open scoped Real
open Navier.FourierClassicalSynthesisHypotheses

/-! ## H1: Constant-1 Space-Time Wiener Algebra & Rectangular-Union Smoothing -/

private lemma qNorm_ge_two_pi_of_ne_zero {k : Wave} (hk : k ≠ 0) :
    2 * Real.pi ≤ qNorm k := by
  have hex : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  rcases hex with ⟨j, hj⟩
  have hj1 : (1 : ℝ) ≤ |(k j : ℝ)| := by
    have : (1 : ℤ) ≤ |k j| := Int.one_le_abs hj
    exact_mod_cast this
  have hqj : 2 * Real.pi ≤ |qVec k j| := by
    unfold qVec
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  exact le_trans hqj (abs_qVec_le_qNorm k j)

private lemma qNorm_add_le (k l : Wave) : qNorm (k + l) ≤ qNorm k + qNorm l := by
  have hcs : (∑ j : Fin 3, qVec k j * qVec l j) ^ 2 ≤ qNormSq k * qNormSq l :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (qVec k) (qVec l)
  have hdot : ∑ j : Fin 3, qVec k j * qVec l j ≤ qNorm k * qNorm l := by
    have h1 : (∑ j : Fin 3, qVec k j * qVec l j) ^ 2 ≤ (qNorm k * qNorm l) ^ 2 := by
      rw [mul_pow, qNorm_sq, qNorm_sq]
      exact hcs
    have hnn : 0 ≤ qNorm k * qNorm l := mul_nonneg (qNorm_nonneg k) (qNorm_nonneg l)
    nlinarith [h1, hnn]
  have hsq : qNormSq (k + l) ≤ (qNorm k + qNorm l) ^ 2 := by
    have hexp : qNormSq (k + l) =
        qNormSq k + 2 * (∑ j : Fin 3, qVec k j * qVec l j) + qNormSq l := by
      unfold qNormSq qVec
      simp only [Fin.sum_univ_three, Pi.add_apply, Int.cast_add]
      ring
    rw [hexp, ← qNorm_sq k, ← qNorm_sq l]
    nlinarith
  have hnn : 0 ≤ qNorm k + qNorm l := add_nonneg (qNorm_nonneg k) (qNorm_nonneg l)
  rw [show qNorm (k + l) = Real.sqrt (qNormSq (k + l)) from rfl, Real.sqrt_le_iff]
  exact ⟨hnn, hsq⟩

/-- Positive Bridge H1a (Constant-1 Unit-Torus Spatial Wiener Weight Submultiplicativity):
On the unit torus `T_1^3` (`q = 2 * pi >= 2`), our synthesis weight
`wWeight s k = (max 1 (qNorm k))^s` is submultiplicative with exact constant 1 for every
wavevector pair `k, l : Wave` and every derivative order `s : ℕ`:
  `wWeight s (k + l) <= wWeight s k * wWeight s l`.
This holds because every nonzero integer wavevector has `qNorm k >= 2 * pi >= 2`, and
for `a, b >= 2`, `a + b <= a * b`. -/
theorem unit_torus_wiener_weight_submul (s : ℕ) (k l : Wave) :
    wWeight s (k + l) ≤ wWeight s k * wWeight s l := by
  have hbase : max 1 (qNorm (k + l)) ≤ max 1 (qNorm k) * max 1 (qNorm l) := by
    by_cases hk : k = 0
    · subst hk
      have h0 : qNorm 0 = 0 := by unfold qNorm qNormSq qVec; simp
      rw [zero_add, h0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), one_mul]
    · by_cases hl : l = 0
      · subst hl
        have h0 : qNorm 0 = 0 := by unfold qNorm qNormSq qVec; simp
        rw [add_zero, h0, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), mul_one]
      · have hpi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hqk : 2 ≤ qNorm k := le_trans hpi (qNorm_ge_two_pi_of_ne_zero hk)
        have hql : 2 ≤ qNorm l := le_trans hpi (qNorm_ge_two_pi_of_ne_zero hl)
        have hmk : max 1 (qNorm k) = qNorm k := max_eq_right (by linarith)
        have hml : max 1 (qNorm l) = qNorm l := max_eq_right (by linarith)
        rw [hmk, hml]
        apply max_le
        · nlinarith
        · have htri := qNorm_add_le k l
          have hprod : qNorm k + qNorm l ≤ qNorm k * qNorm l := by nlinarith
          linarith
  unfold wWeight
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase s

/-- Positive Bridge H1b (Constant-1 Polynomial Temporal Weight Submultiplicativity):
For every `c >= 0`, `r : ℕ`, and `m, n : ℤ`,
  `(1 + c * |m + n|)^r <= (1 + c * |m|)^r * (1 + c * |n|)^r`,
giving a constant-1 submultiplicative temporal weight without an exponential analyticity strip. -/
theorem poly_temporal_weight_submul (c : ℝ) (hc : 0 ≤ c) (r : ℕ) (m n : ℤ) :
    (1 + c * |(m + n : ℝ)|) ^ r ≤ (1 + c * |(m : ℝ)|) ^ r * (1 + c * |(n : ℝ)|) ^ r := by
  have hbase : 1 + c * |(m + n : ℝ)| ≤ (1 + c * |(m : ℝ)|) * (1 + c * |(n : ℝ)|) := by
    have htri : |(m + n : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| := abs_add_le (m : ℝ) (n : ℝ)
    have h1 : c * |(m + n : ℝ)| ≤ c * (|(m : ℝ)| + |(n : ℝ)|) := mul_le_mul_of_nonneg_left htri hc
    have hnn : 0 ≤ (c * |(m : ℝ)|) * (c * |(n : ℝ)|) := by positivity
    nlinarith
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hbase r

/-- Positive Bridge H1c (Rectangular-Union Output-Divergence Stokes Smoothing):
For any `nu, omega, q > 0`, `K, M : ℕ`, and space-time frequency `(m, k)` on the rectangular-union
tail (`q * (K + 1) <= |q_k|` OR `M + 1 <= |m|`) with `|q_k| > 0`, the squared output-divergence
Stokes multiplier satisfies:
  `|q_k|^2 / ((2 * pi * m * omega)^2 + (nu * |q_k|^2)^2)`
  `<= max (1 / (nu * q * (K + 1))^2) (1 / (4 * pi * nu * omega * (M + 1)))`. -/
theorem rectangular_union_stokes_divergence_bound
    {nu omega q qk m_abs : ℝ} {K M : ℕ}
    (hnu : 0 < nu) (homega : 0 < omega) (hq : 0 < q) (hqk_pos : 0 < qk)
    (htail : q * ((K : ℝ) + 1) ≤ qk ∨ ((M : ℝ) + 1) ≤ m_abs) :
    qk ^ 2 / ((2 * Real.pi * m_abs * omega) ^ 2 + (nu * qk ^ 2) ^ 2) ≤
      max (1 / (nu * q * ((K : ℝ) + 1)) ^ 2) (1 / (4 * Real.pi * nu * omega * ((M : ℝ) + 1))) := by
  have hden_pos : 0 < (2 * Real.pi * m_abs * omega) ^ 2 + (nu * qk ^ 2) ^ 2 := by positivity
  rcases htail with hk_big | hm_big
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : (nu * qk ^ 2) ^ 2 ≤ (2 * Real.pi * m_abs * omega) ^ 2 + (nu * qk ^ 2) ^ 2 := by
      linarith [sq_nonneg (2 * Real.pi * m_abs * omega)]
    have h2 : qk ^ 2 / ((2 * Real.pi * m_abs * omega) ^ 2 + (nu * qk ^ 2) ^ 2) ≤
        qk ^ 2 / (nu * qk ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg qk) (by positivity) h1
    have h3 : qk ^ 2 / (nu * qk ^ 2) ^ 2 = 1 / (nu * qk) ^ 2 := by
      field_simp [ne_of_gt hnu, ne_of_gt hqk_pos]
    have h4 : (nu * q * ((K : ℝ) + 1)) ^ 2 ≤ (nu * qk) ^ 2 := by
      have hlin : nu * q * ((K : ℝ) + 1) ≤ nu * qk := by nlinarith
      exact pow_le_pow_left₀ (by positivity) hlin 2
    have h5 : 1 / (nu * qk) ^ 2 ≤ 1 / (nu * q * ((K : ℝ) + 1)) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h4
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hm_pos : 0 < m_abs := by
      have : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      linarith
    -- AM-GM: `(2*pi*m_abs*omega)^2 + (nu*qk^2)^2 >= 4*pi*nu*omega*m_abs*qk^2`.
    have hamgm : 4 * Real.pi * nu * omega * m_abs * qk ^ 2 ≤
        (2 * Real.pi * m_abs * omega) ^ 2 + (nu * qk ^ 2) ^ 2 := by
      have hsq : 0 ≤ (2 * Real.pi * m_abs * omega - nu * qk ^ 2) ^ 2 := sq_nonneg _
      nlinarith
    have h1 : qk ^ 2 / ((2 * Real.pi * m_abs * omega) ^ 2 + (nu * qk ^ 2) ^ 2) ≤
        qk ^ 2 / (4 * Real.pi * nu * omega * m_abs * qk ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg qk) (by positivity) hamgm
    have h2 : qk ^ 2 / (4 * Real.pi * nu * omega * m_abs * qk ^ 2) =
        1 / (4 * Real.pi * nu * omega * m_abs) := by
      field_simp [ne_of_gt hqk_pos, (by positivity : 4 * Real.pi * nu * omega * m_abs ≠ 0)]
    have h3 : 4 * Real.pi * nu * omega * ((M : ℝ) + 1) ≤ 4 * Real.pi * nu * omega * m_abs := by
      have hconst : 0 < 4 * Real.pi * nu * omega := by positivity
      nlinarith
    have h4 : 1 / (4 * Real.pi * nu * omega * m_abs) ≤
        1 / (4 * Real.pi * nu * omega * ((M : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) h3
    linarith

/-- Refutation H1d (Mixed-Frequency Factor-2 Bilinear vs. Diagonal Trap):
For the symmetric bilinear frequency-shift term `B((a1, u1), (a2, u2)) = (C_t / 2) * (a1 * u2 + a2 * u1)`
with quadratic form `Q(x) = B(x, x)` and Frechet derivative `DQ(x)[h] = 2 * B(x, h)` under the
product norm `||(a, u)||_sigma = sigma * |a| + |u|` (`C_t, sigma > 0`):
1. On the diagonal `x = (a, u)` with `||x||_sigma <= 1`, `|Q(x)| = |B(x, x)| = C_t * |a| * |u| <= C_t / (4 * sigma)`,
   attained at `(1 / (2 * sigma), 1 / 2)`.
2. Yet the symmetric bilinear operator norm `Z2 = sup_{||x||,||h||<=1} |B(x, h)|` equals `C_t / (2 * sigma)`
   (proved uniformly for ALL pairs `||x||_sigma <= 1, ||h||_sigma <= 1` and attained at unit vectors
   `x = (1 / sigma, 0)` and `h = (0, 1)`), strictly twice the diagonal value `C_t / (4 * sigma)`,
   so the Frechet derivative norm `||DQ(x)[h]|| = 2 * |B(x, h)|` attains `2 * Z2 = C_t / sigma`!
   (The radii-polynomial checker `Z1 + 2 * Z2 * r < 1` takes the bilinear coefficient `Z2` and supplies the factor `2`.) -/
theorem mixed_frequency_factor_two_derivative_trap (Ct sigma : ℝ)
    (hCt : 0 < Ct) (hsigma : 0 < sigma) :
    (∀ a u : ℝ, sigma * |a| + |u| ≤ 1 → Ct * |a| * |u| ≤ Ct / (4 * sigma)) ∧
    (∀ a1 u1 a2 u2 : ℝ, sigma * |a1| + |u1| ≤ 1 → sigma * |a2| + |u2| ≤ 1 →
      |(Ct / 2) * (a1 * u2 + a2 * u1)| ≤ Ct / (2 * sigma)) ∧
    (sigma * |(1 / (2 * sigma))| + |(1 / 2 : ℝ)| = 1 ∧
      Ct * |(1 / (2 * sigma))| * |(1 / 2 : ℝ)| = Ct / (4 * sigma)) ∧
    (sigma * |(1 / sigma)| + |(0 : ℝ)| = 1 ∧
      sigma * |(0 : ℝ)| + |(1 : ℝ)| = 1 ∧
      (Ct / 2) * ((1 / sigma) * 1 + 0 * 0) = Ct / (2 * sigma) ∧
      2 * ((Ct / 2) * ((1 / sigma) * 1 + 0 * 0)) = Ct / sigma ∧
      Ct / (4 * sigma) < Ct / (2 * sigma)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a u hnorm
    have hsq : 0 ≤ (sigma * |a| - |u|) ^ 2 := sq_nonneg _
    have hprod : 4 * (sigma * |a|) * |u| ≤ (sigma * |a| + |u|) ^ 2 := by nlinarith
    have h1 : (sigma * |a| + |u|) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ sigma * |a| + |u| := by positivity
      nlinarith
    have h2 : 4 * sigma * (|a| * |u|) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity : 0 < 4 * sigma)]
    nlinarith
  · intro a1 u1 a2 u2 h1 h2
    have hnn1 : 0 ≤ sigma * |a1| + |u1| := by positivity
    have hnn2 : 0 ≤ sigma * |a2| + |u2| := by positivity
    have hprod_le : (sigma * |a1| + |u1|) * (sigma * |a2| + |u2|) ≤ 1 := by nlinarith
    have hcross : sigma * (|a1| * |u2| + |a2| * |u1|) ≤ 1 := by
      have hsq1 : 0 ≤ sigma ^ 2 * (|a1| * |a2|) := by positivity
      have hsq2 : 0 ≤ |u1| * |u2| := by positivity
      nlinarith
    have htri : |a1 * u2 + a2 * u1| ≤ |a1| * |u2| + |a2| * |u1| := by
      simpa [abs_mul] using abs_add_le (a1 * u2) (a2 * u1)
    have habs : |(Ct / 2) * (a1 * u2 + a2 * u1)| = (Ct / 2) * |a1 * u2 + a2 * u1| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < Ct / 2)]
    rw [habs, le_div_iff₀ (by positivity : 0 < 2 * sigma)]
    have hstep : (Ct / 2) * |a1 * u2 + a2 * u1| * (2 * sigma) =
        Ct * (sigma * |a1 * u2 + a2 * u1|) := by ring
    rw [hstep]
    have hle1 : sigma * |a1 * u2 + a2 * u1| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left htri hsigma.le) hcross
    nlinarith
  · rw [abs_of_pos (by positivity : 0 < 1 / (2 * sigma)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    field_simp [ne_of_gt hsigma]; ring
  · rw [abs_of_pos (by positivity : 0 < 1 / (2 * sigma)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    field_simp [ne_of_gt hsigma]; ring
  · rw [abs_of_pos (by positivity : 0 < 1 / sigma), abs_zero]
    field_simp [ne_of_gt hsigma]
    ring
  · simp
  · field_simp [ne_of_gt hsigma]
    ring
  · field_simp [ne_of_gt hsigma]
    ring
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Recurrence matching Chebyshev endpoint derivatives `T_j'(1)`: `d_0 = 0`, `d_1 = 1`,
`d_{n+2} = 2 * d_{n+1} - d_n + 2`. -/
def chebDerivAtOne : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * chebDerivAtOne (n + 1) - chebDerivAtOne n + 2

/-- Refutation H1e-i (Quadratic Growth of the Chebyshev Endpoint-Derivative Recurrence):
For every `j : ℕ`, the recurrence `chebDerivAtOne` (`d_0 = 0, d_1 = 1, d_{n+2} = 2 d_{n+1} - d_n + 2`,
matching `T_j'(1)`) evaluates to `j^2`, refuting linear-`j` periodic derivative scaling. -/
theorem chebDerivAtOne_eq_sq (j : ℕ) : chebDerivAtOne j = j ^ 2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      unfold chebDerivAtOne
      rw [ih (n + 1) (by omega), ih n (by omega)]
      have hge : n ^ 2 ≤ 2 * (n + 1) ^ 2 := by
        have h1 : 2 * (n + 1) ^ 2 = n ^ 2 + (n ^ 2 + 4 * n + 2) := by ring
        omega
      have hsum : (n + 2) ^ 2 + n ^ 2 = 2 * (n + 1) ^ 2 + 2 := by ring
      omega

/-- Refutation H1e-ii (Critical 3D `H^{7/2} \ A_2` Dyadic Shell Obstruction):
On 3D integer cube shells `j in [2^m, 2^{m+1} - 1]` (cardinality `24 j^2 + 2`),
setting radial amplitude `a_j = 1 / (j^5 * (m + 1))` gives:
- Uniformly bounded `H^{7/2}` squared shell sum across ALL dyadic blocks `m = 0..M`:
  each block contributes `<= 26 / (m + 1)^2`, so the total sum is `<= 52` for every `M`;
- Divergent `A_2` shell sum: each block contributes `>= 12 / (m + 1)`, so summing `2^k`
  blocks is bounded below by `12 * (1 + k / 2) -> +infinity`. -/
theorem critical_h_seven_halves_not_a2_dyadic_block_refutation (M k : ℕ) :
    -- Each dyadic block `m` has `H^{7/2}` weight `<= 26 / (m + 1)^2` (total `<= 52`)
    (∀ m : ℕ,
      (∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
        (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 7 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) ^ 2) ≤
      26 / ((m : ℝ) + 1) ^ 2) ∧
    ((∑ m ∈ Finset.range (M + 1), (26 : ℝ) / ((m : ℝ) + 1) ^ 2) ≤ 52) ∧
    -- Each dyadic block `m` has `A_2` weight `>= 12 / (m + 1)` (diverges as `>= 12 * (1 + k/2)`)
    (∀ m : ℕ,
      12 / ((m : ℝ) + 1) ≤
      (∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
        (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))))) ∧
    (12 * (1 + (k : ℝ) / 2) ≤
      ∑ m ∈ Finset.range (2 ^ k), (12 : ℝ) / ((m : ℝ) + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hterm : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
        (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 7 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) ^ 2 ≤
          26 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1) ^ 2) := by
      intro j hj
      have hj_ge : 2 ^ m ≤ j := (Finset.mem_Ico.mp hj).1
      have h1_le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hj1 : 1 ≤ j := le_trans h1_le hj_ge
      have hjp : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1_le
      have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge
      have hsimp : (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 7 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) ^ 2 =
          (24 + 2 / (j : ℝ) ^ 2) / ((j : ℝ) * ((m : ℝ) + 1) ^ 2) := by
        field_simp [(by linarith : (j : ℝ) ≠ 0), ne_of_gt hm_pos]
      rw [hsimp]
      have hnum : 24 + 2 / (j : ℝ) ^ 2 ≤ 26 := by
        have : 2 / (j : ℝ) ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (by positivity : 0 < (j : ℝ) ^ 2)]
          nlinarith
        linarith
      have hden : ((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ (j : ℝ) * ((m : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right h2m_le (sq_nonneg _)
      exact le_trans
        (div_le_div_of_nonneg_right hnum (by positivity))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : (2 : ℕ) ^ (m + 1) - 2 ^ m = 2 ^ m := by
      rw [pow_succ, mul_two, Nat.add_sub_cancel]
    rw [hcard] at hsum
    have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have hcancel : ((2 ^ m : ℕ) : ℝ) * (26 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1) ^ 2)) =
        26 / ((m : ℝ) + 1) ^ 2 := by
      field_simp [h2m_ne, ne_of_gt hm_pos]
    linarith
  · have hinv2 : (∑ m ∈ Finset.range (M + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2) ≤ 2 := by
      have hstrong : ∀ K : ℕ,
          (∑ m ∈ Finset.range (K + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((K : ℝ) + 1) := by
        intro K
        induction K with
        | zero => simp; norm_num
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have hrp : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hr2p : (0 : ℝ) < (r : ℝ) + 2 := by positivity
          have hdiff : 1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2) - 1 / ((r : ℝ) + 2) ^ 2 =
              1 / (((r : ℝ) + 1) * ((r : ℝ) + 2) ^ 2) := by
            field_simp [ne_of_gt hrp, ne_of_gt hr2p]; ring
          have hnn : 0 ≤ 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2) ^ 2) := by positivity
          have hcast : (((r + 1 : ℕ) : ℝ) + 1) = (r : ℝ) + 2 := by push_cast; ring
          rw [hcast]
          linarith
      have hs := hstrong M
      have hnn : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
      linarith
    have hrew : (∑ m ∈ Finset.range (M + 1), (26 : ℝ) / ((m : ℝ) + 1) ^ 2) =
        26 * ∑ m ∈ Finset.range (M + 1), (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hrew]
    linarith
  · intro m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hterm : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
        24 / (((2 ^ (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
          (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) := by
      intro j hj
      have hj_ge : 2 ^ m ≤ j := (Finset.mem_Ico.mp hj).1
      have hj_lt : j < 2 ^ (m + 1) := (Finset.mem_Ico.mp hj).2
      have h1_le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hj_ge
      have hj_le : (j : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast le_of_lt hj_lt
      have hsimp : (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) =
          (24 + 2 / (j : ℝ) ^ 2) / ((j : ℝ) * ((m : ℝ) + 1)) := by
        field_simp [ne_of_gt hjp, ne_of_gt hm_pos]
      rw [hsimp]
      have hnum : (24 : ℝ) ≤ 24 + 2 / (j : ℝ) ^ 2 := by
        linarith [show (0 : ℝ) ≤ 2 / (j : ℝ) ^ 2 by positivity]
      have hden : (j : ℝ) * ((m : ℝ) + 1) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hj_le (le_of_lt hm_pos)
      exact le_trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
        (div_le_div_of_nonneg_right hnum (by positivity))
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hcard : (2 : ℕ) ^ (m + 1) - 2 ^ m = 2 ^ m := by
      rw [pow_succ, mul_two, Nat.add_sub_cancel]
    rw [hcard] at hsum
    have hval : ((2 ^ m : ℕ) : ℝ) * (24 / (((2 ^ (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1))) =
        12 / ((m : ℝ) + 1) := by
      push_cast
      rw [pow_succ]
      field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0), ne_of_gt hm_pos]
      ring
    linarith
  · have hharm : 1 + (k : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / ((m : ℝ) + 1) := by
      induction k with
      | zero => simp
      | succ r ih =>
        have hsplit : Finset.range (2 ^ (r + 1)) =
            Finset.range (2 ^ r) ∪ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hdisj : Disjoint (Finset.range (2 ^ r)) (Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have hblock : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((m : ℝ) + 1) := by
          have hterm : ∀ m ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)),
              (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
            intro m hm
            have hm_lt : m < 2 ^ (r + 1) := (Finset.mem_Ico.mp hm).2
            have hm1 : (m : ℝ) + 1 ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := by exact_mod_cast hm_lt
            exact one_div_le_one_div_of_le (by positivity) hm1
          have hge := Finset.sum_le_sum hterm
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hge
          have hcard : (2 : ℕ) ^ (r + 1) - 2 ^ r = 2 ^ r := by
            rw [pow_succ, mul_two, Nat.add_sub_cancel]
          rw [hcard] at hge
          have hval : ((2 ^ r : ℕ) : ℝ) * (1 / ((2 ^ (r + 1) : ℕ) : ℝ)) = 1 / 2 := by
            push_cast
            rw [pow_succ]
            field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
          linarith
        have hcast : (1 + ((r + 1 : ℕ) : ℝ) / 2) = 1 + (r : ℝ) / 2 + 1 / 2 := by push_cast; ring
        linarith
    have hrew : (∑ m ∈ Finset.range (2 ^ k), (12 : ℝ) / ((m : ℝ) + 1)) =
        12 * ∑ m ∈ Finset.range (2 ^ k), (1 : ℝ) / ((m : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hrew]
    linarith

/-! ## H2: Generalized Approximate-Shell Schur, Full 2x2 PSD, Weighted Schur-Perron, & Counterexamples -/

/-- Positive Bridge H2a (Generalized Noncommutative Approximate-Shell Block-LDU Defect & Block-Shear Factorization):
Over ANY noncommutative ring `R` (so it applies to square matrix/operator blocks in any
endomorphism ring `R`), for `J = [[B, C], [E, D]]`, approximate shell inverse `Q` with shell
defect `E_D = 1 - Q * D` (possibly nonzero), approximate Schur complement `S_Q = B - C * Q * E`,
and core inverse `F` with `E_F = 1 - F * S_Q`, the block-LDU preconditioner
`A = [[F, -F*C*Q], [-Q*E*F, Q + Q*E*F*C*Q]]` satisfies:
1. Exact 4-entry defect identity `I - A * J = [[E_F, -F*C*E_D], [-Q*E*E_F, (1 + Q*E*F*C) * E_D]]`;
2. Exact block-shear factorization `A = [[1, 0], [-Q*E, 1]] * [[F, 0], [0, Q]] * [[1, -C*Q], [0, 1]]`;
3. `A` is left-injective on `R × R` iff both `F` and `Q` are left-injective on `R`. -/
theorem generalized_block_ldu_schur_and_shear_factorization {R : Type*} [Ring R]
    (B C E D F Q : R) :
    let SQ : R := B - C * Q * E
    let EF : R := 1 - F * SQ
    let ED : R := 1 - Q * D
    let A11 : R := F
    let A12 : R := -(F * C * Q)
    let A21 : R := -(Q * E * F)
    let A22 : R := Q + Q * E * F * C * Q
    -- (1) Exact 4-entry defect `I - A * J` with nonzero `E_D = 1 - Q * D`
    (1 - (A11 * B + A12 * E) = EF ∧
     -(A11 * C + A12 * D) = -(F * C * ED) ∧
     -(A21 * B + A22 * E) = -(Q * E * EF) ∧
     1 - (A21 * C + A22 * D) = (1 + Q * E * F * C) * ED) ∧
    -- (2) Exact block-shear factorization `A = L * diag(F, Q) * U`
    (A11 = 1 * F * 1 + 0 ∧
     A12 = 1 * F * (-(C * Q)) + 0 ∧
     A21 = (-(Q * E)) * F * 1 + 1 * Q * 0 ∧
     A22 = (-(Q * E)) * F * (-(C * Q)) + 1 * Q * 1) ∧
    -- (3) Left-injectivity of `A` iff left-injectivity of both `F` and `Q`
    (((∀ x : R, F * x = 0 → x = 0) ∧ (∀ y : R, Q * y = 0 → y = 0)) ↔
      (∀ x y : R, A11 * x + A12 * y = 0 → A21 * x + A22 * y = 0 → x = 0 ∧ y = 0)) := by
  intro SQ EF ED A11 A12 A21 A22
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [SQ, EF, A11, A12]; noncomm_ring
  · dsimp only [ED, A11, A12]; noncomm_ring
  · dsimp only [SQ, EF, A21, A22]; noncomm_ring
  · dsimp only [ED, A21, A22]; noncomm_ring
  · dsimp only [A11]; noncomm_ring
  · dsimp only [A12]; noncomm_ring
  · dsimp only [A21]; noncomm_ring
  · dsimp only [A22]; noncomm_ring
  · constructor
    · rintro ⟨hF, hQ⟩ x y h1 h2
      -- Notice `A11*x + A12*y = F * (x - C*Q*y) = 0`, so `x = C*Q*y` by `hF`.
      have h1' : F * (x - C * Q * y) = 0 := by
        have : F * (x - C * Q * y) = A11 * x + A12 * y := by dsimp only [A11, A12]; noncomm_ring
        rw [this, h1]
      have hx_eq : x - C * Q * y = 0 := hF _ h1'
      have hx : x = C * Q * y := sub_eq_zero.mp hx_eq
      -- Substituting `x = C*Q*y` into `A21*x + A22*y = 0` collapses to `Q * y = 0`.
      have h2' : Q * y = 0 := by
        have : Q * y = A21 * x + A22 * y := by
          rw [hx]; dsimp only [A21, A22]; noncomm_ring
        rw [this, h2]
      have hy : y = 0 := hQ _ h2'
      rw [hy, mul_zero] at hx
      exact ⟨hx, hy⟩
    · intro hA
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have h1 : A11 * x + A12 * 0 = 0 := by dsimp only [A11, A12]; rw [mul_zero, add_zero, hx]
        have h2 : A21 * x + A22 * 0 = 0 := by
          dsimp only [A21, A22]
          calc -(Q * E * F) * x + (Q + Q * E * F * C * Q) * 0
              = -(Q * E * (F * x)) := by noncomm_ring
            _ = 0 := by rw [hx, mul_zero, neg_zero]
        exact (hA x 0 h1 h2).1
      · have h1 : A11 * 0 + A12 * y = 0 := by
          dsimp only [A11, A12]
          calc F * 0 + -(F * C * Q) * y
              = -(F * C * (Q * y)) := by noncomm_ring
            _ = 0 := by rw [hy, mul_zero, neg_zero]
        have h2 : A21 * 0 + A22 * y = 0 := by
          dsimp only [A21, A22]
          calc -(Q * E * F) * 0 + (Q + Q * E * F * C * Q) * y
              = (1 + Q * E * F * C) * (Q * y) := by noncomm_ring
            _ = 0 := by rw [hy, mul_zero]
        exact (hA 0 y h1 h2).2

/-- Positive Bridge H2a' (Rectangular Separate-Space Approximate-Shell Block-LDU Corollary):
For separate real normed spaces `E_F` (active core) and `E_T` (tail) with rectangular cross maps
`C : E_T →L[ℝ] E_F`, `E : E_F →L[ℝ] E_T`, core map `B : E_F →L[ℝ] E_F`, tail map `D : E_T →L[ℝ] E_T`,
and approximate inverses `F : E_F →L[ℝ] E_F`, `Q : E_T →L[ℝ] E_T` with possibly nonzero tail defect
`E_D = I - Q ∘ D`, the block-LDU preconditioner `A` satisfies all four exact operator defect
identities on `E_F × E_T` AND is injective on `E_F × E_T` iff both `F` and `Q` are injective. -/
theorem generalized_block_ldu_schur_rectangular_clm
    {E_F E_T : Type*} [NormedAddCommGroup E_F] [NormedSpace ℝ E_F]
    [NormedAddCommGroup E_T] [NormedSpace ℝ E_T]
    (B : E_F →L[ℝ] E_F) (C : E_T →L[ℝ] E_F) (E : E_F →L[ℝ] E_T) (D : E_T →L[ℝ] E_T)
    (F : E_F →L[ℝ] E_F) (Q : E_T →L[ℝ] E_T) :
    let SQ : E_F →L[ℝ] E_F := B - (C.comp Q).comp E
    let EF : E_F →L[ℝ] E_F := ContinuousLinearMap.id ℝ E_F - F.comp SQ
    let ED : E_T →L[ℝ] E_T := ContinuousLinearMap.id ℝ E_T - Q.comp D
    let A11 : E_F →L[ℝ] E_F := F
    let A12 : E_T →L[ℝ] E_F := -((F.comp C).comp Q)
    let A21 : E_F →L[ℝ] E_T := -((Q.comp E).comp F)
    let A22 : E_T →L[ℝ] E_T := Q + (((Q.comp E).comp F).comp C).comp Q
    (ContinuousLinearMap.id ℝ E_F - (A11.comp B + A12.comp E) = EF ∧
     -(A11.comp C + A12.comp D) = -((F.comp C).comp ED) ∧
     -(A21.comp B + A22.comp E) = -((Q.comp E).comp EF) ∧
     ContinuousLinearMap.id ℝ E_T - (A21.comp C + A22.comp D) =
       (ContinuousLinearMap.id ℝ E_T + ((Q.comp E).comp F).comp C).comp ED) ∧
    ((Function.Injective F ∧ Function.Injective Q) ↔
      Function.Injective (fun p : E_F × E_T => (A11 p.1 + A12 p.2, A21 p.1 + A22 p.2))) := by
  intro SQ EF ED A11 A12 A21 A22
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x; simp [SQ, EF, A11, A12]; abel
  · ext y; simp [ED, A11, A12]; abel
  · ext x; simp [SQ, EF, A21, A22]; abel
  · ext y; simp [ED, A21, A22]; abel
  · constructor
    · rintro ⟨hF, hQ⟩ ⟨x1, y1⟩ ⟨x2, y2⟩ hEq
      have h1 : A11 x1 + A12 y1 = A11 x2 + A12 y2 := congrArg Prod.fst hEq
      have h2 : A21 x1 + A22 y1 = A21 x2 + A22 y2 := congrArg Prod.snd hEq
      have h1' : F (x1 - C (Q y1)) = F (x2 - C (Q y2)) := by
        have hl : F (x1 - C (Q y1)) = A11 x1 + A12 y1 := by simp [A11, A12, sub_eq_add_neg]
        have hr : F (x2 - C (Q y2)) = A11 x2 + A12 y2 := by simp [A11, A12, sub_eq_add_neg]
        rw [hl, hr, h1]
      have hx : x1 - C (Q y1) = x2 - C (Q y2) := hF h1'
      have h2' : Q y1 = Q y2 := by
        have hl : Q y1 - Q (E (F (x1 - C (Q y1)))) = A21 x1 + A22 y1 := by
          simp [A21, A22, sub_eq_add_neg]; abel
        have hr : Q y2 - Q (E (F (x2 - C (Q y2)))) = A21 x2 + A22 y2 := by
          simp [A21, A22, sub_eq_add_neg]; abel
        have heq2 : Q y1 - Q (E (F (x1 - C (Q y1)))) = Q y2 - Q (E (F (x2 - C (Q y2)))) := by
          rw [hl, hr, h2]
        rw [hx] at heq2
        exact sub_left_inj.mp heq2
      have hy : y1 = y2 := hQ h2'
      rw [hy] at hx
      exact Prod.ext (sub_left_inj.mp hx) hy
    · intro hA
      refine ⟨?_, ?_⟩
      · intro x1 x2 hFx
        have hEq : (fun p : E_F × E_T => (A11 p.1 + A12 p.2, A21 p.1 + A22 p.2)) (x1, 0) =
            (fun p : E_F × E_T => (A11 p.1 + A12 p.2, A21 p.1 + A22 p.2)) (x2, 0) := by
          simp [A11, A12, A21, A22, hFx]
        exact congrArg Prod.fst (hA hEq)
      · intro y1 y2 hQy
        have hEq : (fun p : E_F × E_T => (A11 p.1 + A12 p.2, A21 p.1 + A22 p.2)) (C (Q y1), y1) =
            (fun p : E_F × E_T => (A11 p.1 + A12 p.2, A21 p.1 + A22 p.2)) (C (Q y2), y2) := by
          simp [A11, A12, A21, A22, hQy]
        exact congrArg Prod.snd (hA hEq)

/-- Positive Bridge H2b (Full 4-Entry 2x2 Comparison Matrix PSD Spectral Norm Bound):
For an ARBITRARY real 2x2 matrix `M = [[m11, m12], [m21, m22]]` (allowing nonzero `m22`,
required for the approximate-shell defect matrix `(1 + l * h) * e_D != 0`), if ALL THREE
PSD inequalities for `Q = z^2 * I - M^T * M` hold:
  1. `Q11 = z^2 - (m11^2 + m21^2) >= 0`,
  2. `Q22 = z^2 - (m12^2 + m22^2) >= 0`,
  3. `Q11 * Q22 >= (m11 * m12 + m21 * m22)^2`,
then `||M v||_2^2 <= z^2 * ||v||_2^2` for EVERY `v = (v1, v2) in ℝ^2`! -/
theorem full_two_by_two_comparison_psd_spectral_norm_bound
    (m11 m12 m21 m22 z : ℝ)
    (h11 : 0 ≤ z ^ 2 - (m11 ^ 2 + m21 ^ 2))
    (h22 : 0 ≤ z ^ 2 - (m12 ^ 2 + m22 ^ 2))
    (hdet : (m11 * m12 + m21 * m22) ^ 2 ≤
      (z ^ 2 - (m11 ^ 2 + m21 ^ 2)) * (z ^ 2 - (m12 ^ 2 + m22 ^ 2)))
    (v1 v2 : ℝ) :
    (m11 * v1 + m12 * v2) ^ 2 + (m21 * v1 + m22 * v2) ^ 2 ≤ z ^ 2 * (v1 ^ 2 + v2 ^ 2) := by
  set a := z ^ 2 - (m11 ^ 2 + m21 ^ 2)
  set c := z ^ 2 - (m12 ^ 2 + m22 ^ 2)
  set b := -(m11 * m12 + m21 * m22)
  have hdiff : z ^ 2 * (v1 ^ 2 + v2 ^ 2) -
      ((m11 * v1 + m12 * v2) ^ 2 + (m21 * v1 + m22 * v2) ^ 2) =
      a * v1 ^ 2 + 2 * b * v1 * v2 + c * v2 ^ 2 := by
    dsimp only [a, b, c]; ring
  suffices hquad : 0 ≤ a * v1 ^ 2 + 2 * b * v1 * v2 + c * v2 ^ 2 by linarith
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      have hsq : b ^ 2 ≤ 0 := by dsimp only [b]; rw [neg_sq]; rw [ha0, zero_mul] at hdet; exact hdet
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg b))
    rw [ha0, hb0]
    nlinarith [sq_nonneg v2]
  · have ha_pos : 0 < a := lt_of_le_of_ne h11 (Ne.symm ha0)
    have hcomplete : a * (a * v1 ^ 2 + 2 * b * v1 * v2 + c * v2 ^ 2) =
        (a * v1 + b * v2) ^ 2 + (a * c - b ^ 2) * v2 ^ 2 := by ring
    have hdet' : 0 ≤ a * c - b ^ 2 := by dsimp only [b]; rw [neg_sq]; linarith
    have hrhs : 0 ≤ (a * v1 + b * v2) ^ 2 + (a * c - b ^ 2) * v2 ^ 2 := by
      nlinarith [sq_nonneg (a * v1 + b * v2), sq_nonneg v2]
    nlinarith

/-- Positive Bridge H2c (Weighted Two-Vector Schur-Perron Streaming Spectral Norm Bound):
For any finite nonnegative matrix `B : Fin n -> Fin n -> ℝ` and strictly positive weight vectors
`u, v : Fin n -> ℝ` satisfying
  `∀ i, sum_j B i j * v j <= z * u i`  AND  `∀ j, sum_i B i j * u i <= z * v j`  (`z >= 0`),
EVERY vector `x : Fin n -> ℝ` satisfies `||B x||_2^2 <= z^2 * ||x||_2^2`!
(Sharpens unbalanced row/column sums in a single streaming pass without storing `B`.) -/
theorem weighted_schur_perron_spectral_norm_bound {n : ℕ}
    (B : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (z : ℝ)
    (hB_nn : ∀ i j, 0 ≤ B i j) (_hu_pos : ∀ i, 0 < u i) (hv_pos : ∀ j, 0 < v j) (hz : 0 ≤ z)
    (hrow : ∀ i, (∑ j : Fin n, B i j * v j) ≤ z * u i)
    (hcol : ∀ j, (∑ i : Fin n, B i j * u i) ≤ z * v j)
    (x : Fin n → ℝ) :
    (∑ i : Fin n, (∑ j : Fin n, B i j * x j) ^ 2) ≤ z ^ 2 * ∑ j : Fin n, (x j) ^ 2 := by
  -- For each row `i`, Cauchy-Schwarz with weights `sqrt(B i j * v j)` and `sqrt(B i j / v j) * x j`:
  -- `(sum_j B i j * x j)^2 <= (sum_j B i j * v j) * (sum_j B i j * x j^2 / v j)`
  -- `<= (z * u i) * (sum_j B i j * x j^2 / v j)`.
  have hrow_cs : ∀ i : Fin n,
      (∑ j : Fin n, B i j * x j) ^ 2 ≤
        (z * u i) * ∑ j : Fin n, B i j * ((x j) ^ 2 / v j) := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt (B i j * v j))
      (fun j => Real.sqrt (B i j / v j) * x j)
    have hlhs : (∑ j : Fin n, Real.sqrt (B i j * v j) * (Real.sqrt (B i j / v j) * x j)) =
        ∑ j : Fin n, B i j * x j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hB := hB_nn i j
      have hv := hv_pos j
      rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg hB (le_of_lt hv))]
      have hsimp : B i j * v j * (B i j / v j) = (B i j) ^ 2 := by
        field_simp [ne_of_gt hv]
      rw [hsimp, Real.sqrt_sq hB]
    have hr1 : (∑ j : Fin n, (Real.sqrt (B i j * v j)) ^ 2) = ∑ j : Fin n, B i j * v j := by
      refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (hB_nn i j) (le_of_lt (hv_pos j)))
    have hr2 : (∑ j : Fin n, (Real.sqrt (B i j / v j) * x j) ^ 2) =
        ∑ j : Fin n, B i j * ((x j) ^ 2 / v j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg (hB_nn i j) (le_of_lt (hv_pos j)))]
      ring
    rw [hlhs, hr1, hr2] at hcs
    have hr2_nn : 0 ≤ ∑ j : Fin n, B i j * ((x j) ^ 2 / v j) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hB_nn i j) (div_nonneg (sq_nonneg _) (le_of_lt (hv_pos j)))
    exact le_trans hcs (mul_le_mul_of_nonneg_right (hrow i) hr2_nn)
  calc (∑ i : Fin n, (∑ j : Fin n, B i j * x j) ^ 2)
      ≤ ∑ i : Fin n, (z * u i) * ∑ j : Fin n, B i j * ((x j) ^ 2 / v j) :=
        Finset.sum_le_sum fun i _ => hrow_cs i
    _ = z * ∑ j : Fin n, ((∑ i : Fin n, B i j * u i) * ((x j) ^ 2 / v j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ z * ∑ j : Fin n, ((z * v j) * ((x j) ^ 2 / v j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hz
        exact mul_le_mul_of_nonneg_right (hcol j) (div_nonneg (sq_nonneg _) (le_of_lt (hv_pos j)))
    _ = z ^ 2 * ∑ j : Fin n, (x j) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [ne_of_gt (hv_pos j)]

/-- Positive Bridge H2d (M-Matrix Comparison Witness for Inverse `l^inf` Norm):
For any finite matrix `T : Fin n -> Fin n -> ℝ` (`n >= 1`) and strictly positive witness
vector `v : Fin n -> ℝ` obeying the division-free M-matrix inequality
  `∀ i, |T i i| * v i - sum_{j != i} |T i j| * v j >= 1`,
every vector `x : Fin n -> ℝ` satisfies `|x i| <= v i * max_k |(T x)_k|`! -/
theorem m_matrix_comparison_inf_norm_bound {n : ℕ}
    (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (hv_pos : ∀ i, 0 < v i)
    (hdiag : ∀ i, 1 ≤ |T i i| * v i - ∑ j ∈ Finset.univ.erase i, |T i j| * v j)
    (x : Fin n → ℝ) (M : ℝ) (hM : ∀ i, |∑ j : Fin n, T i j * x j| ≤ M) :
    ∀ i : Fin n, |x i| ≤ v i * M := by
  by_cases hn : n = 0
  · subst hn; intro i; exact Fin.elim0 i
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    -- Choose `i0` maximizing `|x i| / v i`.
    rcases Finset.exists_max_image Finset.univ (fun i : Fin n => |x i| / v i) hne with
      ⟨i0, _, hmax⟩
    set r : ℝ := |x i0| / v i0
    have hr_nn : 0 ≤ r := div_nonneg (abs_nonneg _) (le_of_lt (hv_pos i0))
    have hx_le : ∀ j : Fin n, |x j| ≤ r * v j := fun j =>
      (div_le_iff₀ (hv_pos j)).mp (hmax j (Finset.mem_univ j))
    have hx0_eq : |x i0| = r * v i0 := by
      dsimp only [r]; field_simp [ne_of_gt (hv_pos i0)]
    have hsplit : T i0 i0 * x i0 =
        (∑ j : Fin n, T i0 j * x j) - ∑ j ∈ Finset.univ.erase i0, T i0 j * x j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      ring
    have htri : |T i0 i0| * |x i0| ≤
        |∑ j : Fin n, T i0 j * x j| + ∑ j ∈ Finset.univ.erase i0, |T i0 j| * |x j| := by
      have h1 : |T i0 i0 * x i0| ≤
          |∑ j : Fin n, T i0 j * x j| + |∑ j ∈ Finset.univ.erase i0, T i0 j * x j| := by
        rw [hsplit]; exact abs_sub _ _
      have h2 : |∑ j ∈ Finset.univ.erase i0, T i0 j * x j| ≤
          ∑ j ∈ Finset.univ.erase i0, |T i0 j * x j| := Finset.abs_sum_le_sum_abs _ _
      have h3 : (∑ j ∈ Finset.univ.erase i0, |T i0 j * x j|) =
          ∑ j ∈ Finset.univ.erase i0, |T i0 j| * |x j| :=
        Finset.sum_congr rfl fun j _ => abs_mul _ _
      rw [abs_mul] at h1
      linarith
    have hoff_le : (∑ j ∈ Finset.univ.erase i0, |T i0 j| * |x j|) ≤
        r * ∑ j ∈ Finset.univ.erase i0, |T i0 j| * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := mul_le_mul_of_nonneg_left (hx_le j) (abs_nonneg (T i0 j))
      linarith
    have hcomb : r * (|T i0 i0| * v i0 - ∑ j ∈ Finset.univ.erase i0, |T i0 j| * v j) ≤ M := by
      have h1 : r * (|T i0 i0| * v i0) = |T i0 i0| * |x i0| := by rw [hx0_eq]; ring
      linarith [hM i0]
    have hr_le_M : r ≤ M := by
      have h1 := mul_le_mul_of_nonneg_left (hdiag i0) hr_nn
      linarith
    intro i
    calc |x i| ≤ r * v i := hx_le i
      _ ≤ M * v i := mul_le_mul_of_nonneg_right hr_le_M (le_of_lt (hv_pos i))
      _ = v i * M := mul_comm _ _

/-- Ceiling right-shift `ceil(x / 2^s) = (x + 2^s - 1) >>> s` on natural numbers. -/
def rshiftCeilNat (x s : ℕ) : ℕ :=
  (x + (1 <<< s) - 1) >>> s

set_option exponentiation.threshold 300 in
/-- Positive Bridge H2e (Exact `U256` Ceiling-Shift Boundary & Overflow Counterexample):
1. For every `x < 2^b` (`b >= 255`) and outward shift `s >= b - 255`,
   the upward-rounded shift `rshiftCeilNat x s = (x + 2^s - 1) >>> s` satisfies
   `rshiftCeilNat x s <= 2^255 < 2^256` (guaranteed to fit `U256`).
2. Sharp boundary counterexample: at `b = 274`, `s = 18 = b - 256` (one bit too small),
   `x = 2^274 - 1 < 2^274` rounds up to `rshiftCeilNat (2^274 - 1) 18 = 2^256`, overflowing `U256`. -/
theorem rshiftCeil_u256_safe_and_boundary_overflow :
    (∀ b s x : ℕ, 255 ≤ b → b - 255 ≤ s → x < 2 ^ b →
      rshiftCeilNat x s ≤ 2 ^ 255 ∧ rshiftCeilNat x s < 2 ^ 256) ∧
    (rshiftCeilNat (2 ^ 274 - 1) 18 = 2 ^ 256) := by
  constructor
  · intro b s x hb hs hx
    unfold rshiftCeilNat
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have hpow_pos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hdiv_le : (x + 2 ^ s - 1) / 2 ^ s ≤ 2 ^ 255 := by
      rw [Nat.div_le_iff_le_mul_add_pred hpow_pos]
      have hle_exp : b ≤ 255 + s := by omega
      have hpow_le : 2 ^ b ≤ 2 ^ (255 + s) := Nat.pow_le_pow_right (by norm_num) hle_exp
      rw [Nat.pow_add] at hpow_le
      omega
    have hlt : 2 ^ 255 < 2 ^ 256 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact ⟨hdiv_le, lt_of_le_of_lt hdiv_le hlt⟩
  · unfold rshiftCeilNat
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ 274 - 1 + 2 ^ 18 - 1 = 2 ^ 18 * 2 ^ 256 + (2 ^ 18 - 2) := by
      have h274 : 2 ^ 274 = 2 ^ 18 * 2 ^ 256 := by rw [← Nat.pow_add]
      have hge1 : 1 ≤ 2 ^ 274 := Nat.one_le_two_pow
      have hge2 : 2 ≤ 2 ^ 18 := by norm_num
      omega
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos 18)]
    have hrem : (2 ^ 18 - 2) / 2 ^ 18 = 0 := Nat.div_eq_of_lt (by norm_num)
    rw [hrem, add_zero]

/-! ## H2 Refutation Suite: 4 Devastating Exact Counterexamples -/

/-- Refutation H2f (Spectral Norm `< 1` Does NOT Certify Wiener `l^1` Contraction):
For the 4x4 matrix `E` with first column `(3/8, 3/8, 3/8, 3/8)^T` and zeros elsewhere:
- Its exact Euclidean spectral norm satisfies `||E v||_2^2 = (9 / 16) * v_0^2 <= (3/4)^2 * ||v||_2^2`
  (strict spectral contraction `||E||_2 = 3/4 < 1`);
- Yet its `l^1` column norm is `||E||_1 = 3/2 > 1` (refuting reuse of spectral gates for Wiener `l^1`)! -/
theorem spectral_norm_does_not_certify_wiener_l1_refutation :
    let col : Fin 4 → ℝ := fun _ => 3 / 8
    (∀ v : Fin 4 → ℝ,
      (∑ i : Fin 4, (col i * v 0) ^ 2) ≤ (3 / 4 : ℝ) ^ 2 * ∑ j : Fin 4, (v j) ^ 2) ∧
    ((3 / 4 : ℝ) < 1) ∧
    (1 < ∑ i : Fin 4, |col i|) := by
  dsimp only
  refine ⟨?_, by norm_num, ?_⟩
  · intro v
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  · simp only [Fin.sum_univ_four]
    norm_num

/-- Refutation H2g (Incomplete 2x2 PSD Zero-Pivot Failure):
For `M = diag(1, 2)` and `z = 1`, `Q = z^2 I - M^T M = diag(0, -3)` satisfies `Q11 = 0 >= 0`
and `det Q = 0 >= 0`, yet `Q22 = -3 < 0` and `||M (0, 1)||_2^2 = 4 > 1 = z^2 ||(0, 1)||_2^2`!
(Proves why checking ALL THREE inequalities in `full_two_by_two_comparison_psd_spectral_norm_bound`
is indispensable.) -/
theorem incomplete_two_by_two_psd_zero_pivot_refutation :
    let m11 : ℝ := 1
    let m12 : ℝ := 0
    let m21 : ℝ := 0
    let m22 : ℝ := 2
    let z : ℝ := 1
    0 ≤ z ^ 2 - (m11 ^ 2 + m21 ^ 2) ∧
    (m11 * m12 + m21 * m22) ^ 2 ≤ (z ^ 2 - (m11 ^ 2 + m21 ^ 2)) * (z ^ 2 - (m12 ^ 2 + m22 ^ 2)) ∧
    z ^ 2 - (m12 ^ 2 + m22 ^ 2) < 0 ∧
    z ^ 2 * ((0 : ℝ) ^ 2 + 1 ^ 2) < (m11 * 0 + m12 * 1) ^ 2 + (m21 * 0 + m22 * 1) ^ 2 := by
  norm_num

/-- Refutation H2h (Sparse Triangular Fibonacci Inverse Blowup Witness):
For the 3-nonzero-per-row unit lower-triangular recurrence `T = I - S - S^2` (`T_{k,k} = 1`,
`T_{k,k-1} = -1`, `T_{k,k-2} = -1`), the exact forward-recurrence witness `x_k = Nat.fib (k + 3) - 1`
satisfies `x 0 = 1`, `x 1 - x 0 = 1`, and `x (k + 2) - x (k + 1) - x k = 1` for every `k : ℕ`,
demonstrating exponential `F_{d+2} - 1` solution growth from a unit right-hand side. -/
theorem sparse_triangular_fibonacci_inverse_blowup :
    let x : ℕ → ℤ := fun k => (Nat.fib (k + 3) : ℤ) - 1
    x 0 = 1 ∧
    x 1 - x 0 = 1 ∧
    (∀ k : ℕ, x (k + 2) - x (k + 1) - x k = 1) := by
  dsimp only
  refine ⟨by decide, by decide, fun k => ?_⟩
  have hfib : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have hcast : (Nat.fib (k + 5) : ℤ) = (Nat.fib (k + 3) : ℤ) + (Nat.fib (k + 4) : ℤ) := by
    exact_mod_cast hfib
  linarith

/-- Refutation H2i (Multiple-Shooting Bidiagonal Exponential Sensitivity Witness):
For the scalar multiple-shooting bidiagonal recurrence `(K_N x)_0 = x_0`, `(K_N x)_{k+1} = x_{k+1} - g * x_k`
(`g > 1`), the exact forward-recurrence witness `x_k = (g^{k+1} - 1) / (g - 1)` satisfies `x 0 = 1`
and `x (k + 1) - g * x k = 1` for every `k : ℕ`, showing exponential `(g^N - 1) / (g - 1)` growth
from a unit right-hand side. -/
theorem multiple_shooting_bidiagonal_exponential_sensitivity {g : ℝ} (hg : 1 < g) :
    let x : ℕ → ℝ := fun k => (g ^ (k + 1) - 1) / (g - 1)
    x 0 = 1 ∧
    (∀ k : ℕ, x (k + 1) - g * x k = 1) := by
  dsimp only
  have hne : g - 1 ≠ 0 := by linarith
  refine ⟨?_, fun k => ?_⟩
  · field_simp [hne]; ring
  · field_simp [hne]
    rw [pow_succ']
    ring

end Navier.SpaceTimeWienerAndGeneralSchurHypotheses
