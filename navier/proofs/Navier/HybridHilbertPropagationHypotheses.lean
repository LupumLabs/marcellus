import Mathlib

/-!
# Hybrid Hilbert-Duhamel Propagation, Balanced Shear Metrics, Terminal-Gate Dominance,
# Pure-Positive-Helicity Vortex Stretching, and Gronwall-Free Partition Uniqueness (Lean 4)

Mechanizes the decisive constructive results and sharp counterexamples on balanced
degree-2 Lyapunov metrics, uniform-`H^2` endpoint regularity, computable high-tail
commutators, terminal-gate Wiener dominance, pure-positive-helicity vortex stretching,
and Fourier Leray-Hopf cross-term uniqueness on `T_1^3 = (R / Z)^3`.
All theorems depend strictly on Lean's standard three axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **H1 (Balanced Degree-2 Shear Metric vs. Canonical Pointwise `q^2` Loss):**
   - `balanced_shear_metric_invariance_and_optimal_gain`: for shear `A = [[0, K], [0, 0]]`,
     `h > 0`, `K >= 0`, `q = K * h >= 0`, `a = sqrt(1 + q^2 / 4)`, `x(t) = q / 2 - K * t`, the
     centered degree-2 metric `P(t) = [[1, x(t)], [x(t), x(t)^2 + a^2]]` satisfies
     `P'(t) + A^T P(t) + P(t) A = 0`, `det P(t) = a^2`, uniform spectral bounds `p_- = a(a - q/2)`,
     `p_+ = a(a + q/2)` giving optimal uniform gain `sqrt(p_+ / p_-) = (sqrt(q^2 + 4) + q) / 2`,
     and exact integer-scaled rational PSD bounds `I <= 2 P(tau) <= (q^2 + 3) I` on `[0, 1]`
     for every `q >= 0` (no even-integer restriction).
   - `canonical_pointwise_shear_metric_q_sq_loss`: defines the uncentered canonical metric
     `P_0(t) = [[1, -K t], [-K t, 1 + K^2 t^2]]` (`det P_0(t) = 1`), evaluates the exact
     Duhamel response `w(h) = (integral_0^h K (h - s) ds, integral_0^h 1 ds) = (q h / 2, h)`
     with norm `h * sqrt(1 + q^2 / 4)` (`O(q)`), and proves the pointwise norm-conversion
     bound `sqrt(P_0(h)_{11}) * integral_0^h sqrt(P_0(s)_{11}) ds >= (h / 2) * q^2` (`Omega(q^2)`),
     strictly exceeding `|w(h)|` for every `q >= 4`.

2. **H2 (Uniform-`H^2` Endpoint `C^2` Refutation & Elementary Cube-Shell `C_2 < 1/5`):**
   - `h2_solenoidal_shear_not_c2_at_zero`: for the solenoidal shear
     `a(x) = (sum_{n >= 1} n^(-3) cos(2 pi n x_2), 0, 0)`, proves `sum_{n >= 1} (2 pi n)^4 (n^(-3))^2 < infinity`
     (hence `a in H^2`), proves pointwise summability (with uniform majorant `n^(-3)`), proves
     for every cutoff `M >= 1` and `t in (0, 1 / (2 M)]` the exact second-difference upper bound
     `(f(t) - 2 f(0) + f(-t)) / t^2 <= -16 * sum_{n=1}^M n^(-1)`, and proves that `16 * sum_{n=1}^M n^(-1)`
     is unbounded above as `M -> infinity` (hence the second difference is unbounded below as `t -> 0^+`).
   - `elementary_cube_shell_c2_bound`: proves the elementary telescoping shell upper bound
     `sum_{n=1}^M (24 n^2 + 2) / (2 pi n)^4 < 1 / 25` for every `M : Nat`, certifying `C_2 < 1/5`
     with zero zeta-value axioms.

3. **H3 (High-Tail Commutator Scalar Envelope vs. 2-Shell `H^s` / `L^2 + alpha H^2` Stretching Floor):**
   - `high_tail_commutator_scalar_envelope`: proves `r^s - r^(-s) <= 2 s (r - 1) + (s (s - 1) / 2) (r - 1)^2`
     for `r >= 1`, `s in [1, 2]`, and proves the concave dissipativity threshold
     `nu kappa^2 >= b + a kappa + beta` extends to all `z >= kappa` whenever `2 nu kappa >= a`.
   - `two_shell_laminar_stretching_floor_all_s`: proves the exact 2-shell laminar threshold
     `R_crit(n, s) = (4 sqrt 2 * pi / a) * n^(s + 1) * (n^2 + 1)^((1 - s) / 2)` stays `Omega(n^2)`
     for every `s in [0, 2]`, and for any hybrid `L^2 + alpha H^2` norm (`alpha >= 0`), the
     squared critical ratio `K_alpha^2 = (1 + alpha (n^2 + 1)^2) / (1 + alpha n^4)` satisfies
     `K_alpha^2 >= 1 = K_0^2` and is strictly increasing in `alpha >= 0`, refuting hybrid-norm escapes.

4. **H4 (Terminal-Gate Wiener Dominance, Tightened Young `A_2` Persistence, & Zero-Safe `H^2` Persistence):**
   - `direct_h1_and_product_gates_imply_wiener`: finite-mode Cauchy-Schwarz inclusions
     `A_{-1} <= C_2(S) * H_1` and `A_{-1} <= C_1(S) * H_0`, proving the direct `H^1` gate
     `C_2(S) * H_1 < sqrt(3 / 2) * nu` implies `A_{-1} < sqrt(3 / 2) * nu` (contained in the
     strengthened `3 sqrt 3 / 2` Wiener basin, NOT in the `c_W = 1` Lei-Lin basin).
   - `tightened_young_a2_persistence`: exact Young inequality
     `3 A_1 A_2 + A_0 A_3 - nu A_4 <= (3 + A_{-1} / (2 nu)) A_1 A_2 - (nu / 2) A_4`
     (valid for all `A_{-1} >= 0` and strictly tighter than `2 + 2 A_{-1} / nu` whenever
     `A_{-1} > (2 / 3) nu`, covering the full `[nu, c_W nu)` regime).
   - `integrating_factor_h2_persistence_without_log`: unconditional `y_2 >= 0` integrating-factor
     comparison `y_2'(t) <= C y_2(t)^2` implies `y_2(t) <= y_2(a) * exp(C * integral_a^t y_2)`
     (and `<= y_2(a) * exp(C * I)` whenever `C >= 0` and `integral_a^t y_2 <= I`), avoiding
     division by zero at `y_2 = 0`.

5. **H5 (Pure Positive-Helicity Vortex Stretching `384 pi^3 > 0`, Reflection Imbalance, & Beltrami Defect):**
   - `pure_positive_helicity_six_mode_vortex_stretching`: explicit 6-mode Hermitian solenoidal
     field on `+- (3, 0, 0), +- (0, 4, 0), +- (3, 4, 0)` where EVERY mode satisfies the exact
     positive-helicity eigenrelation `i k x u_k = |k| u_k` (`Pi^- u = 0`), exact inviscid energy
     and helicity conservation (`sum E_k = 0`, `sum |k| E_k = 0`), yet exact weighted enstrophy
     production `-48` (vortex stretching `Re < (omega . nabla) u, omega > = 384 pi^3 > 0`).
   - `reflection_modewise_helicity_imbalance`: explicit mirror-reflected pair at `(1, 1, 0)` and
     `(-1, 1, 0)` with zero shell helicity sum yet nonzero individual-mode helical imbalance.
   - `beltrami_defect_cross_identity`: exact 3D vector identity `u x (w - lambda u) = u x w`,
     isolating the Beltrami defect `curl u - lambda u` in projected convection.

6. **H6 (Fourier Leray-Hopf Cross-Term Majorant & Gronwall-Free Finite-Partition Uniqueness):**
   - `fourier_cross_term_a1_h0_majorant`: exact finite-sum scalar Cauchy-Schwarz majorant
     `sum_{k in S} q_k u_k (sum_{l in S, shift k l in S} a_l a_{shift k l}) <= A_1(u) * H_0(a)^2`
     valid on ANY finite mode set `S` (including truncated `Z^3` balls, without group closure).
   - `gronwall_free_partition_uniqueness`: for continuous `R >= 0` with `R 0 = 0` and any finite
     partition `0 = t_0 <= t_1 <= ... <= t_m = T` with `integral_{t_i}^{t_{i+1}} 2 C(s) ds < 1`
     and `R t <= R (t_i) + integral_{t_i}^t 2 C(s) R(s) ds`, proves `R t = 0` on `[0, T]`
     without Gronwall's exponential inequality.
-/

namespace Navier.HybridHilbertPropagationHypotheses

open scoped BigOperators

-- ============================================================================
-- H1: Balanced Degree-2 Shear Metric vs. Canonical Pointwise `q^2` Loss
-- ============================================================================

private lemma endpoint_shear_gain_attained {q : ℝ} (hq : 0 ≤ q) :
    ∃ u0 v0 : ℝ, 0 < u0 ^ 2 + v0 ^ 2 ∧
      (u0 + q * v0) ^ 2 + v0 ^ 2 = ((Real.sqrt (q ^ 2 + 4) + q) / 2) ^ 2 * (u0 ^ 2 + v0 ^ 2) := by
  let a : ℝ := Real.sqrt (1 + q ^ 2 / 4)
  have ha2 : a ^ 2 = 1 + q ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have h2a : 2 * a = Real.sqrt (q ^ 2 + 4) := by
    have h1 : (2 * a) ^ 2 = q ^ 2 + 4 := by nlinarith [ha2]
    have h2 : (Real.sqrt (q ^ 2 + 4)) ^ 2 = q ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hs_nn : 0 ≤ Real.sqrt (q ^ 2 + 4) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨1, a + q / 2, by positivity, ?_⟩
  have hsig : (Real.sqrt (q ^ 2 + 4) + q) / 2 = a + q / 2 := by linarith [h2a]
  rw [hsig]
  have hlin : 1 + q * (a + q / 2) = (a + q / 2) ^ 2 := by nlinarith [ha2]
  rw [hlin]
  ring

/-- Positive Bridge H1: Balanced centered degree-2 Lyapunov metric for canonical shear
`A = [[0, K], [0, 0]]` on `[0, h]` (`h > 0, K >= 0, q = K * h`).
Setting `a = sqrt(1 + q^2 / 4)`, `x(t) = q / 2 - K * t`, and
`P(t) = [[1, x(t)], [x(t), x(t)^2 + a^2]]`:
1. Exact Lyapunov invariance: `P'(t) + A^T P(t) + P(t) A = 0` entrywise for all `t : R`;
2. Exact determinant `det P(t) = a^2 > 0`;
3. Uniform constant quadratic-form bounds `p_- (u^2 + v^2) <= Q_{P(t)}(u, v) <= p_+ (u^2 + v^2)`
   for all `t in [0, h]`, giving optimal uniform gain `sqrt(p_+ / p_-) = (sqrt(q^2 + 4) + q) / 2`,
   together with an explicit nonzero singular vector `(u0, v0) = (1, a + q / 2)` attaining the
   exact endpoint shear gain `||(u0 + q * v0, v0)||_2 = ((sqrt(q^2 + 4) + q) / 2) * ||(u0, v0)||_2`;
4. Exact integer-scaled rational PSD bounds `I <= 2 P(tau) <= (q^2 + 3) I` on `tau in [0, 1]`
   for every `q >= 0` (not only even integers), witnessed by explicit SOS factorizations. -/
theorem balanced_shear_metric_invariance_and_optimal_gain {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) :
    let q : ℝ := K * h
    let a : ℝ := Real.sqrt (1 + q ^ 2 / 4)
    let x : ℝ → ℝ := fun t => q / 2 - K * t
    let p00 : ℝ → ℝ := fun _ => 1
    let p01 : ℝ → ℝ := fun t => x t
    let p11 : ℝ → ℝ := fun t => (x t) ^ 2 + a ^ 2
    let p_minus : ℝ := a * (a - q / 2)
    let p_plus : ℝ := a * (a + q / 2)
    -- 1. Entrywise Lyapunov invariance `P' + A^T P + P A = 0`
    (∀ t : ℝ,
      HasDerivAt p00 0 t ∧
      HasDerivAt p01 (-K * p00 t) t ∧
      HasDerivAt p11 (-2 * K * p01 t) t) ∧
    -- 2. Constant determinant `a^2 > 0`
    (∀ t : ℝ, p00 t * p11 t - (p01 t) ^ 2 = a ^ 2 ∧ 0 < a ^ 2) ∧
    -- 3. Optimal uniform spectral bounds, exact gain `sigma(q)`, and endpoint attainment witness
    (0 < p_minus ∧
      Real.sqrt (p_plus / p_minus) = (Real.sqrt (q ^ 2 + 4) + q) / 2 ∧
      (∃ u0 v0 : ℝ, 0 < u0 ^ 2 + v0 ^ 2 ∧
        (u0 + q * v0) ^ 2 + v0 ^ 2 = ((Real.sqrt (q ^ 2 + 4) + q) / 2) ^ 2 * (u0 ^ 2 + v0 ^ 2)) ∧
      ∀ t ∈ Set.Icc 0 h, ∀ u v : ℝ,
        p_minus * (u ^ 2 + v ^ 2) ≤ p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2 ∧
        p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2 ≤ p_plus * (u ^ 2 + v ^ 2)) ∧
    -- 4. Rational integer-scaled bounds `I <= 2 P(tau) <= (q^2 + 3) I` on `tau in [0, 1]`
    (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ,
      let xτ : ℝ := q * (1 - 2 * τ)
      (0 ≤ u ^ 2 + 2 * xτ * u * v + (1 + q ^ 2 * (1 - 2 * τ + 2 * τ ^ 2)) * v ^ 2) ∧
      (0 ≤ (q ^ 2 + 1) * u ^ 2 - 2 * xτ * u * v + (1 + 2 * q ^ 2 * τ * (1 - τ)) * v ^ 2)) := by
  intro q a x p00 p01 p11 p_minus p_plus
  have ha2 : a ^ 2 = 1 + q ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hq_nn : 0 ≤ q := mul_nonneg hK (le_of_lt hh)
  have hpm_pos : 0 < p_minus := by
    have hgt : q / 2 < a := by
      have hsq : (q / 2) ^ 2 < a ^ 2 := by rw [ha2]; linarith
      nlinarith [sq_nonneg (a - q / 2)]
    exact mul_pos ha_pos (sub_pos.mpr hgt)
  refine ⟨?_, ?_, ⟨hpm_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    refine ⟨hasDerivAt_const t 1, ?_, ?_⟩
    · have hd : HasDerivAt x (-K) t := by
        have h1 : HasDerivAt (fun s => q / 2 - K * s) (0 - K * 1) t :=
          (hasDerivAt_const t (q / 2)).fun_sub ((hasDerivAt_id t).const_mul K)
        refine h1.congr_deriv ?_; ring
      simpa [p00, p01] using hd
    · have hdx : HasDerivAt x (-K) t := by
        have h1 : HasDerivAt (fun s => q / 2 - K * s) (0 - K * 1) t :=
          (hasDerivAt_const t (q / 2)).fun_sub ((hasDerivAt_id t).const_mul K)
        refine h1.congr_deriv ?_; ring
      have hsq : HasDerivAt (fun s => (x s) ^ 2) (2 * x t * (-K)) t := by
        simpa [pow_one] using hdx.fun_pow 2
      have hfull := hsq.add_const (a ^ 2)
      refine hfull.congr_deriv ?_
      dsimp only [p01]
      ring
  · intro t
    refine ⟨by dsimp only [p00, p01, p11]; ring, sq_pos_of_pos ha_pos⟩
  · -- Exact gain `sqrt(p_plus / p_minus) = (sqrt(q^2 + 4) + q) / 2`
    have h2a : 2 * a = Real.sqrt (q ^ 2 + 4) := by
      have h1 : (2 * a) ^ 2 = q ^ 2 + 4 := by nlinarith [ha2]
      have h2 : (Real.sqrt (q ^ 2 + 4)) ^ 2 = q ^ 2 + 4 := Real.sq_sqrt (by positivity)
      have hs_nn : 0 ≤ Real.sqrt (q ^ 2 + 4) := Real.sqrt_nonneg _
      nlinarith
    have hratio : p_plus / p_minus = (a + q / 2) ^ 2 := by
      have hprod : (a - q / 2) * (a + q / 2) = 1 := by nlinarith [ha2]
      rw [div_eq_iff (ne_of_gt hpm_pos)]
      dsimp only [p_plus, p_minus]
      have h1 : (a + q / 2) ^ 2 * (a * (a - q / 2)) =
          a * (a + q / 2) * ((a - q / 2) * (a + q / 2)) := by ring
      rw [h1, hprod, mul_one]
    rw [hratio, Real.sqrt_sq (by linarith)]
    linarith [h2a]
  · exact endpoint_shear_gain_attained hq_nn
  · -- Quadratic-form extrema on `t in [0, h]` via `x(t)^2 <= q^2 / 4`
    intro t ht u v
    have hx_le : (x t) ^ 2 ≤ q ^ 2 / 4 := by
      have hlo : -(q / 2) ≤ x t := by
        dsimp only [x, q]; nlinarith [ht.2]
      have hhi : x t ≤ q / 2 := by
        dsimp only [x, q]; nlinarith [ht.1]
      nlinarith
    have hdiff_lo :
        (p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2) - p_minus * (u ^ 2 + v ^ 2) =
          (1 - p_minus) * u ^ 2 + 2 * x t * u * v + (x t ^ 2 + a ^ 2 - p_minus) * v ^ 2 := by
      dsimp only [p00, p01, p11]; ring
    have h1m_pos : 0 ≤ 1 - p_minus := by
      have hprod : (a - q / 2) * (a + q / 2) = 1 := by nlinarith [ha2]
      dsimp only [p_minus]
      nlinarith [ha2]
    have hpm_eq : p_minus = 1 + q ^ 2 / 4 - a * q / 2 := by
      dsimp only [p_minus]; nlinarith [ha2]
    have hpp_eq : p_plus = 1 + q ^ 2 / 4 + a * q / 2 := by
      dsimp only [p_plus]; nlinarith [ha2]
    have hdet_lo : (1 - p_minus) * (x t ^ 2 + a ^ 2 - p_minus) - (x t) ^ 2 ≥ 0 := by
      have hsimp : (1 - p_minus) * (x t ^ 2 + a ^ 2 - p_minus) - (x t) ^ 2 =
          p_minus * (q ^ 2 / 4 - (x t) ^ 2) := by
        rw [hpm_eq]
        linear_combination (a * q / 2) * ha2
      rw [hsimp]
      exact mul_nonneg (le_of_lt hpm_pos) (sub_nonneg.mpr hx_le)
    have hlo_bound : p_minus * (u ^ 2 + v ^ 2) ≤ p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2 := by
      rcases eq_or_lt_of_le h1m_pos with h0 | hpos
      · have hpm1 : p_minus = 1 := by linarith
        have hq0 : q = 0 := by
          have : a * q / 2 = q ^ 2 / 4 := by linarith [hpm_eq, hpm1]
          have h1 : q * (2 * a - q) = 0 := by linarith
          have h2 : 0 < 2 * a - q := by nlinarith [ha2]
          exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt h2)
        have hx0 : x t = 0 := by nlinarith
        have ha1 : a ^ 2 = 1 := by rw [ha2, hq0]; ring
        have hval : p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2 = u ^ 2 + v ^ 2 := by
          dsimp only [p00, p01, p11]
          rw [hx0, ha1]; ring
        rw [hval, hpm1]; linarith
      · have hscaled : 0 ≤ (1 - p_minus) *
            ((1 - p_minus) * u ^ 2 + 2 * x t * u * v + (x t ^ 2 + a ^ 2 - p_minus) * v ^ 2) := by
          have hsq : (1 - p_minus) *
              ((1 - p_minus) * u ^ 2 + 2 * x t * u * v + (x t ^ 2 + a ^ 2 - p_minus) * v ^ 2) =
              ((1 - p_minus) * u + x t * v) ^ 2 +
                ((1 - p_minus) * (x t ^ 2 + a ^ 2 - p_minus) - (x t) ^ 2) * v ^ 2 := by ring
          rw [hsq]
          exact add_nonneg (sq_nonneg _) (mul_nonneg hdet_lo (sq_nonneg v))
        have hres : 0 ≤ (1 - p_minus) * u ^ 2 + 2 * x t * u * v + (x t ^ 2 + a ^ 2 - p_minus) * v ^ 2 :=
          nonneg_of_mul_nonneg_right hscaled hpos
        linarith [hdiff_lo]
    have hdiff_hi :
        p_plus * (u ^ 2 + v ^ 2) - (p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2) =
          (p_plus - 1) * u ^ 2 - 2 * x t * u * v + (p_plus - x t ^ 2 - a ^ 2) * v ^ 2 := by
      dsimp only [p00, p01, p11]; ring
    have hpp_ge1 : 0 ≤ p_plus - 1 := by
      dsimp only [p_plus]; nlinarith [ha2]
    have hdet_hi : (p_plus - 1) * (p_plus - x t ^ 2 - a ^ 2) - (x t) ^ 2 ≥ 0 := by
      have hsimp : (p_plus - 1) * (p_plus - x t ^ 2 - a ^ 2) - (x t) ^ 2 =
          p_plus * (q ^ 2 / 4 - (x t) ^ 2) := by
        rw [hpp_eq]
        linear_combination (-(a * q / 2)) * ha2
      rw [hsimp]
      exact mul_nonneg (by dsimp only [p_plus]; positivity) (sub_nonneg.mpr hx_le)
    have hhi_bound : p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2 ≤ p_plus * (u ^ 2 + v ^ 2) := by
      rcases eq_or_lt_of_le hpp_ge1 with h0 | hpos
      · have hpp1 : p_plus = 1 := by linarith
        have hq0 : q = 0 := by
          have hsum0 : q ^ 2 / 4 + a * q / 2 = 0 := by linarith [hpp_eq, hpp1]
          have h1 : 0 ≤ q ^ 2 / 4 := by positivity
          have h2 : 0 ≤ a * q / 2 := by positivity
          have hqsq : q ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp hqsq
        have hx0 : x t = 0 := by
          have hle : (x t) ^ 2 ≤ 0 := by rw [hq0] at hx_le; linarith
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        have ha1 : a ^ 2 = 1 := by rw [ha2, hq0]; ring
        have hval : p00 t * u ^ 2 + 2 * p01 t * u * v + p11 t * v ^ 2 = u ^ 2 + v ^ 2 := by
          dsimp only [p00, p01, p11]
          rw [hx0, ha1]; ring
        rw [hval, hpp1]; linarith
      · have hscaled : 0 ≤ (p_plus - 1) *
            ((p_plus - 1) * u ^ 2 - 2 * x t * u * v + (p_plus - x t ^ 2 - a ^ 2) * v ^ 2) := by
          have hsq : (p_plus - 1) *
              ((p_plus - 1) * u ^ 2 - 2 * x t * u * v + (p_plus - x t ^ 2 - a ^ 2) * v ^ 2) =
              ((p_plus - 1) * u - x t * v) ^ 2 +
                ((p_plus - 1) * (p_plus - x t ^ 2 - a ^ 2) - (x t) ^ 2) * v ^ 2 := by ring
          rw [hsq]
          exact add_nonneg (sq_nonneg _) (mul_nonneg hdet_hi (sq_nonneg v))
        have hres : 0 ≤ (p_plus - 1) * u ^ 2 - 2 * x t * u * v + (p_plus - x t ^ 2 - a ^ 2) * v ^ 2 :=
          nonneg_of_mul_nonneg_right hscaled hpos
        linarith [hdiff_hi]
    exact ⟨hlo_bound, hhi_bound⟩
  · -- Rational integer-scaled bounds `M_- >= 0` and `M_+ >= 0` for all `tau in [0, 1]`
    intro τ hτ u v xτ
    have hτ0 : 0 ≤ τ := hτ.1
    have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
    constructor
    · have hsos : u ^ 2 + 2 * xτ * u * v + (1 + q ^ 2 * (1 - 2 * τ + 2 * τ ^ 2)) * v ^ 2 =
          (u + xτ * v) ^ 2 + (1 + 2 * q ^ 2 * τ * (1 - τ)) * v ^ 2 := by
        dsimp only [xτ]; ring
      rw [hsos]; positivity
    · have hscale : 0 < q ^ 2 + 1 := by positivity
      have hsos : (q ^ 2 + 1) *
          ((q ^ 2 + 1) * u ^ 2 - 2 * xτ * u * v + (1 + 2 * q ^ 2 * τ * (1 - τ)) * v ^ 2) =
          ((q ^ 2 + 1) * u - xτ * v) ^ 2 +
            (1 + 2 * q ^ 2 * (q ^ 2 + 3) * τ * (1 - τ)) * v ^ 2 := by
        dsimp only [xτ]; ring
      have hnn : 0 ≤ (q ^ 2 + 1) *
          ((q ^ 2 + 1) * u ^ 2 - 2 * xτ * u * v + (1 + 2 * q ^ 2 * τ * (1 - τ)) * v ^ 2) := by
        rw [hsos]; positivity
      exact nonneg_of_mul_nonneg_right hnn hscale

/-- Refutation H1: The uncentered canonical metric `P_0(t) = S(-K t)^T S(-K t) = [[1, -K t], [-K t, 1 + K^2 t^2]]`
loses a full factor of `q` (giving `O(q^2)` instead of `O(q)`) on constant forcing `r = e_2`:
1. `det P_0(t) = 1` identically and `P_0(t)_{11} = 1 + K^2 t^2`;
2. The exact Duhamel response `w(h) = (integral_0^h K (h - s) ds, integral_0^h 1 ds) = (q h / 2, h)`
   has squared Euclidean norm `h^2 (1 + q^2 / 4)`;
3. Since `P_0(h)^{-1} = [[1 + q^2, q], [q, 1]]` satisfies `lambda_max(P_0(h)^{-1}) > 1 + q^2 = P_0(h)_{11}`,
   the quantity `p0_bound = sqrt(P_0(h)_{11}) * integral_0^h sqrt(P_0(s)_{11}) ds` is a strict
   lower bound on the uniform endpoint conversion bound
   `sqrt(lambda_max(P_0(h)^{-1})) * integral_0^h sqrt(P_0(s)_{11}) ds`, and already satisfies
   `(h / 2) * q^2 <= p0_bound`, strictly exceeding `|w(h)|` for every `q >= 4`. -/
theorem canonical_pointwise_shear_metric_q_sq_loss {K h : ℝ} (hK : 0 < K) (hh : 0 < h)
    (hq4 : 4 ≤ K * h) :
    let q : ℝ := K * h
    let p00 : ℝ → ℝ := fun _ => 1
    let p01 : ℝ → ℝ := fun t => -(K * t)
    let p11 : ℝ → ℝ := fun t => 1 + (K * t) ^ 2
    let w1 : ℝ := ∫ s in (0 : ℝ)..h, K * (h - s)
    let w2 : ℝ := ∫ _ in (0 : ℝ)..h, (1 : ℝ)
    let p0_bound : ℝ := Real.sqrt (p11 h) * ∫ s in (0 : ℝ)..h, Real.sqrt (p11 s)
    (∀ t : ℝ, p00 t * p11 t - (p01 t) ^ 2 = 1) ∧
    (w1 = q * h / 2 ∧ w2 = h ∧ w1 ^ 2 + w2 ^ 2 = h ^ 2 * (1 + q ^ 2 / 4)) ∧
    ((h / 2) * q ^ 2 ≤ p0_bound) ∧
    Real.sqrt (w1 ^ 2 + w2 ^ 2) < p0_bound := by
  intro q p00 p01 p11 w1 w2 p0_bound
  have hw1 : w1 = q * h / 2 := by
    dsimp only [w1, q]
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun t => K * (h * t - t ^ 2 / 2)) (K * (h - s)) s := by
      intro s _
      have hd1 : HasDerivAt (fun t => h * t) h s := by
        simpa using (hasDerivAt_id s).const_mul h
      have hd2 : HasDerivAt (fun t => t ^ 2 / 2) s s := by
        have hd := (hasDerivAt_pow 2 s).div_const 2
        refine hd.congr_deriv ?_; ring
      have hd := (hd1.sub hd2).const_mul K
      refine hd.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 h)]
    ring
  have hw2 : w2 = h := by
    dsimp only [w2]; simp
  have hnorm_sq : w1 ^ 2 + w2 ^ 2 = h ^ 2 * (1 + q ^ 2 / 4) := by
    rw [hw1, hw2]; ring
  have hint_Ks : (∫ s in (0 : ℝ)..h, K * s) = q * h / 2 := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t => K * t ^ 2 / 2) (K * s) s := by
      intro s _
      have hd := ((hasDerivAt_pow 2 s).const_mul K).div_const 2
      refine hd.congr_deriv ?_; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 h)]
    dsimp only [q]; ring
  have hint_le : (∫ s in (0 : ℝ)..h, K * s) ≤ ∫ s in (0 : ℝ)..h, Real.sqrt (p11 s) := by
    refine intervalIntegral.integral_mono_on (le_of_lt hh)
      (Continuous.intervalIntegrable (by fun_prop) 0 h)
      (Continuous.intervalIntegrable (by fun_prop) 0 h) fun s hs => ?_
    have hKs_nn : 0 ≤ K * s := mul_nonneg (le_of_lt hK) hs.1
    rw [← Real.sqrt_sq hKs_nn]
    exact Real.sqrt_le_sqrt (by dsimp only [p11]; linarith)
  have hq_le_sqrt : q ≤ Real.sqrt (p11 h) := by
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    rw [← Real.sqrt_sq hq_nn]
    exact Real.sqrt_le_sqrt (by dsimp only [p11, q]; linarith)
  have hlb : (h / 2) * q ^ 2 ≤ p0_bound := by
    dsimp only [p0_bound]
    have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
    have h1 : q * (q * h / 2) ≤ Real.sqrt (p11 h) * ∫ s in (0 : ℝ)..h, Real.sqrt (p11 s) := by
      calc q * (q * h / 2)
          = q * ∫ s in (0 : ℝ)..h, K * s := by rw [hint_Ks]
        _ ≤ Real.sqrt (p11 h) * ∫ s in (0 : ℝ)..h, Real.sqrt (p11 s) :=
            mul_le_mul hq_le_sqrt hint_le
              (by rw [hint_Ks]; positivity) (Real.sqrt_nonneg _)
    linarith
  have hlt : Real.sqrt (w1 ^ 2 + w2 ^ 2) < (h / 2) * q ^ 2 := by
    have hpos : 0 < (h / 2) * q ^ 2 := by dsimp only [q]; positivity
    rw [Real.sqrt_lt' hpos, hnorm_sq]
    have hq_sq : 16 ≤ q ^ 2 := by nlinarith
    have hdiff : ((h / 2) * q ^ 2) ^ 2 - h ^ 2 * (1 + q ^ 2 / 4) =
        (h ^ 2 / 4) * (q ^ 4 - q ^ 2 - 4) := by ring
    have hpoly : 0 < q ^ 4 - q ^ 2 - 4 := by nlinarith
    have hh2 : 0 < h ^ 2 / 4 := by positivity
    nlinarith [mul_pos hh2 hpoly]
  refine ⟨fun t => by dsimp only [p00, p01, p11]; ring, ⟨hw1, hw2, hnorm_sq⟩, hlb, lt_of_lt_of_le hlt hlb⟩

-- ============================================================================
-- H2: Uniform-`H^2` Endpoint `C^2` Refutation & Elementary Cube-Shell `C_2 < 1/5`
-- ============================================================================

/-- Elementary Jordan sine lower bound on `[0, pi / 2]`: `(2 / pi) * x <= sin x`. -/
private theorem two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have h := Real.mul_le_sin hx0 hx1
  linarith

/-- Refutation H2 (Uniform `H^2` Alone Does Not Imply `C^2` at `t = 0`):
For the solenoidal shear `a(x) = (f(x_2), 0, 0)` with `f(y) = sum'_{n=1}^infinity n^(-3) cos(2 pi n y)`:
1. `H^2` membership: the weighted Sobolev series `sum_{n=1}^infinity (2 pi n)^4 * (n^(-3))^2`
   is summable (majorized by `(2 pi)^4 * sum n^(-2)`), and `f` is pointwise absolutely summable
   with uniform majorant `|term n y| <= n^(-3)`;
2. Exact finite-sum second-difference blowup: for every cutoff `M >= 1` and every
   `t in (0, 1 / (2 M)]`,
   `(f(t) - 2 f(0) + f(-t)) / t^2 <= -16 * sum_{n=1}^M (1 / n)`,
   and for every `B : R`, there exists `M >= 1` with `B < 16 * sum_{n=1}^M (1 / n)`
   (unbounded harmonic lower bound, refuting `C^2` at `y = 0`). -/
theorem h2_solenoidal_shear_not_c2_at_zero :
    let term : ℕ → ℝ → ℝ := fun n y => if n = 0 then 0 else ((n : ℝ) ^ 3)⁻¹ * Real.cos (2 * Real.pi * n * y)
    let f : ℝ → ℝ := fun y => ∑' n : ℕ, term n y
    (Summable fun n : ℕ => if n = 0 then (0 : ℝ) else (2 * Real.pi * (n : ℝ)) ^ 4 * (((n : ℝ) ^ 3)⁻¹) ^ 2) ∧
    (∀ y : ℝ, Summable (fun n : ℕ => term n y)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 0 < t → t ≤ 1 / (2 * (M : ℝ)) →
      (f t - 2 * f 0 + f (-t)) / t ^ 2 ≤
        -16 * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) ∧
    (∀ B : ℝ, ∃ M : ℕ, 1 ≤ M ∧ B < 16 * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹)) := by
  intro term f
  have hsum_inv2 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)
  have hsum_inv3 : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 3)
  have h_h2 : Summable fun n : ℕ =>
      if n = 0 then (0 : ℝ) else (2 * Real.pi * (n : ℝ)) ^ 4 * (((n : ℝ) ^ 3)⁻¹) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (hsum_inv2.mul_left ((2 * Real.pi) ^ 4))
    split_ifs with hn
    · positivity
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have heq : (2 * Real.pi * (n : ℝ)) ^ 4 * (((n : ℝ) ^ 3)⁻¹) ^ 2 =
          (2 * Real.pi) ^ 4 * ((n : ℝ) ^ 2)⁻¹ := by
        field_simp [hn_ne]
      rw [heq]
  have h_summ : ∀ y : ℝ, Summable (fun n : ℕ => term n y) := by
    intro y
    refine Summable.of_norm_bounded hsum_inv3 fun n => ?_
    dsimp only [term]
    split_ifs with hn
    · simp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) ^ 3)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h_diff_bound : ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 0 < t → t ≤ 1 / (2 * (M : ℝ)) →
      (f t - 2 * f 0 + f (-t)) / t ^ 2 ≤
        -16 * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹) := by
    intro M hM t ht0 htM
    -- Rewrite `(f t - 2 f 0 + f (-t)) / t^2` as `-4 * tsum (n^(-3) * (sin(pi n t) / t)^2)`.
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hterm_comb : ∀ n : ℕ,
        (term n t - 2 * term n 0 + term n (-t)) / t ^ 2 =
          -(if n = 0 then (0 : ℝ) else 4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2) := by
      intro n
      dsimp only [term]
      split_ifs with hn
      · ring
      · have hcos_neg : Real.cos (2 * Real.pi * n * (-t)) = Real.cos (2 * Real.pi * n * t) := by
          rw [show 2 * Real.pi * (n : ℝ) * (-t) = -(2 * Real.pi * (n : ℝ) * t) by ring, Real.cos_neg]
        have hcos_dbl : Real.cos (2 * Real.pi * n * t) - 1 = -2 * (Real.sin (Real.pi * n * t)) ^ 2 := by
          have h := Real.cos_two_mul' (Real.pi * n * t)
          have hpy := Real.sin_sq_add_cos_sq (Real.pi * n * t)
          rw [show 2 * Real.pi * (n : ℝ) * t = 2 * (Real.pi * (n : ℝ) * t) by ring]
          linarith
        rw [hcos_neg, mul_zero, Real.cos_zero, mul_one]
        have hnum : ((n : ℝ) ^ 3)⁻¹ * Real.cos (2 * Real.pi * n * t) - 2 * ((n : ℝ) ^ 3)⁻¹ +
            ((n : ℝ) ^ 3)⁻¹ * Real.cos (2 * Real.pi * n * t) =
            -4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t)) ^ 2 := by
          linear_combination 2 * ((n : ℝ) ^ 3)⁻¹ * hcos_dbl
        rw [hnum]
        field_simp [ht_ne]
    have hsum_neg : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ) else 4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
        (hsum_inv3.mul_left (4 / t ^ 2))
      split_ifs with hn
      · positivity
      · have hsin_le : (Real.sin (Real.pi * n * t)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        have hrew : 4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2 =
            (4 / t ^ 2) * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t)) ^ 2 := by
          field_simp [ht_ne]
        rw [hrew]
        exact mul_le_of_le_one_right (by positivity) hsin_le
    have htsum_eq : (f t - 2 * f 0 + f (-t)) / t ^ 2 =
        -(∑' n : ℕ, if n = 0 then (0 : ℝ) else
          4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2) := by
      have h1 : f t - 2 * f 0 + f (-t) =
          ∑' n : ℕ, (term n t - 2 * term n 0 + term n (-t)) := by
        dsimp only [f]
        rw [← tsum_mul_left, ← (h_summ t).tsum_sub ((h_summ 0).mul_left 2),
          ← ((h_summ t).sub ((h_summ 0).mul_left 2)).tsum_add (h_summ (-t))]
      rw [h1, ← tsum_div_const]
      simp_rw [hterm_comb, tsum_neg]
    rw [htsum_eq]
    have hfin_le : ∑ n ∈ Finset.Icc 1 M,
        (if n = 0 then (0 : ℝ) else 4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2) ≤
        ∑' n : ℕ, (if n = 0 then (0 : ℝ) else
          4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2) :=
      hsum_neg.sum_le_tsum (Finset.Icc 1 M) (fun n _ => by split_ifs <;> positivity)
    have hlower : 16 * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ)⁻¹) ≤
        ∑ n ∈ Finset.Icc 1 M,
          (if n = 0 then (0 : ℝ) else 4 * ((n : ℝ) ^ 3)⁻¹ * (Real.sin (Real.pi * n * t) / t) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      have hn0 : n ≠ 0 := by omega
      rw [if_neg hn0]
      have harg0 : 0 ≤ Real.pi * (n : ℝ) * t := by positivity
      have harg1 : Real.pi * (n : ℝ) * t ≤ Real.pi / 2 := by
        have hnM_r : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
        have hnt : (n : ℝ) * t ≤ 1 / 2 := by
          calc (n : ℝ) * t ≤ (M : ℝ) * (1 / (2 * (M : ℝ))) :=
                mul_le_mul hnM_r htM (le_of_lt ht0) (le_of_lt hM_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hM_pos]
        have := mul_le_mul_of_nonneg_left hnt (le_of_lt Real.pi_pos)
        linarith
      have hjordan := two_div_pi_mul_le_sin harg0 harg1
      have hsin_div : 2 * (n : ℝ) ≤ Real.sin (Real.pi * (n : ℝ) * t) / t := by
        rw [le_div_iff₀ ht0]
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hsimp : (2 / Real.pi) * (Real.pi * (n : ℝ) * t) = 2 * (n : ℝ) * t := by
          field_simp [hpi_ne]
        linarith
      have hsq_ge : (2 * (n : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * (n : ℝ) * t) / t) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_div 2
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have htarget : 16 * ((n : ℝ)⁻¹) = 4 * ((n : ℝ) ^ 3)⁻¹ * (2 * (n : ℝ)) ^ 2 := by
        field_simp [hn_ne]; ring
      rw [htarget]
      exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    linarith
  refine ⟨h_h2, h_summ, h_diff_bound, ?_⟩
  -- Elementary dyadic lower bound: `sum_{n=1}^{2^k} 1/n >= 1 + k / 2`.
  have hdyadic : ∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), ((n : ℝ)⁻¹) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hpow2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ j)) (Finset.Icc (2 ^ j + 1) (2 ^ (j + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_Icc.mp hx1).2
        have h2 := (Finset.mem_Icc.mp hx2).1
        omega
      have hunion : Finset.Icc (1 : ℕ) (2 ^ (j + 1)) =
          Finset.Icc (1 : ℕ) (2 ^ j) ∪ Finset.Icc (2 ^ j + 1) (2 ^ (j + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      rw [hunion, Finset.sum_union hdisj]
      have hblock : (1 / 2 : ℝ) ≤ ∑ n ∈ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)), ((n : ℝ)⁻¹) := by
        have hpt : ∀ n ∈ Finset.Icc (2 ^ j + 1 : ℕ) (2 ^ (j + 1)),
            (((2 ^ (j + 1) : ℕ) : ℝ)⁻¹) ≤ ((n : ℝ)⁻¹) := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have h0 : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
            exact_mod_cast h0
          have hle : (n : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hn).2
          exact inv_anti₀ hn_pos hle
        have hsum_ge := Finset.sum_le_sum hpt
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_ge
        have hcard : 2 ^ (j + 1) + 1 - (2 ^ j + 1) = 2 ^ j := by omega
        rw [hcard] at hsum_ge
        have h2j_ne : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
        have hhalf : ((2 ^ j : ℕ) : ℝ) * (((2 ^ (j + 1) : ℕ) : ℝ)⁻¹) = 1 / 2 := by
          push_cast
          rw [pow_succ]
          field_simp [h2j_ne]
        linarith
      push_cast
      linarith
  intro B
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 0)
  refine ⟨2 ^ k, Nat.one_le_pow k 2 (by norm_num), ?_⟩
  have h1 := hdyadic k
  have hB : B < (k : ℝ) := lt_of_le_of_lt (le_max_left B 0) hk
  have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right B 0) hk
  linarith

/-- Positive Bridge H2 (Elementary Cube-Shell Lattice Constant `C_2 < 1/5`):
Using the exact shell cardinality `24 n^2 + 2` for `|k|_infty = n` and elementary telescoping
`1 / (n^2) <= 1 / (n (n - 1))` for `n >= 2`, every finite shell sum satisfies
`sum_{n=1}^M (24 n^2 + 2) / (2 pi n)^4 < 1 / 25` (certifying `C_2 < 1/5` with zero zeta values). -/
theorem elementary_cube_shell_c2_bound (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, ((24 * (n : ℝ) ^ 2 + 2) / (2 * Real.pi * (n : ℝ)) ^ 4)) < 1 / 25 := by
  have htele : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 K, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have hstrong : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Icc 1 m, ((n : ℝ) ^ 2)⁻¹ ≤ 2 - ((m : ℝ)⁻¹) := by
      intro m hm
      induction m with
      | zero => omega
      | succ j ihj =>
        rcases eq_or_ne j 0 with rfl | hj
        · simp; norm_num
        · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
          have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
          have hstep : (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((j : ℝ)⁻¹) - (((j + 1 : ℕ) : ℝ)⁻¹) := by
            push_cast
            have hdiff : ((j : ℝ)⁻¹) - ((j : ℝ) + 1)⁻¹ = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
              field_simp [ne_of_gt hj_pos, show (j : ℝ) + 1 ≠ 0 by linarith]
              ring
            rw [hdiff, one_div]
            exact inv_anti₀ (by positivity) (by nlinarith)
          linarith [ihj hj1]
    intro K
    rcases eq_or_ne K 0 with rfl | hK
    · simp
    · have h1 := hstrong K (Nat.one_le_iff_ne_zero.mpr hK)
      have hpos : (0 : ℝ) ≤ ((K : ℝ)⁻¹) := by positivity
      linarith
  have hsum_le : ∑ n ∈ Finset.Icc 1 M, ((24 * (n : ℝ) ^ 2 + 2) / (2 * Real.pi * (n : ℝ)) ^ 4) ≤
      52 / (2 * Real.pi) ^ 4 := by
    have hpt : ∀ n ∈ Finset.Icc 1 M,
        (24 * (n : ℝ) ^ 2 + 2) / (2 * Real.pi * (n : ℝ)) ^ 4 ≤
          (26 / (2 * Real.pi) ^ 4) * ((n : ℝ) ^ 2)⁻¹ := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      have hnum : 24 * (n : ℝ) ^ 2 + 2 ≤ 26 * (n : ℝ) ^ 2 := by linarith
      have hrew : (26 / (2 * Real.pi) ^ 4) * ((n : ℝ) ^ 2)⁻¹ =
          (26 * (n : ℝ) ^ 2) / (2 * Real.pi * (n : ℝ)) ^ 4 := by
        field_simp [ne_of_gt hpi_pos, ne_of_gt hn_pos]
      rw [hrew]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    calc ∑ n ∈ Finset.Icc 1 M, ((24 * (n : ℝ) ^ 2 + 2) / (2 * Real.pi * (n : ℝ)) ^ 4)
        ≤ ∑ n ∈ Finset.Icc 1 M, (26 / (2 * Real.pi) ^ 4) * ((n : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hpt
      _ = (26 / (2 * Real.pi) ^ 4) * ∑ n ∈ Finset.Icc 1 M, ((n : ℝ) ^ 2)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (26 / (2 * Real.pi) ^ 4) * 2 :=
          mul_le_mul_of_nonneg_left (htele M) (by positivity)
      _ = 52 / (2 * Real.pi) ^ 4 := by ring
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hden_gt : (2 * (3.1415 : ℝ)) ^ 4 < (2 * Real.pi) ^ 4 := by gcongr
  have hnum_lt : (52 : ℝ) * 25 < (2 * (3.1415 : ℝ)) ^ 4 := by norm_num
  have hstrict : 52 / (2 * Real.pi) ^ 4 < 1 / 25 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hsum_le hstrict

-- ============================================================================
-- H3: High-Tail Commutator Scalar Envelope vs. 2-Shell `H^s` Stretching Floor
-- ============================================================================

/-- Positive Bridge H3 (Computable High-Tail Scalar Commutator & Concave Cutoff Criterion):
1. For every `r >= 1` and `s in [1, 2]`, `r^s - r^(-s) <= 2 s (r - 1) + (s (s - 1) / 2) (r - 1)^2`
   (giving the computable `(H2-tail)` commutator envelope `(b_s, a_s)` across all `s in [1, 2]`);
2. For `nu > 0`, `a >= 0`, `kappa >= 0` with `2 nu kappa >= a`, verifying the single endpoint
   inequality `nu kappa^2 >= b + a kappa + beta` certifies `nu z^2 >= b + a z + beta` for ALL `z >= kappa`. -/
theorem high_tail_commutator_scalar_envelope :
    (∀ (r s : ℝ), 1 ≤ r → 1 ≤ s → s ≤ 2 →
      r ^ s - r ^ (-s) ≤ 2 * s * (r - 1) + (s * (s - 1) / 2) * (r - 1) ^ 2) ∧
    (∀ (nu a b beta kappa z : ℝ),
      0 < nu → 0 ≤ kappa → a ≤ 2 * nu * kappa →
      b + a * kappa + beta ≤ nu * kappa ^ 2 →
      kappa ≤ z →
      b + a * z + beta ≤ nu * z ^ 2) := by
  constructor
  · intro r s hr hs1 hs2
    -- Prove `f(r) = 2 s (r - 1) + (s(s-1)/2)(r - 1)^2 - (r^s - r^(-s)) >= 0` on `[1, infinity)`
    -- via `f(1) = 0`, `f'(1) = 0`, and `f''(t) = s(s-1) (1 - t^(s-2)) + s(s+1) t^(-s-2) >= 0`.
    let g : ℝ → ℝ := fun t => 2 * s * (t - 1) + (s * (s - 1) / 2) * (t - 1) ^ 2 - (t ^ s - t ^ (-s))
    let g' : ℝ → ℝ := fun t => 2 * s + s * (s - 1) * (t - 1) - (s * t ^ (s - 1) + s * t ^ (-s - 1))
    let g'' : ℝ → ℝ := fun t => s * (s - 1) - (s * (s - 1) * t ^ (s - 2) + s * (-s - 1) * t ^ (-s - 2))
    have hg'_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g' (g'' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have d1 : HasDerivAt (fun x => 2 * s + s * (s - 1) * (x - 1)) (s * (s - 1)) t := by
        have h := (hasDerivAt_const t (2 * s)).fun_add
          (((hasDerivAt_id t).sub_const 1).const_mul (s * (s - 1)))
        refine h.congr_deriv ?_; ring
      have d2 : HasDerivAt (fun x => s * x ^ (s - 1)) (s * ((s - 1) * t ^ (s - 1 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_ne)).const_mul s
      have d3 : HasDerivAt (fun x => s * x ^ (-s - 1)) (s * ((-s - 1) * t ^ (-s - 1 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_ne)).const_mul s
      have hd := d1.fun_sub (d2.fun_add d3)
      refine hd.congr_deriv ?_
      dsimp only [g'']
      rw [show s - 1 - 1 = s - 2 by ring, show -s - 1 - 1 = -s - 2 by ring]
      ring
    have hg''_nn : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ g'' t := by
      intro t ht
      have ht1 : 1 ≤ t := ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hpow_le : t ^ (s - 2) ≤ 1 := by
        have := Real.rpow_le_rpow_of_exponent_le ht1 (show s - 2 ≤ 0 by linarith)
        simpa using this
      have hrew : g'' t = s * (s - 1) * (1 - t ^ (s - 2)) + s * (s + 1) * t ^ (-s - 2) := by
        dsimp only [g'']; ring
      rw [hrew]
      have h1 : 0 ≤ s * (s - 1) * (1 - t ^ (s - 2)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hpow_le)
      have h2 : 0 ≤ s * (s + 1) * t ^ (-s - 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (le_of_lt ht_pos) _)
      linarith
    have hg'_mono : MonotoneOn g' (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hg'_deriv t (interior_subset ht)).deriv]; exact hg''_nn t (interior_subset ht))
    have hg'_nn : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ g' t := by
      intro t ht
      have h1 : g' 1 = 0 := by simp [g']; ring
      have := hg'_mono Set.self_mem_Ici ht ht
      linarith
    have hg_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' t) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have d1 : HasDerivAt (fun x => 2 * s * (x - 1)) (2 * s) t := by
        have h := ((hasDerivAt_id t).sub_const 1).const_mul (2 * s)
        refine h.congr_deriv ?_; ring
      have d2 : HasDerivAt (fun x => (s * (s - 1) / 2) * (x - 1) ^ 2) (s * (s - 1) * (t - 1)) t := by
        have h := (((hasDerivAt_id t).sub_const 1).fun_pow 2).const_mul (s * (s - 1) / 2)
        refine h.congr_deriv ?_; simp [id]; ring
      have d3 : HasDerivAt (fun x => x ^ s) (s * t ^ (s - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_ne)
      have d4 : HasDerivAt (fun x => x ^ (-s)) ((-s) * t ^ (-s - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_ne)
      have hd := (d1.fun_add d2).fun_sub (d3.fun_sub d4)
      refine hd.congr_deriv ?_
      dsimp only [g']; ring
    have hg_mono : MonotoneOn g (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hg_deriv t (interior_subset ht)).deriv]; exact hg'_nn t (interior_subset ht))
    have hg1 : g 1 = 0 := by simp [g]
    have hgr : g 1 ≤ g r := hg_mono Set.self_mem_Ici hr hr
    dsimp only [g] at hgr
    linarith [hg1]
  · intro nu a b beta kappa z hnu hk ha hend hkz
    have hdiff : (nu * z ^ 2 - a * z) - (nu * kappa ^ 2 - a * kappa) =
        (z - kappa) * (nu * (z + kappa) - a) := by ring
    have h1 : 0 ≤ z - kappa := sub_nonneg.mpr hkz
    have h2 : 0 ≤ nu * (z + kappa) - a := by nlinarith
    nlinarith [mul_nonneg h1 h2]

/-- Refutation H3 (2-Shell Laminar Stretching Floor Across All `s in [0, 2]` & Hybrid `L^2 + alpha H^2`):
1. On the exact 2-shell laminar block `(n, n^2 + 1)`, the critical threshold
   `R_crit(n, s) = (4 sqrt 2 * pi / a) * n^(s + 1) * (n^2 + 1)^((1 - s) / 2)` satisfies
   `R_crit(n, s) >= (2 sqrt 2 * pi / a) * n^2` for EVERY `n >= 1` and EVERY `s in [0, 2]`,
   proving that lowering `s` cannot escape the `Theta(n^2)` strain floor;
2. For any hybrid `L^2 + alpha H^2` norm (`alpha >= 0`), the squared critical multiplier
   `K_alpha^2 = (1 + alpha (n^2 + 1)^2) / (1 + alpha n^4)` satisfies `1 <= K_alpha^2` and is
   strictly increasing in `alpha >= 0` (so `K_alpha^2 > 1` for every `alpha > 0`), proving hybrid
   `L^2 + alpha H^2` weights can only worsen the threshold. -/
theorem two_shell_laminar_stretching_floor_all_s {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    let nR : ℝ := (n : ℝ)
    (∀ s : ℝ, 0 ≤ s → s ≤ 2 →
      (2 * Real.sqrt 2 * Real.pi / a) * nR ^ 2 ≤
        (4 * Real.sqrt 2 * Real.pi / a) * nR ^ (s + 1) * (nR ^ 2 + 1) ^ ((1 - s) / 2)) ∧
    (∀ α : ℝ, 0 ≤ α →
      1 ≤ (1 + α * (nR ^ 2 + 1) ^ 2) / (1 + α * nR ^ 4)) ∧
    (∀ α1 α2 : ℝ, 0 ≤ α1 → α1 < α2 →
      (1 + α1 * (nR ^ 2 + 1) ^ 2) / (1 + α1 * nR ^ 4) <
        (1 + α2 * (nR ^ 2 + 1) ^ 2) / (1 + α2 * nR ^ 4)) := by
  intro nR
  have hn1 : (1 : ℝ) ≤ nR := by dsimp only [nR]; exact_mod_cast hn
  have hn_pos : 0 < nR := lt_of_lt_of_le zero_lt_one hn1
  refine ⟨?_, ?_, ?_⟩
  · intro s hs0 hs2
    -- Since `nR^2 <= nR^2 + 1 <= 2 nR^2`, we have `(nR^2 + 1)^((1 - s)/2) >= (2 nR^2)^((1 - s)/2)`
    -- for `s >= 1` (so `(1 - s)/2 <= 0`) and `>= (nR^2)^((1 - s)/2)` for `s <= 1`.
    have hcoeff_pos : 0 < 4 * Real.sqrt 2 * Real.pi / a := by positivity
    have hpow_lb : (1 / 2 : ℝ) * nR ^ 2 ≤ nR ^ (s + 1) * (nR ^ 2 + 1) ^ ((1 - s) / 2) := by
      by_cases hs1 : s ≤ 1
      · have hexp_nn : 0 ≤ (1 - s) / 2 := by linarith
        have h1 : (nR ^ 2) ^ ((1 - s) / 2) ≤ (nR ^ 2 + 1) ^ ((1 - s) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hexp_nn
        have h2 : (nR ^ 2) ^ ((1 - s) / 2) = nR ^ (1 - s) := by
          rw [show nR ^ 2 = nR ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 1; ring
        have h3 : nR ^ (s + 1) * nR ^ (1 - s) = nR ^ 2 := by
          rw [← Real.rpow_add hn_pos, show (s + 1) + (1 - s) = (2 : ℝ) by ring]
          norm_cast
        have h4 : nR ^ 2 ≤ nR ^ (s + 1) * (nR ^ 2 + 1) ^ ((1 - s) / 2) := by
          calc nR ^ 2 = nR ^ (s + 1) * (nR ^ 2) ^ ((1 - s) / 2) := by rw [h2, h3]
            _ ≤ nR ^ (s + 1) * (nR ^ 2 + 1) ^ ((1 - s) / 2) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hn_pos) _)
        linarith [sq_nonneg nR]
      · have hexp_np : (1 - s) / 2 ≤ 0 := by linarith
        have hle2 : nR ^ 2 + 1 ≤ 2 * nR ^ 2 := by nlinarith
        have h1 : (2 * nR ^ 2) ^ ((1 - s) / 2) ≤ (nR ^ 2 + 1) ^ ((1 - s) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle2 hexp_np
        have h2 : (2 * nR ^ 2) ^ ((1 - s) / 2) = 2 ^ ((1 - s) / 2) * nR ^ (1 - s) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            show nR ^ 2 = nR ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (le_of_lt hn_pos)]
          congr 2; ring
        have h3 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((1 - s) / 2) := by
          have hge : (-1 : ℝ) ≤ (1 - s) / 2 := by linarith
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hge
          simpa [Real.rpow_neg_one] using this
        have h4 : nR ^ (s + 1) * nR ^ (1 - s) = nR ^ 2 := by
          rw [← Real.rpow_add hn_pos, show (s + 1) + (1 - s) = (2 : ℝ) by ring]
          norm_cast
        calc (1 / 2 : ℝ) * nR ^ 2
            ≤ (2 : ℝ) ^ ((1 - s) / 2) * nR ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          _ = nR ^ (s + 1) * (2 ^ ((1 - s) / 2) * nR ^ (1 - s)) := by rw [← h4]; ring
          _ = nR ^ (s + 1) * (2 * nR ^ 2) ^ ((1 - s) / 2) := by rw [h2]
          _ ≤ nR ^ (s + 1) * (nR ^ 2 + 1) ^ ((1 - s) / 2) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hn_pos) _)
    have hmul := mul_le_mul_of_nonneg_left hpow_lb (le_of_lt hcoeff_pos)
    have hsimp : (4 * Real.sqrt 2 * Real.pi / a) * ((1 / 2 : ℝ) * nR ^ 2) =
        (2 * Real.sqrt 2 * Real.pi / a) * nR ^ 2 := by ring
    linarith
  · intro α hα
    have hden : 0 < 1 + α * nR ^ 4 := by positivity
    rw [le_div_iff₀ hden, one_mul]
    have hsq : nR ^ 4 ≤ (nR ^ 2 + 1) ^ 2 := by nlinarith
    nlinarith
  · intro α1 α2 hα1 hlt
    have hα2 : 0 ≤ α2 := le_of_lt (lt_of_le_of_lt hα1 hlt)
    have hd1 : 0 < 1 + α1 * nR ^ 4 := by positivity
    have hd2 : 0 < 1 + α2 * nR ^ 4 := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : (1 + α2 * (nR ^ 2 + 1) ^ 2) * (1 + α1 * nR ^ 4) -
        (1 + α1 * (nR ^ 2 + 1) ^ 2) * (1 + α2 * nR ^ 4) =
        (α2 - α1) * (2 * nR ^ 2 + 1) := by ring
    have hpos : 0 < (α2 - α1) * (2 * nR ^ 2 + 1) :=
      mul_pos (sub_pos.mpr hlt) (by positivity)
    linarith

-- ============================================================================
-- H4: Terminal-Gate Wiener Dominance, Tightened Young `A_2`, & Zero-Safe `H^2`
-- ============================================================================

/-- Positive Bridge H4a (Finite-Mode `H^1` and `H^0` Cauchy-Schwarz Inclusions into Wiener `A_{-1}`):
For any finite mode set `S`, positive frequencies `q_k > 0`, and nonnegative amplitudes `u_k >= 0`:
1. `A_{-1} <= C_2(S) * H_1` with `C_2(S) = sqrt(sum q_k^(-4))` (so `C_2(S) * H_1 < sqrt(3/2) * nu`
   implies `A_{-1} < sqrt(3/2) * nu`);
2. `A_{-1} <= C_1(S) * H_0` with `C_1(S) = sqrt(sum q_k^(-2))` and `H_0 = sqrt(sum u_k^2)`;
3. Strict basin ordering `1 < sqrt(3/2) < 3 sqrt 3 / 2` (so the `sqrt(3/2) * nu` gate lies strictly
   inside the strengthened `3 sqrt 3 / 2` Wiener basin, NOT inside the `c_W = 1` Lei-Lin basin). -/
theorem direct_h1_and_product_gates_imply_wiener {ι : Type*} (S : Finset ι)
    (q u : ι → ℝ) (hq : ∀ k ∈ S, 0 < q k) (hu : ∀ k ∈ S, 0 ≤ u k) :
    let A_neg1 : ℝ := ∑ k ∈ S, (q k)⁻¹ * u k
    let H0 : ℝ := Real.sqrt (∑ k ∈ S, (u k) ^ 2)
    let H1 : ℝ := Real.sqrt (∑ k ∈ S, (q k) ^ 2 * (u k) ^ 2)
    let C1_S : ℝ := Real.sqrt (∑ k ∈ S, ((q k) ^ 2)⁻¹)
    let C2_S : ℝ := Real.sqrt (∑ k ∈ S, ((q k) ^ 4)⁻¹)
    (A_neg1 ≤ C2_S * H1) ∧
    (A_neg1 ≤ C1_S * H0) ∧
    (∀ nu : ℝ, 0 < nu → C2_S * H1 < Real.sqrt (3 / 2 : ℝ) * nu →
      A_neg1 < Real.sqrt (3 / 2 : ℝ) * nu) ∧
    (1 < Real.sqrt (3 / 2 : ℝ) ∧ Real.sqrt (3 / 2 : ℝ) < 3 * Real.sqrt 3 / 2) := by
  intro A_neg1 H0 H1 C1_S C2_S
  have hcs : A_neg1 ^ 2 ≤ (∑ k ∈ S, ((q k) ^ 4)⁻¹) * (∑ k ∈ S, (q k) ^ 2 * (u k) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => ((q k) ^ 2)⁻¹) (fun k => q k * u k)
    have hlhs : ∑ k ∈ S, ((q k) ^ 2)⁻¹ * (q k * u k) = A_neg1 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hqk : q k ≠ 0 := ne_of_gt (hq k hk)
      field_simp [hqk]
    have hr1 : ∑ k ∈ S, (((q k) ^ 2)⁻¹) ^ 2 = ∑ k ∈ S, ((q k) ^ 4)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    have hr2 : ∑ k ∈ S, (q k * u k) ^ 2 = ∑ k ∈ S, (q k) ^ 2 * (u k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hlhs, hr1, hr2] at h
    exact h
  have hle : A_neg1 ≤ C2_S * H1 := by
    have hA_nn : 0 ≤ A_neg1 := Finset.sum_nonneg fun k hk =>
      mul_nonneg (inv_nonneg.mpr (le_of_lt (hq k hk))) (hu k hk)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun k _ => by positivity)]
    rw [← Real.sqrt_sq hA_nn]
    exact Real.sqrt_le_sqrt hcs
  have hcs0 : A_neg1 ^ 2 ≤ (∑ k ∈ S, ((q k) ^ 2)⁻¹) * (∑ k ∈ S, (u k) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => (q k)⁻¹) u
    have hr1 : ∑ k ∈ S, ((q k)⁻¹) ^ 2 = ∑ k ∈ S, ((q k) ^ 2)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hr1] at h
    exact h
  have hle0 : A_neg1 ≤ C1_S * H0 := by
    have hA_nn : 0 ≤ A_neg1 := Finset.sum_nonneg fun k hk =>
      mul_nonneg (inv_nonneg.mpr (le_of_lt (hq k hk))) (hu k hk)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun k _ => by positivity)]
    rw [← Real.sqrt_sq hA_nn]
    exact Real.sqrt_le_sqrt hcs0
  refine ⟨hle, hle0, fun nu _ hlt => lt_of_le_of_lt hle hlt, ?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have hsq : (Real.sqrt (3 / 2 : ℝ)) ^ 2 < (3 * Real.sqrt 3 / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      have : (3 * Real.sqrt 3 / 2) ^ 2 = 27 / 4 := by
        have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith
      linarith
    nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ), Real.sqrt_nonneg (3 : ℝ)]

/-- Positive Bridge H4b (Tightened Young `A_2` Persistence Across the Full `[nu, c_W nu)` Regime):
Expanding `(q_h + q_m)^2 = q_h^2 + 2 q_h q_m + q_m^2` gives `3 A_1 A_2 + A_0 A_3`. Applying
Cauchy-Schwarz `A_0^2 <= A_{-1} A_1`, `A_3^2 <= A_2 A_4`, and Young's inequality yields
  `3 A_1 A_2 + A_0 A_3 - nu A_4 <= (3 + A_{-1} / (2 nu)) A_1 A_2 - (nu / 2) A_4`,
valid for ALL `A_{-1} >= 0` (no `A_{-1} < nu` restriction!) and strictly tighter than the naive
`2 + 2 A_{-1} / nu` split whenever `A_{-1} > (2 / 3) nu`. -/
theorem tightened_young_a2_persistence {nu A_neg1 A0 A1 A2 A3 A4 : ℝ}
    (hnu : 0 < nu) (hneg1 : 0 ≤ A_neg1) (h1 : 0 ≤ A1)
    (h2 : 0 ≤ A2) (h4 : 0 ≤ A4)
    (hcs0 : A0 ^ 2 ≤ A_neg1 * A1) (hcs3 : A3 ^ 2 ≤ A2 * A4) :
    (3 * A1 * A2 + A0 * A3 - nu * A4 ≤ (3 + A_neg1 / (2 * nu)) * A1 * A2 - (nu / 2) * A4) ∧
    ((2 / 3 : ℝ) * nu < A_neg1 → 3 + A_neg1 / (2 * nu) < 2 + 2 * A_neg1 / nu) := by
  constructor
  · have hprod : (A0 * A3) ^ 2 ≤ (A_neg1 * A1 * A2) * A4 := by
      calc (A0 * A3) ^ 2 = A0 ^ 2 * A3 ^ 2 := by ring
        _ ≤ (A_neg1 * A1) * (A2 * A4) := mul_le_mul hcs0 hcs3 (sq_nonneg _) (by positivity)
        _ = (A_neg1 * A1 * A2) * A4 := by ring
    have hyoung : A0 * A3 ≤ (A_neg1 / (2 * nu)) * A1 * A2 + (nu / 2) * A4 := by
      have hsq : 0 ≤ ((A_neg1 / (2 * nu)) * A1 * A2 + (nu / 2) * A4) ^ 2 - (A0 * A3) ^ 2 := by
        have hdiff : ((A_neg1 / (2 * nu)) * A1 * A2 + (nu / 2) * A4) ^ 2 - (A_neg1 * A1 * A2) * A4 =
            ((A_neg1 / (2 * nu)) * A1 * A2 - (nu / 2) * A4) ^ 2 := by
          field_simp [ne_of_gt hnu]; ring
        nlinarith [sq_nonneg ((A_neg1 / (2 * nu)) * A1 * A2 - (nu / 2) * A4)]
      have hrhs_nn : 0 ≤ (A_neg1 / (2 * nu)) * A1 * A2 + (nu / 2) * A4 := by positivity
      nlinarith [hrhs_nn]
    linarith
  · intro hgt
    have hdiff : (2 + 2 * A_neg1 / nu) - (3 + A_neg1 / (2 * nu)) = (3 * A_neg1 - 2 * nu) / (2 * nu) := by
      field_simp [ne_of_gt hnu]; ring
    have hpos : 0 < (3 * A_neg1 - 2 * nu) / (2 * nu) := div_pos (by linarith) (by positivity)
    linarith

/-- Positive Bridge H4c (Zero-Safe Integrating-Factor `H^2` Persistence Without `ln y_2`):
If `y_2` is continuous on `[a, b]` with `HasDerivAt y_2 (y_2' t) t` and `y_2' t <= C * y_2 t ^ 2`
on the open interior `(a, b)` (no differentiability required at endpoints `a, b`, and no positivity
assumption on `y_2`), then differentiating `y_2(t) * exp(-C * integral_a^t y_2(s) ds)` proves
`y_2(t) <= y_2(a) * exp(C * integral_a^t y_2(s) ds)` unconditionally (avoiding the zero-division
singularity of `d/dt ln y_2`). -/
theorem integrating_factor_h2_persistence_without_log {y2 y2' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn y2 (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt y2 (y2' t) t)
    (hineq : ∀ t ∈ Set.Ioo a b, y2' t ≤ C * (y2 t) ^ 2) :
    ∀ t ∈ Set.Icc a b, y2 t ≤ y2 a * Real.exp (C * ∫ s in a..t, y2 s) := by
  let I : ℝ → ℝ := fun t => ∫ s in a..t, y2 s
  let F : ℝ → ℝ := fun t => y2 t * Real.exp (-(C * I t))
  have hI_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt I (y2 t) t := by
    intro t ht
    have hint : ∀ x ∈ Set.Icc a b, IntervalIntegrable y2 MeasureTheory.volume a x :=
      fun x hx => (hcont.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    have hcont_at : ContinuousAt y2 t :=
      hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right
      (hint t (Set.Ioo_subset_Icc_self ht))
      ((hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      hcont_at
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have hI_cont : ContinuousOn I (Set.Icc a b) := by
      intro t ht
      have hsub : ∀ x ∈ Set.Icc a b, IntervalIntegrable y2 MeasureTheory.volume a x :=
        fun x hx => (hcont.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
      have hInt : IntervalIntegrable y2 MeasureTheory.volume a b := hsub b ⟨hab, le_rfl⟩
      have ha_mem : a ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩
      have hc := intervalIntegral.continuousOn_primitive_interval' hInt ha_mem
      rw [Set.uIcc_of_le hab] at hc
      exact hc t ht
    exact hcont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont).neg)
  have hF_deriv_nonpos : ∀ t ∈ Set.Ioo a b,
      HasDerivAt F ((y2' t - C * (y2 t) ^ 2) * Real.exp (-(C * I t))) t ∧
      (y2' t - C * (y2 t) ^ 2) * Real.exp (-(C * I t)) ≤ 0 := by
    intro t ht
    have hdI := hI_deriv t ht
    have hdExp : HasDerivAt (fun x => Real.exp (-(C * I x)))
        (Real.exp (-(C * I t)) * (-(C * y2 t))) t := by
      exact ((hdI.const_mul C).fun_neg).exp
    have hdF := (hderiv t ht).fun_mul hdExp
    have hEq : y2' t * Real.exp (-(C * I t)) + y2 t * (Real.exp (-(C * I t)) * -(C * y2 t)) =
        (y2' t - C * (y2 t) ^ 2) * Real.exp (-(C * I t)) := by ring
    refine ⟨hdF.congr_deriv hEq, ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht)) (le_of_lt (Real.exp_pos _))
  have hF_anti : AntitoneOn F (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hF_cont
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hF_deriv_nonpos t ht).1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hF_deriv_nonpos t ht).1.deriv]
        exact (hF_deriv_nonpos t ht).2)
  intro t ht
  have hle : F t ≤ F a := hF_anti ⟨le_rfl, hab⟩ ht ht.1
  have hFa : F a = y2 a := by simp [F, I]
  rw [hFa] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (C * I t)))
  have hcancel : F t * Real.exp (C * I t) = y2 t := by
    dsimp only [F]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hcancel] at hmul
  exact hmul

-- ============================================================================
-- H5: Pure Positive-Helicity Vortex Stretching (`384 pi^3 > 0`), Reflection
--     Imbalance, & Near-Beltrami `D_lambda` Defect Identity
-- ============================================================================

/-- Complex 3-vector dot product `k . u` with integer wavevector `k : Fin 3 -> Z`. -/
def zcDot (k : Fin 3 → ℤ) (u : Fin 3 → ℂ) : ℂ :=
  (k 0 : ℂ) * u 0 + (k 1 : ℂ) * u 1 + (k 2 : ℂ) * u 2

/-- Complex 3-vector cross product `k x u` with integer wavevector `k : Fin 3 -> Z`. -/
def zcCross (k : Fin 3 → ℤ) (u : Fin 3 → ℂ) : Fin 3 → ℂ
  | 0 => (k 1 : ℂ) * u 2 - (k 2 : ℂ) * u 1
  | 1 => (k 2 : ℂ) * u 0 - (k 0 : ℂ) * u 2
  | 2 => (k 0 : ℂ) * u 1 - (k 1 : ℂ) * u 0

/-- Hermitian inner product `sum_j conj(a_j) * b_j` on `C^3`. -/
def cInner (a b : Fin 3 → ℂ) : ℂ :=
  star (a 0) * b 0 + star (a 1) * b 1 + star (a 2) * b 2

/-- Integer squared norm `|k|^2` of a lattice wavevector. -/
def zNormSq (k : Fin 3 → ℤ) : ℤ := (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2

/-- Six-mode purely positive-helicity Pythagorean triad field on
`+- (3, 0, 0), +- (0, 4, 0), +- (3, 4, 0)`. -/
def sixModePosHel : (Fin 3 → ℤ) → (Fin 3 → ℂ)
  | k =>
    if k = ![3, 0, 0] then ![0, 1, Complex.I]
    else if k = ![-3, 0, 0] then ![0, 1, -Complex.I]
    else if k = ![0, 4, 0] then ![Complex.I, 0, 1]
    else if k = ![0, -4, 0] then ![-Complex.I, 0, 1]
    else if k = ![3, 4, 0] then ![4, -3, -5 * Complex.I]
    else if k = ![-3, -4, 0] then ![4, -3, 5 * Complex.I]
    else ![0, 0, 0]

/-- The 6 active lattice modes of `sixModePosHel`. -/
def sixModeSupport : Finset (Fin 3 → ℤ) :=
  {![3, 0, 0], ![-3, 0, 0], ![0, 4, 0], ![0, -4, 0], ![3, 4, 0], ![-3, -4, 0]}

/-- Exact Leray-projected convection `B_k / (2 pi)` for a finite-support Fourier field on `S`. -/
noncomputable def projectedConvectionOverTwoPi (S : Finset (Fin 3 → ℤ))
    (u : (Fin 3 → ℤ) → (Fin 3 → ℂ)) (k : Fin 3 → ℤ) : Fin 3 → ℂ :=
  let raw : Fin 3 → ℂ := fun j =>
    ∑ h ∈ S, Complex.I * zcDot (k - h) (u h) * u (k - h) j
  let nk : ℂ := (zNormSq k : ℂ)
  fun j => raw j - (zcDot k raw / nk) * (k j : ℂ)

/-- Refutation H5a (Pure Positive Helicity Does NOT Kill Vortex Stretching):
On the explicit 6-mode Hermitian solenoidal field `sixModePosHel` supported on the Pythagorean
triad `+- (3, 0, 0)` (`|k| = 3`), `+- (0, 4, 0)` (`|k| = 4`), `+- (3, 4, 0)` (`|k| = 5`):
1. Exact Hermitian conjugacy `u(-k) = conj(u(k))` and exact solenoidality `k . u_k = 0`;
2. Exact pure positive helicity on EVERY active mode: `i k x u_k = |k| u_k` (`Pi^- u = 0`);
3. Exact inviscid energy conservation `sum Re <u_k, B_k/(2 pi)> = 0` and exact inviscid
   helicity conservation `sum |k| Re <u_k, B_k/(2 pi)> = 0`;
4. Strictly positive vortex stretching: `sum |k|^2 Re <u_k, B_k/(2 pi)> = -48`, giving
   `Re < (omega . nabla) u, omega > = -(2 pi)^3 * (-48) = 384 pi^3 > 0`! -/
theorem pure_positive_helicity_six_mode_vortex_stretching :
    let u := sixModePosHel
    let S := sixModeSupport
    let kLen : (Fin 3 → ℤ) → ℤ := fun k =>
      if zNormSq k = 9 then 3 else if zNormSq k = 16 then 4 else if zNormSq k = 25 then 5 else 0
    (∀ k ∈ S, (∀ j : Fin 3, u (-k) j = star (u k j)) ∧ zcDot k (u k) = 0) ∧
    (∀ k ∈ S, ∀ j : Fin 3, Complex.I * zcCross k (u k) j = (kLen k : ℂ) * u k j) ∧
    (∑ k ∈ S, (cInner (u k) (projectedConvectionOverTwoPi S u k)).re = 0) ∧
    (∑ k ∈ S, (kLen k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re = 0) ∧
    (∑ k ∈ S, (zNormSq k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re = -48) ∧
    (-(2 * Real.pi) ^ 3 *
      (∑ k ∈ S, (zNormSq k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re) =
      384 * Real.pi ^ 3) := by
  intro u S kLen
  have h1 : ∀ k ∈ S, (∀ j : Fin 3, u (-k) j = star (u k j)) ∧ zcDot k (u k) = 0 := by
    intro k hk
    simp only [S, sixModeSupport, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · constructor
      · intro j; fin_cases j <;> simp [u, sixModePosHel]
      · simp [u, sixModePosHel, zcDot]; try norm_num
  have h2 : ∀ k ∈ S, ∀ j : Fin 3, Complex.I * zcCross k (u k) j = (kLen k : ℂ) * u k j := by
    intro k hk j
    simp only [S, sixModeSupport, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · fin_cases j <;> simp [u, sixModePosHel, zcCross, kLen, zNormSq] <;> ring_nf <;>
        simp [Complex.I_sq]
  have h_e : ∀ k ∈ S,
      (cInner (u k) (projectedConvectionOverTwoPi S u k)).re =
        if k = ![3, 0, 0] ∨ k = ![-3, 0, 0] then -12
        else if k = ![0, 4, 0] ∨ k = ![0, -4, 0] then 24
        else -12 := by
    intro k hk
    simp only [S, sixModeSupport, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [projectedConvectionOverTwoPi, cInner, zcDot, zNormSq, u, sixModePosHel, S,
        sixModeSupport, Fin.isValue]
      norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.I_re, Complex.I_im]
  have hsum_en : ∑ k ∈ S, (cInner (u k) (projectedConvectionOverTwoPi S u k)).re = 0 := by
    rw [Finset.sum_congr rfl h_e]
    simp [S, sixModeSupport]; norm_num
  have hsum_hel : ∑ k ∈ S, (kLen k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re = 0 := by
    have hc : ∀ k ∈ S, (kLen k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re =
        (kLen k : ℝ) * (if k = ![3, 0, 0] ∨ k = ![-3, 0, 0] then -12
          else if k = ![0, 4, 0] ∨ k = ![0, -4, 0] then 24 else -12) :=
      fun k hk => congrArg ((kLen k : ℝ) * ·) (h_e k hk)
    rw [Finset.sum_congr rfl hc]
    simp [S, sixModeSupport, kLen, zNormSq]; norm_num
  have hsum_ens : ∑ k ∈ S, (zNormSq k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re = -48 := by
    have hc : ∀ k ∈ S, (zNormSq k : ℝ) * (cInner (u k) (projectedConvectionOverTwoPi S u k)).re =
        (zNormSq k : ℝ) * (if k = ![3, 0, 0] ∨ k = ![-3, 0, 0] then -12
          else if k = ![0, 4, 0] ∨ k = ![0, -4, 0] then 24 else -12) :=
      fun k hk => congrArg ((zNormSq k : ℝ) * ·) (h_e k hk)
    rw [Finset.sum_congr rfl hc]
    simp [S, sixModeSupport, zNormSq]; norm_num
  refine ⟨h1, h2, hsum_en, hsum_hel, hsum_ens, ?_⟩
  rw [hsum_ens]; ring

/-- Refutation H5b (Mirror Reflection Does Not Balance Individual-Mode Helicity):
Under reflection `R(x_1, x_2, x_3) = (-x_1, x_2, x_3)`, the mode pair `k_1 = (1, 1, 0)` with
purely positive-helicity amplitude `u_1 = (1, -1, -sqrt 2 i)` and its reflected partner
`k_2 = (-1, 1, 0)` with `u_2 = R u_1 = (-1, -1, -sqrt 2 i)` satisfy:
1. `u_1` is purely positive-helicity (`i k_1 x u_1 = sqrt 2 u_1`) and `u_2` is purely
   negative-helicity (`i k_2 x u_2 = -sqrt 2 u_2`);
2. Total shell helicity `<u_1, i k_1 x u_1> + <u_2, i k_2 x u_2> = 0` vanishes identically,
   yet mode `k_1` itself has strictly positive helicity `4 sqrt 2 != 0` (no modewise balance). -/
theorem reflection_modewise_helicity_imbalance :
    let k1 : Fin 3 → ℤ := ![1, 1, 0]
    let k2 : Fin 3 → ℤ := ![-1, 1, 0]
    let s2 : ℂ := (Real.sqrt 2 : ℂ)
    let u1 : Fin 3 → ℂ := ![1, -1, -s2 * Complex.I]
    let u2 : Fin 3 → ℂ := ![-1, -1, -s2 * Complex.I]
    (zcDot k1 u1 = 0 ∧ zcDot k2 u2 = 0) ∧
    (∀ j : Fin 3, Complex.I * zcCross k1 u1 j = s2 * u1 j) ∧
    (∀ j : Fin 3, Complex.I * zcCross k2 u2 j = -s2 * u2 j) ∧
    ((cInner u1 (fun j => Complex.I * zcCross k1 u1 j)).re = 4 * Real.sqrt 2) ∧
    ((cInner u1 (fun j => Complex.I * zcCross k1 u1 j)).re +
      (cInner u2 (fun j => Complex.I * zcCross k2 u2 j)).re = 0) := by
  intro k1 k2 s2 u1 u2
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2c : s2 ^ 2 = (2 : ℂ) := by
    dsimp only [s2]; norm_cast
  refine ⟨⟨by simp [zcDot, k1, u1], by simp [zcDot, k2, u2]⟩, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp [zcCross, k1, u1] <;> ring_nf <;> simp [Complex.I_sq, hs2c]
  · intro j; fin_cases j <;> simp [zcCross, k2, u2] <;> ring_nf <;> simp [Complex.I_sq, hs2c]
  · simp [cInner, zcCross, k1, u1, s2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [hs2]
  · simp [cInner, zcCross, k1, k2, u1, u2, s2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

/-- Positive Bridge H5 (Near-Beltrami Defect Identity):
For any real 3-vectors `u, w : Fin 3 -> R` and any scalar `lam : R`,
`u x (w - lam u) = u x w` identically (since `u x u = 0`), isolating the Beltrami defect
`curl u - lam u` in Lamb-form convection `u x curl u`. -/
theorem beltrami_defect_cross_identity (u w : Fin 3 → ℝ) (lam : ℝ) :
    let rCross : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun a b j =>
      match j with
      | 0 => a 1 * b 2 - a 2 * b 1
      | 1 => a 2 * b 0 - a 0 * b 2
      | 2 => a 0 * b 1 - a 1 * b 0
    ∀ j : Fin 3, rCross u (fun i => w i - lam * u i) j = rCross u w j := by
  intro rCross j
  fin_cases j <;> dsimp only [rCross] <;> ring

-- ============================================================================
-- H6: Fourier Leray-Hopf Cross-Term Majorant & Gronwall-Free Partition Uniqueness
-- ============================================================================

/-- Positive Bridge H6a (Fourier Cross-Term `A_1(u) * H_0(a)^2` Scalar Majorant):
For any finite mode set `S` (including truncated `Z^3` balls, with no group-closure assumption),
any injective shift `shift k` on `S`, nonnegative frequency weights `q_k >= 0`, and nonnegative
mode norms `a_k, u_k >= 0`, the convective cross-term majorant satisfies
  `sum_{k in S} q_k * u_k * (sum_{l in S, shift k l in S} a_l * a_(shift k l)) <= (sum_{k in S} q_k * u_k) * (sum_{l in S} a_l^2)`. -/
theorem fourier_cross_term_a1_h0_majorant {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (q u a : ι → ℝ) (shift : ι → ι → ι)
    (hshift_inj : ∀ k ∈ S, Set.InjOn (shift k) S)
    (hq : ∀ k ∈ S, 0 ≤ q k) (hu : ∀ k ∈ S, 0 ≤ u k) (ha : ∀ l ∈ S, 0 ≤ a l) :
    (∑ k ∈ S, q k * u k * (∑ l ∈ S.filter (fun l => shift k l ∈ S), a l * a (shift k l))) ≤
      (∑ k ∈ S, q k * u k) * (∑ l ∈ S, (a l) ^ 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  set F := S.filter (fun l => shift k l ∈ S)
  have hF_sub : F ⊆ S := Finset.filter_subset _ S
  have hinner : ∑ l ∈ F, a l * a (shift k l) ≤ ∑ l ∈ S, (a l) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F a (fun l => a (shift k l))
    have hsub1 : ∑ l ∈ F, (a l) ^ 2 ≤ ∑ l ∈ S, (a l) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => sq_nonneg _)
    have hsub2 : ∑ l ∈ F, (a (shift k l)) ^ 2 ≤ ∑ m ∈ S, (a m) ^ 2 := by
      have himg : ∑ l ∈ F, (a (shift k l)) ^ 2 = ∑ m ∈ F.image (shift k), (a m) ^ 2 :=
        (Finset.sum_image (f := fun m => (a m) ^ 2)
          (fun x hx y hy hxy => hshift_inj k hk (hF_sub hx) (hF_sub hy) hxy)).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr fun l hl => (Finset.mem_filter.mp hl).2)
        (fun _ _ _ => sq_nonneg _)
    have hsq : (∑ l ∈ F, a l * a (shift k l)) ^ 2 ≤ (∑ l ∈ S, (a l) ^ 2) ^ 2 := by
      calc (∑ l ∈ F, a l * a (shift k l)) ^ 2
          ≤ (∑ l ∈ F, (a l) ^ 2) * (∑ l ∈ F, (a (shift k l)) ^ 2) := hcs
        _ ≤ (∑ l ∈ S, (a l) ^ 2) * (∑ m ∈ S, (a m) ^ 2) :=
            mul_le_mul hsub1 hsub2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = (∑ l ∈ S, (a l) ^ 2) ^ 2 := by ring
    have hnn1 : 0 ≤ ∑ l ∈ F, a l * a (shift k l) :=
      Finset.sum_nonneg fun l hl =>
        mul_nonneg (ha l (hF_sub hl)) (ha (shift k l) (Finset.mem_filter.mp hl).2)
    have hnn2 : 0 ≤ ∑ l ∈ S, (a l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_left hinner (mul_nonneg (hq k hk) (hu k hk))

/-- Positive Bridge H6b (Gronwall-Free Finite-Partition Uniqueness Lemma):
If `R : R -> R` is continuous and nonnegative on `[0, T]` with `R 0 = 0`, `C >= 0` is continuous
on `[0, T]`, and `0 = t_0 <= t_1 <= ... <= t_m = T` is ANY finite partition on which each sub-slab
satisfies `integral_{t_i}^{t_{i+1}} 2 C(s) ds < 1` and
`R t <= R (t_i) + integral_{t_i}^t 2 C(s) R(s) ds` for `t in [t_i, t_{i+1}]`,
then `R t = 0` identically for EVERY `t in [0, T]` (using only `IsCompact.exists_isMaxOn` and
finite induction, with ZERO Gronwall exponential!). -/
theorem gronwall_free_partition_uniqueness {R C : ℝ → ℝ} {T : ℝ}
    (_hT : 0 ≤ T)
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hC_cont : ContinuousOn C (Set.Icc 0 T))
    (hR_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t)
    (hC_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ C t)
    (hR0 : R 0 = 0)
    (m : ℕ) (part : ℕ → ℝ)
    (hpart0 : part 0 = 0)
    (hpartm : part m = T)
    (hpart_mono : ∀ i < m, part i ≤ part (i + 1))
    (hsub_small : ∀ i < m, (∫ s in part i..part (i + 1), 2 * C s) < 1)
    (hsub_ineq : ∀ i < m, ∀ t ∈ Set.Icc (part i) (part (i + 1)),
      R t ≤ R (part i) + ∫ s in part i..t, 2 * C s * R s) :
    ∀ t ∈ Set.Icc 0 T, R t = 0 := by
  have hpart_le_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ m → part i ≤ part j := by
    intro i j hij hjm
    induction j with
    | zero =>
      have : i = 0 := Nat.le_zero.mp hij
      subst this; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjm)) (hpart_mono k (Nat.lt_of_succ_le hjm))
  have hpart_in : ∀ i ≤ m, part i ∈ Set.Icc 0 T := fun i hi =>
    ⟨hpart0 ▸ hpart_le_mono (Nat.zero_le i) hi, hpartm ▸ hpart_le_mono hi le_rfl⟩
  have hzero_up_to : ∀ k ≤ m, ∀ t ∈ Set.Icc 0 (part k), R t = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      rw [hpart0] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hR0]
    | succ i ih =>
      intro hi_le t ht
      have hi_lt : i < m := Nat.lt_of_succ_le hi_le
      have hprev := ih (Nat.le_of_succ_le hi_le)
      by_cases hle : t ≤ part i
      · exact hprev t ⟨ht.1, hle⟩
      · have ht_sub : t ∈ Set.Icc (part i) (part (i + 1)) := ⟨le_of_not_ge hle, ht.2⟩
        have hRi0 : R (part i) = 0 := hprev (part i) ⟨(hpart_in i (Nat.le_of_succ_le hi_le)).1, le_rfl⟩
        -- Maximize `R` on the compact interval `[part i, part (i + 1)]`.
        have hsub_in : Set.Icc (part i) (part (i + 1)) ⊆ Set.Icc 0 T :=
          Set.Icc_subset_Icc (hpart_in i (Nat.le_of_succ_le hi_le)).1 (hpart_in (i + 1) hi_le).2
        have hne : (Set.Icc (part i) (part (i + 1))).Nonempty := ⟨part i, le_rfl, hpart_mono i hi_lt⟩
        obtain ⟨tmax, htmax_mem, htmax_max⟩ :=
          isCompact_Icc.exists_isMaxOn hne (hR_cont.mono hsub_in)
        have hM_nn : 0 ≤ R tmax := hR_nn tmax (hsub_in htmax_mem)
        have hstep := hsub_ineq i hi_lt tmax htmax_mem
        rw [hRi0, zero_add] at hstep
        have hint_le : (∫ s in part i..tmax, 2 * C s * R s) ≤
            (∫ s in part i..part (i + 1), 2 * C s) * R tmax := by
          have hsub_t : Set.Icc (part i) tmax ⊆ Set.Icc 0 T :=
            Set.Icc_subset_Icc (hpart_in i (Nat.le_of_succ_le hi_le)).1
              (le_trans htmax_mem.2 (hpart_in (i + 1) hi_le).2)
          have hC_int : IntervalIntegrable (fun s => 2 * C s) MeasureTheory.volume (part i) tmax :=
            ((continuousOn_const.mul (hC_cont.mono hsub_t)).intervalIntegrable_of_Icc htmax_mem.1)
          have hCR_int : IntervalIntegrable (fun s => 2 * C s * R s) MeasureTheory.volume (part i) tmax :=
            (((continuousOn_const.mul (hC_cont.mono hsub_t)).mul
              (hR_cont.mono hsub_t)).intervalIntegrable_of_Icc htmax_mem.1)
          have h1 : (∫ s in part i..tmax, 2 * C s * R s) ≤
              ∫ s in part i..tmax, 2 * C s * R tmax := by
            refine intervalIntegral.integral_mono_on htmax_mem.1 hCR_int
              (hC_int.mul_const (R tmax)) fun s hs => ?_
            have hs_sub : s ∈ Set.Icc (part i) (part (i + 1)) := ⟨hs.1, le_trans hs.2 htmax_mem.2⟩
            exact mul_le_mul_of_nonneg_left (htmax_max hs_sub)
              (mul_nonneg (by norm_num) (hC_nn s (hsub_in hs_sub)))
          rw [intervalIntegral.integral_mul_const] at h1
          have h2 : (∫ s in part i..tmax, 2 * C s) ≤ ∫ s in part i..part (i + 1), 2 * C s := by
            have hC_int2 : IntervalIntegrable (fun s => 2 * C s) MeasureTheory.volume tmax (part (i + 1)) :=
              (continuousOn_const.mul (hC_cont.mono
                (Set.Icc_subset_Icc (le_trans (hpart_in i (Nat.le_of_succ_le hi_le)).1 htmax_mem.1)
                  (hpart_in (i + 1) hi_le).2))).intervalIntegrable_of_Icc htmax_mem.2
            rw [← intervalIntegral.integral_add_adjacent_intervals hC_int hC_int2]
            have htail_nn : 0 ≤ ∫ s in tmax..part (i + 1), 2 * C s :=
              intervalIntegral.integral_nonneg htmax_mem.2 fun s hs =>
                mul_nonneg (by norm_num) (hC_nn s (hsub_in ⟨le_trans htmax_mem.1 hs.1, hs.2⟩))
            linarith
          exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hM_nn)
        have hsmall := hsub_small i hi_lt
        have hM_zero : R tmax = 0 := by nlinarith
        have hRt_le : R t ≤ 0 := hM_zero ▸ htmax_max ht_sub
        exact le_antisymm hRt_le (hR_nn t (hsub_in ht_sub))
  intro t ht
  exact hzero_up_to m le_rfl t (hpartm.symm ▸ ht)

end Navier.HybridHilbertPropagationHypotheses
