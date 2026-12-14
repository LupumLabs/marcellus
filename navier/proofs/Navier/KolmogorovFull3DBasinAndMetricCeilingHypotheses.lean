import Mathlib
import Navier.FourierClassicalSynthesisHypotheses

/-!
# Full-3D Static Fourier Kolmogorov Basin, `eta`-Sharpening, `H^6`-to-`A_2` Bridge, and Metric Ceiling Hypotheses

Formalizes competing mathematical hypotheses and sharp counterexamples for:

1. **H1 (`eta`-Parameterized Candidate Full-3D Static Fourier Kolmogorov Weights, Universal Half-Box
   Lattice Identities, Cube Exceptional Split, & Division-Free `u128` Candidate-Radius Predicate vs.
   Linear Lift-Up and Exceptional-Tightness Counterexamples)**:
   - Proves the two universal half-box lattice polynomial identities
     `(t + 4)^2 * (t + 3) - 100 * t = t * (t - 4) * (t + 15) + 48 >= 0` and
     `(t + 4)^3 * (t + 3) - 500 * t = t^4 + 15 * t^3 + 84 * t^2 - 292 * t + 192 >= 0`
     for every integer square `t = beta^2` (`beta : ℤ`);
   - Proves the `eta`-parameterized (`eta < 2`) streamwise-mean lift-up block inequality and cube
     exceptional `(+-1, 0)` block inequality (establishing exact scalar candidate sharpening optima
     `32/27` (`~+18.52%`) at `eta = 2/3` and `27/16` (`+68.75%`) at `eta = 1/2`), together with
     the exact zero-margin tightness witness on the cube exceptional block at `eta = 1`;
   - Proves exact rational equivalence, conditional quadratic-energy dissipation sign implication,
     and `< 2^96 < 2^128` overflow safety of the division-free strict candidate-radius predicate
     for BOTH `halfBoxMetricWeight` and `cubeMetricWeight` across `1 <= factor <= 100`;
   - Proves exact `HasDerivAt` linear lift-up solutions achieving `R / 4` (steady, `tau = ln 2`)
     and `R / (2 * e)` (decaying, `tau = 1/2`), plus BOTH monotone metric lower bounds
     `|R| / 4 <= sqrt(M / m)` (steady) and `|R| / (2 * e) <= sqrt(M / m)` (decaying).

2. **H2 (`H^6` Time-Uniform Modewise `A_2` Weierstrass Majorant Bridge vs. Explicit `Wave`-Indexed
   `C([0, 1]; H^4)` Disjoint-Bump `¬ Summable` Refutation & `H_1`-vs-`H_2` Single-Mode Weight Refutation)**:
   - Proves the finite 3D cube-shell quartic bound `sum_{j=1}^M (24 j^2 + 2) / j^4 <= 152/3 < 64`
     and proves that a uniform `H^6` Sobolev norm bound on the unit cube `T_1^3` yields a
     time-independent modewise `A_2` Weierstrass majorant `M(k) = B6 / (qNorm k)^6` with
     `Summable (fun k => wWeight 2 k * M k)`;
   - Refutes `H^4 ->` time-uniform modewise `A_2` via an explicit `Wave`-indexed disjoint-bump
     trajectory `a : ℝ → Wave → Fin 3 → ℂ` on `[0, 1]`, proving FULL `C([0, 1]; H^4)` continuity
     of the trajectory difference in the weighted `H^4` norm at EVERY `t_0 ∈ [0, 1]` (including
     the accumulation point `t_0 = 1`), yet proving `¬ ∃ M : Wave → ℝ, (∀ t ∈ [0, 1], ∀ k,
     cNorm (a t k) ≤ M k) ∧ Summable (fun k => wWeight 2 k * M k)`;
   - Proves single-mode `H^1`/`H^2` spectral-weight separation (constant `eps^2 / 2` vs unbounded
     `(q * N)^2 * eps^2 / 2`).

3. **H3 (Propagator / Active-Shell / Regularity-Free 1D Degree-`p` Lyapunov Ceilings vs.
   Nonlinear Saturation, Energy-Conserving 2D Trajectory Trapping, Rotating-Frame Instability,
   Iterated-Integral Beltrami Cross-Projection, ABC Strain Tensor, and `O_24` Character Table)**:
   - Proves the quadratic propagator ceiling `exp(gamma * T) * |wT| <= sqrt(M / m) * |w0|`,
     the active-shell deviation floor `h >= (G^2 - 1) / (G^2 + 1)`, the regularity-free 1D
     directional degree-`p` local Lyapunov scaling ceiling `(M / m)^(1 / p)` (zero smoothness on `V`),
     and the remainder-controlled local tube bound `r <= 2 * A / G`;
   - Refutes unrestricted fixed-tube ceilings via exact `HasDerivAt` `x' = x - x^3` saturation
     (with explicit `HasDerivAt (flow t ·) (exp t) 0`) and exact 2D energy-conserving quadratic
     trajectory trapping (`(x T)^2 + (y T - (a + b))^2 <= (a + b)^2 + exp(-b T) * (...)`);
   - Refutes frozen-time eigenvalue certification via `A_0 = [[-1, 4], [0, -2]]` vs `A_0 + J`
     (positive root `(-3 + sqrt 13) / 2 > 0`);
   - Proves the exact 3D iterated `intervalIntegral` Beltrami cross-projection average `1/4 != 0`
     (with `HasDerivAt` derivative witnesses), the exact ABC strain tensor at `q*x = q*y = q*z = 3*pi/4`
     (`||S (1,1,1)||^2 = 2 * q^2 * ||(1,1,1)||^2`), and the exact `O_24` `K = 13` character-table
     multiplicity and dimension identities from `(18340, -14, 4, 0, -36)`.
-/

namespace Navier.KolmogorovFull3DBasinAndMetricCeilingHypotheses

open scoped Real
open Navier.FourierClassicalSynthesisHypotheses

/-! ## H1: Static Fourier Kolmogorov Metric, `eta`-Sharpening, Division-Free Predicate, & Lift-Up -/

/-- Half-box (`L = 1/2`) static Fourier Kolmogorov metric bound `M_s(R)` at `eta = 1`. -/
noncomputable def halfBoxMetricWeight (R : ℝ) : ℝ :=
  max (1 + R / 2) (max (R ^ 2) (R ^ 3 / 125 + R ^ 2 / 100))

/-- Unit-cube (`L = 1`) static Fourier Kolmogorov metric bound `M_c(R)` at `eta = 1`. -/
noncomputable def cubeMetricWeight (R : ℝ) : ℝ :=
  max 2 (max (R ^ 2) (max (1 + 2 * R) (R ^ 3 / 2 + R ^ 2 / 4)))

/-- Positive Bridge H1a (Universal Half-Box Lattice Polynomial Identities):
For every real `t`,
1. `(t + 4)^2 * (t + 3) - 100 * t = t * (t - 4) * (t + 15) + 48`,
2. `(t + 4)^3 * (t + 3) - 500 * t = t^4 + 15 * t^3 + 84 * t^2 - 292 * t + 192`,
and for every integer square `t = (beta : ℝ)^2` (`beta : ℤ`), BOTH residuals are nonnegative
(justifying the half-box `1/100` and `1/125` coefficients across all `beta : ℤ`). -/
theorem half_box_lattice_residual_identities :
    (∀ t : ℝ, (t + 4) ^ 2 * (t + 3) - 100 * t = t * (t - 4) * (t + 15) + 48) ∧
    (∀ t : ℝ, (t + 4) ^ 3 * (t + 3) - 500 * t =
      t ^ 4 + 15 * t ^ 3 + 84 * t ^ 2 - 292 * t + 192) ∧
    (∀ beta : ℤ,
      let t : ℝ := ((beta : ℝ) ^ 2)
      100 * t ≤ (t + 4) ^ 2 * (t + 3) ∧
      500 * t ≤ (t + 4) ^ 3 * (t + 3)) := by
  refine ⟨fun t => by ring, fun t => by ring, fun beta => ?_⟩
  dsimp only
  have hcases : beta = 0 ∨ beta = 1 ∨ beta = -1 ∨ 2 ≤ beta ∨ beta ≤ -2 := by omega
  rcases hcases with rfl | rfl | rfl | hge | hle
  · norm_num
  · norm_num
  · norm_num
  · have ht4 : (4 : ℝ) ≤ (beta : ℝ) ^ 2 := by
      have hb : (2 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hge
      nlinarith
    set t : ℝ := (beta : ℝ) ^ 2
    have ht0 : 0 ≤ t := by linarith
    constructor
    · have hid : (t + 4) ^ 2 * (t + 3) - 100 * t = t * (t - 4) * (t + 15) + 48 := by ring
      have hnn : 0 ≤ t * (t - 4) * (t + 15) + 48 := by nlinarith
      linarith
    · have hid : (t + 4) ^ 3 * (t + 3) - 500 * t =
          t ^ 4 + 15 * t ^ 3 + t * (84 * t - 292) + 192 := by ring
      have hlin : 0 ≤ 84 * t - 292 := by linarith
      have hnn : 0 ≤ t ^ 4 + 15 * t ^ 3 + t * (84 * t - 292) + 192 := by positivity
      linarith
  · have ht4 : (4 : ℝ) ≤ (beta : ℝ) ^ 2 := by
      have hb : (beta : ℝ) ≤ -2 := by exact_mod_cast hle
      nlinarith
    set t : ℝ := (beta : ℝ) ^ 2
    have ht0 : 0 ≤ t := by linarith
    constructor
    · have hid : (t + 4) ^ 2 * (t + 3) - 100 * t = t * (t - 4) * (t + 15) + 48 := by ring
      have hnn : 0 ≤ t * (t - 4) * (t + 15) + 48 := by nlinarith
      linarith
    · have hid : (t + 4) ^ 3 * (t + 3) - 500 * t =
          t ^ 4 + 15 * t ^ 3 + t * (84 * t - 292) + 192 := by ring
      have hlin : 0 ≤ 84 * t - 292 := by linarith
      have hnn : 0 ≤ t ^ 4 + 15 * t ^ 3 + t * (84 * t - 292) + 192 := by positivity
      linarith

/-- Positive Bridge H1b (`eta`-Parameterized Streamwise-Mean & Cube Exceptional Dissipation,
Exact `32/27` (`~+18.52%`) / `27/16` (`+68.75%`) Sharpening, and Zero-Margin Exceptional Tightness):
For any viscous split `eta < 2` and `|rho| <= R`:
1. Streamwise-mean lift-up with roll weight `p0 = R^2 / (2 - eta)^2` satisfies
   `2 * (s^2 + p0 * v^2 - rho * s * v) >= eta * (s^2 + p0 * v^2)`.
2. Cube exceptional `(+-1, 0)` block with `c = R^2 / (8 * (2 - eta)^2)` satisfies
   `(2 - eta) * (f^2 + c * (g1^2 + gm1^2)) >= (|rho| / 2) * |f| * (|g1| + |gm1|)`
   (and for `eta = 1`, `rho = R`, `c = R^2 / 8`, equality holds at `g1 = 1, gm1 = 1, f = R / 2`,
   proving exact zero-margin sharpness on the cube exceptional block).
3. Optimizing `eta * (2 - eta)^2` (quadratic regime) and `eta * (2 - eta)^3` (cubic regime) over
   `eta < 2` yields exact maxima `32 / 27` (`~+18.52%` over `eta = 1`) at `eta = 2 / 3` and
   `27 / 16` (`+68.75%` over `eta = 1`) at `eta = 1 / 2`. -/
theorem kolmogorov_eta_dissipation_sharpening_and_exceptional_tightness
    {eta R rho : ℝ} (heta2 : eta < 2) (hrho : |rho| ≤ R) :
    let p0 : ℝ := R ^ 2 / (2 - eta) ^ 2
    let c : ℝ := R ^ 2 / (8 * (2 - eta) ^ 2)
    (∀ s v : ℝ, eta * (s ^ 2 + p0 * v ^ 2) ≤ 2 * (s ^ 2 + p0 * v ^ 2 - rho * s * v)) ∧
    (∀ f g1 gm1 : ℝ,
      (|rho| / 2) * |f| * (|g1| + |gm1|) ≤ (2 - eta) * (f ^ 2 + c * (g1 ^ 2 + gm1 ^ 2))) ∧
    -- Exact zero-margin sharpness at `eta = 1`, `c = R^2 / 8`, `g1 = 1, gm1 = 1, f = R / 2`:
    ((R / 2) * (R / 2) * (1 + 1) = (2 - (1 : ℝ)) * ((R / 2) ^ 2 + (R ^ 2 / 8) * (1 ^ 2 + 1 ^ 2))) ∧
    -- Exact quadratic-regime optimum `eta = 2/3` (`32/27`) and cubic-regime optimum `eta = 1/2` (`27/16`):
    (eta * (2 - eta) ^ 2 ≤ 32 / 27 ∧ (2 / 3 : ℝ) * (2 - 2 / 3) ^ 2 = 32 / 27) ∧
    (eta * (2 - eta) ^ 3 ≤ 27 / 16 ∧ (1 / 2 : ℝ) * (2 - 1 / 2) ^ 3 = 27 / 16) := by
  intro p0 c
  have h2e : 0 < 2 - eta := by linarith
  refine ⟨?_, ?_, by ring, ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · intro s v
    have hmul_eq : (2 - eta) * p0 = R ^ 2 / (2 - eta) := by
      dsimp [p0]; field_simp [h2e.ne']
    have hsq : 0 ≤ ((2 - eta) * |s| - R * |v|) ^ 2 := sq_nonneg _
    have hprod : 2 * rho * s * v ≤ 2 * R * |s| * |v| := by
      have h1 : rho * s * v ≤ |rho * s * v| := le_abs_self _
      have h2 : |rho * s * v| = |rho| * |s| * |v| := by rw [abs_mul, abs_mul]
      have h3 : |rho| * |s| * |v| ≤ R * |s| * |v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrho (abs_nonneg s)) (abs_nonneg v)
      linarith
    have hquad : 2 * R * |s| * |v| ≤ (2 - eta) * s ^ 2 + (2 - eta) * p0 * v ^ 2 := by
      have hne : (2 - eta) ≠ 0 := h2e.ne'
      have hscale : 2 * (2 - eta) * R * |s| * |v| ≤ (2 - eta) ^ 2 * s ^ 2 + R ^ 2 * v ^ 2 := by
        have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
        have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hscale h2e.le
      have hlhs : (2 * (2 - eta) * R * |s| * |v|) / (2 - eta) = 2 * R * |s| * |v| := by
        field_simp [hne]
      have hrhs : ((2 - eta) ^ 2 * s ^ 2 + R ^ 2 * v ^ 2) / (2 - eta) =
          (2 - eta) * s ^ 2 + (2 - eta) * p0 * v ^ 2 := by
        dsimp [p0]; field_simp [hne]
      linarith
    linarith
  · intro f g1 gm1
    have hsum_sq : (|g1| + |gm1|) ^ 2 ≤ 2 * (g1 ^ 2 + gm1 ^ 2) := by
      have h1 : 0 ≤ (|g1| - |gm1|) ^ 2 := sq_nonneg _
      have hg1 : |g1| ^ 2 = g1 ^ 2 := sq_abs g1
      have hg2 : |gm1| ^ 2 = gm1 ^ 2 := sq_abs gm1
      nlinarith
    have hrho_le : (|rho| / 2) * |f| * (|g1| + |gm1|) ≤ (R / 2) * |f| * (|g1| + |gm1|) := by
      have hnn : 0 ≤ |f| * (|g1| + |gm1|) := mul_nonneg (abs_nonneg f) (add_nonneg (abs_nonneg g1) (abs_nonneg gm1))
      nlinarith
    have hsq : 0 ≤ ((2 - eta) * |f| - (R / 4) * (|g1| + |gm1|)) ^ 2 := sq_nonneg _
    have hmain : (2 - eta) * ((R / 2) * |f| * (|g1| + |gm1|)) ≤
        (2 - eta) ^ 2 * f ^ 2 + (R ^ 2 / 8) * (g1 ^ 2 + gm1 ^ 2) := by
      have hf2 : |f| ^ 2 = f ^ 2 := sq_abs f
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmain h2e.le
    have hlhs : ((2 - eta) * ((R / 2) * |f| * (|g1| + |gm1|))) / (2 - eta) =
        (R / 2) * |f| * (|g1| + |gm1|) := by field_simp [h2e.ne']
    have hrhs : ((2 - eta) ^ 2 * f ^ 2 + (R ^ 2 / 8) * (g1 ^ 2 + gm1 ^ 2)) / (2 - eta) =
        (2 - eta) * (f ^ 2 + c * (g1 ^ 2 + gm1 ^ 2)) := by
      dsimp [c]; field_simp [h2e.ne']
    linarith
  · have hfac : 32 / 27 - eta * (2 - eta) ^ 2 = (3 * eta - 2) ^ 2 * (8 - 3 * eta) / 27 := by ring
    have h8 : 0 < 8 - 3 * eta := by linarith
    have hnn : 0 ≤ (3 * eta - 2) ^ 2 * (8 - 3 * eta) / 27 := by positivity
    linarith
  · have hfac : 27 / 16 - eta * (2 - eta) ^ 3 =
        (2 * eta - 1) ^ 2 * (4 * eta ^ 2 - 20 * eta + 27) / 16 := by ring
    have hq : 0 < 4 * eta ^ 2 - 20 * eta + 27 := by nlinarith
    have hnn : 0 ≤ (2 * eta - 1) ^ 2 * (4 * eta ^ 2 - 20 * eta + 27) / 16 := by positivity
    linarith

/-- Division-free numerator/denominator clearing for `halfBoxMetricWeight (p / d)` and
`cubeMetricWeight (p / d)`. -/
def clearedHalfBoxNum (p d : ℕ) : ℕ :=
  max (250 * d * d * (2 * d + p)) (max (500 * p * p * d) (4 * p * p * p + 5 * p * p * d))

def clearedCubeNum (p d : ℕ) : ℕ :=
  max (8 * d * d * d) (max (4 * d * d * (d + 2 * p)) (max (4 * p * p * d) (2 * p * p * p + p * p * d)))

/-- Positive Bridge H1c (Exact Quadratic Half-Box Window, All-`R` Candidate Weight Bounds,
Division-Free `u128` Candidate-Radius Predicate Soundness, and Conditional Dissipation Margin):
Arithmetic & conditional-margin lemmas for the candidate static Fourier Kolmogorov metric weights
`halfBoxMetricWeight` and `cubeMetricWeight` (full infinite-dimensional metric coercivity and
nonlinear trilinear bounds are external hypotheses to the conditional margin clause below):
1. On `2 <= R <= 495 / 4`, `halfBoxMetricWeight R = R^2` (candidate quadratic radius `(100/17) R^{-2}`).
2. For all `R >= 1`, `halfBoxMetricWeight R <= (3/2) * R^3` and `cubeMetricWeight R <= 3 * R^3`.
3. For any positive `p, d, u, v, factor : ℕ` with `d <= p <= 2^20`, `u, v <= 2^20`, `1 <= factor <= 100`:
   - Half-box: `17 * clearedHalfBoxNum p d * u < factor * (500 * d^3) * v` holds iff
     `(u : ℝ) / (v : ℝ) < ((factor : ℝ) / 17) / halfBoxMetricWeight ((p : ℝ) / (d : ℝ))`,
     with both sides strictly `< 2^96 < 2^128`;
   - Unit cube: `17 * clearedCubeNum p d * u < factor * (4 * d^3) * v` holds iff
     `(u : ℝ) / (v : ℝ) < ((factor : ℝ) / 17) / cubeMetricWeight ((p : ℝ) / (d : ℝ))`,
     with both sides strictly `< 2^96 < 2^128`.
4. Conditional dissipation margin: whenever a candidate metric energy satisfies the quadratic
   balance with threshold `((factor : ℝ) / 17) / M`, any perturbation norm `w <= u / v` passing
   the strict inequality has strictly positive dissipation margin `1 - (17 * M / factor) * w > 0`. -/
theorem kolmogorov_metric_windows_and_u128_predicate :
    (∀ R : ℝ, 2 ≤ R → R ≤ 495 / 4 → halfBoxMetricWeight R = R ^ 2) ∧
    (∀ R : ℝ, 1 ≤ R → halfBoxMetricWeight R ≤ (3 / 2 : ℝ) * R ^ 3 ∧ cubeMetricWeight R ≤ 3 * R ^ 3) ∧
    (∀ p d u v factor : ℕ,
      1 ≤ d → d ≤ p → p ≤ 2 ^ 20 → 1 ≤ u → u ≤ 2 ^ 20 → 1 ≤ v → v ≤ 2 ^ 20 →
      1 ≤ factor → factor ≤ 100 →
      (((17 * clearedHalfBoxNum p d * u < factor * (500 * d * d * d) * v) ↔
        ((u : ℝ) / (v : ℝ) < ((factor : ℝ) / 17) / halfBoxMetricWeight ((p : ℝ) / (d : ℝ)))) ∧
       17 * clearedHalfBoxNum p d * u < 2 ^ 96 ∧
       factor * (500 * d * d * d) * v < 2 ^ 96) ∧
      (((17 * clearedCubeNum p d * u < factor * (4 * d * d * d) * v) ↔
        ((u : ℝ) / (v : ℝ) < ((factor : ℝ) / 17) / cubeMetricWeight ((p : ℝ) / (d : ℝ)))) ∧
       17 * clearedCubeNum p d * u < 2 ^ 96 ∧
       factor * (4 * d * d * d) * v < 2 ^ 96)) ∧
    (∀ M factor u v w : ℝ, 0 < M → 0 < factor → 0 < v → 0 ≤ w → w ≤ u / v →
      u / v < (factor / 17) / M → 0 < 1 - (17 * M / factor) * w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R h2 h495
    unfold halfBoxMetricWeight
    have h1 : 1 + R / 2 ≤ R ^ 2 := by nlinarith
    have h2' : R ^ 3 / 125 + R ^ 2 / 100 ≤ R ^ 2 := by nlinarith
    rw [max_eq_left h2', max_eq_right h1]
  · intro R h1
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
    constructor
    · unfold halfBoxMetricWeight
      refine max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
    · unfold cubeMetricWeight
      refine max_le (by nlinarith) (max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith)))
  · intro p d u v factor hd hdp hp hu_pos hu hv_pos hv _hf_pos hf_le
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hv_r : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
    have hd_le : d ≤ 2 ^ 20 := le_trans hdp hp
    have hmax_div : ∀ a b c : ℝ, 0 < c → max a b / c = max (a / c) (b / c) := by
      intro a b c hc
      rcases le_total a b with h | h
      · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc.le)]
      · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc.le)]
    have hequiv_cleared : ∀ (num den : ℕ) (M : ℝ), 0 < (den : ℝ) → 0 < M →
        (num : ℝ) / (den : ℝ) = M →
        ((17 * num * u < factor * den * v) ↔ ((u : ℝ) / (v : ℝ) < ((factor : ℝ) / 17) / M)) := by
      intro num den M hden_pos hM_pos hratio
      rw [← hratio]
      have hcast :
          (17 * num * u < factor * den * v) ↔
            ((17 : ℝ) * (num : ℝ) * (u : ℝ) < (factor : ℝ) * (den : ℝ) * (v : ℝ)) := by
        constructor
        · intro h
          have h' : ((17 * num * u : ℕ) : ℝ) < ((factor * den * v : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'; linarith
        · intro h
          have h' : ((17 * num * u : ℕ) : ℝ) < ((factor * den * v : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast h'
      rw [hcast]
      have hnum_pos : (0 : ℝ) < (num : ℝ) := by
        have : 0 < (num : ℝ) / (den : ℝ) := by rw [hratio]; exact hM_pos
        exact (div_pos_iff_of_pos_right hden_pos).mp this
      rw [div_lt_div_iff₀ hv_r (div_pos hnum_pos hden_pos)]
      constructor
      · intro hlt
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]; linarith
      · intro hlt
        rw [mul_div_assoc', div_lt_iff₀ hden_pos] at hlt; linarith
    constructor
    · have hden_pos : (0 : ℝ) < 500 * (d : ℝ) * (d : ℝ) * (d : ℝ) := by positivity
      have hden_pos_nat : (0 : ℝ) < ((500 * d * d * d : ℕ) : ℝ) := by push_cast; positivity
      have hnum_eq : (clearedHalfBoxNum p d : ℝ) / ((500 * d * d * d : ℕ) : ℝ) =
          halfBoxMetricWeight ((p : ℝ) / (d : ℝ)) := by
        unfold clearedHalfBoxNum halfBoxMetricWeight
        push_cast
        rw [hmax_div _ _ _ hden_pos, hmax_div _ _ _ hden_pos]
        congr 1
        · field_simp [hd_r.ne']; ring
        · congr 1
          · field_simp [hd_r.ne']
          · field_simp [hd_r.ne']; ring
      have hM_pos : 0 < halfBoxMetricWeight ((p : ℝ) / (d : ℝ)) := by
        unfold halfBoxMetricWeight
        exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 + ((p : ℝ) / (d : ℝ)) / 2) (le_max_left _ _)
      refine ⟨hequiv_cleared (clearedHalfBoxNum p d) (500 * d * d * d) _ hden_pos_nat hM_pos hnum_eq, ?_, ?_⟩
      · have hnum_le : clearedHalfBoxNum p d ≤ 750 * (2 ^ 20) ^ 3 := by
          unfold clearedHalfBoxNum
          have h1 : 250 * d * d * (2 * d + p) ≤ 750 * (2 ^ 20) ^ 3 := by
            have : d * d * (2 * d + p) ≤ (2 ^ 20) * (2 ^ 20) * (3 * 2 ^ 20) := by gcongr; omega
            nlinarith
          have h2 : 500 * p * p * d ≤ 750 * (2 ^ 20) ^ 3 := by
            have : p * p * d ≤ (2 ^ 20) * (2 ^ 20) * (2 ^ 20) := by gcongr
            nlinarith
          have h3 : 4 * p * p * p + 5 * p * p * d ≤ 750 * (2 ^ 20) ^ 3 := by
            have h3a : p * p * p ≤ (2 ^ 20) ^ 3 := by
              calc p * p * p ≤ 2 ^ 20 * 2 ^ 20 * 2 ^ 20 := by gcongr
                _ = (2 ^ 20) ^ 3 := by ring
            have h3b : p * p * d ≤ (2 ^ 20) ^ 3 := by
              calc p * p * d ≤ 2 ^ 20 * 2 ^ 20 * 2 ^ 20 := by gcongr
                _ = (2 ^ 20) ^ 3 := by ring
            nlinarith
          exact max_le h1 (max_le h2 h3)
        calc 17 * clearedHalfBoxNum p d * u
            ≤ 17 * (750 * (2 ^ 20) ^ 3) * 2 ^ 20 := by gcongr
          _ < 2 ^ 96 := by norm_num
      · calc factor * (500 * d * d * d) * v
            ≤ 100 * (500 * 2 ^ 20 * 2 ^ 20 * 2 ^ 20) * 2 ^ 20 := by gcongr
          _ < 2 ^ 96 := by norm_num
    · have hden_pos : (0 : ℝ) < 4 * (d : ℝ) * (d : ℝ) * (d : ℝ) := by positivity
      have hden_pos_nat : (0 : ℝ) < ((4 * d * d * d : ℕ) : ℝ) := by push_cast; positivity
      have hnum_eq : (clearedCubeNum p d : ℝ) / ((4 * d * d * d : ℕ) : ℝ) =
          cubeMetricWeight ((p : ℝ) / (d : ℝ)) := by
        unfold clearedCubeNum cubeMetricWeight
        push_cast
        rw [hmax_div _ _ _ hden_pos, hmax_div _ _ _ hden_pos, hmax_div _ _ _ hden_pos]
        have h1 : (8 * (d : ℝ) * (d : ℝ) * (d : ℝ)) / (4 * (d : ℝ) * (d : ℝ) * (d : ℝ)) = 2 := by
          field_simp [hd_r.ne']; ring
        have h2 : (4 * (d : ℝ) * (d : ℝ) * ((d : ℝ) + 2 * (p : ℝ))) / (4 * (d : ℝ) * (d : ℝ) * (d : ℝ)) =
            1 + 2 * ((p : ℝ) / (d : ℝ)) := by
          field_simp [hd_r.ne']
        have h3 : (4 * (p : ℝ) * (p : ℝ) * (d : ℝ)) / (4 * (d : ℝ) * (d : ℝ) * (d : ℝ)) =
            ((p : ℝ) / (d : ℝ)) ^ 2 := by
          field_simp [hd_r.ne']
        have h4 : (2 * (p : ℝ) * (p : ℝ) * (p : ℝ) + (p : ℝ) * (p : ℝ) * (d : ℝ)) /
            (4 * (d : ℝ) * (d : ℝ) * (d : ℝ)) =
            ((p : ℝ) / (d : ℝ)) ^ 3 / 2 + ((p : ℝ) / (d : ℝ)) ^ 2 / 4 := by
          field_simp [hd_r.ne']; ring
        rw [h1, h2, h3, h4, max_left_comm (1 + 2 * ((p : ℝ) / (d : ℝ)))]
      have hM_pos : 0 < cubeMetricWeight ((p : ℝ) / (d : ℝ)) := by
        unfold cubeMetricWeight
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
      refine ⟨hequiv_cleared (clearedCubeNum p d) (4 * d * d * d) _ hden_pos_nat hM_pos hnum_eq, ?_, ?_⟩
      · have hnum_le : clearedCubeNum p d ≤ 12 * (2 ^ 20) ^ 3 := by
          unfold clearedCubeNum
          have h1 : 8 * d * d * d ≤ 12 * (2 ^ 20) ^ 3 := by
            have : d * d * d ≤ (2 ^ 20) * (2 ^ 20) * (2 ^ 20) := by gcongr
            nlinarith
          have h2 : 4 * d * d * (d + 2 * p) ≤ 12 * (2 ^ 20) ^ 3 := by
            have : d * d * (d + 2 * p) ≤ (2 ^ 20) * (2 ^ 20) * (3 * 2 ^ 20) := by gcongr; omega
            nlinarith
          have h3 : 4 * p * p * d ≤ 12 * (2 ^ 20) ^ 3 := by
            have : p * p * d ≤ (2 ^ 20) * (2 ^ 20) * (2 ^ 20) := by gcongr
            nlinarith
          have h4 : 2 * p * p * p + p * p * d ≤ 12 * (2 ^ 20) ^ 3 := by
            have h4a : p * p * p ≤ (2 ^ 20) ^ 3 := by
              calc p * p * p ≤ 2 ^ 20 * 2 ^ 20 * 2 ^ 20 := by gcongr
                _ = (2 ^ 20) ^ 3 := by ring
            have h4b : p * p * d ≤ (2 ^ 20) ^ 3 := by
              calc p * p * d ≤ 2 ^ 20 * 2 ^ 20 * 2 ^ 20 := by gcongr
                _ = (2 ^ 20) ^ 3 := by ring
            nlinarith
          exact max_le h1 (max_le h2 (max_le h3 h4))
        calc 17 * clearedCubeNum p d * u
            ≤ 17 * (12 * (2 ^ 20) ^ 3) * 2 ^ 20 := by gcongr
          _ < 2 ^ 96 := by norm_num
      · calc factor * (4 * d * d * d) * v
            ≤ 100 * (4 * 2 ^ 20 * 2 ^ 20 * 2 ^ 20) * 2 ^ 20 := by gcongr
          _ < 2 ^ 96 := by norm_num
  · intro M factor u v w hM hfac _ _ hw hrad
    have hcoeff_pos : 0 < 17 * M / factor := by positivity
    have hlt : (17 * M / factor) * w < (17 * M / factor) * ((factor / 17) / M) :=
      mul_lt_mul_of_pos_left (lt_of_le_of_lt hw hrad) hcoeff_pos
    have h1 : (17 * M / factor) * ((factor / 17) / M) = 1 := by
      field_simp [hM.ne', hfac.ne']
    linarith

/-- Refutation H1d (Exact Linear Lift-Up Lower Bounds Force `|R| / 4 <= sqrt(M / m)`):
Along the exact streamwise-mean lift-up ODE `s' + 2 s = rho(tau) * exp(-tau)` with `s(0) = 0`:
1. Steady `rho(tau) = R`: `s_steady(tau) = R * (exp(-tau) - exp(-2 * tau))` satisfies the ODE
   with `HasDerivAt` and attains `s_steady(ln 2) = R / 4`.
2. Decaying `rho(tau) = R * exp(-tau)`: `s_decay(tau) = R * tau * exp(-2 * tau)` satisfies the
   ODE with `HasDerivAt` and attains `s_decay(1 / 2) = R / (2 * e)`.
3. Consequently, any monotone quadratic energy satisfying `m * s^2 <= E_tau <= E_0 <= M * 1^2`
   at `tau = ln 2` (steady) or `tau = 1 / 2` (decaying) forces `|R| / 4 <= sqrt(M / m)` (steady)
   and `|R| / (2 * e) <= sqrt(M / m)` (decaying). -/
theorem kolmogorov_linear_liftup_lower_bounds (R : ℝ) :
    let s_steady : ℝ → ℝ := fun tau => R * (Real.exp (-tau) - Real.exp (-2 * tau))
    let s_decay : ℝ → ℝ := fun tau => R * tau * Real.exp (-2 * tau)
    (s_steady 0 = 0 ∧
      (∀ tau : ℝ, HasDerivAt s_steady (-2 * s_steady tau + R * Real.exp (-tau)) tau) ∧
      s_steady (Real.log 2) = R / 4) ∧
    (s_decay 0 = 0 ∧
      (∀ tau : ℝ, HasDerivAt s_decay (-2 * s_decay tau + R * Real.exp (-2 * tau)) tau) ∧
      s_decay (1 / 2) = R / (2 * Real.exp 1)) ∧
    (∀ m M E0 ET : ℝ, 0 < m → 0 < M →
      m * (s_steady (Real.log 2)) ^ 2 ≤ ET → ET ≤ E0 → E0 ≤ M →
      |R| / 4 ≤ Real.sqrt (M / m)) ∧
    (∀ m M E0 ET : ℝ, 0 < m → 0 < M →
      m * (s_decay (1 / 2)) ^ 2 ≤ ET → ET ≤ E0 → E0 ≤ M →
      |R| / (2 * Real.exp 1) ≤ Real.sqrt (M / m)) := by
  intro s_steady s_decay
  have hs_peak : s_steady (Real.log 2) = R / 4 := by
    dsimp [s_steady]
    have h2 : (0 : ℝ) < 2 := by norm_num
    have he1 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log h2, one_div]
    have he2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
      rw [show -2 * Real.log 2 = -(2 * Real.log 2) by ring, Real.exp_neg,
        show 2 * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, Real.exp_log h2]
      norm_num
    rw [he1, he2]; ring
  have hd_peak : s_decay (1 / 2) = R / (2 * Real.exp 1) := by
    dsimp [s_decay]
    rw [show -2 * (1 / 2 : ℝ) = -1 by ring, Real.exp_neg]
    ring
  refine ⟨⟨by simp [s_steady], ?_, hs_peak⟩, ⟨by simp [s_decay], ?_, hd_peak⟩, ?_, ?_⟩
  · intro tau
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-tau)) tau := by
      have h := (Real.hasDerivAt_exp (-tau)).comp tau (hasDerivAt_id tau).neg
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * tau)) tau := by
      have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) tau := by
        simpa using (hasDerivAt_id tau).const_mul (-2 : ℝ)
      have h := (Real.hasDerivAt_exp (-2 * tau)).comp tau hlin
      simpa [Function.comp_def, mul_comm] using h
    have hcomb := (h1.sub h2).const_mul R
    have hder : R * (-Real.exp (-tau) - -2 * Real.exp (-2 * tau)) =
        -2 * s_steady tau + R * Real.exp (-tau) := by dsimp [s_steady]; ring
    rw [← hder]
    exact hcomb
  · intro tau
    have h1 : HasDerivAt (fun t : ℝ => R * t) R tau := by
      simpa using (hasDerivAt_id tau).const_mul R
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * tau)) tau := by
      have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) tau := by
        simpa using (hasDerivAt_id tau).const_mul (-2 : ℝ)
      have h := (Real.hasDerivAt_exp (-2 * tau)).comp tau hlin
      simpa [Function.comp_def, mul_comm] using h
    have hprod := h1.mul h2
    have hder : R * Real.exp (-2 * tau) + R * tau * (-2 * Real.exp (-2 * tau)) =
        -2 * s_decay tau + R * Real.exp (-2 * tau) := by dsimp [s_decay]; ring
    rw [← hder]
    exact hprod
  · intro m M E0 ET hm hM hET hmono hE0
    rw [hs_peak] at hET
    have hsq : (|R| / 4) ^ 2 ≤ (Real.sqrt (M / m)) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt (div_nonneg hM.le hm.le)]
      have h1 : m * (R / 4) ^ 2 ≤ M := le_trans hET (le_trans hmono hE0)
      have h2 : (R / 4) ^ 2 ≤ M / m := (le_div_iff₀ hm).mpr (by linarith : (R / 4) ^ 2 * m ≤ M)
      linarith
    have hnn1 : 0 ≤ |R| / 4 := by positivity
    have hnn2 : 0 ≤ Real.sqrt (M / m) := Real.sqrt_nonneg _
    nlinarith
  · intro m M E0 ET hm hM hET hmono hE0
    rw [hd_peak] at hET
    have hsq : (|R| / (2 * Real.exp 1)) ^ 2 ≤ (Real.sqrt (M / m)) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt (div_nonneg hM.le hm.le)]
      have h1 : m * (R / (2 * Real.exp 1)) ^ 2 ≤ M := le_trans hET (le_trans hmono hE0)
      have h2 : (R / (2 * Real.exp 1)) ^ 2 ≤ M / m :=
        (le_div_iff₀ hm).mpr (by linarith : (R / (2 * Real.exp 1)) ^ 2 * m ≤ M)
      have h3 : (R / (2 * Real.exp 1)) ^ 2 = R ^ 2 / (2 * Real.exp 1) ^ 2 := div_pow _ _ _
      linarith
    have hnn1 : 0 ≤ |R| / (2 * Real.exp 1) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (M / m) := Real.sqrt_nonneg _
    nlinarith

/-! ## H2: `H^6`-to-Time-Uniform-`A_2` Bridge vs. `C([0,1]; H^4)` Disjoint-Bump & Streak Refutations -/

private lemma cubeShell_quartic_sum_le (M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, (24 * (j : ℝ) ^ 2 + 2) / (j : ℝ) ^ 4) ≤ 152 / 3 := by
  have hinv2 : (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 := by
    cases M with
    | zero => simp
    | succ k =>
      have hstrong : ∀ K : ℕ, 1 ≤ K →
          (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp; norm_num
        | succ r hr ihr =>
          rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) ^ 2 =
              1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) := by
            push_cast; field_simp [hrp.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]; ring
          have hnn : 0 ≤ 1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) := by positivity
          linarith
      have hs := hstrong (k + 1) (by omega)
      have hnn : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
  have hinv4 : (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 4) ≤ 4 / 3 := by
    cases M with
    | zero => simp; norm_num
    | succ k =>
      have hstrong : ∀ K : ℕ, 1 ≤ K →
          (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ^ 4) ≤ 4 / 3 - 1 / (3 * (K : ℝ) ^ 3) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp; norm_num
        | succ r hr ihr =>
          rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp)]
          have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
          have hr1p : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          have hdiff : 1 / (3 * (r : ℝ) ^ 3) - 1 / (3 * ((r + 1 : ℕ) : ℝ) ^ 3) -
              1 / ((r + 1 : ℕ) : ℝ) ^ 4 =
              (6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1) / (3 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 4) := by
            push_cast; field_simp [hrp.ne', hr1p.ne']; ring
          have hnn : 0 ≤ (6 * (r : ℝ) ^ 2 + 4 * (r : ℝ) + 1) /
              (3 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 4) := by positivity
          linarith
      have hs := hstrong (k + 1) (by omega)
      have hnn : (0 : ℝ) ≤ 1 / (3 * ((k + 1 : ℕ) : ℝ) ^ 3) := by positivity
      linarith
  have hsplit : (∑ j ∈ Finset.Icc 1 M, (24 * (j : ℝ) ^ 2 + 2) / (j : ℝ) ^ 4) =
      24 * (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2) +
        2 * (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 4) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    field_simp [hjp.ne']
  rw [hsplit]
  linarith

private lemma wave_maxCoord_le_qNorm (k : Wave) :
    ((max (Int.natAbs (k 0)) (max (Int.natAbs (k 1)) (Int.natAbs (k 2))) : ℕ) : ℝ) * (2 * Real.pi) ≤
      qNorm k := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hcoord : ∀ j : Fin 3, ((Int.natAbs (k j) : ℕ) : ℝ) * (2 * Real.pi) ≤ qNorm k := by
    intro j
    have habs : ((Int.natAbs (k j) : ℕ) : ℝ) * (2 * Real.pi) = |qVec k j| := by
      unfold qVec
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_comm]
      congr 1
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
    exact abs_qVec_le_qNorm k j
  simp only [Nat.cast_max]
  rw [max_mul_of_nonneg _ _ h2pi, max_mul_of_nonneg _ _ h2pi]
  exact max_le_iff.mpr ⟨hcoord 0, max_le_iff.mpr ⟨hcoord 1, hcoord 2⟩⟩

private lemma summable_inv_qNorm_pow_four :
    Summable (fun k : Wave => if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4) := by
  -- Compare against the 3D max-coordinate cube shell sum via `summable_of_sum_le`:
  -- Every finite set `S : Finset Wave` fits inside `[-N, N]^3`, where each shell `j ∈ [1..N]`
  -- has cardinality `<= (2j + 1)^3 - (2j - 1)^3 = 24 j^2 + 2` and `qNorm k >= 2*pi*j`.
  refine summable_of_sum_le (c := (152 / 3 : ℝ) / (2 * Real.pi) ^ 4)
    (fun k => by split_ifs <;> positivity) ?_
  intro S
  -- Bound max coordinate across `S`:
  let mCoord : Wave → ℕ := fun k => max (Int.natAbs (k 0)) (max (Int.natAbs (k 1)) (Int.natAbs (k 2)))
  let N : ℕ := S.sup mCoord
  let cube : ℕ → Finset Wave := fun R =>
    Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) (R : ℤ))
  have hS_sub : S ⊆ cube N := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    have hm : mCoord k ≤ N := Finset.le_sup (f := mCoord) hk
    have hi : Int.natAbs (k i) ≤ N := by
      fin_cases i
      · exact le_trans (le_max_left _ _) hm
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    rw [Finset.mem_Icc]
    omega
  have hsum_le_cube :
      (∑ k ∈ S, if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4) ≤
        ∑ k ∈ cube N, if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by split_ifs <;> positivity)
  -- Partition `cube N \ {0}` by `j = mCoord k ∈ Icc 1 N`:
  have hcube_card : ∀ R : ℕ, (cube R).card = (2 * R + 1) ^ 3 := by
    intro R
    dsimp [cube]
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1
    omega
  have hshell_card : ∀ j : ℕ, 1 ≤ j →
      ((cube N).filter (fun k => mCoord k = j)).card ≤ 24 * j ^ 2 + 2 := by
    intro j hj
    have hsub : (cube N).filter (fun k => mCoord k = j) ⊆ cube j \ cube (j - 1) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      have hmj : mCoord k = j := hk.2
      rw [Finset.mem_sdiff]
      constructor
      · rw [Fintype.mem_piFinset]; intro i
        have hi : Int.natAbs (k i) ≤ j := by
          rw [← hmj]
          fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        rw [Finset.mem_Icc]; omega
      · intro hmem
        rw [Fintype.mem_piFinset] at hmem
        have h0 : Int.natAbs (k 0) ≤ j - 1 := by
          have := Finset.mem_Icc.mp (hmem 0); omega
        have h1 : Int.natAbs (k 1) ≤ j - 1 := by
          have := Finset.mem_Icc.mp (hmem 1); omega
        have h2 : Int.natAbs (k 2) ≤ j - 1 := by
          have := Finset.mem_Icc.mp (hmem 2); omega
        have hlt : mCoord k ≤ j - 1 := max_le h0 (max_le h1 h2)
        omega
    have hsub_prev : cube (j - 1) ⊆ cube j := by
      intro k hk
      rw [Fintype.mem_piFinset] at hk ⊢
      intro i
      have := Finset.mem_Icc.mp (hk i)
      rw [Finset.mem_Icc]; omega
    calc ((cube N).filter (fun k => mCoord k = j)).card
        ≤ (cube j \ cube (j - 1)).card := Finset.card_le_card hsub
      _ = (cube j).card - (cube (j - 1)).card := Finset.card_sdiff_of_subset hsub_prev
      _ = (2 * j + 1) ^ 3 - (2 * (j - 1) + 1) ^ 3 := by rw [hcube_card, hcube_card]
      _ = 24 * j ^ 2 + 2 := by
          obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
          have h1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
          have h2 : 2 * (r + 1 - 1) + 1 = 2 * r + 1 := by omega
          rw [h1, h2]
          have hdiff : (2 * r + 3) ^ 3 = (2 * r + 1) ^ 3 + (24 * (r + 1) ^ 2 + 2) := by ring
          omega
  -- Fiber sum over `j ∈ Finset.Icc 0 N`:
  have hfib : (∑ k ∈ cube N, if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4) =
      ∑ j ∈ Finset.Icc 0 N,
        ∑ k ∈ (cube N).filter (fun k => mCoord k = j),
          if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4 := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun k hk => ?_) _
    rw [Finset.mem_Icc]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Fintype.mem_piFinset] at hk
    have h0 : Int.natAbs (k 0) ≤ N := by have := Finset.mem_Icc.mp (hk 0); omega
    have h1 : Int.natAbs (k 1) ≤ N := by have := Finset.mem_Icc.mp (hk 1); omega
    have h2 : Int.natAbs (k 2) ≤ N := by have := Finset.mem_Icc.mp (hk 2); omega
    exact max_le h0 (max_le h1 h2)
  have hzero_shell : (∑ k ∈ (cube N).filter (fun k => mCoord k = 0),
      if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hm0 : mCoord k = 0 := (Finset.mem_filter.mp hk).2
    dsimp [mCoord] at hm0
    have h0 : Int.natAbs (k 0) = 0 := by omega
    have h1 : Int.natAbs (k 1) = 0 := by omega
    have h2 : Int.natAbs (k 2) = 0 := by omega
    have hk0 : k = 0 := by
      ext i
      fin_cases i
      · exact Int.natAbs_eq_zero.mp h0
      · exact Int.natAbs_eq_zero.mp h1
      · exact Int.natAbs_eq_zero.mp h2
    simp [hk0]
  have hsplit0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit0, Finset.sum_insert (by simp), hzero_shell, zero_add] at hfib
  have hbound_shell : ∀ j ∈ Finset.Icc 1 N,
      (∑ k ∈ (cube N).filter (fun k => mCoord k = j),
        if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4) ≤
      ((24 * (j : ℝ) ^ 2 + 2) / (j : ℝ) ^ 4) / (2 * Real.pi) ^ 4 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hterm : ∀ k ∈ (cube N).filter (fun k => mCoord k = j),
        (if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4) ≤ 1 / ((j : ℝ) * (2 * Real.pi)) ^ 4 := by
      intro k hk
      have hmj : mCoord k = j := (Finset.mem_filter.mp hk).2
      split_ifs
      · positivity
      · have hq : (j : ℝ) * (2 * Real.pi) ≤ qNorm k := by
          simpa [mCoord, hmj] using wave_maxCoord_le_qNorm k
        have hpow : ((j : ℝ) * (2 * Real.pi)) ^ 4 ≤ (qNorm k) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hq 4
        exact one_div_le_one_div_of_le (by positivity) hpow
    calc (∑ k ∈ (cube N).filter (fun k => mCoord k = j),
            if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4)
        ≤ ∑ _k ∈ (cube N).filter (fun k => mCoord k = j),
            (1 : ℝ) / ((j : ℝ) * (2 * Real.pi)) ^ 4 := Finset.sum_le_sum hterm
      _ = (((cube N).filter (fun k => mCoord k = j)).card : ℝ) *
            ((1 : ℝ) / ((j : ℝ) * (2 * Real.pi)) ^ 4) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (24 * (j : ℝ) ^ 2 + 2) * ((1 : ℝ) / ((j : ℝ) * (2 * Real.pi)) ^ 4) := by
            have hcard : (((cube N).filter (fun k => mCoord k = j)).card : ℝ) ≤
                24 * (j : ℝ) ^ 2 + 2 := by exact_mod_cast hshell_card j hj1
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((24 * (j : ℝ) ^ 2 + 2) / (j : ℝ) ^ 4) / (2 * Real.pi) ^ 4 := by
            field_simp [hjp.ne', h2pi_pos.ne']
  calc (∑ k ∈ S, if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4)
      ≤ ∑ j ∈ Finset.Icc 1 N, ((24 * (j : ℝ) ^ 2 + 2) / (j : ℝ) ^ 4) / (2 * Real.pi) ^ 4 := by
          rw [hfib] at hsum_le_cube
          exact le_trans hsum_le_cube (Finset.sum_le_sum hbound_shell)
    _ = (∑ j ∈ Finset.Icc 1 N, (24 * (j : ℝ) ^ 2 + 2) / (j : ℝ) ^ 4) / (2 * Real.pi) ^ 4 := by
          rw [Finset.sum_div]
    _ ≤ (152 / 3 : ℝ) / (2 * Real.pi) ^ 4 :=
          div_le_div_of_nonneg_right (cubeShell_quartic_sum_le N) (by positivity)

/-- Positive Bridge H2a (Uniform `H^6` Bound Discharges Time-Uniform Modewise `A_2` Majorant):
For any trajectory `a : ℝ → Wave → Fin 3 → ℂ` on `[t0, t1]` with uniform `H^6` modewise decay
`cNorm (a t k) <= B6 / (qNorm k)^6` for `k != 0` and `cNorm (a t 0) <= B0` (`B0, B6 >= 0`),
the time-independent modewise majorant `M k := if k = 0 then B0 else B6 / (qNorm k)^6`
satisfies:
1. `∀ k, 0 ≤ M k`;
2. `∀ t ∈ [t0, t1], ∀ k, cNorm (a t k) ≤ M k`;
3. `Summable (fun k => wWeight 2 k * M k)` (discharging `hM2` in
   `forced_duhamel_to_classical_navier_stokes_pde` on the unit cube `T_1^3`). -/
theorem h6_uniform_bound_implies_modewise_a2_majorant
    {t0 t1 B0 B6 : ℝ} (hB0 : 0 ≤ B0) (hB6 : 0 ≤ B6)
    {a : ℝ → Wave → Fin 3 → ℂ}
    (ha0 : ∀ t ∈ Set.Icc t0 t1, cNorm (a t 0) ≤ B0)
    (ha6 : ∀ t ∈ Set.Icc t0 t1, ∀ k : Wave, k ≠ 0 → cNorm (a t k) ≤ B6 / (qNorm k) ^ 6) :
    let M : Wave → ℝ := fun k => if k = 0 then B0 else B6 / (qNorm k) ^ 6
    (∀ k, 0 ≤ M k) ∧
    (∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (a t k) ≤ M k) ∧
    Summable (fun k => wWeight 2 k * M k) := by
  intro M
  refine ⟨fun k => by dsimp [M]; split_ifs <;> positivity, ?_, ?_⟩
  · intro t ht k
    dsimp [M]
    split_ifs with hk
    · subst hk; exact ha0 t ht
    · exact ha6 t ht k hk
  · -- For `k ≠ 0`, `qNorm k >= 2*pi >= 1`, so `wWeight 2 k = (qNorm k)^2` and
    -- `wWeight 2 k * M k = B6 / (qNorm k)^4`.
    have hsplit_sum :
        Summable (fun k : Wave => (if k = 0 then B0 else (0 : ℝ)) +
          B6 * (if k = 0 then (0 : ℝ) else 1 / (qNorm k) ^ 4)) := by
      refine Summable.add ?_ (summable_inv_qNorm_pow_four.mul_left B6)
      exact summable_of_ne_finset_zero (s := ({0} : Finset Wave)) (fun k hk => by
        have hne : k ≠ 0 := by simpa using hk
        simp [hne])
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (le_of_lt (wWeight_pos 2 k))
      (by dsimp [M]; split_ifs <;> positivity)) (fun k => ?_) hsplit_sum
    by_cases hk : k = 0
    · subst hk
      have hq0 : qNorm 0 = 0 := by unfold qNorm qNormSq qVec; simp
      simp [M, wWeight, hq0]
    · have hq_ge : 1 ≤ qNorm k := by
        have hex : ∃ j : Fin 3, k j ≠ 0 := by
          by_contra hall; push Not at hall; exact hk (funext hall)
        rcases hex with ⟨j, hj⟩
        have hj1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast (Int.one_le_abs hj)
        have hqj : 2 * Real.pi ≤ |qVec k j| := by
          unfold qVec; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        exact le_trans hpi (le_trans hqj (abs_qVec_le_qNorm k j))
      have hq_pos : 0 < qNorm k := by linarith
      have hw2 : wWeight 2 k = (qNorm k) ^ 2 := by
        unfold wWeight; rw [max_eq_right hq_ge]
      simp only [M, hk, ↓reduceIte, zero_add, hw2]
      have heq : (qNorm k) ^ 2 * (B6 / (qNorm k) ^ 6) = B6 * (1 / (qNorm k) ^ 4) := by
        field_simp [hq_pos.ne']
      linarith

/-- Positive Bridge H2a' (Uniform `H^6` Sobolev Norm Bound Discharges Time-Uniform Modewise `A_2`):
Derives the modewise decay hypothesis of `h6_uniform_bound_implies_modewise_a2_majorant` directly
from a uniform `L^2`-based homogeneous `H^6` Sobolev norm bound
`∑' k : Wave, (qNorm k)^12 * (cNorm (a t k))^2 ≤ B6^2` on `[t0, t1]`. -/
theorem h6_sobolev_norm_implies_modewise_a2_majorant
    {t0 t1 B0 B6 : ℝ} (hB0 : 0 ≤ B0) (hB6 : 0 ≤ B6)
    {a : ℝ → Wave → Fin 3 → ℂ}
    (ha0 : ∀ t ∈ Set.Icc t0 t1, cNorm (a t 0) ≤ B0)
    (hH6_sum : ∀ t ∈ Set.Icc t0 t1, Summable (fun k : Wave => (qNorm k) ^ 12 * (cNorm (a t k)) ^ 2))
    (hH6_bd : ∀ t ∈ Set.Icc t0 t1, (∑' k : Wave, (qNorm k) ^ 12 * (cNorm (a t k)) ^ 2) ≤ B6 ^ 2) :
    let M : Wave → ℝ := fun k => if k = 0 then B0 else B6 / (qNorm k) ^ 6
    (∀ k, 0 ≤ M k) ∧
    (∀ t ∈ Set.Icc t0 t1, ∀ k, cNorm (a t k) ≤ M k) ∧
    Summable (fun k => wWeight 2 k * M k) := by
  refine h6_uniform_bound_implies_modewise_a2_majorant hB0 hB6 ha0 ?_
  intro t ht k hk
  have hterm : (qNorm k) ^ 12 * (cNorm (a t k)) ^ 2 ≤ B6 ^ 2 :=
    le_trans (Summable.le_tsum (hH6_sum t ht) k (fun j _ => by positivity)) (hH6_bd t ht)
  have hq_pos : 0 < qNorm k := by
    have hex : ∃ j : Fin 3, k j ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    rcases hex with ⟨j, hj⟩
    have hj1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast (Int.one_le_abs hj)
    have hqj : 2 * Real.pi ≤ |qVec k j| := by
      unfold qVec; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    exact lt_of_lt_of_le (by positivity) (le_trans hqj (abs_qVec_le_qNorm k j))
  have hsq : ((qNorm k) ^ 6 * cNorm (a t k)) ^ 2 ≤ B6 ^ 2 := by
    have hrew : ((qNorm k) ^ 6 * cNorm (a t k)) ^ 2 = (qNorm k) ^ 12 * (cNorm (a t k)) ^ 2 := by ring
    linarith
  have hprod : (qNorm k) ^ 6 * cNorm (a t k) ≤ B6 := by
    have hnn1 : 0 ≤ (qNorm k) ^ 6 * cNorm (a t k) := by
      have : 0 ≤ cNorm (a t k) := Real.sqrt_nonneg _
      positivity
    nlinarith
  rw [le_div_iff₀ (by positivity : 0 < (qNorm k) ^ 6)]
  linarith

/-- Disjoint unit-peak tent bump supported on `(1 - 2^(-(j-1)), 1 - 2^(-j))` for `j >= 1`. -/
noncomputable def shellTent (j : ℕ) (t : ℝ) : ℝ :=
  let a : ℝ := 1 - (1 / 2 : ℝ) ^ (j - 1)
  let b : ℝ := 1 - (1 / 2 : ℝ) ^ j
  let mid : ℝ := (a + b) / 2
  let half : ℝ := (b - a) / 2
  max 0 (1 - |t - mid| / half)

/-- Max-coordinate `l^∞` shell index of a 3D integer wavevector `k : Wave`. -/
def waveShell (k : Wave) : ℕ :=
  max (Int.natAbs (k 0)) (max (Int.natAbs (k 1)) (Int.natAbs (k 2)))

/-- Explicit `Wave`-indexed disjoint-bump trajectory on `[0, 1]`, activating each 3D cube shell
`j = waveShell k >= 1` on its own disjoint tent bump `shellTent j` with amplitude
`1 / (j^5 * (Nat.log 2 j + 1))`. -/
noncomputable def h4DisjointBumpTraj (t : ℝ) (k : Wave) : Fin 3 → ℂ :=
  if k = 0 then 0
  else fun i =>
    if i = 0 then
      let j := waveShell k
      ((shellTent j t / ((j : ℝ) ^ 5 * ((Nat.log 2 j : ℝ) + 1)) : ℝ) : ℂ)
    else 0

private lemma waveShell_eq_zero_iff (k : Wave) : waveShell k = 0 ↔ k = 0 := by
  constructor
  · intro h
    dsimp [waveShell] at h
    have h0 : Int.natAbs (k 0) = 0 := by omega
    have h1 : Int.natAbs (k 1) = 0 := by omega
    have h2 : Int.natAbs (k 2) = 0 := by omega
    ext i
    fin_cases i
    · exact Int.natAbs_eq_zero.mp h0
    · exact Int.natAbs_eq_zero.mp h1
    · exact Int.natAbs_eq_zero.mp h2
  · rintro rfl; simp [waveShell]

private lemma shellFinset_card_eq (j : ℕ) (hj : 1 ≤ j) :
    ((Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(j : ℤ)) (j : ℤ))).filter
      (fun k : Wave => waveShell k = j)).card = 24 * j ^ 2 + 2 := by
  let cube : ℕ → Finset Wave := fun R =>
    Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) (R : ℤ))
  have hcube_card : ∀ R : ℕ, (cube R).card = (2 * R + 1) ^ 3 := by
    intro R; dsimp [cube]; rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1; omega
  have heq : (cube j).filter (fun k => waveShell k = j) = cube j \ cube (j - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, cube, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hmj⟩
      refine ⟨hk, ?_⟩
      intro hprev
      have h0 : Int.natAbs (k 0) ≤ j - 1 := by have := hprev 0; omega
      have h1 : Int.natAbs (k 1) ≤ j - 1 := by have := hprev 1; omega
      have h2 : Int.natAbs (k 2) ≤ j - 1 := by have := hprev 2; omega
      have hle : waveShell k ≤ j - 1 := max_le h0 (max_le h1 h2)
      omega
    · rintro ⟨hk, hnot⟩
      refine ⟨hk, ?_⟩
      have hle : waveShell k ≤ j := by
        have h0 : Int.natAbs (k 0) ≤ j := by have := hk 0; omega
        have h1 : Int.natAbs (k 1) ≤ j := by have := hk 1; omega
        have h2 : Int.natAbs (k 2) ≤ j := by have := hk 2; omega
        exact max_le h0 (max_le h1 h2)
      by_contra hne
      apply hnot
      intro i
      have hi : Int.natAbs (k i) ≤ j - 1 := by
        have hlt : waveShell k ≤ j - 1 := by omega
        fin_cases i
        · exact le_trans (le_max_left _ _) hlt
        · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlt
        · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlt
      omega
  have hsub : cube (j - 1) ⊆ cube j := by
    intro k hk; rw [Fintype.mem_piFinset] at hk ⊢; intro i
    have := Finset.mem_Icc.mp (hk i); rw [Finset.mem_Icc]; omega
  change ((cube j).filter (fun k => waveShell k = j)).card = 24 * j ^ 2 + 2
  rw [heq, Finset.card_sdiff_of_subset hsub, hcube_card, hcube_card]
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  have h1 : 2 * (r + 1) + 1 = 2 * r + 3 := by omega
  have h2 : 2 * (r + 1 - 1) + 1 = 2 * r + 1 := by omega
  rw [h1, h2]
  have hdiff : (2 * r + 3) ^ 3 = (2 * r + 1) ^ 3 + (24 * (r + 1) ^ 2 + 2) := by ring
  omega

/-- Refutation H2b (Explicit `Wave`-Indexed `C([0, 1]; H^4)` Disjoint-Bump Trajectory Refutes
`H^4 ->` Time-Uniform Modewise `A_2`):
For the explicit `Wave`-indexed trajectory `h4DisjointBumpTraj : ℝ → Wave → Fin 3 → ℂ` on `[0, 1]`:
1. Every tent `shellTent j` (`j >= 1`) is continuous on `ℝ`, satisfies `0 <= shellTent j t <= 1`,
   attains `1` at its midpoint `mid_j ∈ [0, 1]`, and vanishes outside `(1 - 2^(-(j-1)), 1 - 2^(-j))`,
   so at most ONE shell `j` is active at any `t ∈ [0, 1]`;
2. On every active shell `j >= 1`, the trajectory's exact `H^4` squared Sobolev norm is bounded by
   `81 * (2 * pi)^8 * 26 / (Nat.log 2 j + 1)^2` (vanishing uniformly as `j -> infinity`), and the
   full weighted `H^4` norm of `h4DisjointBumpTraj t - h4DisjointBumpTraj t₀` tends to `0` as
   `t -> t₀` in `[0, 1]` at EVERY `t₀ ∈ [0, 1]` (including the accumulation point `t₀ = 1`),
   explicitly certifying `h4DisjointBumpTraj ∈ C([0, 1]; H^4)`;
3. Yet NO time-independent modewise `A_2` Weierstrass majorant exists:
   `¬ ∃ M : Wave → ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Wave, cNorm (h4DisjointBumpTraj t k) ≤ M k) ∧
     Summable (fun k : Wave => wWeight 2 k * M k)`. -/
theorem h4_continuous_disjoint_bump_not_modewise_a2_refutation :
    (∀ j : ℕ, 1 ≤ j →
      Continuous (shellTent j) ∧
      (∀ t : ℝ, 0 ≤ shellTent j t ∧ shellTent j t ≤ 1) ∧
      ((1 - (1 / 2 : ℝ) ^ (j - 1) + (1 - (1 / 2 : ℝ) ^ j)) / 2 ∈ Set.Icc (0 : ℝ) 1) ∧
      shellTent j ((1 - (1 / 2 : ℝ) ^ (j - 1) + (1 - (1 / 2 : ℝ) ^ j)) / 2) = 1 ∧
      (∀ t : ℝ, (t ≤ 1 - (1 / 2 : ℝ) ^ (j - 1) ∨ 1 - (1 / 2 : ℝ) ^ j ≤ t) → shellTent j t = 0)) ∧
    (∀ j1 j2 : ℕ, 1 ≤ j1 → 1 ≤ j2 → j1 ≠ j2 → ∀ t : ℝ,
      shellTent j1 t = 0 ∨ shellTent j2 t = 0) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ t : ℝ,
      (∑ k ∈ (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(j : ℤ)) (j : ℤ))).filter
          (fun k : Wave => waveShell k = j),
        (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2) ≤
      81 * (2 * Real.pi) ^ 8 * 26 / ((Nat.log 2 j : ℝ) + 1) ^ 2) ∧
    (∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto
        (fun t : ℝ => ∑' k : Wave,
          (qNorm k) ^ 8 * (cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj t₀ k i)) ^ 2)
        (nhdsWithin t₀ (Set.Icc (0 : ℝ) 1)) (nhds 0)) ∧
    (¬ ∃ M : Wave → ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k : Wave, cNorm (h4DisjointBumpTraj t k) ≤ M k) ∧
      Summable (fun k : Wave => wWeight 2 k * M k)) := by
  have htent : ∀ j : ℕ, 1 ≤ j →
      Continuous (shellTent j) ∧
      (∀ t : ℝ, 0 ≤ shellTent j t ∧ shellTent j t ≤ 1) ∧
      ((1 - (1 / 2 : ℝ) ^ (j - 1) + (1 - (1 / 2 : ℝ) ^ j)) / 2 ∈ Set.Icc (0 : ℝ) 1) ∧
      shellTent j ((1 - (1 / 2 : ℝ) ^ (j - 1) + (1 - (1 / 2 : ℝ) ^ j)) / 2) = 1 ∧
      (∀ t : ℝ, (t ≤ 1 - (1 / 2 : ℝ) ^ (j - 1) ∨ 1 - (1 / 2 : ℝ) ^ j ≤ t) → shellTent j t = 0) := by
    intro j hj
    have hpow_le1 : (1 / 2 : ℝ) ^ (j - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    have hab : 1 - (1 / 2 : ℝ) ^ (j - 1) < 1 - (1 / 2 : ℝ) ^ j := by
      have hpow : (1 / 2 : ℝ) ^ j < (1 / 2 : ℝ) ^ (j - 1) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub, pow_succ]
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
        linarith
      linarith
    have hhalf : 0 < ((1 - (1 / 2 : ℝ) ^ j) - (1 - (1 / 2 : ℝ) ^ (j - 1))) / 2 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold shellTent
      exact continuous_const.max
        (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))
    · intro t
      unfold shellTent
      dsimp only
      refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
      have hnn : 0 ≤ |t - (1 - (1 / 2 : ℝ) ^ (j - 1) + (1 - (1 / 2 : ℝ) ^ j)) / 2| /
          ((1 - (1 / 2 : ℝ) ^ j - (1 - (1 / 2 : ℝ) ^ (j - 1))) / 2) :=
        div_nonneg (abs_nonneg _) hhalf.le
      linarith
    · rw [Set.mem_Icc]
      constructor <;> linarith
    · unfold shellTent
      simp
    · intro t ht
      unfold shellTent
      dsimp only
      apply max_eq_left
      have hge1 : 1 ≤ |t - (1 - (1 / 2 : ℝ) ^ (j - 1) + (1 - (1 / 2 : ℝ) ^ j)) / 2| /
          ((1 - (1 / 2 : ℝ) ^ j - (1 - (1 / 2 : ℝ) ^ (j - 1))) / 2) := by
        rw [one_le_div hhalf]
        rcases ht with hle | hge
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      linarith
  have hcNorm_traj : ∀ (t : ℝ) (k : Wave), k ≠ 0 →
      cNorm (h4DisjointBumpTraj t k) =
        shellTent (waveShell k) t / ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1)) := by
    intro t k hk
    have hj1 : 1 ≤ waveShell k := by
      have hne : waveShell k ≠ 0 := mt (waveShell_eq_zero_iff k).mp hk
      omega
    have htent_nn : 0 ≤ shellTent (waveShell k) t := (htent (waveShell k) hj1).2.1 t |>.1
    have hval_nn : 0 ≤ shellTent (waveShell k) t /
        ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1)) := by positivity
    unfold cNorm h4DisjointBumpTraj
    simp only [hk, ↓reduceIte, Fin.sum_univ_three]
    have h01 : (1 : Fin 3) ≠ 0 := by decide
    have h02 : (2 : Fin 3) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h02, Complex.normSq_zero, add_zero, Complex.normSq_ofReal]
    rw [← sq, Real.sqrt_sq hval_nn]
  have hdisj : ∀ j1 j2 : ℕ, 1 ≤ j1 → 1 ≤ j2 → j1 ≠ j2 → ∀ t : ℝ,
      shellTent j1 t = 0 ∨ shellTent j2 t = 0 := by
    intro j1 j2 hj1 hj2 hne t
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : j1 ≤ j2 - 1 := by omega
      have hpow : (1 / 2 : ℝ) ^ (j2 - 1) ≤ (1 / 2 : ℝ) ^ j1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      by_cases ht : t ≤ 1 - (1 / 2 : ℝ) ^ (j2 - 1)
      · exact Or.inr ((htent j2 hj2).2.2.2.2 t (Or.inl ht))
      · push Not at ht
        exact Or.inl ((htent j1 hj1).2.2.2.2 t (Or.inr (by linarith)))
    · have hle : j2 ≤ j1 - 1 := by omega
      have hpow : (1 / 2 : ℝ) ^ (j1 - 1) ≤ (1 / 2 : ℝ) ^ j2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      by_cases ht : t ≤ 1 - (1 / 2 : ℝ) ^ (j1 - 1)
      · exact Or.inl ((htent j1 hj1).2.2.2.2 t (Or.inl ht))
      · push Not at ht
        exact Or.inr ((htent j2 hj2).2.2.2.2 t (Or.inr (by linarith)))
  have hshell_bd : ∀ j : ℕ, 1 ≤ j → ∀ t : ℝ,
      (∑ k ∈ (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(j : ℤ)) (j : ℤ))).filter
          (fun k : Wave => waveShell k = j),
        (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2) ≤
      81 * (2 * Real.pi) ^ 8 * 26 / ((Nat.log 2 j : ℝ) + 1) ^ 2 := by
    intro j hj t
    let S := (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(j : ℤ)) (j : ℤ))).filter
      (fun k : Wave => waveShell k = j)
    have hjp : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hmp : (0 : ℝ) < (Nat.log 2 j : ℝ) + 1 := by positivity
    have hterm : ∀ k ∈ S,
        (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2 ≤
          81 * (2 * Real.pi) ^ 8 * (j : ℝ) ^ 8 *
            (1 / ((j : ℝ) ^ 5 * ((Nat.log 2 j : ℝ) + 1))) ^ 2 := by
      intro k hk
      have hmj : waveShell k = j := (Finset.mem_filter.mp hk).2
      have hk0 : k ≠ 0 := fun h => by rw [(waveShell_eq_zero_iff k).mpr h] at hmj; omega
      have hqsq : qNormSq k ≤ 3 * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2 := by
        unfold qNormSq qVec
        rw [Fin.sum_univ_three]
        have hcoord : ∀ i : Fin 3, ((k i : ℝ)) ^ 2 ≤ (j : ℝ) ^ 2 := by
          intro i
          have hi : Int.natAbs (k i) ≤ j := by
            rw [← hmj]
            fin_cases i
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          have habs : |(k i : ℝ)| ≤ (j : ℝ) := by
            have : ((Int.natAbs (k i) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi
            rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at this
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at this
        have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
        nlinarith [sq_nonneg (2 * Real.pi)]
      have hq8 : (qNorm k) ^ 8 ≤ 81 * (2 * Real.pi) ^ 8 * (j : ℝ) ^ 8 := by
        have hsq_eq : (qNorm k) ^ 2 = qNormSq k := by
          unfold qNorm; exact Real.sq_sqrt (qNormSq_nonneg k)
        have hpow4 : (qNormSq k) ^ 4 ≤ (3 * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2) ^ 4 :=
          pow_le_pow_left₀ (qNormSq_nonneg k) hqsq 4
        have hlhs : (qNorm k) ^ 8 = (qNormSq k) ^ 4 := by
          calc (qNorm k) ^ 8 = ((qNorm k) ^ 2) ^ 4 := by ring
            _ = (qNormSq k) ^ 4 := by rw [hsq_eq]
        have hrhs : (3 * (2 * Real.pi) ^ 2 * (j : ℝ) ^ 2) ^ 4 =
            81 * (2 * Real.pi) ^ 8 * (j : ℝ) ^ 8 := by ring
        linarith
      have hc_le : cNorm (h4DisjointBumpTraj t k) ≤ 1 / ((j : ℝ) ^ 5 * ((Nat.log 2 j : ℝ) + 1)) := by
        rw [hcNorm_traj t k hk0, hmj]
        exact div_le_div_of_nonneg_right ((htent j hj).2.1 t).2 (by positivity)
      have hc2 : (cNorm (h4DisjointBumpTraj t k)) ^ 2 ≤
          (1 / ((j : ℝ) ^ 5 * ((Nat.log 2 j : ℝ) + 1))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hc_le 2
      exact mul_le_mul hq8 hc2 (sq_nonneg _) (by positivity)
    calc (∑ k ∈ S, (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2)
        ≤ ∑ _k ∈ S, 81 * (2 * Real.pi) ^ 8 * (j : ℝ) ^ 8 *
            (1 / ((j : ℝ) ^ 5 * ((Nat.log 2 j : ℝ) + 1))) ^ 2 := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (81 * (2 * Real.pi) ^ 8 * (j : ℝ) ^ 8 *
            (1 / ((j : ℝ) ^ 5 * ((Nat.log 2 j : ℝ) + 1))) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ = 81 * (2 * Real.pi) ^ 8 *
            ((24 + 2 / (j : ℝ) ^ 2) / ((Nat.log 2 j : ℝ) + 1) ^ 2) := by
          have hcard : (S.card : ℝ) = 24 * (j : ℝ) ^ 2 + 2 := by
            exact_mod_cast shellFinset_card_eq j hj
          rw [hcard]
          field_simp [hjp.ne', hmp.ne']
      _ ≤ 81 * (2 * Real.pi) ^ 8 * 26 / ((Nat.log 2 j : ℝ) + 1) ^ 2 := by
          have h2 : 2 / (j : ℝ) ^ 2 ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          have hdiv : (24 + 2 / (j : ℝ) ^ 2) / ((Nat.log 2 j : ℝ) + 1) ^ 2 ≤
              26 / ((Nat.log 2 j : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 81 * (2 * Real.pi) ^ 8)
          rw [mul_div_assoc]
          exact hmul
  refine ⟨htent, hdisj, hshell_bd, ?_, ?_⟩
  · -- Full `C([0, 1]; H^4)` continuity of `h4DisjointBumpTraj` at every `t₀ ∈ [0, 1]` (including `t₀ = 1`):
    intro t₀ ht₀
    have hcNorm_diff : ∀ (t : ℝ) (k : Wave),
        cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj t₀ k i) =
          if k = 0 then 0 else
            |shellTent (waveShell k) t - shellTent (waveShell k) t₀| /
              ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1)) := by
      intro t k
      by_cases hk0 : k = 0
      · subst hk0
        simp [h4DisjointBumpTraj, cNorm]
      · simp only [hk0, ↓reduceIte]
        have hj1 : 1 ≤ waveShell k := by
          have hne : waveShell k ≠ 0 := mt (waveShell_eq_zero_iff k).mp hk0
          omega
        have hden_pos : 0 < (waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1) := by
          have : (0 : ℝ) < (waveShell k : ℝ) := by exact_mod_cast hj1
          positivity
        unfold cNorm h4DisjointBumpTraj
        simp only [hk0, ↓reduceIte, Fin.sum_univ_three]
        have h01 : (1 : Fin 3) ≠ 0 := by decide
        have h02 : (2 : Fin 3) ≠ 0 := by decide
        simp only [↓reduceIte, h01, h02, sub_self, Complex.normSq_zero, add_zero]
        have hsub : ((shellTent (waveShell k) t /
              ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1)) : ℝ) : ℂ) -
            ((shellTent (waveShell k) t₀ /
              ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1)) : ℝ) : ℂ) =
            (((shellTent (waveShell k) t - shellTent (waveShell k) t₀) /
              ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub, Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs, abs_div,
          abs_of_pos hden_pos]
    by_cases ht1 : t₀ < 1
    · -- Case 1: `t₀ < 1`. Pick `J` with `t₀ < 1 - (1/2)^J`; on `(-∞, 1 - (1/2)^J)`,
      -- every mode with `waveShell k > J` vanishes identically at both `t` and `t₀`.
      have hgap : 0 < 1 - t₀ := by linarith
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, (1 / 2 : ℝ) ^ J < 1 - t₀ := by
        have htend : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp htend (1 - t₀) hgap)
        refine ⟨J, ?_⟩
        have h := hJ J le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h
      let B : Finset Wave := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(J : ℤ)) (J : ℤ))
      have hzero_out : ∀ t : ℝ, t < 1 - (1 / 2 : ℝ) ^ J → ∀ k : Wave, k ∉ B →
          (qNorm k) ^ 8 * (cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj t₀ k i)) ^ 2 = 0 := by
        intro t ht_lt k hkB
        have hgt : J < waveShell k := by
          by_contra hle
          push Not at hle
          apply hkB
          simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
          intro i
          have hi : Int.natAbs (k i) ≤ J := by
            refine le_trans ?_ hle
            fin_cases i
            · exact le_max_left _ _
            · exact le_trans (le_max_left _ _) (le_max_right _ _)
            · exact le_trans (le_max_right _ _) (le_max_right _ _)
          have habs : |k i| ≤ (J : ℤ) := by
            have : (Int.natAbs (k i) : ℤ) ≤ (J : ℤ) := by exact_mod_cast hi
            rwa [Int.natCast_natAbs] at this
          exact abs_le.mp habs
        have hj1 : 1 ≤ waveShell k := by omega
        have hpow_le : (1 / 2 : ℝ) ^ (waveShell k - 1) ≤ (1 / 2 : ℝ) ^ J :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hzt : shellTent (waveShell k) t = 0 :=
          (htent (waveShell k) hj1).2.2.2.2 t (Or.inl (by linarith))
        have hzt0 : shellTent (waveShell k) t₀ = 0 :=
          (htent (waveShell k) hj1).2.2.2.2 t₀ (Or.inl (by linarith))
        rw [hcNorm_diff]
        split_ifs <;> simp [hzt, hzt0]
      have hfin_cont : Continuous (fun t : ℝ => ∑ k ∈ B,
          (qNorm k) ^ 8 * (cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj t₀ k i)) ^ 2) := by
        refine continuous_finsetSum B fun k _ => ?_
        have hfun : (fun t : ℝ => (qNorm k) ^ 8 *
            (cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj t₀ k i)) ^ 2) =
            (fun t : ℝ => (qNorm k) ^ 8 *
              (if k = 0 then (0 : ℝ) else
                |shellTent (waveShell k) t - shellTent (waveShell k) t₀| /
                  ((waveShell k : ℝ) ^ 5 * ((Nat.log 2 (waveShell k) : ℝ) + 1))) ^ 2) := by
          ext t; rw [hcNorm_diff]
        rw [hfun]
        by_cases hk0 : k = 0
        · simp [hk0]; exact continuous_const
        · simp only [hk0, ↓reduceIte]
          have hj1 : 1 ≤ waveShell k := by
            have hne : waveShell k ≠ 0 := mt (waveShell_eq_zero_iff k).mp hk0
            omega
          exact continuous_const.mul
            ((((((htent (waveShell k) hj1).1.sub continuous_const).abs).div_const _)).pow 2)
      have hfin_at : (∑ k ∈ B,
          (qNorm k) ^ 8 * (cNorm (fun i => h4DisjointBumpTraj t₀ k i - h4DisjointBumpTraj t₀ k i)) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hcNorm_diff]; split_ifs <;> simp
      have htend_fin : Filter.Tendsto (fun t : ℝ => ∑ k ∈ B,
          (qNorm k) ^ 8 * (cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj t₀ k i)) ^ 2)
          (nhdsWithin t₀ (Set.Icc (0 : ℝ) 1)) (nhds 0) := by
        rw [← hfin_at]
        exact (hfin_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      refine htend_fin.congr' ?_
      have hmem_nhds : Set.Iio (1 - (1 / 2 : ℝ) ^ J) ∈ nhdsWithin t₀ (Set.Icc (0 : ℝ) 1) :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show t₀ < 1 - (1 / 2 : ℝ) ^ J by linarith))
      filter_upwards [hmem_nhds] with t ht
      exact (tsum_eq_sum fun k hk => hzero_out t ht k hk).symm
    · -- Case 2: `t₀ = 1`. Every tent vanishes at `t₀ = 1`; for `t ∈ (1 - (1/2)^N, 1]` at most one
      -- shell `j > N` is active and its `H^4` norm is `<= C / (Nat.log 2 j + 1)^2 < ε`.
      have ht0_eq : t₀ = 1 := le_antisymm ht₀.2 (not_lt.mp ht1)
      subst ht0_eq
      have htent_at_1 : ∀ j : ℕ, 1 ≤ j → shellTent j 1 = 0 := by
        intro j hj
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
        exact (htent j hj).2.2.2.2 1 (Or.inr (by linarith))
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      set C : ℝ := 81 * (2 * Real.pi) ^ 8 * 26
      have hC_pos : 0 < C := by positivity
      obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt (C / ε))
      set N : ℕ := 2 ^ K
      have hN_pos : 1 ≤ N := Nat.one_le_two_pow
      refine ⟨(1 / 2 : ℝ) ^ N, by positivity, ?_⟩
      intro t ht_icc hdist
      have ht_gt : 1 - (1 / 2 : ℝ) ^ N < t := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht_icc.2])] at hdist
        linarith
      -- Rewrite `diff` at `t₀ = 1` as `h4DisjointBumpTraj t` directly:
      have hterm_eq : ∀ k : Wave,
          (qNorm k) ^ 8 * (cNorm (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj 1 k i)) ^ 2 =
            (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2 := by
        intro k
        by_cases hk0 : k = 0
        · subst hk0; simp [h4DisjointBumpTraj, cNorm]
        · have hj1 : 1 ≤ waveShell k := by
            have hne : waveShell k ≠ 0 := mt (waveShell_eq_zero_iff k).mp hk0
            omega
          have h1z : h4DisjointBumpTraj 1 k = 0 := by
            ext i; simp [h4DisjointBumpTraj, hk0, htent_at_1 (waveShell k) hj1]
          have hfun : (fun i => h4DisjointBumpTraj t k i - h4DisjointBumpTraj 1 k i) =
              h4DisjointBumpTraj t k := by
            ext i; rw [h1z]; simp
          rw [hfun]
      simp_rw [hterm_eq]
      by_cases hact : ∃ j : ℕ, 1 ≤ j ∧ shellTent j t ≠ 0
      · obtain ⟨j, hj1, hj_ne⟩ := hact
        have hj_gt : N < j := by
          by_contra hle
          push Not at hle
          have hpow : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ j :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
          exact hj_ne ((htent j hj1).2.2.2.2 t (Or.inr (by linarith)))
        let S := (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(j : ℤ)) (j : ℤ))).filter
          (fun k : Wave => waveShell k = j)
        have hzero_out : ∀ k : Wave, k ∉ S → (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2 = 0 := by
          intro k hkS
          by_cases hk0 : k = 0
          · subst hk0; simp [h4DisjointBumpTraj, cNorm]
          · have hk1 : 1 ≤ waveShell k := by
              have hne : waveShell k ≠ 0 := mt (waveShell_eq_zero_iff k).mp hk0
              omega
            have hne_j : waveShell k ≠ j := by
              intro heq
              apply hkS
              rw [Finset.mem_filter]
              refine ⟨?_, heq⟩
              simp only [Fintype.mem_piFinset, Finset.mem_Icc]
              intro i
              have hi : Int.natAbs (k i) ≤ j := by
                rw [← heq]
                fin_cases i
                · exact le_max_left _ _
                · exact le_trans (le_max_left _ _) (le_max_right _ _)
                · exact le_trans (le_max_right _ _) (le_max_right _ _)
              have habs : |k i| ≤ (j : ℤ) := by
                have : (Int.natAbs (k i) : ℤ) ≤ (j : ℤ) := by exact_mod_cast hi
                rwa [Int.natCast_natAbs] at this
              exact abs_le.mp habs
            have hzk : shellTent (waveShell k) t = 0 :=
              (hdisj (waveShell k) j hk1 hj1 hne_j t).resolve_right hj_ne
            rw [hcNorm_traj t k hk0, hzk]; simp
        have hsum_nn : 0 ≤ ∑ b ∈ S, (qNorm b) ^ 8 * (cNorm (h4DisjointBumpTraj t b)) ^ 2 :=
          Finset.sum_nonneg fun b _ => mul_nonneg (pow_nonneg (by unfold qNorm; exact Real.sqrt_nonneg _) _) (sq_nonneg _)
        rw [tsum_eq_sum hzero_out, Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
        have hle_j : (∑ k ∈ S, (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2) ≤
            C / ((Nat.log 2 j : ℝ) + 1) ^ 2 := hshell_bd j hj1 t
        have hlog_ge : K ≤ Nat.log 2 j := by
          have hpow_le : 2 ^ K ≤ j := by omega
          exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow_le
        have hlog_r : (K : ℝ) ≤ (Nat.log 2 j : ℝ) := by exact_mod_cast hlog_ge
        have hK_lt : Real.sqrt (C / ε) < (Nat.log 2 j : ℝ) + 1 := by linarith
        have hsq_gt : C / ε < ((Nat.log 2 j : ℝ) + 1) ^ 2 := by
          have h1 := pow_lt_pow_left₀ hK_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt (div_nonneg hC_pos.le hε.le)] at h1
        have hdiv_lt : C / ((Nat.log 2 j : ℝ) + 1) ^ 2 < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hε).mp hsq_gt
          linarith
        linarith
      · -- No shell active at `t`, so every mode is `0`.
        push Not at hact
        have hall0 : ∀ k : Wave, (qNorm k) ^ 8 * (cNorm (h4DisjointBumpTraj t k)) ^ 2 = 0 := by
          intro k
          by_cases hk0 : k = 0
          · subst hk0; simp [h4DisjointBumpTraj, cNorm]
          · have hk1 : 1 ≤ waveShell k := by
              have hne : waveShell k ≠ 0 := mt (waveShell_eq_zero_iff k).mp hk0
              omega
            rw [hcNorm_traj t k hk0, hact (waveShell k) hk1]; simp
        simp [hall0, hε]
  · -- Refutation of existence of a time-uniform modewise `A_2` Weierstrass majorant:
    rintro ⟨M, hM_bd, hM_sum⟩
    have hM_nn : ∀ k : Wave, 0 ≤ wWeight 2 k * M k := by
      intro k
      have h0 : 0 ≤ M k := le_trans (Real.sqrt_nonneg _) (hM_bd 0 (by norm_num) k)
      exact mul_nonneg (le_of_lt (wWeight_pos 2 k)) h0
    have hharm : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ n), (1 : ℝ) / ((m : ℝ) + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, mul_two, Finset.sum_range_add]
        have htail : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range (2 ^ r), (1 : ℝ) / (((2 ^ r + m : ℕ) : ℝ) + 1) := by
          have hterm : ∀ m ∈ Finset.range (2 ^ r),
              (1 : ℝ) / (2 * ((2 ^ r : ℕ) : ℝ)) ≤ (1 : ℝ) / (((2 ^ r + m : ℕ) : ℝ) + 1) := by
            intro m hm
            have hmlt : m < 2 ^ r := Finset.mem_range.mp hm
            have hle : ((2 ^ r + m : ℕ) : ℝ) + 1 ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by
              have : 2 ^ r + m + 1 ≤ 2 * 2 ^ r := by omega
              exact_mod_cast this
            exact one_div_le_one_div_of_le (by positivity) hle
          have hs := Finset.sum_le_sum hterm
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
          have h2rp : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos r
          have hcancel : ((2 ^ r : ℕ) : ℝ) * (1 / (2 * ((2 ^ r : ℕ) : ℝ))) = 1 / 2 := by
            field_simp [h2rp.ne']
          linarith
        push_cast at htail ⊢
        linarith
    -- For every `n : ℕ`, summing `wWeight 2 k * M k` over shells `1 <= j < 2^(2^n)` gives
    -- `>= 12 * (1 + n / 2)`, contradicting `tsum < infinity`:
    have hlower : ∀ n : ℕ, 12 * (1 + (n : ℝ) / 2) ≤ ∑' k : Wave, wWeight 2 k * M k := by
      intro n
      let sh : ℕ → Finset Wave := fun j =>
        (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(j : ℤ)) (j : ℤ))).filter
          (fun k : Wave => waveShell k = j)
      let block : ℕ → Finset Wave := fun m => (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))).biUnion sh
      let S : Finset Wave := (Finset.range (2 ^ n)).biUnion block
      have hdisj_sh : ∀ m : ℕ,
          ((Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))) : Set ℕ).PairwiseDisjoint sh := by
        intro m j1 _ j2 _ hne
        change Disjoint (sh j1) (sh j2)
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 : waveShell k = j1 := (Finset.mem_filter.mp hk1).2
        have h2 : waveShell k = j2 := (Finset.mem_filter.mp hk2).2
        exact hne (h1.symm.trans h2)
      have hdisj_blk : ((Finset.range (2 ^ n)) : Set ℕ).PairwiseDisjoint block := by
        intro m1 _ m2 _ hne
        change Disjoint (block m1) (block m2)
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_biUnion.mp hk1 with ⟨j1, hj1, hkj1⟩
        rcases Finset.mem_biUnion.mp hk2 with ⟨j2, hj2, hkj2⟩
        have heqj : j1 = j2 := (Finset.mem_filter.mp hkj1).2.symm.trans (Finset.mem_filter.mp hkj2).2
        subst heqj
        have hlog1 : Nat.log 2 j1 = m1 :=
          Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hj1).1 (Finset.mem_Ico.mp hj1).2
        have hlog2 : Nat.log 2 j1 = m2 :=
          Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hj2).1 (Finset.mem_Ico.mp hj2).2
        exact hne (hlog1.symm.trans hlog2)
      have hsum_S : (∑ k ∈ S, wWeight 2 k * M k) =
          ∑ m ∈ Finset.range (2 ^ n), ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
            ∑ k ∈ sh j, wWeight 2 k * M k := by
        rw [Finset.sum_biUnion hdisj_blk]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_biUnion (hdisj_sh m)
      have hsh_lb : ∀ m : ℕ, ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
          (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) ≤
            ∑ k ∈ sh j, wWeight 2 k * M k := by
        intro m j hj
        have hj1 : 1 ≤ j := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hj).1
        have hlog : Nat.log 2 j = m :=
          Nat.log_eq_of_pow_le_of_lt_pow (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
        have hterm : ∀ k ∈ sh j,
            (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) ≤ wWeight 2 k * M k := by
          intro k hk
          have hmj : waveShell k = j := (Finset.mem_filter.mp hk).2
          have hk0 : k ≠ 0 := fun h => by rw [(waveShell_eq_zero_iff k).mpr h] at hmj; omega
          have hmid_mem := (htent j hj1).2.2.1
          have hmid_peak := (htent j hj1).2.2.2.1
          have hMk : 1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1)) ≤ M k := by
            have h1 := hM_bd _ hmid_mem k
            rw [hcNorm_traj _ k hk0, hmj, hmid_peak, hlog] at h1
            exact h1
          have hw2 : (j : ℝ) ^ 2 ≤ wWeight 2 k := by
            have hq : (j : ℝ) * (2 * Real.pi) ≤ qNorm k := by
              rw [← hmj]; exact wave_maxCoord_le_qNorm k
            have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
            have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
            have hqj : (j : ℝ) ≤ qNorm k := by nlinarith
            have hq1 : 1 ≤ qNorm k := le_trans hj_ge1 hqj
            have hw : wWeight 2 k = (qNorm k) ^ 2 := by unfold wWeight; rw [max_eq_right hq1]
            rw [hw]
            exact pow_le_pow_left₀ (by positivity) hqj 2
          exact mul_le_mul hw2 hMk (by positivity) (le_of_lt (wWeight_pos 2 k))
        have hs := Finset.sum_le_sum hterm
        rw [Finset.sum_const, nsmul_eq_mul] at hs
        have hcard : ((sh j).card : ℝ) = 24 * (j : ℝ) ^ 2 + 2 := by
          exact_mod_cast shellFinset_card_eq j hj1
        rw [hcard] at hs
        linarith
      have hblk_lb : ∀ m : ℕ,
          12 / ((m : ℝ) + 1) ≤
            ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ∑ k ∈ sh j, wWeight 2 k * M k := by
        intro m
        have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2mp : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos m
        have hterm : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
            12 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
              (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) := by
          intro j hj
          have hj_lo : (1 : ℝ) ≤ (j : ℝ) := by
            exact_mod_cast (le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hj).1)
          have hjp : (0 : ℝ) < (j : ℝ) := by linarith
          have hj_hi : (j : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by
            have hlt : j < 2 ^ (m + 1) := (Finset.mem_Ico.mp hj).2
            have hnat : j ≤ 2 * 2 ^ m := by rw [pow_succ, mul_two] at hlt; omega
            exact_mod_cast hnat
          have hrew : (24 * (j : ℝ) ^ 2 + 2) * (j : ℝ) ^ 2 * (1 / ((j : ℝ) ^ 5 * ((m : ℝ) + 1))) =
              (24 + 2 / (j : ℝ) ^ 2) / ((j : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hjp.ne', hmp.ne']
          rw [hrew]
          have h1 : 24 / (2 * ((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
              24 / ((j : ℝ) * ((m : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          have h2 : 24 / ((j : ℝ) * ((m : ℝ) + 1)) ≤
              (24 + 2 / (j : ℝ) ^ 2) / ((j : ℝ) * ((m : ℝ) + 1)) :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 2 / (j : ℝ) ^ 2 by positivity])
              (by positivity)
          have h3 : 12 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1)) =
              24 / (2 * ((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [h2mp.ne', hmp.ne']; ring
          linarith
        have hstep1 : ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
            12 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1)) ≤
            ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ∑ k ∈ sh j, wWeight 2 k * M k :=
          Finset.sum_le_sum fun j hj => le_trans (hterm j hj) (hsh_lb m j hj)
        rw [Finset.sum_const, Nat.card_Ico,
          show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ, mul_two, Nat.add_sub_cancel],
          nsmul_eq_mul] at hstep1
        have hcancel : ((2 ^ m : ℕ) : ℝ) * (12 / (((2 ^ m : ℕ) : ℝ) * ((m : ℝ) + 1))) =
            12 / ((m : ℝ) + 1) := by field_simp [h2mp.ne', hmp.ne']
        linarith
      have hfin : 12 * (1 + (n : ℝ) / 2) ≤ ∑ k ∈ S, wWeight 2 k * M k := by
        rw [hsum_S]
        have hmul := mul_le_mul_of_nonneg_left (hharm n) (by norm_num : (0 : ℝ) ≤ 12)
        have hrew : 12 * ∑ m ∈ Finset.range (2 ^ n), (1 : ℝ) / ((m : ℝ) + 1) =
            ∑ m ∈ Finset.range (2 ^ n), (12 : ℝ) / ((m : ℝ) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        have hsum_blk : ∑ m ∈ Finset.range (2 ^ n), (12 : ℝ) / ((m : ℝ) + 1) ≤
            ∑ m ∈ Finset.range (2 ^ n),
              ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ∑ k ∈ sh j, wWeight 2 k * M k :=
          Finset.sum_le_sum fun m _ => hblk_lb m
        linarith
      exact le_trans hfin (hM_sum.sum_le_tsum S (fun k _ => hM_nn k))
    obtain ⟨n, hn⟩ := exists_nat_gt (∑' k : Wave, wWeight 2 k * M k)
    have hcontra := hlower n
    linarith

/-- Refutation H2c (`H_1`-vs-`H_2` Single-Mode Spectral Weight Gap):
For the single-mode streak spectral weights with wavenumber `q * N` and amplitude `eps / (q * N)`
(`eps > 0, q > 0, N >= 1`), the squared `H^1` spectral weight
`(q * N)^2 * (eps / (q * N))^2 / 2 = eps^2 / 2` is constant in `N`, while the squared `H^2`
spectral weight `(q * N)^4 * (eps / (q * N))^2 / 2 = (q * N)^2 * eps^2 / 2` exceeds any bound `B`
for large `N`. -/
theorem h1_vs_h2_streak_refutation {eps q B : ℝ} (heps : 0 < eps) (hq : 0 < q) :
    (∀ N : ℕ, 1 ≤ N →
      (q * (N : ℝ)) ^ 2 * (eps / (q * (N : ℝ))) ^ 2 / 2 = eps ^ 2 / 2 ∧
      (q * (N : ℝ)) ^ 4 * (eps / (q * (N : ℝ))) ^ 2 / 2 = (q * (N : ℝ)) ^ 2 * eps ^ 2 / 2) ∧
    (∃ N : ℕ, 1 ≤ N ∧ B < (q * (N : ℝ)) ^ 2 * eps ^ 2 / 2) := by
  constructor
  · intro N hN
    have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    constructor <;> field_simp [hq.ne', hNp.ne']
  · obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (Real.sqrt (max (2 * B / (q ^ 2 * eps ^ 2)) 0)))
    refine ⟨N, ?_, ?_⟩
    · have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
    · have hrt : Real.sqrt (max (2 * B / (q ^ 2 * eps ^ 2)) 0) < (N : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hN
      have hsq : max (2 * B / (q ^ 2 * eps ^ 2)) 0 < (N : ℝ) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hrt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (le_max_right _ _)] at h1
      have hB : 2 * B / (q ^ 2 * eps ^ 2) < (N : ℝ) ^ 2 := lt_of_le_of_lt (le_max_left _ _) hsq
      rw [div_lt_iff₀ (by positivity)] at hB
      nlinarith

/-! ## H3: Propagator / Degree-`p` Ceilings vs. Nonlinear Tube, Rotating-Frame, & Beltrami Refutations -/

/-- Positive Bridge H3a (Propagator Condition Ceiling, Active-Shell Deviation Floor,
Regularity-Free 1D Directional Degree-`p` Scaling Ceiling, and Remainder-Controlled Local Tube Bound):
1. Uniform `m * w0^2 <= E0 <= M * w0^2`, `m * wT^2 <= ET`, and `ET <= exp(-2*gamma*T) * E0`
   implies `exp(gamma * T) * |wT| <= sqrt(M / m) * |w0|`.
2. Shell deviation `h ∈ [0, 1)` with `m = 1 - h, M = 1 + h` and `G <= sqrt((1 + h)/(1 - h))`
   forces `h >= (G^2 - 1) / (G^2 + 1)`.
3. Regularity-free 1D directional degree-`p` (`p > 0`) local Lyapunov ceiling: for `S, V : ℝ → ℝ`
   with `S(0) = 0`, `HasDerivAt (fun eps => S (eps * v)) Phi_v 0`, and for all small `eps > 0`
   `m * |S (eps * v)|^p <= V (S (eps * v))`, `V (eps * v) <= M * |eps * v|^p`, and
   `V (S (eps * v)) <= exp(-p * gamma * T) * V (eps * v)` (with NO smoothness assumption on `V`),
   `exp(gamma * T) * |Phi_v| <= (M / m)^(1/p) * |v|`.
4. Remainder-controlled local tube bound: if `|S_x - G * x| <= B * x^2`, `|S_x| <= A`,
   `x = r > 0`, and `B * r <= G / 2` (`G > 0`), then `r <= 2 * A / G`. -/
theorem propagator_deviation_degree_p_and_local_tube_ceilings :
    (∀ m M gamma T w0 wT E0 ET : ℝ, 0 < m → 0 < M →
      m * wT ^ 2 ≤ ET → E0 ≤ M * w0 ^ 2 → ET ≤ Real.exp (-2 * gamma * T) * E0 →
      Real.exp (gamma * T) * |wT| ≤ Real.sqrt (M / m) * |w0|) ∧
    (∀ h G : ℝ, 0 ≤ h → h < 1 → 0 ≤ G → G ≤ Real.sqrt ((1 + h) / (1 - h)) →
      (G ^ 2 - 1) / (G ^ 2 + 1) ≤ h) ∧
    (∀ (p m M gamma T v Phi_v : ℝ) (S V : ℝ → ℝ),
      0 < p → 0 < m → 0 < M → S 0 = 0 →
      HasDerivAt (fun eps : ℝ => S (eps * v)) Phi_v 0 →
      (∃ delta > 0, ∀ eps : ℝ, 0 < eps → eps < delta →
        m * |S (eps * v)| ^ p ≤ V (S (eps * v)) ∧
        V (eps * v) ≤ M * |eps * v| ^ p ∧
        V (S (eps * v)) ≤ Real.exp (-p * gamma * T) * V (eps * v)) →
      Real.exp (gamma * T) * |Phi_v| ≤ (M / m) ^ (1 / p) * |v|) ∧
    (∀ G B A r S_r : ℝ, 0 < G → 0 ≤ B → 0 < r →
      |S_r - G * r| ≤ B * r ^ 2 → |S_r| ≤ A → B * r ≤ G / 2 → r ≤ 2 * A / G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m M gamma T w0 wT E0 ET hm hM hwT hE0 hdec
    have hsq : (Real.exp (gamma * T) * |wT|) ^ 2 ≤ (Real.sqrt (M / m) * |w0|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt (div_nonneg hM.le hm.le)]
      have hexp : (Real.exp (gamma * T)) ^ 2 * Real.exp (-2 * gamma * T) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        have : gamma * T + gamma * T + -2 * gamma * T = 0 := by ring
        rw [this, Real.exp_zero]
      have h1 : m * wT ^ 2 ≤ Real.exp (-2 * gamma * T) * (M * w0 ^ 2) :=
        le_trans hwT (le_trans hdec (mul_le_mul_of_nonneg_left hE0 (Real.exp_pos _).le))
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.exp (gamma * T)))
      have h3 : (Real.exp (gamma * T)) ^ 2 * (Real.exp (-2 * gamma * T) * (M * w0 ^ 2)) =
          M * w0 ^ 2 := by
        calc (Real.exp (gamma * T)) ^ 2 * (Real.exp (-2 * gamma * T) * (M * w0 ^ 2))
            = ((Real.exp (gamma * T)) ^ 2 * Real.exp (-2 * gamma * T)) * (M * w0 ^ 2) := by ring
          _ = M * w0 ^ 2 := by rw [hexp, one_mul]
      rw [h3] at h2
      have hdiv := div_le_div_of_nonneg_right h2 hm.le
      have hlhs : ((Real.exp (gamma * T)) ^ 2 * (m * wT ^ 2)) / m =
          (Real.exp (gamma * T)) ^ 2 * wT ^ 2 := by field_simp [hm.ne']
      have hrhs : (M * w0 ^ 2) / m = (M / m) * w0 ^ 2 := by ring
      linarith
    have hnn1 : 0 ≤ Real.exp (gamma * T) * |wT| := by positivity
    have hnn2 : 0 ≤ Real.sqrt (M / m) * |w0| := by positivity
    nlinarith
  · intro h G hh0 hh1 hG0 hG
    have h1mh : 0 < 1 - h := by linarith
    have hsq : G ^ 2 ≤ (1 + h) / (1 - h) := by
      have h1 := pow_le_pow_left₀ hG0 hG 2
      rwa [Real.sq_sqrt (div_nonneg (by linarith) h1mh.le)] at h1
    rw [le_div_iff₀ h1mh] at hsq
    rw [div_le_iff₀ (by positivity : 0 < G ^ 2 + 1)]
    nlinarith
  · intro p m M gamma T v Phi_v S V hp hm hM hS0 hderiv hloc
    rcases hloc with ⟨delta, hdelta, hV⟩
    -- Along `eps > 0`, `|S(eps * v) / eps| <= exp(-gamma * T) * (M / m)^(1/p) * |v|`.
    have hratio : ∀ eps : ℝ, 0 < eps → eps < delta →
        |S (eps * v) / eps| ≤ Real.exp (-gamma * T) * (M / m) ^ (1 / p) * |v| := by
      intro eps heps0 heps_lt
      rcases hV eps heps0 heps_lt with ⟨hlo, hhi, hdec⟩
      have hchain : m * |S (eps * v)| ^ p ≤ Real.exp (-p * gamma * T) * (M * |eps * v| ^ p) :=
        le_trans hlo (le_trans hdec (mul_le_mul_of_nonneg_left hhi (Real.exp_pos _).le))
      have hdiv_m : |S (eps * v)| ^ p ≤ Real.exp (-p * gamma * T) * (M / m) * (eps ^ p * |v| ^ p) := by
        have h1 := div_le_div_of_nonneg_right hchain hm.le
        rw [abs_mul, abs_of_pos heps0, Real.mul_rpow heps0.le (abs_nonneg v)] at h1
        have hlhs : (m * |S (eps * v)| ^ p) / m = |S (eps * v)| ^ p := by field_simp [hm.ne']
        have hrhs : (Real.exp (-p * gamma * T) * (M * (eps ^ p * |v| ^ p))) / m =
            Real.exp (-p * gamma * T) * (M / m) * (eps ^ p * |v| ^ p) := by ring
        linarith
      have heps_p : 0 < eps ^ p := Real.rpow_pos_of_pos heps0 p
      have hquot_p : (|S (eps * v) / eps|) ^ p ≤
          Real.exp (-p * gamma * T) * (M / m) * |v| ^ p := by
        rw [abs_div, abs_of_pos heps0, Real.div_rpow (abs_nonneg _) heps0.le]
        rw [div_le_iff₀ heps_p]
        linarith
      have h1p : 0 ≤ 1 / p := by positivity
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hquot_p h1p
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
      have hrhs_eq :
          (Real.exp (-p * gamma * T) * (M / m) * |v| ^ p) ^ (1 / p) =
            Real.exp (-gamma * T) * (M / m) ^ (1 / p) * |v| := by
        rw [Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (div_nonneg hM.le hm.le))
              (Real.rpow_nonneg (abs_nonneg v) p),
            Real.mul_rpow (Real.exp_pos _).le (div_nonneg hM.le hm.le),
            ← Real.exp_mul, ← Real.rpow_mul (abs_nonneg v),
            mul_one_div_cancel hp.ne', Real.rpow_one]
        congr 2
        congr 1
        field_simp [hp.ne']
      linarith
    -- Pass to the limit `eps -> 0^+` using `HasDerivAt.tendsto_slope_zero_right`:
    have htend : Filter.Tendsto (fun eps : ℝ => |S (eps * v) / eps|) (nhdsWithin 0 (Set.Ioi 0))
        (nhds |Phi_v|) := by
      have hsl := hderiv.tendsto_slope_zero_right
      have hrew : (fun t : ℝ => t⁻¹ • (S ((0 + t) * v) - S (0 * v))) =
          fun eps => S (eps * v) / eps := by
        ext eps; simp [hS0, smul_eq_mul, div_eq_inv_mul]
      rw [hrew] at hsl
      exact hsl.abs
    have hev : ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |S (eps * v) / eps| ≤ Real.exp (-gamma * T) * (M / m) ^ (1 / p) * |v| := by
      filter_upwards [Ioo_mem_nhdsGT hdelta] with eps heps
      exact hratio eps heps.1 heps.2
    have hlim : |Phi_v| ≤ Real.exp (-gamma * T) * (M / m) ^ (1 / p) * |v| :=
      le_of_tendsto htend hev
    have hmul := mul_le_mul_of_nonneg_left hlim (Real.exp_pos (gamma * T)).le
    have hcancel : Real.exp (gamma * T) * (Real.exp (-gamma * T) * (M / m) ^ (1 / p) * |v|) =
        (M / m) ^ (1 / p) * |v| := by
      have h0 : gamma * T + -gamma * T = 0 := by ring
      calc Real.exp (gamma * T) * (Real.exp (-gamma * T) * (M / m) ^ (1 / p) * |v|)
          = (Real.exp (gamma * T) * Real.exp (-gamma * T)) * ((M / m) ^ (1 / p) * |v|) := by ring
        _ = (M / m) ^ (1 / p) * |v| := by rw [← Real.exp_add, h0, Real.exp_zero, one_mul]
    linarith
  · intro G B A r S_r hG _hB hr hrem hA hBr
    have h1 : G * r - |S_r| ≤ |S_r - G * r| := by
      have := abs_sub_abs_le_abs_sub (G * r) S_r
      rw [abs_of_pos (mul_pos hG hr), abs_sub_comm] at this
      linarith
    have h2 : G * r - A ≤ B * r ^ 2 := by linarith
    have h3 : B * r ^ 2 ≤ (G / 2) * r := by nlinarith
    have h4 : (G / 2) * r ≤ A := by linarith
    rw [le_div_iff₀ hG]
    linarith

/-- Refutation H3b (Exact Closed-Form `x' = x - x^3` Saturation Refutes Unrestricted Fixed-Tube Ceiling):
For every `|x0| <= 1` and `t >= 0`, `flow(t, x0) = exp(t) * x0 / sqrt(1 + (exp(2*t) - 1) * x0^2)`
satisfies `flow(0, x0) = x0`, `HasDerivAt (flow · x0) (flow t x0 - (flow t x0)^3) t`,
`HasDerivAt (fun x0 => flow t x0) (Real.exp t) 0` (exact linear propagator `exp(t)` at `x0 = 0`),
and `|flow t x0| <= 1` globally for ALL `t >= 0`, even though `exp(t)` is unbounded
(`∀ C, ∃ t >= 0, C < exp(t)`). -/
theorem nonlinear_saturation_refutes_unrestricted_tube_ceiling :
    let flow : ℝ → ℝ → ℝ := fun t x0 =>
      Real.exp t * x0 / Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2)
    (∀ x0 : ℝ, flow 0 x0 = x0) ∧
    (∀ x0 t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => flow s x0) (flow t x0 - (flow t x0) ^ 3) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun x0 => flow t x0) (Real.exp t) 0) ∧
    (∀ x0 t : ℝ, |x0| ≤ 1 → 0 ≤ t → |flow t x0| ≤ 1) ∧
    (∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ C < Real.exp t) := by
  intro flow
  refine ⟨fun x0 => by simp [flow], ?_, ?_, ?_, ?_⟩
  · intro x0 t ht
    have hexp_ge : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hd_pos : 0 < 1 + (Real.exp (2 * t) - 1) * x0 ^ 2 := by nlinarith [sq_nonneg x0]
    have hnum : HasDerivAt (fun s => Real.exp s * x0) (Real.exp t * x0) t :=
      (Real.hasDerivAt_exp t).mul_const x0
    have hinner : HasDerivAt (fun s => 1 + (Real.exp (2 * s) - 1) * x0 ^ 2)
        (2 * Real.exp (2 * t) * x0 ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have he : HasDerivAt (fun s => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
        have h := (Real.hasDerivAt_exp (2 * t)).comp t hlin
        simpa [Function.comp_def, mul_comm] using h
      have h1 := ((he.sub_const 1).mul_const (x0 ^ 2)).const_add 1
      convert h1 using 1
    have hden : HasDerivAt (fun s => Real.sqrt (1 + (Real.exp (2 * s) - 1) * x0 ^ 2))
        ((2 * Real.exp (2 * t) * x0 ^ 2) / (2 * Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2))) t := by
      simpa using hinner.sqrt hd_pos.ne'
    have hsq_pos : 0 < Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2) :=
      Real.sqrt_pos.mpr hd_pos
    have hq := hnum.div hden hsq_pos.ne'
    have hder :
        ((Real.exp t * x0) * Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2) -
          (Real.exp t * x0) *
            ((2 * Real.exp (2 * t) * x0 ^ 2) /
              (2 * Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2)))) /
          (Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2)) ^ 2 =
        flow t x0 - (flow t x0) ^ 3 := by
      dsimp [flow]
      set D : ℝ := 1 + (Real.exp (2 * t) - 1) * x0 ^ 2
      have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hd_pos.le
      have hE2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
        rw [show 2 * t = t + t by ring, Real.exp_add, sq]
      field_simp [hsq_pos.ne']
      rw [hE2]
      ring
    rw [← hder]
    exact hq
  · intro t _ht
    have hnum : HasDerivAt (fun x0 : ℝ => Real.exp t * x0) (Real.exp t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.exp t)
    have hsq0 : HasDerivAt (fun x0 : ℝ => x0 ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have hinner : HasDerivAt (fun x0 : ℝ => 1 + (Real.exp (2 * t) - 1) * x0 ^ 2) 0 0 := by
      simpa using (hsq0.const_mul (Real.exp (2 * t) - 1)).const_add 1
    have hden : HasDerivAt (fun x0 : ℝ => Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2)) 0 0 := by
      have h := hinner.sqrt (by norm_num)
      simpa using h
    have hq := hnum.div hden (by norm_num)
    simpa [flow, Pi.div_def] using hq
  · intro x0 t hx0 ht
    have hexp_ge : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hd_pos : 0 < 1 + (Real.exp (2 * t) - 1) * x0 ^ 2 := by nlinarith [sq_nonneg x0]
    have hx0_sq : x0 ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (abs_nonneg x0) hx0 2
      rwa [sq_abs, one_pow] at this
    dsimp [flow]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hd_pos), div_le_one (Real.sqrt_pos.mpr hd_pos)]
    have hsq : (|Real.exp t * x0|) ^ 2 ≤ (Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt hd_pos.le]
      have hE2 : Real.exp t ^ 2 = Real.exp (2 * t) := by
        rw [show 2 * t = t + t by ring, Real.exp_add, sq]
      rw [hE2]
      nlinarith
    have hnn1 : 0 ≤ |Real.exp t * x0| := abs_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (1 + (Real.exp (2 * t) - 1) * x0 ^ 2) := Real.sqrt_nonneg _
    nlinarith
  · intro C
    refine ⟨max 0 (Real.log (max C 0 + 1)), le_max_left _ _, ?_⟩
    have h1 : Real.log (max C 0 + 1) ≤ max 0 (Real.log (max C 0 + 1)) := le_max_right _ _
    have h2 : max C 0 + 1 = Real.exp (Real.log (max C 0 + 1)) :=
      (Real.exp_log (by positivity)).symm
    have h3 : Real.exp (Real.log (max C 0 + 1)) ≤ Real.exp (max 0 (Real.log (max C 0 + 1))) :=
      Real.exp_le_exp.mpr h1
    have h4 : C ≤ max C 0 := le_max_left _ _
    linarith

/-- Refutation H3c (2D Quadratic Energy-Conserving Global Ball Trapping Refutes Tube Ceiling):
For `x' = a * x - x * y`, `y' = x^2 - b * y` (`a > 0, b > 0`):
1. The quadratic nonlinearity is strictly energy-conserving: `x * (-x * y) + y * x^2 = 0`;
2. Shifting `z = y - (a + b)`, the shifted Lyapunov function `V(x, y) = x^2 + z^2` satisfies
   `x * (a * x - x * y) + (y - (a + b)) * (x^2 - b * y) = -b * x^2 - b * z^2 - b * (a + b) * z`,
   which is `<= 0` whenever `x^2 + z^2 >= (a + b)^2`;
3. For EVERY differentiable ODE trajectory `(x, y)` on `[0, T]` (`T >= 0`), the weighted
   Lyapunov excess `g(t) = exp(b * t) * (x(t)^2 + (y(t) - (a + b))^2 - (a + b)^2)` satisfies
   `g'(t) = -b * exp(b * t) * (x(t)^2 + y(t)^2) <= 0` unconditionally, yielding the explicit
   trajectory absorbing-ball bound
   `x(t)^2 + (y(t) - (a + b))^2 <= (a + b)^2 + exp(-b * t) * (x(0)^2 + (y(0) - (a + b))^2 - (a + b)^2)`
   and exact forward-invariance of the disk `x^2 + (y - (a + b))^2 <= (a + b)^2`. -/
theorem quadratic_energy_conserving_global_trapping_refutation
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ x y : ℝ, x * (-x * y) + y * x ^ 2 = 0) ∧
    (∀ x y : ℝ,
      let z := y - (a + b)
      x * (a * x - x * y) + z * (x ^ 2 - b * y) = -b * x ^ 2 - b * z ^ 2 - b * (a + b) * z) ∧
    (∀ x y : ℝ,
      let z := y - (a + b)
      (a + b) ^ 2 ≤ x ^ 2 + z ^ 2 →
      x * (a * x - x * y) + z * (x ^ 2 - b * y) ≤ 0) ∧
    (∀ (T : ℝ) (x y : ℝ → ℝ), 0 ≤ T →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (a * x t - x t * y t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y ((x t) ^ 2 - b * y t) t) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (x t) ^ 2 + (y t - (a + b)) ^ 2 ≤
          (a + b) ^ 2 +
            Real.exp (-b * t) * ((x 0) ^ 2 + (y 0 - (a + b)) ^ 2 - (a + b) ^ 2)) := by
  refine ⟨fun x y => by ring, fun x y => by dsimp only; ring, ?_, ?_⟩
  · intro x y z hge
    have hid : x * (a * x - x * y) + z * (x ^ 2 - b * y) =
        -b * (x ^ 2 + z ^ 2) - b * (a + b) * z := by dsimp [z]; ring
    rw [hid]
    have hab : 0 < a + b := by linarith
    have hz_le : -z ≤ Real.sqrt (x ^ 2 + z ^ 2) := by
      have h1 : (-z) ^ 2 ≤ x ^ 2 + z ^ 2 := by nlinarith [sq_nonneg x]
      have h2 : |(-z)| ≤ Real.sqrt (x ^ 2 + z ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
      exact le_trans (le_abs_self _) h2
    have hsqrt_ge : a + b ≤ Real.sqrt (x ^ 2 + z ^ 2) := by
      rw [← Real.sqrt_sq hab.le]; exact Real.sqrt_le_sqrt hge
    have hprod : (a + b) * (-z) ≤ x ^ 2 + z ^ 2 := by
      have h1 : (a + b) * (-z) ≤ Real.sqrt (x ^ 2 + z ^ 2) * Real.sqrt (x ^ 2 + z ^ 2) := by
        by_cases hz : 0 ≤ -z
        · exact mul_le_mul hsqrt_ge hz_le hz (Real.sqrt_nonneg _)
        · push Not at hz
          have : (a + b) * (-z) < 0 := mul_neg_of_pos_of_neg hab hz
          linarith [mul_self_nonneg (Real.sqrt (x ^ 2 + z ^ 2))]
      rwa [Real.mul_self_sqrt (by positivity)] at h1
    nlinarith
  · intro T x y hT hx hy t ht
    let g : ℝ → ℝ := fun s =>
      Real.exp (b * s) * ((x s) ^ 2 + (y s - (a + b)) ^ 2 - (a + b) ^ 2)
    have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt g (-b * Real.exp (b * s) * ((x s) ^ 2 + (y s) ^ 2)) s := by
      intro s hs
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (b * u)) (b * Real.exp (b * s)) s := by
        have hlin : HasDerivAt (fun u : ℝ => b * u) b s := by
          simpa using (hasDerivAt_id s).const_mul b
        have h := (Real.hasDerivAt_exp (b * s)).comp s hlin
        simpa [Function.comp_def, mul_comm] using h
      have hx2 : HasDerivAt (fun u => (x u) ^ 2) (2 * x s * (a * x s - x s * y s)) s := by
        have h := (hx s hs).pow 2
        simpa [Pi.pow_def, pow_one, mul_assoc] using h
      have hyz : HasDerivAt (fun u => (y u - (a + b)) ^ 2)
          (2 * (y s - (a + b)) * ((x s) ^ 2 - b * y s)) s := by
        have h := ((hy s hs).sub_const (a + b)).pow 2
        simpa [Pi.pow_def, pow_one, mul_assoc] using h
      have hV : HasDerivAt (fun u => (x u) ^ 2 + (y u - (a + b)) ^ 2 - (a + b) ^ 2)
          (2 * x s * (a * x s - x s * y s) + 2 * (y s - (a + b)) * ((x s) ^ 2 - b * y s)) s :=
        (hx2.add hyz).sub_const ((a + b) ^ 2)
      have hprod := hexp.mul hV
      have hder :
          b * Real.exp (b * s) * ((x s) ^ 2 + (y s - (a + b)) ^ 2 - (a + b) ^ 2) +
            Real.exp (b * s) *
              (2 * x s * (a * x s - x s * y s) + 2 * (y s - (a + b)) * ((x s) ^ 2 - b * y s)) =
          -b * Real.exp (b * s) * ((x s) ^ 2 + (y s) ^ 2) := by ring
      rw [← hder]
      exact hprod
    have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_deriv s (interior_subset hs)).hasDerivWithinAt)
        (fun s hs => by
          have : 0 ≤ b * Real.exp (b * s) * ((x s) ^ 2 + (y s) ^ 2) := by positivity
          linarith)
    have hle : g t ≤ g 0 := hg_anti ⟨le_refl 0, hT⟩ ht ht.1
    dsimp [g] at hle
    rw [mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-b * t)).le
    have hcancel : Real.exp (-b * t) *
        (Real.exp (b * t) * ((x t) ^ 2 + (y t - (a + b)) ^ 2 - (a + b) ^ 2)) =
        (x t) ^ 2 + (y t - (a + b)) ^ 2 - (a + b) ^ 2 := by
      have h0 : -b * t + b * t = 0 := by ring
      calc Real.exp (-b * t) *
              (Real.exp (b * t) * ((x t) ^ 2 + (y t - (a + b)) ^ 2 - (a + b) ^ 2))
          = (Real.exp (-b * t) * Real.exp (b * t)) *
              ((x t) ^ 2 + (y t - (a + b)) ^ 2 - (a + b) ^ 2) := by ring
        _ = (x t) ^ 2 + (y t - (a + b)) ^ 2 - (a + b) ^ 2 := by
            rw [← Real.exp_add, h0, Real.exp_zero, one_mul]
    linarith

/-- Refutation H3d (Frozen-vs-Rotating Frame Eigenvalue Trap):
`A0 = [[-1, 4], [0, -2]]` has characteristic polynomial `lam^2 + 3 * lam + 2 = (lam + 1)(lam + 2)`
(strictly stable eigenvalues `-1, -2`), yet adding the skew rotation `J = [[0, -1], [1, 0]]`
gives `A0 + J = [[-1, 3], [1, -2]]` with characteristic `lam^2 + 3 * lam - 1` and an explicit
strictly positive eigenvalue `lam_+ = (-3 + sqrt 13) / 2 > 0` with eigenvector `(3, (sqrt 13 - 1) / 2)`. -/
theorem frozen_vs_rotating_frame_instability_refutation :
    (∀ lam : ℝ, (lam - (-1)) * (lam - (-2)) - 4 * 0 = (lam + 1) * (lam + 2)) ∧
    (∀ lam : ℝ, (lam - (-1)) * (lam - (-2)) - 3 * 1 = lam ^ 2 + 3 * lam - 1) ∧
    (let lam_pos : ℝ := (-3 + Real.sqrt 13) / 2
     let v1 : ℝ := 3
     let v2 : ℝ := (Real.sqrt 13 - 1) / 2
     0 < lam_pos ∧
     (-1) * v1 + 3 * v2 = lam_pos * v1 ∧
     1 * v1 + (-2) * v2 = lam_pos * v2) := by
  refine ⟨fun lam => by ring, fun lam => by ring, ?_⟩
  dsimp only
  have h13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hgt : (3 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by linarith, by ring, ?_⟩
  nlinarith

private lemma integral_sin_two_pi : (∫ t in (0 : ℝ)..2 * Real.pi, Real.sin t) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -Real.cos t) (f' := Real.sin)
    (fun t _ => by simpa [Pi.neg_def] using (Real.hasDerivAt_cos t).neg)
    (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi))
  rw [h, Real.cos_two_pi, Real.cos_zero]
  ring

private lemma integral_cos_two_pi : (∫ t in (0 : ℝ)..2 * Real.pi, Real.cos t) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.sin) (f' := Real.cos)
    (fun t _ => Real.hasDerivAt_sin t)
    (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
  rw [h, Real.sin_two_pi, Real.sin_zero]
  ring

private lemma integral_sin_sq_two_pi : (∫ t in (0 : ℝ)..2 * Real.pi, (Real.sin t) ^ 2) = Real.pi := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t / 2 - Real.sin (2 * t) / 4) (f' := fun t => (Real.sin t) ^ 2)
    (fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have hlin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => Real.sin (2 * u) / 4) (Real.cos (2 * t) / 2) t := by
        have hc := ((Real.hasDerivAt_sin (2 * t)).comp t hlin).div_const (4 : ℝ)
        have hsimp : Real.cos (2 * t) * 2 / 4 = Real.cos (2 * t) / 2 := by ring
        simpa [Function.comp_def, hsimp] using hc
      have hsub := h1.sub h2
      have htrig : 1 / 2 - Real.cos (2 * t) / 2 = (Real.sin t) ^ 2 := by
        linarith [Real.cos_two_mul' t, Real.sin_sq_add_cos_sq t]
      rw [htrig] at hsub
      exact hsub)
    ((Real.continuous_sin.pow 2).intervalIntegrable 0 (2 * Real.pi))
  rw [h]
  have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi 4
  rw [h4pi, mul_zero, Real.sin_zero]
  ring

/-- Off-diagonal entry `(q / 2) * (cos theta - sin theta)` of the symmetric strain tensor
`S = (nabla V_q + nabla V_q^T) / 2` for the `1:1:1` ABC flow `V_q` at `q * x = q * y = q * z = theta`. -/
noncomputable def abcStrainOff (q theta : ℝ) : ℝ :=
  (q / 2) * (Real.cos theta - Real.sin theta)

/-- Refutation H3e (Iterated-Integral Beltrami Cross-Projection `1/4 != 0`, Genuine ABC Strain
Tensor Witness `||S||_op >= sqrt(2) * q`, and Exact `O_24` `K = 13` Character Table):
1. For the `1:1:1` ABC flow `V = (sin z + cos y, sin x + cos z, sin y + cos x)`, solenoidal mode
   `F = (0, -sin z * cos x, 0)`, and Beltrami mode `C = (0, sin x, cos x)`, proves the exact
   partial derivatives (`HasDerivAt`) forming `V . nabla F + F . nabla V` and evaluates the
   genuine 3D iterated `intervalIntegral` over `[0, 2*pi]^3`:
   `(1 / (2*pi)^3) * ∫_0^{2*pi} ∫_0^{2*pi} ∫_0^{2*pi} ((V . nabla F + F . nabla V) . C) = 1/4 != 0`.
2. Derives the symmetric strain tensor `S` of `V_q(x, y, z) = (sin(q z) + cos(q y), sin(q x) + cos(q z),
   sin(q y) + cos(q x))` via `HasDerivAt`, evaluates it at `q * x = q * y = q * z = 3 * pi / 4`
   where `S_12 = S_13 = S_23 = abcStrainOff q (3*pi/4) = -q / sqrt 2`, and proves the exact 3x3
   characteristic polynomial `(lam - q / sqrt 2)^2 * (lam + 2 * q / sqrt 2)` and eigenvector
   `(1, 1, 1)` giving `||S (1,1,1)||^2 = 2 * q^2 * ||(1,1,1)||^2` (`||S||_op >= sqrt(2) * q`).
3. Verifies all 5 `O_24` character-table orthogonality relations and dimension sum from the
   spherical `K = 13` class character vector `(18340, -14, 4, 0, -36)` (independently computed
   from the 3D integer lattice `0 < |k|^2 <= 169` in the Rust companion test), yielding exact
   irrep multiplicities `(A_1, A_2, E, T_1, T_2) = (751, 769, 1534, 2301, 2283)`. -/
theorem beltrami_cross_projection_strain_witness_and_o24_k13 (q : ℝ) :
    -- 1) Partial derivatives and genuine 3D iterated `intervalIntegral` of `(V . nabla F + F . nabla V) . C`:
    (∀ x y z : ℝ,
      HasDerivAt (fun x' => -Real.sin z * Real.cos x') (Real.sin z * Real.sin x) x ∧
      HasDerivAt (fun z' => -Real.sin z' * Real.cos x) (-Real.cos z * Real.cos x) z ∧
      HasDerivAt (fun y' => Real.sin y' + Real.cos x) (Real.cos y) y) ∧
    ((1 / (2 * Real.pi) ^ 3) *
      (∫ x in (0 : ℝ)..2 * Real.pi,
        ∫ y in (0 : ℝ)..2 * Real.pi,
          ∫ z in (0 : ℝ)..2 * Real.pi,
            (((Real.sin z + Real.cos y) * (Real.sin z * Real.sin x) +
              (Real.sin y + Real.cos x) * (-Real.cos z * Real.cos x)) * Real.sin x +
             (-Real.sin z * Real.cos x * Real.cos y) * Real.cos x)) = 1 / 4 ∧
      (1 / 4 : ℝ) ≠ 0) ∧
    -- 2) Exact ABC strain tensor partials, value at `3*pi/4`, 3x3 determinant, and norm witness:
    (∀ x y z : ℝ,
      HasDerivAt (fun y' => Real.sin (q * z) + Real.cos (q * y')) (-q * Real.sin (q * y)) y ∧
      HasDerivAt (fun x' => Real.sin (q * x') + Real.cos (q * z)) (q * Real.cos (q * x)) x ∧
      HasDerivAt (fun z' => Real.sin (q * z') + Real.cos (q * y)) (q * Real.cos (q * z)) z ∧
      HasDerivAt (fun x' => Real.sin (q * y) + Real.cos (q * x')) (-q * Real.sin (q * x)) x ∧
      HasDerivAt (fun z' => Real.sin (q * x) + Real.cos (q * z')) (-q * Real.sin (q * z)) z ∧
      HasDerivAt (fun y' => Real.sin (q * y') + Real.cos (q * x)) (q * Real.cos (q * y)) y) ∧
    (abcStrainOff q (3 * Real.pi / 4) = -q / Real.sqrt 2 ∧
      (∀ lam : ℝ,
        let s := abcStrainOff q (3 * Real.pi / 4)
        lam * (lam ^ 2 - s ^ 2) - s * (s * lam + s ^ 2) - s * (s ^ 2 + s * lam) =
          (lam + s) ^ 2 * (lam - 2 * s)) ∧
      (let s := abcStrainOff q (3 * Real.pi / 4)
       (s * 1 + s * 1) ^ 2 + (s * 1 + s * 1) ^ 2 + (s * 1 + s * 1) ^ 2 =
         2 * q ^ 2 * ((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2))) ∧
    -- 3) Exact `O_24` `K = 13` character-table orthogonality and irrep dimension sum:
    (24 * 751 = 1 * 18340 + 8 * (-14 : ℤ) + 3 * 4 + 6 * 0 + 6 * (-36) ∧
      24 * 769 = 1 * 18340 + 8 * (-14 : ℤ) + 3 * 4 - 6 * 0 - 6 * (-36) ∧
      24 * 1534 = 1 * 2 * 18340 + 8 * (-1 : ℤ) * (-14) + 3 * 2 * 4 ∧
      24 * 2301 = 1 * 3 * 18340 + 3 * (-1 : ℤ) * 4 + 6 * 1 * 0 + 6 * (-1) * (-36) ∧
      24 * 2283 = 1 * 3 * 18340 + 3 * (-1 : ℤ) * 4 + 6 * (-1) * 0 + 6 * 1 * (-36) ∧
      1 * 751 + 1 * 769 + 2 * 1534 + 3 * 2301 + 3 * 2283 = 18340) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsin_3pi4 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have hrew : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hrew, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos_3pi4 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have hrew : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hrew, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs_val : abcStrainOff q (3 * Real.pi / 4) = -q / Real.sqrt 2 := by
    unfold abcStrainOff
    rw [hcos_3pi4, hsin_3pi4]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2_ne]
    rw [Real.sq_sqrt (by norm_num)]
    ring
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro x y z
    refine ⟨?_, ?_, ?_⟩
    · have h := (Real.hasDerivAt_cos x).const_mul (-Real.sin z)
      rw [show -Real.sin z * -Real.sin x = Real.sin z * Real.sin x by ring] at h
      exact h
    · have h := ((Real.hasDerivAt_sin z).neg).mul_const (Real.cos x)
      simpa [Pi.neg_def] using h
    · simpa using (Real.hasDerivAt_sin y).add_const (Real.cos x)
  · refine ⟨?_, by norm_num⟩
    have hz_int : ∀ x y : ℝ,
        (∫ z in (0 : ℝ)..2 * Real.pi,
          (((Real.sin z + Real.cos y) * (Real.sin z * Real.sin x) +
            (Real.sin y + Real.cos x) * (-Real.cos z * Real.cos x)) * Real.sin x +
           (-Real.sin z * Real.cos x * Real.cos y) * Real.cos x)) =
        Real.pi * (Real.sin x) ^ 2 := by
      intro x y
      have hrew : (fun z : ℝ =>
          (((Real.sin z + Real.cos y) * (Real.sin z * Real.sin x) +
            (Real.sin y + Real.cos x) * (-Real.cos z * Real.cos x)) * Real.sin x +
           (-Real.sin z * Real.cos x * Real.cos y) * Real.cos x)) =
        fun z : ℝ =>
          ((Real.sin x) ^ 2 * (Real.sin z) ^ 2 +
            (Real.cos y * ((Real.sin x) ^ 2 - (Real.cos x) ^ 2)) * Real.sin z) +
            (-(Real.sin y + Real.cos x) * (Real.cos x * Real.sin x)) * Real.cos z := by
        ext z; ring
      rw [hrew]
      have hc1 : IntervalIntegrable (fun z => (Real.sin x) ^ 2 * (Real.sin z) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Real.continuous_sin.pow 2).const_mul _).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun z => (Real.cos y * ((Real.sin x) ^ 2 - (Real.cos x) ^ 2)) * Real.sin z) MeasureTheory.volume 0 (2 * Real.pi) :=
        (Real.continuous_sin.const_mul _).intervalIntegrable _ _
      have hc3 : IntervalIntegrable (fun z => (-(Real.sin y + Real.cos x) * (Real.cos x * Real.sin x)) * Real.cos z) MeasureTheory.volume 0 (2 * Real.pi) :=
        (Real.continuous_cos.const_mul _).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hc1.add hc2) hc3,
          intervalIntegral.integral_add hc1 hc2,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          integral_sin_sq_two_pi, integral_sin_two_pi, integral_cos_two_pi]
      ring
    simp_rw [hz_int, intervalIntegral.integral_const, smul_eq_mul]
    have hrew_x : (fun x : ℝ => (2 * Real.pi - 0) * (Real.pi * (Real.sin x) ^ 2)) =
        fun x : ℝ => (2 * Real.pi ^ 2) * (Real.sin x) ^ 2 := by ext x; ring
    rw [hrew_x, intervalIntegral.integral_const_mul, integral_sin_sq_two_pi]
    field_simp [hpi_ne]
    ring
  · intro x y z
    have hcos_q : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Real.cos (q * t)) (-q * Real.sin (q * u)) u := by
      intro u
      have hlin : HasDerivAt (fun t : ℝ => q * t) q u := by simpa using (hasDerivAt_id u).const_mul q
      have h := (Real.hasDerivAt_cos (q * u)).comp u hlin
      have heq : -Real.sin (q * u) * q = -q * Real.sin (q * u) := by ring
      simpa [Function.comp_def, heq] using h
    have hsin_q : ∀ u : ℝ, HasDerivAt (fun t : ℝ => Real.sin (q * t)) (q * Real.cos (q * u)) u := by
      intro u
      have hlin : HasDerivAt (fun t : ℝ => q * t) q u := by simpa using (hasDerivAt_id u).const_mul q
      have h := (Real.hasDerivAt_sin (q * u)).comp u hlin
      have heq : Real.cos (q * u) * q = q * Real.cos (q * u) := by ring
      simpa [Function.comp_def, heq] using h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (hcos_q y).const_add (Real.sin (q * z))
    · simpa using (hsin_q x).add_const (Real.cos (q * z))
    · simpa using (hsin_q z).add_const (Real.cos (q * y))
    · simpa using (hcos_q x).const_add (Real.sin (q * y))
    · simpa using (hcos_q z).const_add (Real.sin (q * x))
    · simpa using (hsin_q y).add_const (Real.cos (q * x))
  · refine ⟨hs_val, fun lam => by dsimp only; ring, ?_⟩
    dsimp only
    rw [hs_val]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsq2_ne]
    nlinarith

end Navier.KolmogorovFull3DBasinAndMetricCeilingHypotheses
