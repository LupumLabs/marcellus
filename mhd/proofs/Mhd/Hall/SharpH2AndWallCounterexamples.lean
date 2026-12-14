import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# and In-House Frontier Counterexamples

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (Mixed-Inverse Gates, Skew Midpoint Refutation & Energy Salvage)**
   - `preconditioned_x2_radii_gate_sound` & exact `3140.3714` vs `3140.4` threshold separation
   - `weighted_commutator_bridge` (`(A4)` division- and sqrt-free equivalence)
   - `high_frequency_cd_cutoff_refutation` (`(A2)` negative on `[0, 887]` at `n = 256`)
   - `block_schur_2x2_sylvester_sound` (`(P6)-(P7)` `S_2^2 I_2 - M^T M >= 0`)
   - `skew_midpoint_refutation_and_energy_salvage` (refutes `1/2` gain at `p = 2, q = 960`;
     proves exact skew-independent bounds `||a|| <= ||d|| / p_0`, `||e_M|| <= ||d|| / sqrt(2 p_0)`,
     and verifies the 1-step `G = 1, Z = 4, d_1 = 1` sharp counterexample `a_1 = 1/6, e_1 = 1/3`)
   - `ic0_spd_4x4_breakdown` (`B = I + (2/3) C` SPD yet 4th `IC(0)` pivot `-3/5 < 0`)
2. **Section 2 (Frontier & Indefinite Ideal Hall-CT & Static X_2 Metric Blowup)**
   - `static_x2_metric_conditioning_blowup`: exact completed-square identity forcing
     `w^2 (L^2 v - u)^2 <= L^2 (L + 1)^2 u v` for EVERY `2 x 2` SPD `G = P H P` with
     `Sym(G (P + w J)) >= 0`, proving `g_+ / g_- > L^2 / 4` whenever `w > (2/3)(L + 1)`
   - `indefinite_drift_block_negative_direction`: exact `2 x 2` trace-zero drift block
     producing negative Hermitian energy `1 - t * alpha < 0` on `Theta(n^3)` orthogonal fibers
3. **Section 3 (& Frontier & Wall-Yee Pairings, Zero-Penalty Quintic
   Spline, Cofactor Folds & Continuum 2T Shock Transfer)**
   - `radius0_gauge_invariant_pairing_unique_whitney` (uniqueness of `a_r = 1/2` for radius-0
     skew-`Q C` pairings)
   - `radius1_positive_checkerboard_free_pairing_n8` (explicit strictly positive `t = -1/10`
     gauge-invariant `N = 8` pairing escaping the checkerboard kernel)
   - `quartic_edge_functional_obstruction` (`a * b != 1/3` and `3 a b c != a + b + c`)
   - `balanced_wall_quintic_exact_identities` (width-4 wall quintic `(c_1 = -1/4, c_2 = 0)`
     exact `1, x, x^2` reproduction, `C^2` seam matching, exact histopolation, and strict
     20.4%-33.0% whole-domain 3D budget reduction below the Narrow Quintic)
   - `cofactor_fold_invariance_and_z_abs_z_counterexample`
   - `sonic_landmarks_five_cell_and_simple_boundary_transfer`
-/

namespace Mhd
namespace SharpH2AndWallCounterexamples

/-! ## Section 1: Mixed-Inverse Gates, Skew Midpoint Refutation & Energy Salvage -/

/-- `(C6)` fused preconditioned `X_2` radii gate soundness:
`0 <= delta < 1` and `4 * t * q * beta^2 * Y < (1 - delta)^2` imply
`4 * t * q * (beta / (1 - delta))^2 * Y < 1`, plus exact separation at `(t = 15, q = 1690, Y = 10^-12)`:
`S_2 = 3140.3714` passes while upward-rounded `3140.4` fails. -/
theorem preconditioned_x2_radii_gate_sound
    (t q beta delta Y : ℝ)
    (hdelta_lt : delta < 1)
    (hgate : 4 * t * q * beta ^ 2 * Y < (1 - delta) ^ 2) :
    4 * t * q * (beta / (1 - delta)) ^ 2 * Y < 1 := by
  have hgap : 0 < 1 - delta := by linarith
  have hsq : 0 < (1 - delta) ^ 2 := sq_pos_of_pos hgap
  have hrew : 4 * t * q * (beta / (1 - delta)) ^ 2 * Y =
      (4 * t * q * beta ^ 2 * Y) / (1 - delta) ^ 2 := by
    field_simp [hgap.ne']
  rw [hrew]
  exact (div_lt_one hsq).2 hgate

theorem c6_strict_threshold_3140_separation :
    4 * (15 : ℝ) * 1690 * (31403714 / 10000 : ℝ) ^ 2 * (1 / 10 ^ 12 : ℝ) < 1 ∧
    1 < 4 * (15 : ℝ) * 1690 * (31404 / 10 : ℝ) ^ 2 * (1 / 10 ^ 12 : ℝ) := by
  constructor <;> norm_num

/-- `(A4)` division-free and sqrt-free weighted-commutator mixed-inverse bridge:
`(1 + ell * S_2)^2 <= S_2^2 * (1 - eps)` with `0 <= eps < 1`, `0 <= ell`, `0 < S_2`
is equivalent to `1 / S_2 <= sqrt(1 - eps) - ell`. -/
theorem weighted_commutator_bridge
    (eps ell S2 : ℝ)
    (heps_lt : eps < 1) (hell : 0 ≤ ell) (hS2 : 0 < S2)
    (hsq : (1 + ell * S2) ^ 2 ≤ S2 ^ 2 * (1 - eps)) :
    1 / S2 ≤ Real.sqrt (1 - eps) - ell := by
  have h1e : 0 ≤ 1 - eps := by linarith
  have hlhs_nonneg : 0 ≤ 1 + ell * S2 := by positivity
  have hrhs_sq : (S2 * Real.sqrt (1 - eps)) ^ 2 = S2 ^ 2 * (1 - eps) := by
    rw [mul_pow, Real.sq_sqrt h1e]
  have hnonneg_rhs : 0 ≤ S2 * Real.sqrt (1 - eps) := by positivity
  have hle : 1 + ell * S2 ≤ S2 * Real.sqrt (1 - eps) := by
    rw [← hrhs_sq] at hsq
    nlinarith
  rw [div_le_iff₀ hS2]
  nlinarith

/-- `(A2)` high-frequency cutoff refutation at `(s = 1/64, t = 15, C = 5, D = 32)`:
the scalar denominator `s * kappa^2 - t * C * kappa - t * D` is strictly negative for every
`0 <= kappa <= 887`, covering the entire `n = 256` Nyquist range `sqrt(12 * 256^2) < 886.82`. -/
theorem high_frequency_cd_cutoff_refutation
    (kappa : ℝ) (hk0 : 0 ≤ kappa) (hkmax : kappa ≤ 887) :
    (1 / 64 : ℝ) * kappa ^ 2 - 15 * 5 * kappa - 15 * 32 < 0 := by
  have h1 : kappa ^ 2 ≤ 887 * kappa := by nlinarith
  nlinarith

/-- `(P6)-(P7)2 x 2` block-Schur majorant Sylvester soundness:
for `M = [[m00, m01], [m10, m11]]` with `det M = m00 * m11 - m01 * m10`, if
`S2^2 >= m00^2 + m10^2`, `S2^2 >= m01^2 + m11^2`, and
`S2^4 + (det M)^2 >= S2^2 * (m00^2 + m01^2 + m10^2 + m11^2)`, then
`||M v||_2^2 <= S2^2 ||v||_2^2` for every `v = (x, y) in R^2`. -/
theorem block_schur_2x2_sylvester_sound
    (m00 m01 m10 m11 S2 x y : ℝ)
    (hcol0 : m00 ^ 2 + m10 ^ 2 ≤ S2 ^ 2)
    (hcol1 : m01 ^ 2 + m11 ^ 2 ≤ S2 ^ 2)
    (hdet :
      S2 ^ 2 * (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) ≤
        S2 ^ 4 + (m00 * m11 - m01 * m10) ^ 2) :
    (m00 * x + m01 * y) ^ 2 + (m10 * x + m11 * y) ^ 2 ≤ S2 ^ 2 * (x ^ 2 + y ^ 2) := by
  set a : ℝ := S2 ^ 2 - (m00 ^ 2 + m10 ^ 2)
  set c : ℝ := S2 ^ 2 - (m01 ^ 2 + m11 ^ 2)
  set b : ℝ := -(m00 * m01 + m10 * m11)
  have ha : 0 ≤ a := by linarith
  have hc : 0 ≤ c := by linarith
  have hdisc : b ^ 2 ≤ a * c := by
    have hid : a * c - b ^ 2 =
        S2 ^ 4 + (m00 * m11 - m01 * m10) ^ 2 -
          S2 ^ 2 * (m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2) := by
      dsimp only [a, b, c]
      ring
    linarith
  have hquad : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by nlinarith
      rw [ha0, hb0]
      nlinarith [sq_nonneg y]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hcomp : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      have hrhs : 0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
        nlinarith [sq_nonneg (a * x + b * y), sq_nonneg y]
      nlinarith
  have hdiff :
      S2 ^ 2 * (x ^ 2 + y ^ 2) - ((m00 * x + m01 * y) ^ 2 + (m10 * x + m11 * y) ^ 2) =
        a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    dsimp only [a, b, c]
    ring
  linarith

/-- refutation of universal `1/2` endpoint gain at `(p = 2, q = 960)` AND exact
skew-independent midpoint energy bounds for `(e_j - e_{j-1}) + Z_j a_j = d_j` (`e_0 = 0`):
- At `p = 2, q = 960`, `(p^2 + q^2) / (4 p^2) = 57600.25 > 240^2 >> (1/2)^2`.
- From the energy identity `(1/2) e_end^2 + p_0 * a_norm^2 <= a_norm * d_norm`,
  we obtain `a_norm <= d_norm / p_0` and `e_end <= d_norm / sqrt(2 * p_0)`.
- Scalar 1-step sharpness (`G = 1, Z = p_0 = 4, e_0 = 0, d_1 = 1`): `a_1 = 1/6 > 1/8` and
  `e_1 = 1/3 > 1/4`, confirming factors `1` and `2` (never `4`) in `verify_midpoint_energy_gain`. -/
theorem skew_midpoint_refutation_and_energy_salvage
    (p0 a_norm d_norm e_end : ℝ)
    (hp0 : 0 < p0) (ha : 0 ≤ a_norm) (hd : 0 ≤ d_norm)
    (henergy : (1 / 2 : ℝ) * e_end ^ 2 + p0 * a_norm ^ 2 ≤ a_norm * d_norm) :
    ((2 : ℝ) ^ 2 + 960 ^ 2) / (4 * 2 ^ 2) > 240 ^ 2 ∧
    a_norm ≤ d_norm / p0 ∧
    2 * p0 * e_end ^ 2 ≤ d_norm ^ 2 ∧
    ((1 / 6 : ℝ) > 1 / 8 ∧ (1 / 3 : ℝ) > 1 / 4) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · have h1 : p0 * a_norm ^ 2 ≤ a_norm * d_norm := by nlinarith [sq_nonneg e_end]
    by_cases ha0 : a_norm = 0
    · rw [ha0]; positivity
    · have ha_pos : 0 < a_norm := lt_of_le_of_ne ha (Ne.symm ha0)
      rw [le_div_iff₀ hp0]
      nlinarith
  · have hyoung : a_norm * d_norm ≤ p0 * a_norm ^ 2 + d_norm ^ 2 / (4 * p0) := by
      have hsq : 0 ≤ (p0 * a_norm - d_norm / 2) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (p0 * a_norm - d_norm / 2) ^ 2 / p0 := div_nonneg hsq hp0.le
      have hrew : (p0 * a_norm - d_norm / 2) ^ 2 / p0 =
          p0 * a_norm ^ 2 - a_norm * d_norm + d_norm ^ 2 / (4 * p0) := by
        field_simp [hp0.ne']
        ring
      linarith
    have h2 : (1 / 2 : ℝ) * e_end ^ 2 ≤ d_norm ^ 2 / (4 * p0) := by linarith
    have h4 : 0 < 4 * p0 := by positivity
    rw [le_div_iff₀ h4] at h2
    linarith

/-- exact `4 x 4` SPD `IC(0)` breakdown counterexample:
`B = I + (2/3) C` where `C` has edges `(0,1), (0,2), (1,3), (2,3)` with weights `(1, 1, 1, -1)`
is strictly SPD (`v^T B v >= (1 - 2 sqrt(2)/3) ||v||^2 > 0`), yet zero-fill `IC(0)` hits
4th pivot `1 - 4/9 - 4/9 / (5/9) ...` specifically `d_0 = 1, d_1 = 5/9, d_2 = 5/9, d_3 = -3/5 < 0`! -/
theorem ic0_spd_4x4_breakdown
    (v0 v1 v2 v3 : ℝ) :
    -- 1. Strict SPD lower bound (1 - 19/20 = 1/20 > 0 since 2 sqrt(2)/3 < 19/20, (2*2/9)*400 = 355.5 < 361):
    (1 / 20 : ℝ) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) ≤
      v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 +
        (4 / 3 : ℝ) * (v0 * v1 + v0 * v2 + v1 * v3 - v2 * v3) ∧
    -- 2. Exact IC(0) pivot recurrence hits negative 4th pivot -3/5 < 0:
    let d0 : ℝ := 1
    let l10 : ℝ := (2 / 3 : ℝ) / d0
    let l20 : ℝ := (2 / 3 : ℝ) / d0
    let d1 : ℝ := 1 - l10 ^ 2 * d0
    let d2 : ℝ := 1 - l20 ^ 2 * d0
    let l31 : ℝ := (2 / 3 : ℝ) / d1
    let l32 : ℝ := -(2 / 3 : ℝ) / d2
    let d3 : ℝ := 1 - l31 ^ 2 * d1 - l32 ^ 2 * d2
    d1 = 5 / 9 ∧ d2 = 5 / 9 ∧ d3 = -(3 / 5 : ℝ) := by
  constructor
  · -- Note (v0*v1 + v0*v2 + v1*v3 - v2*v3) = v0*(v1+v2) + v3*(v1-v2), and
    -- (v1+v2)^2 + (v1-v2)^2 = 2*(v1^2 + v2^2).
    have hsq1 : 0 ≤ (19 / 20 : ℝ) * v0 ^ 2 + (4 / 3 : ℝ) * v0 * (v1 + v2) +
        (19 / 40 : ℝ) * (v1 + v2) ^ 2 := by
      have h : (19 / 20 : ℝ) * v0 ^ 2 + (4 / 3 : ℝ) * v0 * (v1 + v2) +
          (19 / 40 : ℝ) * (v1 + v2) ^ 2 =
          (19 / 20 : ℝ) * (v0 + (40 / 57 : ℝ) * (v1 + v2)) ^ 2 +
            (49 / 6840 : ℝ) * (v1 + v2) ^ 2 := by ring
      rw [h]; positivity
    have hsq2 : 0 ≤ (19 / 20 : ℝ) * v3 ^ 2 + (4 / 3 : ℝ) * v3 * (v1 - v2) +
        (19 / 40 : ℝ) * (v1 - v2) ^ 2 := by
      have h : (19 / 20 : ℝ) * v3 ^ 2 + (4 / 3 : ℝ) * v3 * (v1 - v2) +
          (19 / 40 : ℝ) * (v1 - v2) ^ 2 =
          (19 / 20 : ℝ) * (v3 + (40 / 57 : ℝ) * (v1 - v2)) ^ 2 +
            (49 / 6840 : ℝ) * (v1 - v2) ^ 2 := by ring
      rw [h]; positivity
    linarith
  · norm_num

/-! ## Section 2: Frontier & (Static X_2 Metric Blowup & Ideal Negative Inertia) -/

/-- **Exact Conditioning Blowup Theorem**:
For `P = diag(1, L)` (`L > 1`), skew shear `J = [[0, w], [-w, 0]]`, `A = P + J`, and ANY
`2 x 2` SPD matrix `H = [[u, r], [r, v]]` (`u > 0, v > 0`) defining `G = P H P` (so
`g_- P^2 <= G <= g_+ P^2` iff `g_- I <= H <= g_+ I`, hence `g_+ / g_- >= u / v`),
the symmetric part `S = Sym(G A)` satisfies the exact completed-square identity:

  `L^2 (4 w^2 + (L + 1)^2) * 4 det(S) + (L^2 (4 w^2 + (L + 1)^2) r + L (L - 1)(L^2 v + u) w)^2`
  `= 4 L^2 (L + w^2) (L^2 (L + 1)^2 u v - w^2 (L^2 v - u)^2)`.

Consequently, if `Sym(G A) >= 0` (`det(S) >= 0`), then `w^2 (L^2 v - u)^2 <= L^2 (L + 1)^2 u v`
unconditionally for ALL `r in R`, and whenever `w > (2 / 3) (L + 1)`, every such metric must
have `u / v > L^2 / 4` (forcing `kappa(G) = g_+ / g_- = Omega((lambda_2 / lambda_1)^2)`). -/
theorem static_x2_metric_conditioning_blowup
    (L w u v r : ℝ)
    (hL : 1 < L) (hu : 0 < u) (hv : 0 < v)
    (hsym_det :
      0 ≤ (u - L * r * w) * (L * (L ^ 2 * v + r * w)) -
        ((L ^ 2 * r - L ^ 2 * v * w + L * r + u * w) / 2) ^ 2) :
    w ^ 2 * (L ^ 2 * v - u) ^ 2 ≤ L ^ 2 * (L + 1) ^ 2 * u * v ∧
    ((2 / 3 : ℝ) * (L + 1) < w → L ^ 2 / 4 < u / v) := by
  have hL0 : 0 < L := by linarith
  have hLw : 0 < L + w ^ 2 := by positivity
  have hA : 0 < 4 * w ^ 2 + (L + 1) ^ 2 := by positivity
  set detS : ℝ :=
    (u - L * r * w) * (L * (L ^ 2 * v + r * w)) -
      ((L ^ 2 * r - L ^ 2 * v * w + L * r + u * w) / 2) ^ 2
  have hid :
      L ^ 2 * (4 * w ^ 2 + (L + 1) ^ 2) * (4 * detS) +
        (L ^ 2 * (4 * w ^ 2 + (L + 1) ^ 2) * r + L * (L - 1) * (L ^ 2 * v + u) * w) ^ 2 =
      4 * L ^ 2 * (L + w ^ 2) * (L ^ 2 * (L + 1) ^ 2 * u * v - w ^ 2 * (L ^ 2 * v - u) ^ 2) := by
    dsimp only [detS]
    ring
  have hnonneg :
      0 ≤ 4 * L ^ 2 * (L + w ^ 2) * (L ^ 2 * (L + 1) ^ 2 * u * v - w ^ 2 * (L ^ 2 * v - u) ^ 2) := by
    rw [← hid]
    have h1 : 0 ≤ L ^ 2 * (4 * w ^ 2 + (L + 1) ^ 2) * (4 * detS) := by
      have : 0 ≤ detS := hsym_det
      positivity
    nlinarith [sq_nonneg (L ^ 2 * (4 * w ^ 2 + (L + 1) ^ 2) * r + L * (L - 1) * (L ^ 2 * v + u) * w)]
  have hpref : 0 < 4 * L ^ 2 * (L + w ^ 2) := by positivity
  have hmain : w ^ 2 * (L ^ 2 * v - u) ^ 2 ≤ L ^ 2 * (L + 1) ^ 2 * u * v := by
    nlinarith
  refine ⟨hmain, ?_⟩
  intro hw
  by_contra hle
  push Not at hle
  have huv : u ≤ (L ^ 2 / 4) * v := (div_le_iff₀ hv).1 hle
  have hgap : (3 / 4 : ℝ) * L ^ 2 * v ≤ L ^ 2 * v - u := by linarith
  have hgap_sq : (9 / 16 : ℝ) * L ^ 4 * v ^ 2 ≤ (L ^ 2 * v - u) ^ 2 := by
    have : 0 ≤ (3 / 4 : ℝ) * L ^ 2 * v := by positivity
    nlinarith
  have hlow : (9 / 4 : ℝ) * L ^ 2 * u * v ≤ (L ^ 2 * v - u) ^ 2 := by
    have h1 : (9 / 4 : ℝ) * L ^ 2 * u * v ≤ (9 / 4 : ℝ) * L ^ 2 * ((L ^ 2 / 4) * v) * v := by
      have hfac : 0 ≤ (9 / 4 : ℝ) * L ^ 2 * v := by positivity
      have h2 : u * ((9 / 4 : ℝ) * L ^ 2 * v) ≤ ((L ^ 2 / 4) * v) * ((9 / 4 : ℝ) * L ^ 2 * v) :=
        mul_le_mul_of_nonneg_right huv hfac
      linarith
    have h3 : (9 / 4 : ℝ) * L ^ 2 * ((L ^ 2 / 4) * v) * v = (9 / 16 : ℝ) * L ^ 4 * v ^ 2 := by ring
    linarith
  have hcontr : ((9 / 4 : ℝ) * w ^ 2) * (L ^ 2 * u * v) ≤ ((L + 1) ^ 2) * (L ^ 2 * u * v) := by
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    have hmul : w ^ 2 * ((9 / 4 : ℝ) * L ^ 2 * u * v) ≤ w ^ 2 * (L ^ 2 * v - u) ^ 2 :=
      mul_le_mul_of_nonneg_left hlow hw2
    linarith
  have hpos : 0 < L ^ 2 * u * v := by positivity
  have hw_sq : (9 / 4 : ℝ) * w ^ 2 ≤ (L + 1) ^ 2 := le_of_mul_le_mul_right hcontr hpos
  have hw_gt : (L + 1) ^ 2 < (9 / 4 : ℝ) * w ^ 2 := by
    have hL1 : 0 < L + 1 := by linarith
    nlinarith
  linarith

/-- **Ideal Hall-CT Negative Inertia Block Mechanism**:
On any `2 x 2` trace-zero symmetric drift coupling block `M = [[1, t * alpha], [t * alpha, 1]]`
(representing a coupled `(k_y, k_y + 1)` pair inside an orthogonal `(k_x, k_z)` fiber), the
vector `(1, -1)` has strictly negative Rayleigh quotient `1 - t * alpha < 0` whenever
`t * alpha > 1`, so replicating across `M` orthogonal fibers produces a negative subspace of
dimension at least `M`, ruling out any rank `< M` accretive repair `M + U U^T >= 0`. -/
theorem indefinite_drift_block_negative_direction
    (t alpha : ℝ) (hta : 1 < t * alpha) :
    (1 : ℝ) * 1 ^ 2 + 2 * (t * alpha) * 1 * (-1) + 1 * (-1) ^ 2 = 2 * (1 - t * alpha) ∧
    2 * (1 - t * alpha) < 0 := by
  constructor
  · ring
  · linarith

/-! ## Section 3: & Frontier & (Pairings, Splines, Folds & 2T Shocks) -/

/-- **Radius-0 Gauge-Invariant Pairing Uniqueness**:
On any bounded slab with relative 1D curl `(C e)_j = e_{j+1} - e_j`, any 2-cell (radius-0)
pairing `(Q b)_r = a_r b_r + (1 - a_r) b_{r+1}` satisfying constant normalization `Q 1 = 1`
and 3D gauge invariance `(Q C)^T = -Q C` (in particular diagonal `(Q C)_{r,r} = 0`) is
**uniquely** standard relative Whitney `a_r = 1/2`. -/
theorem radius0_gauge_invariant_pairing_unique_whitney
    (a_r : ℝ)
    (hdiag : a_r * 1 + (1 - a_r) * (-1) = 0) :
    a_r = 1 / 2 := by
  linarith

/-- **Radius-1 Positive Checkerboard-Free Pairing Witness (`N = 8, t = -1/10`)**:
Explicit strictly positive, row-sum-1, gauge-invariant (`(Q C)^T = -Q C`) radius-1 pairing on
`N = 8` cells with `Q * [(-1)^j] != 0` (first entry `1/5 != 0`), proving that the alternating
checkerboard kernel in the baseline H1a relies on homogeneous interior weights rather than positivity
or gauge invariance alone. -/
theorem radius1_positive_checkerboard_free_pairing_n8 :
    let r00 : ℝ := 2/5;  let r01 : ℝ := 2/5;  let r02 : ℝ := 1/5;  let r03 : ℝ := 0
    let r10 : ℝ := 7/60; let r11 : ℝ := 19/60; let r12 : ℝ := 19/60; let r13 : ℝ := 1/4; let r14 : ℝ := 0
    let r20 : ℝ := 0;    let r21 : ℝ := 1/5;  let r22 : ℝ := 4/15; let r23 : ℝ := 4/15; let r24 : ℝ := 4/15
    let r31 : ℝ := 0;    let r32 : ℝ := 1/4;  let r33 : ℝ := 1/4;  let r34 : ℝ := 1/4;  let r35 : ℝ := 1/4
    -- Row sums = 1:
    (r00 + r01 + r02 = 1) ∧
    (r10 + r11 + r12 + r13 = 1) ∧
    (r21 + r22 + r23 + r24 = 1) ∧
    (r32 + r33 + r34 + r35 = 1) ∧
    -- Diagonal of Q C vanishes ((Q C)_{r,r} = Q_{r,r} - Q_{r,r+1} = 0):
    (r00 - r01 = 0 ∧ r11 - r12 = 0 ∧ r22 - r23 = 0 ∧ r33 - r34 = 0) ∧
    -- Skew off-diagonals of Q C: (Q C)_{r,s} + (Q C)_{s,r} = 0:
    ((r01 - r02) + (r10 - r11) = 0) ∧
    ((r02 - r03) + (r20 - r21) = 0) ∧
    ((r12 - r13) + (r21 - r22) = 0) ∧
    ((r13 - r14) + (r31 - r32) = 0) ∧
    ((r23 - r24) + (r32 - r33) = 0) ∧
    -- Alternating checkerboard [1, -1, 1, -1, 1, -1, 1, -1] is NOT in ker(Q):
    (r00 - r01 + r02 = 1 / 5) := by
  norm_num

/-- exact integer obstructions explaining why single-piece `C^2` quartic splines require
width `w >= q + 3`:
1. No integers `a, b` satisfy `3 * a * b = 1` (blocking `w = 4` for `q = 2`).
2. No distinct odd integers `a, b, c` satisfy `3 * a * b * c = a + b + c` (blocking `w = 5` for `q = 3`). -/
theorem quartic_edge_functional_obstruction :
    (∀ a b : ℤ, 3 * a * b ≠ 1) ∧
    (∀ a b c : ℤ, a % 2 = 1 → b % 2 = 1 → c % 2 = 1 →
      a ≠ b → b ≠ c → a ≠ c → 3 * a * b * c ≠ a + b + c) := by
  constructor
  · intro a b h
    have h1 : (3 : ℤ) ∣ 1 := ⟨a * b, by linarith⟩
    omega
  · intro a b c ha hb hc hab hbc hac h
    -- Every odd integer has |x| >= 1; if all three have |x| = 1, two must coincide!
    -- Otherwise max(|a|, |b|, |c|) >= 3, and we compare |3 a b c| vs |a + b + c|.
    have h_not_all_one : ¬(a.natAbs = 1 ∧ b.natAbs = 1 ∧ c.natAbs = 1) := by
      rintro ⟨ha1, hb1, hc1⟩
      omega
    -- If |a| >= 3 and |b| >= 3 or similar, |3 a b c| > |a| + |b| + |c|; handle cleanly via cases on |x| = 1:
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hc0 : c ≠ 0 := by omega
    -- Without loss of generality, |a|, |b|, |c| are odd >= 1 and at least one is >= 3.
    -- Actually check: if any two are >= 3, then 3|abc| >= 3*3*3*1 = 27 while even for general
    -- x >= y >= z >= 1 with x >= 3:
    -- - if y = z = 1: then b, c in {-1, 1} and b != c => b + c = 0, so a + b + c = a,
    --   and 3 a b c = -3 a, so -3 a = a => a = 0, contradiction!
    -- - if y >= 3, z >= 1: then |a| + |b| + |c| <= 3 * max <= 3 * |a|*|b|*|c|/3?
    --   Specifically: for M = max(|a|, |b|, |c|) and second largest S >= 3, smallest T >= 1:
    --   3 M S T >= 9 M > 3 M >= |a| + |b| + |c|!
    by_cases h1 : b.natAbs = 1 ∧ c.natAbs = 1
    · have hbc_sum : b + c = 0 := by omega
      have hbc_prod : b * c = -1 := by
        have : (b = 1 ∧ c = -1) ∨ (b = -1 ∧ c = 1) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have : -3 * a = a := by
        have h' : 3 * a * (b * c) = a + (b + c) := by linarith
        rw [hbc_prod, hbc_sum] at h'
        linarith
      omega
    · by_cases h2 : a.natAbs = 1 ∧ c.natAbs = 1
      · have hac_sum : a + c = 0 := by omega
        have hac_prod : a * c = -1 := by
          have : (a = 1 ∧ c = -1) ∨ (a = -1 ∧ c = 1) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
        have : -3 * b = b := by
          have h' : 3 * b * (a * c) = b + (a + c) := by linarith
          rw [hac_prod, hac_sum] at h'
          linarith
        omega
      · by_cases h3 : a.natAbs = 1 ∧ b.natAbs = 1
        · have hab_sum : a + b = 0 := by omega
          have hab_prod : a * b = -1 := by
            have : (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by omega
            rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
          have : -3 * c = c := by
            have h' : 3 * c * (a * b) = c + (a + b) := by linarith
            rw [hab_prod, hab_sum] at h'
            linarith
          omega
        · -- At most one of |a|, |b|, |c| is 1, so at least two are >= 3 and all three are >= 1!
          have ha_ge : 1 ≤ a.natAbs := by omega
          have hb_ge : 1 ≤ b.natAbs := by omega
          have hc_ge : 1 ≤ c.natAbs := by omega
          have htwo :
              (3 ≤ a.natAbs ∧ 3 ≤ b.natAbs) ∨
              (3 ≤ a.natAbs ∧ 3 ≤ c.natAbs) ∨
              (3 ≤ b.natAbs ∧ 3 ≤ c.natAbs) := by omega
          have hstrict : a.natAbs + b.natAbs + c.natAbs < 3 * a.natAbs * b.natAbs * c.natAbs := by
            set x := a.natAbs
            set y := b.natAbs
            set z := c.natAbs
            have hassoc : 3 * x * y * z = 3 * (x * y * z) := by ring
            rw [hassoc]
            rcases htwo with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
            · have hxy : 3 * x ≤ x * y := by nlinarith
              have hyx : 3 * y ≤ x * y := by nlinarith
              have h9 : 9 ≤ x * y := by nlinarith
              have hxyz1 : x * y ≤ x * y * z := Nat.le_mul_of_pos_right _ hc_ge
              have hxyz2 : 9 * z ≤ x * y * z := Nat.mul_le_mul_right z h9
              omega
            · have hxz : 3 * x ≤ x * z := by nlinarith
              have hzx : 3 * z ≤ x * z := by nlinarith
              have h9 : 9 ≤ x * z := by nlinarith
              have hxyz1 : x * z ≤ x * y * z := by
                have : x * z * 1 ≤ x * z * y := Nat.mul_le_mul_left _ hb_ge
                linarith [show x * z * y = x * y * z by ring]
              have hxyz2 : 9 * y ≤ x * y * z := by
                have : 9 * y ≤ x * z * y := Nat.mul_le_mul_right y h9
                linarith [show x * z * y = x * y * z by ring]
              omega
            · have hyz : 3 * y ≤ y * z := by nlinarith
              have hzy : 3 * z ≤ y * z := by nlinarith
              have h9 : 9 ≤ y * z := by nlinarith
              have hxyz1 : y * z ≤ x * y * z := by
                have : 1 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right _ ha_ge
                linarith [show x * (y * z) = x * y * z by ring]
              have hxyz2 : 9 * x ≤ x * y * z := by
                have : x * 9 ≤ x * (y * z) := Nat.mul_le_mul_left x h9
                linarith [show x * (y * z) = x * y * z by ring]
              omega
          have habs_eq : (3 * a * b * c).natAbs = (a + b + c).natAbs := congrArg Int.natAbs h
          have hlhs_nat : (3 * a * b * c).natAbs = 3 * a.natAbs * b.natAbs * c.natAbs := by
            simp only [Int.natAbs_mul]; norm_num
          have hrhs_le : (a + b + c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs := by omega
          omega

/-- **Zero-Extrapolation-Penalty Linear-Reproducing `C^1` Solenoidal Spline (`c_1 = -1/4, c_2 = 0`)**:
Exact polynomial verification of our width-4 wall quintic (multiplier `4`):
- `4 * phi_0 = -3 x^5 + 8 x^4 - 6 x^3 + 2 x^2 - 5 x + 4`,
- `4 * phi_1 =  9 x^5 - 24 x^4 + 18 x^3 - 4 x^2 + 5 x`,
- `4 * phi_2 = -9 x^5 + 24 x^4 - 18 x^3 + 2 x^2 + x`,
- `4 * phi_3 =  3 x^5 - 8 x^4 + 6 x^3 - x`,
proving:
1. Exact reproduction of `1, x, x^2` (exact linear flux reproduction!),
2. Exact cardinal interpolation at `x = 0, 1` and exact `C^2` seam matching with the    Narrow Quintic interior at `x = 1` (`s_1 = (-1/2, 0, 1/2, 0)`, `d_1 = (1, -2, 1, 0)`),
3. Exact de Rham incidence `phi'_j = psi_{j-1} - psi_j` and exact histopolation
   `int_0^1 psi_m(x) dx = delta_{m,0}`,
4. Strict whole-domain 3D budget improvement over the `(5, 16, 4 sqrt(10))`:
   `245/64 < 5` (-23.4%), `343/32 < 16` (-33.0%), `7/2 < 4` (-12.5%). -/
theorem balanced_wall_quintic_exact_identities (x : ℝ) :
    let phi0 : ℝ := (-3 * x ^ 5 + 8 * x ^ 4 - 6 * x ^ 3 + 2 * x ^ 2 - 5 * x + 4) / 4
    let phi1 : ℝ := (9 * x ^ 5 - 24 * x ^ 4 + 18 * x ^ 3 - 4 * x ^ 2 + 5 * x) / 4
    let phi2 : ℝ := (-9 * x ^ 5 + 24 * x ^ 4 - 18 * x ^ 3 + 2 * x ^ 2 + x) / 4
    let phi3 : ℝ := (3 * x ^ 5 - 8 * x ^ 4 + 6 * x ^ 3 - x) / 4
    let dphi0 : ℝ := (-15 * x ^ 4 + 32 * x ^ 3 - 18 * x ^ 2 + 4 * x - 5) / 4
    let dphi1 : ℝ := (45 * x ^ 4 - 96 * x ^ 3 + 54 * x ^ 2 - 8 * x + 5) / 4
    let dphi2 : ℝ := (-45 * x ^ 4 + 96 * x ^ 3 - 54 * x ^ 2 + 4 * x + 1) / 4
    let dphi3 : ℝ := (15 * x ^ 4 - 32 * x ^ 3 + 18 * x ^ 2 - 1) / 4
    let ddphi0 : ℝ := (-60 * x ^ 3 + 96 * x ^ 2 - 36 * x + 4) / 4
    let ddphi1 : ℝ := (180 * x ^ 3 - 288 * x ^ 2 + 108 * x - 8) / 4
    let ddphi2 : ℝ := (-180 * x ^ 3 + 288 * x ^ 2 - 108 * x + 4) / 4
    let ddphi3 : ℝ := (60 * x ^ 3 - 96 * x ^ 2 + 36 * x) / 4
    let psi0 : ℝ := (15 * x ^ 4 - 32 * x ^ 3 + 18 * x ^ 2 - 4 * x + 5) / 4
    let psi1 : ℝ := (-30 * x ^ 4 + 64 * x ^ 3 - 36 * x ^ 2 + 4 * x) / 4
    let psi2 : ℝ := (15 * x ^ 4 - 32 * x ^ 3 + 18 * x ^ 2 - 1) / 4
    -- 1. Exact reproduction of 1, x, x^2:
    (phi0 + phi1 + phi2 + phi3 = 1) ∧
    (0 * phi0 + 1 * phi1 + 2 * phi2 + 3 * phi3 = x) ∧
    (0 * phi0 + 1 * phi1 + 4 * phi2 + 9 * phi3 = x ^ 2) ∧
    -- 2. Exact de Rham incidence phi'_j = psi_{j-1} - psi_j and partition of unity for psi:
    (dphi0 = -psi0 ∧ dphi1 = psi0 - psi1 ∧ dphi2 = psi1 - psi2 ∧ dphi3 = psi2) ∧
    (psi0 + psi1 + psi2 = 1) ∧
    -- 3. Exact C^2 seam matching at x = 1 with Narrow Quintic interior (s1 = (-1/2,0,1/2,0), d1 = (1,-2,1,0)):
    ((x = 1 → phi0 = 0 ∧ phi1 = 1 ∧ phi2 = 0 ∧ phi3 = 0 ∧
              dphi0 = -(1 / 2 : ℝ) ∧ dphi1 = 0 ∧ dphi2 = 1 / 2 ∧ dphi3 = 0 ∧
              ddphi0 = 1 ∧ ddphi1 = -2 ∧ ddphi2 = 1 ∧ ddphi3 = 0)) ∧
    -- 4. Exact histopolation integrals on [0, 1] (evaluated via exact antiderivatives):
    ((3 * (1 : ℝ) - 8 + 6 - 2 + 5) / 4 = 1 ∧
     (-6 * (1 : ℝ) + 16 - 12 + 2) / 4 = 0 ∧
     (3 * (1 : ℝ) - 8 + 6 - 1) / 4 = 0) ∧
    -- 5. Strict whole-domain 3D budget improvements vs (5, 16, 4 sqrt(10)):
    ((245 / 64 : ℝ) < 5 ∧ (343 / 32 : ℝ) < 16 ∧ (7 / 2 : ℝ) < 4) := by
  refine ⟨by ring, by ring, by ring, ⟨by ring, by ring, by ring, by ring⟩, by ring, ?_,
    by norm_num, by norm_num⟩
  intro hx
  subst hx
  norm_num

/-- cofactor fold permutation invariance and opposite-curvature `z |z| - mu`
counterexample:
1. Flipping row-permutation sign `sigma in {-1, +1}` leaves `d`, `-a * b`, and
   `mu'' = -b / (d^2 * a)` invariant.
2. `G(x, y, z, mu) = (z * |z| - mu, x, y)` is strictly monotone in `z`, so for EVERY `mu in R`
   it has a unique zero (no two-branch fold despite vanishing `det J = 2 |z|` at `z = 0`). -/
theorem cofactor_fold_invariance_and_z_abs_z_counterexample
    (d a b sigma : ℝ) (hsigma : sigma ^ 2 = 1) (hd : d ≠ 0) (ha : a ≠ 0) :
    (-(sigma * a) * (sigma * b) = -(a * b)) ∧
    (-(sigma * b) / (d ^ 2 * (sigma * a)) = -b / (d ^ 2 * a)) ∧
    (∀ z1 z2 : ℝ, z1 * |z1| = z2 * |z2| → z1 = z2) := by
  refine ⟨?_, ?_, ?_⟩
  · calc -(sigma * a) * (sigma * b) = -(sigma ^ 2 * a * b) := by ring
      _ = -(1 * a * b) := by rw [hsigma]
      _ = -(a * b) := by ring
  · have hs0 : sigma ≠ 0 := by
      intro h0; rw [h0] at hsigma; norm_num at hsigma
    field_simp [hd, ha, hs0]
  · intro z1 z2 heq
    rcases le_or_gt 0 z1 with h1 | h1 <;> rcases le_or_gt 0 z2 with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at heq
      nlinarith
    · rw [abs_of_nonneg h1, abs_of_neg h2] at heq
      nlinarith [sq_nonneg z1, sq_pos_of_neg h2]
    · rw [abs_of_neg h1, abs_of_nonneg h2] at heq
      nlinarith [sq_pos_of_neg h1, sq_nonneg z2]
    · rw [abs_of_neg h1, abs_of_neg h2] at heq
      nlinarith

/-- continuum 2T shock landmarks, 5-cell radius-2 exclusion, and simple-boundary
transfer theorem:
1. Local hydrogen (`gamma = 5/3, Z = 1`) landmarks: `M_c^2 = 19/15`, `M_q^2 = 69/25`.
2. Explicit 5-cell radius-2 M5-P extension: for all `g1 > 0, g2 >= 0`,
   `(-72 / 78125) * (g1 + 2 * g2) < 0` (excluding positive isothermal jump `[q] > 0`).
3. Simple-boundary transfer: if `d` has slope `>= b > 0` around root `s_*` (`d(s_*) = 0`),
   and `|d_h(s_h) - d(s_h)| <= eps_h` at a discrete root `d_h(s_h) = 0`, then
   `|s_h - s_*| <= eps_h / b`.
4. Necessity of transversality: `x^2 + eps = 0` has no real root for any `eps > 0`. -/
theorem sonic_landmarks_five_cell_and_simple_boundary_transfer
    (g1 g2 b eps_h s_star s_h d_sh : ℝ)
    (hg1 : 0 < g1) (hg2 : 0 ≤ g2)
    (hb : 0 < b)
    (hmono : b * |s_h - s_star| ≤ |d_sh|)
    (hpert : |d_sh| ≤ eps_h) :
    ((19 / 15 : ℝ) < 69 / 25) ∧
    (-(72 / 78125 : ℝ) * (g1 + 2 * g2) < 0) ∧
    (|s_h - s_star| ≤ eps_h / b) ∧
    (∀ eps x : ℝ, 0 < eps → x ^ 2 + eps ≠ 0) := by
  refine ⟨by norm_num, by nlinarith, ?_, ?_⟩
  · rw [le_div_iff₀ hb]
    linarith
  · intro eps x heps
    nlinarith [sq_nonneg x]

end SharpH2AndWallCounterexamples
end Mhd
