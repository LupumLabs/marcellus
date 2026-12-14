import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Rank-1 KYP Bounds, `h/c`-Free Expander Damping, Hall Obstructions, Yee Strip-7, and Periodic Stein

This module mechanizes exact real-analytic and algebraic theorems across four areas:

1. **Four-dimensional rank-1 KYP conditional scalar lower bounds and singular-corner polynomials:**
   - Exact spectral-gap bound `35 (a^2 - b^2)^2 < 2 a^2 + 2 b^2 + 1 -> ||a| - |b|| < 1 / √5`.
   - Conditional scalar lower bound `J > 1323 / 8 = 165.375` (doubling the gap above `147` from
     `2499 / 16 = 156.1875` via `ρ / (7 (1 + e) - 2 h) ≤ 1 / (3 + 7 e)` and the PSD diagonal
     AM-GM inequality `|y| √H_44 ≤ D / √15`, with `2499 / 16 < J` as an immediate corollary;
     derived from the explicit normalized scalar trace, residual, and off-diagonal hypotheses
     without deriving those scalar premises from the matrix PSD KYP system here).
   - Fixed 4D rank-1 singular-corner polynomial inequalities on `[0, 8]` and `[0, 6]`
     (`(6 - x)(361 x^2 + 94 x + 25) ≥ 0`) and associated constant `442225 / 126144 > 2025 / 1024`.

2. **Conditional scalar non-diagonal expander damping bounds and commuting edge annihilation:**
   - Exact symplectic trace identity `tr(R (S_H^T P + P S_H)) = 0` for `R = diag(H^{-1}, I)`.
   - Exact `h/c`-free eigenbasis sum-of-squares inequality
     `[(a - u^2 b)^2 + (a - v^2 b)^2] - (a - u v b)^2 = (a - (u^2 + v^2 - u v) b)^2 + 2 u v (u - v)^2 b^2 ≥ 0`,
     giving `∑_{i,j} (A_{ij} - u_i u_j B_{ij})^2 ≤ 2 ∑_{i,j} (A_{ij} - u_i^2 B_{ij})^2`, together
     with the conditional scalar inequality `h_0 q^2 / (8 κ^2 D) ≤ η` (assuming the caller-supplied
     Lyapunov commutator, residual, and separator scalar bounds) and rational benchmark evaluation
     `1 / 1313280 = 8 * (1 / 10506240)` at `(c=1, d=3, κ=3/2, h_0=1/10)`.
   - Commuting total-edge-annihilation counterexample: on every finite `d`-regular triangle-free
     graph with `H = (c + d) I - A` and every `c > 0`, `Y = (c + d) I + A` is SPD
     (`c I ≤ Y ≤ (c + 2 d) I`), commutes with `H`, and `X = H Y` vanishes on every edge of `G`.

3. **Hall operator exact algebraic obstructions and linear-null rays:**
   - Principal-symbol cross-product identity `ξ × ((ξ × v) × B) = (B · ξ)(ξ × v)`.
   - Explicit ABC Beltrami Nelson-comparison obstruction at `x_0 = 0`, `ξ_0 = (1, 0, -1)`
     (`B(0) · ξ_0 = 0`, `ξ_0^T DB(0) ξ_0 = -5`) and global amplitude bounds `3 ≤ ‖B(x)‖ ≤ 7`.
   - Linear-null outer-sphere characteristic latitudes `cos^2 θ = 1/3` and exact finite-time
     Hamilton escape ray `z(s) = z_0 (1 - 2 v_0 s)^2`, `ξ_z(s) = v_0 / (1 - 2 v_0 s)`.

4. **Scalar Yee strip bounds (`12 -> 7` and `D < √5/2` expression negativity), exact Schur lifting,
   and holonomy-closed periodic Stein + `ℚ(φ)` exact sign decision:**
   - Exact staggered-averaging polynomial bound `z (a(1 - b) + b(1 - a)) + (1 - z)(1 - a)(1 - b) ≤ 1`.
   - Scalar strip-12 (`loss ≤ 177/784`, `exp(τ/2) / (1 - loss) < 2`) and sharpened strip-7
     (`loss ≤ 641769/1960000` for `τ ≤ 1/2`, `loss ≤ 270/2401` for `1/2 ≤ τ ≤ 1`,
     `exp(τ/2) / (1 - loss) < 2`) via elementary rational Taylor bounds on `cosh` and `exp`;
     connecting `loss` to a concrete weighted Yee operator is an external caller premise.
   - Exact scalar breakdown witness proving `4 - e_τ^2 - b e_τ √(1 + 4 cosh(τ/2)^2) < 0` for
     `τ = 2 / (D (1 + b)) ≤ 1` whenever `0 < D < √5 / 2`; identifying this expression with a
     concrete lattice symbol eigenvalue is an external caller premise.
   - Exact boundary-layer Schur transfer identity `α (D E_A g) = D_B S_A g` (with explicit
     `α ≠ 0` interior-row vanishing corollary) and full 2x2 counterexample (`A = [[2,-1],[-1,2]]`,
     `A_+ = A + D^T D = 3 I`, `g = 1`, `x_I = 1/2`, `D E_A(1) = 3/2 ≠ 0`, `S_A = 3/2 ≠ 3 = S_{A+}`).
   - Irrationality `u^2 ≠ 5 v^2` and exact sign-decision equivalence for `u + v √5` in `ℚ(√5)`,
     one-step residual identities over `{E, E^{-1}, ρ J_0}`, arbitrary holonomy-closed cyclic word
     positivity (`periodic_stein_word_cycle_sound`), and canonical `E^k E^{-k} (J_0 / 2)` cycle
     strict positivity (`canonical_stein_cycle_strict_positivity`).
-/

namespace Mhd.Frontiers.Rank1KypSosDampingStripStein

open Matrix BigOperators

/-! ### Section 1: Four-Dimensional Rank-1 KYP Universal Lower Bounds & Singular-Corner Scaling -/

/-- Exact spectral-weight necessary criterion for normalized 4D rank-1 KYP implies
`| |a| - |b| | < 1 / √5`. -/
theorem rank1_kyp_spectral_gap_diff_bound (a b : ℝ)
    (hspec : 35 * (a ^ 2 - b ^ 2) ^ 2 < 2 * a ^ 2 + 2 * b ^ 2 + 1) :
    (|a| - |b|) ^ 2 < 1 / 5 ∧ |(|a| - |b|)| < 1 / Real.sqrt 5 := by
  set u : ℝ := |(|a| - |b|)|
  set v : ℝ := |a| + |b|
  have hu_nn : 0 ≤ u := abs_nonneg _
  have hv_ge : u ≤ v := by
    dsimp [u, v]
    rw [abs_le]
    constructor <;> linarith [abs_nonneg a, abs_nonneg b]
  have h1 : (a ^ 2 - b ^ 2) ^ 2 = u ^ 2 * v ^ 2 := by
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb : |b| ^ 2 = b ^ 2 := sq_abs b
    have hu2 : u ^ 2 = (|a| - |b|) ^ 2 := sq_abs _
    dsimp [v]
    nlinarith [ha, hb, hu2]
  have h2 : 2 * a ^ 2 + 2 * b ^ 2 + 1 = u ^ 2 + v ^ 2 + 1 := by
    have ha : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb : |b| ^ 2 = b ^ 2 := sq_abs b
    have hu2 : u ^ 2 = (|a| - |b|) ^ 2 := sq_abs _
    dsimp [v]
    nlinarith [ha, hb, hu2]
  have huv : 35 * u ^ 2 * v ^ 2 < u ^ 2 + v ^ 2 + 1 := by linarith [hspec, h1, h2]
  have hu2_lt : u ^ 2 < 1 / 5 := by
    by_contra hge
    push Not at hge
    have hcoeff : 0 ≤ 35 * u ^ 2 - 1 := by linarith
    have hv2_ge : u ^ 2 ≤ v ^ 2 := by nlinarith [hu_nn, hv_ge]
    have hstep1 : (35 * u ^ 2 - 1) * u ^ 2 ≤ (35 * u ^ 2 - 1) * v ^ 2 :=
      mul_le_mul_of_nonneg_left hv2_ge hcoeff
    have hfact : (35 * u ^ 2 - 1) * u ^ 2 - (u ^ 2 + 1) = (5 * u ^ 2 - 1) * (7 * u ^ 2 + 1) := by
      ring
    have hstep2 : 0 ≤ (5 * u ^ 2 - 1) * (7 * u ^ 2 + 1) := by nlinarith [sq_nonneg u, hge]
    linarith [huv, hstep1, hfact, hstep2]
  have hsq : (|a| - |b|) ^ 2 < 1 / 5 := by rwa [sq_abs] at hu2_lt
  refine ⟨hsq, ?_⟩
  have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hrt5_pos]
  have hmul_sq : (u * Real.sqrt 5) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hu2_lt]
  have hnn : 0 ≤ u * Real.sqrt 5 := mul_nonneg hu_nn hrt5_pos.le
  nlinarith [hmul_sq, hnn]

set_option maxHeartbeats 400000 in
/-- Conditional scalar lower bound `J > 1323 / 8 = 165.375` for the normalized 4D rank-1 KYP
scalar reduction (doubling the gap above `147` over `2499 / 16 = 156.1875`).

Assumes the normalized rank-1 block scalar variables `(ρ, q, z, w, y, a, b, H11, H44)` satisfy the
explicit trace, residual, and off-diagonal inequalities at `J = 32 q^2 ρ (7 - 5 ρ)` (these scalar
premises are assumed rather than derived here from the full 4D matrix PSD KYP system), and derives
a contradiction from `J ≤ 1323 / 8` using:
1. `ρ / (7 (1 + e) - 2 (7 - 5 ρ)) ≤ 1 / (3 + 7 e)` (from `7 (1 - e) (ρ - 1) ≥ 0`),
2. `|y| √H_44 ≤ D / √15` (AM-GM on `(15/4) y^2 + H_44 ≤ D`), and
3. `H_11 ≤ 4/5 - D`, `ρ s = 7/10 - D/4`. -/
theorem rank1_kyp_universal_lower_bound_1323_8
    (ρ q z w y a b H11 H44 : ℝ)
    (hρ_gt : 1 < ρ) (hρ_lt : ρ < 7 / 5)
    (hq_pos : 0 < q) (hz_pos : 0 < z)
    (hZ_trace : (15 / 4) * (z ^ 2 + w ^ 2) ≤ 4 * (q * z) - 2)
    (hD_nn : 0 ≤ 14 / 5 - 4 * ρ * (q * z))
    (hH11_nn : 0 ≤ H11)
    (hH11_le : H11 ≤ 4 / 5 - (14 / 5 - 4 * ρ * (q * z)))
    (hH44_nn : 0 ≤ H44)
    (hH44_eq : H44 = 7 / 5 + 4 * ρ * q * b * y)
    (hH44_y_lo : (15 / 4) * y ^ 2 ≤ H44)
    (hH44_y_hi : (15 / 4) * y ^ 2 + H44 ≤ 14 / 5 - 4 * ρ * (q * z))
    (hH14_psd : (2 * ρ * q * (y + b * z - a * w)) ^ 2 ≤ H11 * H44)
    (hab_diff : |a| ≤ |b| + 1 / Real.sqrt 5)
    (hJ_gt_147 : 147 < 32 * q ^ 2 * ρ * (7 - 5 * ρ)) :
    1323 / 8 < 32 * q ^ 2 * ρ * (7 - 5 * ρ) := by
  set J : ℝ := 32 * q ^ 2 * ρ * (7 - 5 * ρ)
  set h : ℝ := 7 - 5 * ρ
  set s : ℝ := q * z
  set u0 : ℝ := 7 / (10 * ρ)
  set D : ℝ := 14 / 5 - 4 * ρ * s
  set e : ℝ := J / 147 - 1
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_lt : h < 2 := by dsimp [h]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have he_pos : 0 < e := by dsimp [e]; linarith [hJ_gt_147]
  by_contra hJ_le
  push Not at hJ_le
  have he_le : e ≤ 1 / 8 := by dsimp [e]; linarith [hJ_le]
  have h1pe_pos : 0 < 1 + e := by linarith
  have hq2_eq : q ^ 2 = 147 * (1 + e) / (32 * ρ * h) := by
    have hJ_eq : J = 147 * (1 + e) := by dsimp [e]; ring
    have hden_ne : 32 * ρ * h ≠ 0 := by positivity
    dsimp [J] at hJ_eq
    field_simp [hden_ne]
    linarith [hJ_eq]
  have hs_le_u0 : s ≤ u0 := by
    dsimp [u0, D] at hD_nn ⊢
    rw [le_div_iff₀ (by positivity : 0 < 10 * ρ)]
    linarith [hD_nn]
  -- Quadratic trace slack `f(s) = (16 s - 8)/15 - s^2 / q^2 ≥ w^2 ≥ 0`
  have hfs_ge_w2 : w ^ 2 ≤ (16 * s - 8) / 15 - s ^ 2 / q ^ 2 := by
    have hq2_ne : q ^ 2 ≠ 0 := (sq_pos_of_pos hq_pos).ne'
    have hsz : s ^ 2 / q ^ 2 = z ^ 2 := by dsimp [s]; field_simp [hq2_ne]
    rw [hsz]
    linarith [hZ_trace]
  have hfu0_eq : (16 * u0 - 8) / 15 - u0 ^ 2 / q ^ 2 = 8 * h * e / (75 * ρ * (1 + e)) := by
    rw [hq2_eq]
    dsimp [u0, h]
    have hne1 : ρ ≠ 0 := hρ_pos.ne'
    have hne2 : 7 - 5 * ρ ≠ 0 := hh_pos.ne'
    have hne3 : 1 + e ≠ 0 := h1pe_pos.ne'
    field_simp [hne1, hne2, hne3]
    ring
  have hsecant_id :
      ((16 * u0 - 8) / 15 - u0 ^ 2 / q ^ 2) - ((16 * s - 8) / 15 - s ^ 2 / q ^ 2) =
        (u0 - s) * (16 / 15 - (u0 + s) / q ^ 2) := by
    have hq2_ne : q ^ 2 ≠ 0 := (sq_pos_of_pos hq_pos).ne'
    field_simp [hq2_ne]; ring
  have hslope_ge :
      16 * (7 * (1 + e) - 2 * h) / (105 * (1 + e)) ≤ 16 / 15 - (u0 + s) / q ^ 2 := by
    have h2u0 : (u0 + s) / q ^ 2 ≤ 2 * u0 / q ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [hs_le_u0]) (sq_nonneg q)
    have h2u0_eq : 2 * u0 / q ^ 2 = 32 * h / (105 * (1 + e)) := by
      rw [hq2_eq]; dsimp [u0]
      have hne1 : ρ ≠ 0 := hρ_pos.ne'
      have hne2 : 1 + e ≠ 0 := h1pe_pos.ne'
      have hne3 : h ≠ 0 := hh_pos.ne'
      field_simp [hne1, hne2, hne3]; ring
    have h_alg :
        16 / 15 - 32 * h / (105 * (1 + e)) = 16 * (7 * (1 + e) - 2 * h) / (105 * (1 + e)) := by
      have hne : 1 + e ≠ 0 := h1pe_pos.ne'
      field_simp [hne]; ring
    linarith [h2u0, h2u0_eq, h_alg]
  have hdenom_pos : 0 < 7 * (1 + e) - 2 * h := by linarith [hh_lt, he_pos]
  have hD_eq : D = 4 * ρ * (u0 - s) := by
    dsimp [D, u0]
    have hne : ρ ≠ 0 := hρ_pos.ne'
    field_simp [hne]; ring
  -- Tight ρ-coupled bound on `D`
  have hD_exact_le : D ≤ 14 * h * e / (5 * (7 * (1 + e) - 2 * h)) := by
    have hdiff_le : (u0 - s) * (16 / 15 - (u0 + s) / q ^ 2) ≤ 8 * h * e / (75 * ρ * (1 + e)) := by
      have hfs_nn : 0 ≤ (16 * s - 8) / 15 - s ^ 2 / q ^ 2 := le_trans (sq_nonneg w) hfs_ge_w2
      linarith [hsecant_id, hfu0_eq, hfs_nn]
    have hprod_le :
        (u0 - s) * (16 * (7 * (1 + e) - 2 * h) / (105 * (1 + e))) ≤
          8 * h * e / (75 * ρ * (1 + e)) :=
      le_trans (mul_le_mul_of_nonneg_left hslope_ge (by linarith [hs_le_u0])) hdiff_le
    rw [hD_eq]
    have hne1 : 1 + e ≠ 0 := h1pe_pos.ne'
    have hne2 : ρ ≠ 0 := hρ_pos.ne'
    have hne3 : 7 * (1 + e) - 2 * h ≠ 0 := hdenom_pos.ne'
    rw [le_div_iff₀ (by positivity : 0 < 5 * (7 * (1 + e) - 2 * h))]
    have hmul : (u0 - s) * (16 * (7 * (1 + e) - 2 * h)) * (75 * ρ * (1 + e)) ≤
        8 * h * e * (105 * (1 + e)) := by
      have h1 : (u0 - s) * (16 * (7 * (1 + e) - 2 * h)) / (105 * (1 + e)) ≤
          8 * h * e / (75 * ρ * (1 + e)) := by
        simpa [mul_div_assoc] using hprod_le
      have h2 := (div_le_div_iff₀ (by positivity : 0 < 105 * (1 + e))
        (by positivity : 0 < 75 * ρ * (1 + e))).mp h1
      exact h2
    have hcancel : (u0 - s) * (16 * (7 * (1 + e) - 2 * h)) * (75 * ρ) ≤ 8 * h * e * 105 := by
      nlinarith only [hmul, h1pe_pos]
    linarith only [hcancel]
  -- Key monotone identity: `ρ / (7 (1 + e) - 2 h) ≤ 1 / (3 + 7 e)` (no ρ-splitting!)
  have hρ_mono : ρ * (3 + 7 * e) ≤ 7 * (1 + e) - 2 * h := by
    have h_id : (7 * (1 + e) - 2 * h) - ρ * (3 + 7 * e) = 7 * (1 - e) * (ρ - 1) := by
      dsimp [h]; ring
    have hnn : 0 ≤ 7 * (1 - e) * (ρ - 1) := by nlinarith only [hρ_gt, he_le]
    linarith only [h_id, hnn]
  have h3p7e_pos : 0 < 3 + 7 * e := by linarith only [he_pos]
  -- Uniform numerical bounds at `e ≤ 1/8`:
  -- `D ≤ 28/155`, `ρ s ≥ 1015/1550`, `ρ^2 q^2 D ≤ 9261/19840`
  have hD_le_const : D ≤ 28 / 155 := by
    have h1 : 3 + 7 * e ≤ 7 * (1 + e) - 2 * h := by linarith only [hh_lt]
    have h2 : 14 * h * e / (5 * (7 * (1 + e) - 2 * h)) ≤ 28 * e / (5 * (3 + 7 * e)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ha : 14 * h * e * (5 * (3 + 7 * e)) ≤ 28 * e * (5 * (3 + 7 * e)) := by
        have he_fac : 0 < e * (5 * (3 + 7 * e)) := by positivity
        nlinarith only [hh_lt, he_fac]
      have hb : 28 * e * (5 * (3 + 7 * e)) ≤ 28 * e * (5 * (7 * (1 + e) - 2 * h)) := by
        nlinarith only [h1, he_pos]
      linarith only [ha, hb]
    have h3 : 28 * e / (5 * (3 + 7 * e)) ≤ 28 / 155 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [he_le]
    linarith only [hD_exact_le, h2, h3]
  have hρs_ge : 1015 / 1550 ≤ ρ * s := by
    have : 4 * (ρ * s) = 14 / 5 - D := by dsimp [D]; ring
    linarith only [this, hD_le_const]
  have hρ2q2D_le : ρ ^ 2 * q ^ 2 * D ≤ 9261 / 19840 := by
    have hstep1 : ρ ^ 2 * q ^ 2 * D ≤
        ρ ^ 2 * (147 * (1 + e) / (32 * ρ * h)) * (14 * h * e / (5 * (7 * (1 + e) - 2 * h))) := by
      rw [← hq2_eq]
      exact mul_le_mul_of_nonneg_left hD_exact_le (by positivity)
    have hstep2 :
        ρ ^ 2 * (147 * (1 + e) / (32 * ρ * h)) * (14 * h * e / (5 * (7 * (1 + e) - 2 * h))) =
          (1029 / 80) * e * (1 + e) * ρ / (7 * (1 + e) - 2 * h) := by
      have hne1 : ρ ≠ 0 := hρ_pos.ne'
      have hne2 : h ≠ 0 := hh_pos.ne'
      have hne3 : 7 * (1 + e) - 2 * h ≠ 0 := hdenom_pos.ne'
      field_simp [hne1, hne2, hne3]; ring
    have hstep3 :
        (1029 / 80) * e * (1 + e) * ρ / (7 * (1 + e) - 2 * h) ≤
          (1029 / 80) * e * (1 + e) / (3 + 7 * e) := by
      rw [div_le_div_iff₀ hdenom_pos h3p7e_pos]
      have hfac_nn : 0 ≤ (1029 / 80) * e * (1 + e) := by positivity
      nlinarith only [hρ_mono, hfac_nn]
    have hstep4 : (1029 / 80) * e * (1 + e) / (3 + 7 * e) ≤ 9261 / 19840 := by
      rw [div_le_div_iff₀ h3p7e_pos (by norm_num)]
      have h_id :
          9261 * (3 + 7 * e) - 19840 * ((1029 / 80) * e * (1 + e)) =
            (1 - 8 * e) * (27783 + 31899 * e) := by ring
      have hnn : 0 ≤ (1 - 8 * e) * (27783 + 31899 * e) := by nlinarith only [he_le, he_pos]
      linarith only [h_id, hnn]
    linarith only [hstep1, hstep2, hstep3, hstep4]
  -- Bound `|w| / z = (ρ q |w|) / (ρ s) < 19 / 50`
  have hqw_sq : (ρ * q * |w|) ^ 2 ≤ 49 / 800 := by
    have h1 : w ^ 2 ≤ 8 * h * e / (75 * ρ * (1 + e)) := by
      have hdec : (16 * s - 8) / 15 - s ^ 2 / q ^ 2 ≤ (16 * u0 - 8) / 15 - u0 ^ 2 / q ^ 2 := by
        have hpos_slope : 0 ≤ 16 / 15 - (u0 + s) / q ^ 2 :=
          le_trans (by positivity) hslope_ge
        have hmul : 0 ≤ (u0 - s) * (16 / 15 - (u0 + s) / q ^ 2) :=
          mul_nonneg (by linarith only [hs_le_u0]) hpos_slope
        linarith only [hsecant_id, hmul]
      linarith only [hfs_ge_w2, hdec, hfu0_eq]
    have h2 : (ρ * q * |w|) ^ 2 = ρ ^ 2 * q ^ 2 * w ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [h2]
    have h3 : ρ ^ 2 * q ^ 2 * w ^ 2 ≤ ρ ^ 2 * (147 * (1 + e) / (32 * ρ * h)) * (8 * h * e / (75 * ρ * (1 + e))) := by
      rw [← hq2_eq]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : ρ ^ 2 * (147 * (1 + e) / (32 * ρ * h)) * (8 * h * e / (75 * ρ * (1 + e))) = 49 * e / 100 := by
      have hne1 : ρ ≠ 0 := hρ_pos.ne'
      have hne2 : h ≠ 0 := hh_pos.ne'
      have hne3 : 1 + e ≠ 0 := h1pe_pos.ne'
      field_simp [hne1, hne2, hne3]; ring
    linarith only [h3, h4, he_le]
  have hwz_lt : |w| / z < 19 / 50 := by
    have h_eq : |w| / z = (ρ * q * |w|) / (ρ * s) := by
      dsimp [s]
      have hne1 : ρ ≠ 0 := hρ_pos.ne'
      have hne2 : q ≠ 0 := hq_pos.ne'
      have hne3 : z ≠ 0 := hz_pos.ne'
      field_simp [hne1, hne2, hne3]
    rw [h_eq, div_lt_iff₀ (by linarith only [hρs_ge] : 0 < ρ * s)]
    have hrhs_gt : 19 / 50 * (1015 / 1550) ≤ 19 / 50 * (ρ * s) := by linarith only [hρs_ge]
    have hsq_lt : (ρ * q * |w|) ^ 2 < (19 / 50 * (1015 / 1550)) ^ 2 := by
      have : (49 : ℝ) / 800 < (19 / 50 * (1015 / 1550)) ^ 2 := by norm_num
      linarith only [hqw_sq, this]
    have hnn : 0 ≤ ρ * q * |w| := by positivity
    nlinarith only [hsq_lt, hrhs_gt, hnn]
  -- Multiply the `|b|` upper inequality from `(H_V)_14` by `4 ρ q |y|` and compare with `7/5 - H44 ≤ 4 ρ q |b| |y|`
  have hy2_le : y ^ 2 ≤ 2 * D / 15 := by linarith only [hH44_y_lo, hH44_y_hi]
  have hρqy_sq : (ρ * q * |y|) ^ 2 ≤ 6174 / 99200 := by
    have h1 : (ρ * q * |y|) ^ 2 = ρ ^ 2 * q ^ 2 * y ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [h1]
    have h2 : ρ ^ 2 * q ^ 2 * y ^ 2 ≤ ρ ^ 2 * q ^ 2 * (2 * D / 15) :=
      mul_le_mul_of_nonneg_left hy2_le (by positivity)
    linarith only [h2, hρ2q2D_le]
  -- AM-GM on `(15/4) y^2 + H44 ≤ D`: `|y| √H44 ≤ D / √15`
  have hyH44_sq : y ^ 2 * H44 ≤ D ^ 2 / 15 := by
    have hx_le : (15 / 4) * y ^ 2 * H44 ≤ D ^ 2 / 4 := by
      have h1 : 0 ≤ ((15 / 4) * y ^ 2 - H44) ^ 2 := sq_nonneg _
      nlinarith only [h1, hH44_y_hi, hH44_nn, sq_nonneg y]
    linarith only [hx_le]
  -- Triangle inequality on `(H_V)_14 = 2 ρ q (y + b z - a w)`
  have h14_abs : 2 * ρ * q * |y + b * z - a * w| ≤ Real.sqrt (H11 * H44) := by
    have hsq : (2 * ρ * q * |y + b * z - a * w|) ^ 2 ≤ H11 * H44 := by
      have : (2 * ρ * q * |y + b * z - a * w|) ^ 2 = (2 * ρ * q * (y + b * z - a * w)) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]
      linarith only [hH14_psd, this]
    exact Real.le_sqrt_of_sq_le hsq
  have hb_upper :
      |b| * (1 - |w| / z) ≤ |w| / z * (1 / Real.sqrt 5) + |y| / z + Real.sqrt (H11 * H44) / (2 * ρ * s) := by
    have hbz : |b| * z ≤ |a| * |w| + |y| + |y + b * z - a * w| := by
      have htri1 : |b * z| = |(y + b * z - a * w) + a * w - y| := by congr 1; ring
      have htri2 : |(y + b * z - a * w) + a * w - y| ≤ |y + b * z - a * w| + |a * w| + |y| := by
        calc |(y + b * z - a * w) + a * w - y|
            ≤ |(y + b * z - a * w) + a * w| + |y| := abs_sub _ _
          _ ≤ |y + b * z - a * w| + |a * w| + |y| := by linarith only [abs_add_le (y + b * z - a * w) (a * w)]
      have hbz_eq : |b * z| = |b| * z := by rw [abs_mul, abs_of_pos hz_pos]
      have haw_eq : |a * w| = |a| * |w| := abs_mul a w
      linarith only [htri1, htri2, hbz_eq, haw_eq]
    have hbz2 : |b| * z - |b| * |w| ≤ |w| * (1 / Real.sqrt 5) + |y| + |y + b * z - a * w| := by
      have haw_le : |a| * |w| ≤ (|b| + 1 / Real.sqrt 5) * |w| :=
        mul_le_mul_of_nonneg_right hab_diff (abs_nonneg w)
      linarith only [hbz, haw_le]
    have h_div := div_le_div_of_nonneg_right hbz2 hz_pos.le
    have h_lhs : (|b| * z - |b| * |w|) / z = |b| * (1 - |w| / z) := by
      field_simp [hz_pos.ne']
    have h_rhs :
        (|w| * (1 / Real.sqrt 5) + |y| + |y + b * z - a * w|) / z =
          |w| / z * (1 / Real.sqrt 5) + |y| / z + |y + b * z - a * w| / z := by
      field_simp [hz_pos.ne']
    have h_last : |y + b * z - a * w| / z ≤ Real.sqrt (H11 * H44) / (2 * ρ * s) := by
      have h2ρs_pos : 0 < 2 * ρ * s := by dsimp [s]; positivity
      rw [div_le_div_iff₀ hz_pos h2ρs_pos]
      have : |y + b * z - a * w| * (2 * ρ * s) = (2 * ρ * q * |y + b * z - a * w|) * z := by
        dsimp [s]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h14_abs hz_pos.le
    linarith only [h_div, h_lhs, h_rhs, h_last]
  -- Lower bound from `(H_V)_44 = 7/5 + 4 ρ q b y ≤ D`
  have h4ρqby_ge : 7 / 5 - D ≤ 4 * ρ * q * |y| * |b| := by
    have hH44_le_D : H44 ≤ D := by linarith only [hH44_y_hi, sq_nonneg y]
    have h1 : 7 / 5 - D ≤ -(4 * ρ * q * b * y) := by linarith only [hH44_eq, hH44_le_D]
    have h2 : -(4 * ρ * q * b * y) ≤ |4 * ρ * q * b * y| := neg_le_abs _
    have h3 : |4 * ρ * q * b * y| = 4 * ρ * q * |y| * |b| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hρ_pos, abs_of_pos hq_pos]
      ring
    linarith only [h1, h2, h3]
  -- Multiply `hb_upper` by `4 ρ q |y| ≥ 0` and apply `h4ρqby_ge`
  have hcomb :
      (7 / 5 - D) * (1 - |w| / z) ≤
        4 * (ρ * q * |y|) * (|w| / z * (1 / Real.sqrt 5)) +
          4 * (ρ * q * |y|) ^ 2 / (ρ * s) +
          2 * ((ρ * q * |y|) * Real.sqrt (H11 * H44)) / (ρ * s) := by
    have h4y_nn : 0 ≤ 4 * ρ * q * |y| := by positivity
    have h1m_nn : 0 ≤ 1 - |w| / z := by linarith only [hwz_lt]
    have hstep1 : (7 / 5 - D) * (1 - |w| / z) ≤ (4 * ρ * q * |y| * |b|) * (1 - |w| / z) :=
      mul_le_mul_of_nonneg_right h4ρqby_ge h1m_nn
    have hstep2 : (4 * ρ * q * |y| * |b|) * (1 - |w| / z) =
        (4 * ρ * q * |y|) * (|b| * (1 - |w| / z)) := by ring
    have hstep3 := mul_le_mul_of_nonneg_left hb_upper h4y_nn
    have h_alg :
        (4 * ρ * q * |y|) * (|w| / z * (1 / Real.sqrt 5) + |y| / z + Real.sqrt (H11 * H44) / (2 * ρ * s)) =
          4 * (ρ * q * |y|) * (|w| / z * (1 / Real.sqrt 5)) +
            4 * (ρ * q * |y|) ^ 2 / (ρ * s) +
            2 * ((ρ * q * |y|) * Real.sqrt (H11 * H44)) / (ρ * s) := by
      dsimp [s]
      have hne1 : ρ ≠ 0 := hρ_pos.ne'
      have hne2 : q ≠ 0 := hq_pos.ne'
      have hne3 : z ≠ 0 := hz_pos.ne'
      field_simp [hne1, hne2, hne3]; ring
    linarith only [hstep1, hstep2, hstep3, h_alg]
  -- Numerical bounds on LHS and each of the three RHS terms
  have hLHS_ge : (7 / 5 - 28 / 155) * (1 - 19 / 50) < (7 / 5 - D) * (1 - |w| / z) := by
    have h1 : 7 / 5 - 28 / 155 ≤ 7 / 5 - D := by linarith only [hD_le_const]
    have h2 : 1 - 19 / 50 < 1 - |w| / z := by linarith only [hwz_lt]
    nlinarith only [h1, h2]
  have hT1_lt : 4 * (ρ * q * |y|) * (|w| / z * (1 / Real.sqrt 5)) < 172 / 1000 := by
    have hρqy_lt : ρ * q * |y| < 1 / 4 := by
      have hnn : 0 ≤ ρ * q * |y| := by positivity
      have hsq : (ρ * q * |y|) ^ 2 < (1 / 4 : ℝ) ^ 2 := by linarith only [hρqy_sq]
      nlinarith only [hsq, hnn]
    have hinv5 : 1 / Real.sqrt 5 < 9 / 20 := by
      have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ hrt5_pos (by norm_num)]
      have hsq : (20 : ℝ) ^ 2 < (9 * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, hrt5_pos]
    have hwz_nn : 0 ≤ |w| / z := by positivity
    have h1 : |w| / z * (1 / Real.sqrt 5) < (19 / 50) * (9 / 20) := by
      have hpos5 : 0 < 1 / Real.sqrt 5 := by positivity
      nlinarith only [hwz_lt, hinv5, hwz_nn, hpos5]
    have hnn_y : 0 ≤ ρ * q * |y| := by positivity
    have hnn_w : 0 ≤ |w| / z * (1 / Real.sqrt 5) := by positivity
    nlinarith only [hρqy_lt, h1, hnn_y, hnn_w]
  have hT2_le : 4 * (ρ * q * |y|) ^ 2 / (ρ * s) ≤ 39 / 100 := by
    rw [div_le_iff₀ (by linarith only [hρs_ge] : 0 < ρ * s)]
    linarith only [hρqy_sq, hρs_ge]
  have hT3_le : 2 * ((ρ * q * |y|) * Real.sqrt (H11 * H44)) / (ρ * s) ≤ 19 / 100 := by
    have hD_fac : D * (4 / 5 - D) ≤ (28 / 155) * (4 / 5 - 28 / 155) := by
      have h_id : (28 / 155) * (4 / 5 - 28 / 155) - D * (4 / 5 - D) =
          (28 / 155 - D) * (4 / 5 - 28 / 155 - D) := by ring
      have hnn : 0 ≤ (28 / 155 - D) * (4 / 5 - 28 / 155 - D) := by
        nlinarith only [hD_nn, hD_le_const]
      linarith only [h_id, hnn]
    have hprod_sq : ((ρ * q * |y|) * Real.sqrt (H11 * H44)) ^ 2 ≤ 35 / 10000 := by
      have h1 : ((ρ * q * |y|) * Real.sqrt (H11 * H44)) ^ 2 =
          ρ ^ 2 * q ^ 2 * (y ^ 2 * H44) * H11 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg hH11_nn hH44_nn)]
        ring
      rw [h1]
      have h2 : ρ ^ 2 * q ^ 2 * (y ^ 2 * H44) * H11 ≤
          ρ ^ 2 * q ^ 2 * (D ^ 2 / 15) * (4 / 5 - D) := by
        have ha : ρ ^ 2 * q ^ 2 * (y ^ 2 * H44) ≤ ρ ^ 2 * q ^ 2 * (D ^ 2 / 15) :=
          mul_le_mul_of_nonneg_left hyH44_sq (by positivity)
        exact mul_le_mul ha hH11_le hH11_nn (by positivity)
      have h3 : ρ ^ 2 * q ^ 2 * (D ^ 2 / 15) * (4 / 5 - D) =
          (ρ ^ 2 * q ^ 2 * D) * (D * (4 / 5 - D)) / 15 := by ring
      have h4 : (ρ ^ 2 * q ^ 2 * D) * (D * (4 / 5 - D)) / 15 ≤
          (9261 / 19840) * ((28 / 155) * (4 / 5 - 28 / 155)) / 15 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hρ2q2D_le hD_fac (mul_nonneg hD_nn (by linarith only [hD_le_const])) (by norm_num)
      linarith only [h2, h3, h4]
    have hprod_le : (ρ * q * |y|) * Real.sqrt (H11 * H44) ≤ 6 / 100 := by
      have hnn : 0 ≤ (ρ * q * |y|) * Real.sqrt (H11 * H44) := by positivity
      have hsq : ((ρ * q * |y|) * Real.sqrt (H11 * H44)) ^ 2 ≤ (6 / 100 : ℝ) ^ 2 := by
        linarith only [hprod_sq]
      nlinarith only [hsq, hnn]
    rw [div_le_iff₀ (by linarith only [hρs_ge] : 0 < ρ * s)]
    linarith only [hprod_le, hρs_ge]
  linarith only [hcomb, hLHS_ge, hT1_lt, hT2_le, hT3_le]

/-- Immediate corollary: conditional scalar lower bound `2499 / 16 < J` under the same
normalized 4D rank-1 KYP scalar premises. -/
theorem rank1_kyp_universal_lower_bound_2499_16
    (ρ q z w y a b H11 H44 : ℝ)
    (hρ_gt : 1 < ρ) (hρ_lt : ρ < 7 / 5)
    (hq_pos : 0 < q) (hz_pos : 0 < z)
    (hZ_trace : (15 / 4) * (z ^ 2 + w ^ 2) ≤ 4 * (q * z) - 2)
    (hD_nn : 0 ≤ 14 / 5 - 4 * ρ * (q * z))
    (hH11_nn : 0 ≤ H11)
    (hH11_le : H11 ≤ 4 / 5 - (14 / 5 - 4 * ρ * (q * z)))
    (hH44_nn : 0 ≤ H44)
    (hH44_eq : H44 = 7 / 5 + 4 * ρ * q * b * y)
    (hH44_y_lo : (15 / 4) * y ^ 2 ≤ H44)
    (hH44_y_hi : (15 / 4) * y ^ 2 + H44 ≤ 14 / 5 - 4 * ρ * (q * z))
    (hH14_psd : (2 * ρ * q * (y + b * z - a * w)) ^ 2 ≤ H11 * H44)
    (hab_diff : |a| ≤ |b| + 1 / Real.sqrt 5)
    (hJ_gt_147 : 147 < 32 * q ^ 2 * ρ * (7 - 5 * ρ)) :
    2499 / 16 < 32 * q ^ 2 * ρ * (7 - 5 * ρ) := by
  have h := rank1_kyp_universal_lower_bound_1323_8 ρ q z w y a b H11 H44
    hρ_gt hρ_lt hq_pos hz_pos hZ_trace hD_nn hH11_nn hH11_le hH44_nn hH44_eq
    hH44_y_lo hH44_y_hi hH14_psd hab_diff hJ_gt_147
  linarith

/-- Fixed 4D rank-1 singular-corner polynomial inequalities and constant comparison:
1. On `[0, 8]`: `16 (1 + 3 x)^2 > 9 (1 + x)(1 + 6 x + x^2)`.
2. On `[0, 6]`:
   `511 (1 + 3 x)^2 - 361 (1 + x)(1 + 6 x + x^2) = (6 - x)(361 x^2 + 94 x + 25) ≥ 0`.
3. Algebraic constant identity `64 * ((35/96) √(7/12) (19/√511))^2 = 442225 / 126144 > 2025 / 1024`.
Connecting these polynomial inequalities to asymptotic `liminf δ J` lower bounds for the 4D rank-1
KYP singular corner relies on an external asymptotic reduction not proved in this file. -/
theorem rank1_kyp_singular_corner_polynomial_bounds :
    (∀ x : ℝ, 0 ≤ x → x ≤ 8 →
      9 * (1 + x) * (1 + 6 * x + x ^ 2) < 16 * (1 + 3 * x) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 6 →
      361 * (1 + x) * (1 + 6 * x + x ^ 2) ≤ 511 * (1 + 3 * x) ^ 2) ∧
    (64 * ((35 : ℝ) / 96 * Real.sqrt (7 / 12) * (19 / Real.sqrt 511)) ^ 2 =
      442225 / 126144) ∧
    ((2025 : ℝ) / 1024 < 442225 / 126144) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx0 hx8
    have h_id : 16 * (1 + 3 * x) ^ 2 - 9 * (1 + x) * (1 + 6 * x + x ^ 2) =
        7 + 33 * x + 9 * x ^ 2 * (9 - x) := by ring
    have hpos : 0 < 7 + 33 * x + 9 * x ^ 2 * (9 - x) := by nlinarith only [hx0, hx8, sq_nonneg x]
    linarith only [h_id, hpos]
  · intro x hx0 hx6
    have h_id : 511 * (1 + 3 * x) ^ 2 - 361 * (1 + x) * (1 + 6 * x + x ^ 2) =
        (6 - x) * (361 * x ^ 2 + 94 * x + 25) := by ring
    have hnn : 0 ≤ (6 - x) * (361 * x ^ 2 + 94 * x + 25) := by nlinarith only [hx0, hx6, sq_nonneg x]
    linarith only [h_id, hnn]
  · have h511 : Real.sqrt 511 ^ 2 = 511 := Real.sq_sqrt (by norm_num)
    have h712 : Real.sqrt (7 / 12) ^ 2 = 7 / 12 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [inv_pow, h511, h712]
    norm_num
  · norm_num

/-! ### Section 2: Near-Scalar Non-Diagonal Expander Damping & Commuting Edge Annihilation -/

/-- Exact symplectic trace identity: for symmetric `H`, `H_inv` with `H * H_inv = I`, and any
symmetric `2n × 2n` block metric `P = [[X, K], [K^T, Y]]`, the weighted Lyapunov defect
`R (S_H^T P + P S_H)` with `R = diag(H^{-1}, I)` has identically zero trace. -/
theorem expander_symplectic_trace_identity {n : Type*} [Fintype n] [DecidableEq n]
    (H H_inv K : Matrix n n ℝ)
    (hH_sym : Hᵀ = H) (hH_inv_sym : H_invᵀ = H_inv)
    (hH_inv : H_inv * H = 1) :
    Matrix.trace (H_inv * (-(H * Kᵀ) - K * H)) + Matrix.trace (K + Kᵀ) = 0 := by
  have h1 : Matrix.trace (H_inv * (-(H * Kᵀ) - K * H)) =
      -(Matrix.trace (H_inv * H * Kᵀ)) - Matrix.trace (H_inv * K * H) := by
    rw [mul_sub, mul_neg, Matrix.trace_sub, Matrix.trace_neg, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : Matrix.trace (H_inv * H * Kᵀ) = Matrix.trace Kᵀ := by
    rw [hH_inv, Matrix.one_mul]
  have h3 : Matrix.trace (H_inv * K * H) = Matrix.trace K := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hcomm : H * H_inv = 1 := by
      have ht := congrArg Matrix.transpose hH_inv
      rw [Matrix.transpose_mul, hH_sym, hH_inv_sym, Matrix.transpose_one] at ht
      exact ht
    rw [← Matrix.mul_assoc, hcomm, Matrix.one_mul]
  rw [h1, h2, h3, Matrix.trace_add]
  ring

/-- One-line scalar sum-of-squares identity eliminating the `(1 + h/c)` blowup from the
square-root commutator inequality: for all real `a, b` and `u, v ≥ 0`,
`(a - u v b)^2 ≤ (a - u^2 b)^2 + (a - v^2 b)^2`. -/
theorem eigenbasis_sqrt_commutator_sos_identity (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (a - u * v * b) ^ 2 ≤ (a - u ^ 2 * b) ^ 2 + (a - v ^ 2 * b) ^ 2 := by
  have h_id :
      ((a - u ^ 2 * b) ^ 2 + (a - v ^ 2 * b) ^ 2) - (a - u * v * b) ^ 2 =
        (a - (u ^ 2 + v ^ 2 - u * v) * b) ^ 2 + 2 * u * v * (u - v) ^ 2 * b ^ 2 := by
    ring
  have hnn : 0 ≤ (a - (u ^ 2 + v ^ 2 - u * v) * b) ^ 2 + 2 * u * v * (u - v) ^ 2 * b ^ 2 := by
    have h1 : 0 ≤ (a - (u ^ 2 + v ^ 2 - u * v) * b) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 2 * u * v * (u - v) ^ 2 * b ^ 2 := by positivity
    linarith only [h1, h2]
  linarith only [h_id, hnn]

/-- Matrix-level eigenbasis corollary: for symmetric `A, B` and nonnegative eigenvalues `u_i = √λ_i`,
`‖A - diag(u) B diag(u)‖_F^2 ≤ 2 ‖A - diag(u^2) B‖_F^2`, completely independent of `h/c`. -/
theorem eigenbasis_sqrt_commutator_frobenius_bound {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (u : n → ℝ)
    (hA_sym : ∀ i j, A i j = A j i) (hB_sym : ∀ i j, B i j = B j i)
    (hu_nn : ∀ i, 0 ≤ u i) :
    ∑ i : n, ∑ j : n, (A i j - u i * u j * B i j) ^ 2 ≤
      2 * ∑ i : n, ∑ j : n, (A i j - u i ^ 2 * B i j) ^ 2 := by
  have h_pt :
      ∑ i : n, ∑ j : n, (A i j - u i * u j * B i j) ^ 2 ≤
        ∑ i : n, ∑ j : n, ((A i j - u i ^ 2 * B i j) ^ 2 + (A i j - u j ^ 2 * B i j) ^ 2) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      eigenbasis_sqrt_commutator_sos_identity (A i j) (B i j) (u i) (u j) (hu_nn i) (hu_nn j)
  have h_swap :
      ∑ i : n, ∑ j : n, (A i j - u j ^ 2 * B i j) ^ 2 =
        ∑ i : n, ∑ j : n, (A i j - u i ^ 2 * B i j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hA_sym i j, hB_sym i j]
  have h_split :
      ∑ i : n, ∑ j : n, ((A i j - u i ^ 2 * B i j) ^ 2 + (A i j - u j ^ 2 * B i j) ^ 2) =
        2 * ∑ i : n, ∑ j : n, (A i j - u i ^ 2 * B i j) ^ 2 := by
    simp only [Finset.sum_add_distrib]
    rw [h_swap]
    ring
  linarith [h_pt, h_split]

/-- Conditional scalar non-diagonal damping floor:
assuming independent scalar bounds representing the Lyapunov commutator upper bound
`normC2 ≤ κ^2 n D η`, the `h/c`-free eigenbasis SOS bound `normR02 ≤ 2 normC2`, the edge-residual
lower bound `2 M q^2 ≤ normR02`, and the separator count bound `h_0 n / 8 ≤ M`, this proves
`h_0 q^2 / (8 κ^2 D) ≤ η`. Establishing those four scalar estimates for a concrete graph and
Lyapunov inequality `2 η P - (S_H^T P + P S_H) ≥ 0` is an external caller premise. -/
theorem expander_nondiagonal_damping_floor_sharpened
    (n M h0 q κ D η normC2 normR02 : ℝ)
    (hn_pos : 0 < n) (hκ_pos : 0 < κ) (hD_pos : 0 < D)
    (hC_up : normC2 ≤ κ ^ 2 * n * D * η)
    (hR0_up : normR02 ≤ 2 * normC2)
    (hR0_lo : 2 * M * q ^ 2 ≤ normR02)
    (hM_lo : h0 * n / 8 ≤ M) :
    h0 * q ^ 2 / (8 * κ ^ 2 * D) ≤ η := by
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have h1 : h0 * n / 8 * q ^ 2 ≤ M * q ^ 2 := mul_le_mul_of_nonneg_right hM_lo hq2_nn
  have h2 : M * q ^ 2 ≤ κ ^ 2 * n * D * η := by linarith [hR0_lo, hR0_up, hC_up]
  have h3 : h0 * q ^ 2 * n ≤ (8 * κ ^ 2 * D) * η * n := by linarith [h1, h2]
  have h4 : h0 * q ^ 2 ≤ (8 * κ ^ 2 * D) * η := by nlinarith [h3, hn_pos]
  rw [div_le_iff₀ (by positivity : 0 < 8 * κ ^ 2 * D)]
  linarith [h4]

/-- Conditional scalar formula evaluation at `(c = 1, d = 3, h = 7, κ = 3/2, h_0 = 1/10, q = 1/4, D = 456)`:
evaluates the `h/c`-free formula `h_0 q^2 / (8 κ^2 D) = 1 / 1313280` versus the Sylvester formula
`h_0 q^2 / (8 (1 + h/c) κ^2 D) = 1 / 10506240` (exact ratio `8`), without instantiating a concrete
graph or proving the Lyapunov/separator premises for it. -/
theorem expander_damping_benchmark_8x_sharpening :
    let c : ℝ := 1
    let d : ℝ := 3
    let h : ℝ := c + 2 * d
    let κ : ℝ := 3 / 2
    let h0 : ℝ := 1 / 10
    let q : ℝ := (κ + 1 - (c + d) * (κ - 1)) / 2
    let D : ℝ := 8 + 4 * h * (1 + h) * (1 + 1 / c)
    h0 * q ^ 2 / (8 * (1 + h / c) * κ ^ 2 * D) = 1 / 10506240 ∧
    h0 * q ^ 2 / (8 * κ ^ 2 * D) = 1 / 1313280 ∧
    (1 : ℝ) / 1313280 = 8 * (1 / 10506240) := by
  norm_num

/-- Triangle-free commuting total-edge-annihilation counterexample:
for every finite `d`-regular triangle-free graph adjacency matrix `A` and every `c > 0`,
`H = (c + d) I - A` and `Y = (c + d) I + A` satisfy:
1. `H * Y = Y * H` (exact commutation),
2. `Y` is symmetric and `c ∑ x_i^2 ≤ ∑_{i,j} x_i Y_{ij} x_j ≤ (c + 2 d) ∑ x_i^2` (strict SPD),
3. `(H * Y) i j = 0` on EVERY edge `i ~ j` of `G` (100% edge annihilation in `X = H Y`). -/
theorem triangle_free_commuting_total_edge_annihilation {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (c d : ℝ)
    (hA_sym : ∀ i j, A i j = A j i)
    (hA_diag : ∀ i, A i i = 0)
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_deg : ∀ i, ∑ j : n, A i j = d)
    (hA_tri_free : ∀ i j, A i j ≠ 0 → ∑ k : n, A i k * A k j = 0) :
    let H : Matrix n n ℝ := (c + d) • (1 : Matrix n n ℝ) - A
    let Y : Matrix n n ℝ := (c + d) • (1 : Matrix n n ℝ) + A
    H * Y = Y * H ∧
    (∀ x : n → ℝ,
      c * ∑ i : n, x i ^ 2 ≤ ∑ i : n, ∑ j : n, x i * Y i j * x j ∧
      ∑ i : n, ∑ j : n, x i * Y i j * x j ≤ (c + 2 * d) * ∑ i : n, x i ^ 2) ∧
    (∀ i j : n, A i j ≠ 0 → (H * Y) i j = 0) := by
  intro H Y
  have hHY_eq : H * Y = (c + d) ^ 2 • (1 : Matrix n n ℝ) - A * A := by
    dsimp [H, Y]
    rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, pow_two]
    abel
  have hYH_eq : Y * H = (c + d) ^ 2 • (1 : Matrix n n ℝ) - A * A := by
    dsimp [H, Y]
    rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, pow_two]
    abel
  refine ⟨by rw [hHY_eq, hYH_eq], ?_, ?_⟩
  · intro x
    have hdiag_sum :
        ∑ i : n, ∑ j : n, x i * ((c + d) • (1 : Matrix n n ℝ)) i j * x j =
          (c + d) * ∑ i : n, x i ^ 2 := by
      have h_in : ∀ i : n,
          ∑ j : n, x i * ((c + d) • (1 : Matrix n n ℝ)) i j * x j = (c + d) * x i ^ 2 := by
        intro i
        have h_term : ∀ j : n,
            x i * ((c + d) • (1 : Matrix n n ℝ)) i j * x j =
              if i = j then (c + d) * x i ^ 2 else 0 := by
          intro j
          rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs with h
          · subst h; ring
          · ring
        simp_rw [h_term]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [h_in, ← Finset.mul_sum]
    have hY_split :
        ∑ i : n, ∑ j : n, x i * Y i j * x j =
          (c + d) * ∑ i : n, x i ^ 2 + ∑ i : n, ∑ j : n, A i j * (x i * x j) := by
      have h_rew : ∀ i j : n,
          x i * Y i j * x j =
            x i * ((c + d) • (1 : Matrix n n ℝ)) i j * x j + A i j * (x i * x j) := by
        intro i j; dsimp [Y]; ring
      calc ∑ i : n, ∑ j : n, x i * Y i j * x j
          = ∑ i : n, ∑ j : n, (x i * ((c + d) • (1 : Matrix n n ℝ)) i j * x j + A i j * (x i * x j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h_rew i j
        _ = (∑ i : n, ∑ j : n, x i * ((c + d) • (1 : Matrix n n ℝ)) i j * x j) +
            ∑ i : n, ∑ j : n, A i j * (x i * x j) := by
            simp only [Finset.sum_add_distrib]
        _ = (c + d) * ∑ i : n, x i ^ 2 + ∑ i : n, ∑ j : n, A i j * (x i * x j) := by
            rw [hdiag_sum]
    have hdeg_sq :
        ∑ i : n, ∑ j : n, A i j * (x i ^ 2 + x j ^ 2) = 2 * d * ∑ i : n, x i ^ 2 := by
      have h_split :
          ∑ i : n, ∑ j : n, A i j * (x i ^ 2 + x j ^ 2) =
            (∑ i : n, ∑ j : n, A i j * x i ^ 2) + (∑ i : n, ∑ j : n, A i j * x j ^ 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      have h_left : ∑ i : n, ∑ j : n, A i j * x i ^ 2 = d * ∑ i : n, x i ^ 2 := by
        have h_in : ∀ i : n, ∑ j : n, A i j * x i ^ 2 = d * x i ^ 2 := by
          intro i; rw [← Finset.sum_mul, hA_deg i]
        simp_rw [h_in, ← Finset.mul_sum]
      have h_right : ∑ i : n, ∑ j : n, A i j * x j ^ 2 = d * ∑ i : n, x i ^ 2 := by
        rw [Finset.sum_comm]
        have h_in : ∀ j : n, ∑ i : n, A i j * x j ^ 2 = d * x j ^ 2 := by
          intro j
          rw [← Finset.sum_mul]
          have : ∑ i : n, A i j = ∑ i : n, A j i := Finset.sum_congr rfl fun i _ => hA_sym i j
          rw [this, hA_deg j]
        simp_rw [h_in, ← Finset.mul_sum]
      rw [h_split, h_left, h_right]; ring
    have h_lo_A : -(d * ∑ i : n, x i ^ 2) ≤ ∑ i : n, ∑ j : n, A i j * (x i * x j) := by
      have h_nn : 0 ≤ ∑ i : n, ∑ j : n, A i j * (x i + x j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hA_nn i j) (sq_nonneg _)
      have h_exp :
          ∑ i : n, ∑ j : n, A i j * (x i + x j) ^ 2 =
            ∑ i : n, ∑ j : n, A i j * (x i ^ 2 + x j ^ 2) +
              2 * ∑ i : n, ∑ j : n, A i j * (x i * x j) := by
        have : ∀ i j : n, A i j * (x i + x j) ^ 2 =
            A i j * (x i ^ 2 + x j ^ 2) + 2 * (A i j * (x i * x j)) := fun i j => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [h_nn, h_exp, hdeg_sq]
    have h_hi_A : ∑ i : n, ∑ j : n, A i j * (x i * x j) ≤ d * ∑ i : n, x i ^ 2 := by
      have h_nn : 0 ≤ ∑ i : n, ∑ j : n, A i j * (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hA_nn i j) (sq_nonneg _)
      have h_exp :
          ∑ i : n, ∑ j : n, A i j * (x i - x j) ^ 2 =
            ∑ i : n, ∑ j : n, A i j * (x i ^ 2 + x j ^ 2) -
              2 * ∑ i : n, ∑ j : n, A i j * (x i * x j) := by
        have : ∀ i j : n, A i j * (x i - x j) ^ 2 =
            A i j * (x i ^ 2 + x j ^ 2) - 2 * (A i j * (x i * x j)) := fun i j => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [h_nn, h_exp, hdeg_sq]
    constructor <;> linarith [hY_split, h_lo_A, h_hi_A]
  · intro i j hAij
    have hne : i ≠ j := by
      intro heq; subst heq; exact hAij (hA_diag i)
    rw [hHY_eq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, ite_false,
      smul_eq_mul, mul_zero, zero_sub, Matrix.mul_apply]
    rw [hA_tri_free i j hAij, neg_zero]

/-! ### Section 3: Hall Operator Principal Symbol, Nelson Obstruction, and Linear-Null Ray -/

/-- Exact 3D vector cross product on `Fin 3 → ℝ`. -/
def vec3Cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => a 1 * b 2 - a 2 * b 1
  | 1 => a 2 * b 0 - a 0 * b 2
  | 2 => a 0 * b 1 - a 1 * b 0

/-- Exact 3D Euclidean dot product on `Fin 3 → ℝ`. -/
def vec3Dot (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Hall principal symbol polynomial identity: `ξ × ((ξ × v) × B) = (B · ξ) (ξ × v)`. -/
theorem hall_principal_symbol_cross_identity (ξ v B : Fin 3 → ℝ) :
    vec3Cross ξ (vec3Cross (vec3Cross ξ v) B) = fun i => vec3Dot B ξ * vec3Cross ξ v i := by
  ext i
  fin_cases i <;> simp [vec3Cross, vec3Dot] <;> ring

/-- ABC Beltrami field `B(x, y, z) = (5 sin z + cos y, sin x + 5 cos z, sin y + cos x)`:
1. Globally `3 ≤ ‖B(x, y, z)‖ ≤ 7` (i.e. `9 ≤ ‖B(x, y, z)‖^2 ≤ 49`).
2. Directly from the coordinate definitions, `B(0, 0, 0) = (1, 5, 1)` and all nine coordinate
   partial derivatives (`HasDerivAt`) at `(0, 0, 0)` equal `DB0 = [[0, 0, 5], [1, 0, 0], [0, 1, 0]]`,
   so the characteristic covector `ξ_0 = (1, 0, -1)` satisfies `B(0, 0, 0) · ξ_0 = 0` and
   `ξ_0^T DB0 ξ_0 = -5`. -/
theorem abc_beltrami_nelson_obstruction_and_bounds (x y z : ℝ) :
    let B1 : ℝ → ℝ → ℝ → ℝ := fun _ b c => 5 * Real.sin c + Real.cos b
    let B2 : ℝ → ℝ → ℝ → ℝ := fun a _ c => Real.sin a + 5 * Real.cos c
    let B3 : ℝ → ℝ → ℝ → ℝ := fun a b _ => Real.sin b + Real.cos a
    let B0 : Fin 3 → ℝ := ![B1 0 0 0, B2 0 0 0, B3 0 0 0]
    let ξ0 : Fin 3 → ℝ := ![1, 0, -1]
    let DB0 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 5; 1, 0, 0; 0, 1, 0]
    (9 ≤ B1 x y z ^ 2 + B2 x y z ^ 2 + B3 x y z ^ 2 ∧
      B1 x y z ^ 2 + B2 x y z ^ 2 + B3 x y z ^ 2 ≤ 49) ∧
    (B0 = ![1, 5, 1] ∧
      HasDerivAt (fun t => B1 t 0 0) (DB0 0 0) 0 ∧
      HasDerivAt (fun t => B1 0 t 0) (DB0 0 1) 0 ∧
      HasDerivAt (fun t => B1 0 0 t) (DB0 0 2) 0 ∧
      HasDerivAt (fun t => B2 t 0 0) (DB0 1 0) 0 ∧
      HasDerivAt (fun t => B2 0 t 0) (DB0 1 1) 0 ∧
      HasDerivAt (fun t => B2 0 0 t) (DB0 1 2) 0 ∧
      HasDerivAt (fun t => B3 t 0 0) (DB0 2 0) 0 ∧
      HasDerivAt (fun t => B3 0 t 0) (DB0 2 1) 0 ∧
      HasDerivAt (fun t => B3 0 0 t) (DB0 2 2) 0 ∧
      vec3Dot B0 ξ0 = 0 ∧
      ∑ i : Fin 3, ∑ j : Fin 3, ξ0 i * DB0 i j * ξ0 j = -5) := by
  intro B1 B2 B3 B0 ξ0 DB0
  constructor
  · have hsz : Real.sin z ^ 2 + Real.cos z ^ 2 = 1 := Real.sin_sq_add_cos_sq z
    have hsy : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
    have hsx : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    set v12_sq : ℝ := Real.cos y ^ 2 + Real.sin x ^ 2 + (Real.sin y + Real.cos x) ^ 2
    have h_v12_sq : v12_sq ≤ 4 := by
      have h1 : 2 * Real.sin y * Real.cos x ≤ Real.sin y ^ 2 + Real.cos x ^ 2 := by
        nlinarith only [sq_nonneg (Real.sin y - Real.cos x)]
      dsimp [v12_sq]
      nlinarith only [hsy, hsx, h1]
    have h_v12_nn : 0 ≤ v12_sq := by dsimp [v12_sq]; positivity
    set dot5 : ℝ := 5 * Real.sin z * Real.cos y + 5 * Real.cos z * Real.sin x
    have h_inner_sq : dot5 ^ 2 ≤ 25 * v12_sq := by
      have hcs : (Real.sin z * Real.cos y + Real.cos z * Real.sin x) ^ 2 ≤
          (Real.sin z ^ 2 + Real.cos z ^ 2) * (Real.cos y ^ 2 + Real.sin x ^ 2) := by
        nlinarith only [sq_nonneg (Real.sin z * Real.sin x - Real.cos z * Real.cos y)]
      have hnn3 : 0 ≤ (Real.sin y + Real.cos x) ^ 2 := sq_nonneg _
      have hdot5_eq : dot5 ^ 2 = 25 * (Real.sin z * Real.cos y + Real.cos z * Real.sin x) ^ 2 := by
        dsimp [dot5]; ring
      dsimp [v12_sq]
      nlinarith only [hcs, hsz, hnn3, hdot5_eq]
    set s12 : ℝ := Real.sqrt v12_sq
    have hs12_nn : 0 ≤ s12 := Real.sqrt_nonneg _
    have hs12_sq : s12 ^ 2 = v12_sq := Real.sq_sqrt h_v12_nn
    have hs12_le : s12 ≤ 2 := by nlinarith only [hs12_sq, h_v12_sq, hs12_nn]
    have h_dot_sq : dot5 ^ 2 ≤ (5 * s12) ^ 2 := by
      rw [mul_pow, hs12_sq]; linarith only [h_inner_sq]
    have h_dot_lo : -(5 * s12) ≤ dot5 := by nlinarith only [h_dot_sq, hs12_nn]
    have h_dot_hi : dot5 ≤ 5 * s12 := by nlinarith only [h_dot_sq, hs12_nn]
    have h_decomp : B1 x y z ^ 2 + B2 x y z ^ 2 + B3 x y z ^ 2 = 25 + 2 * dot5 + s12 ^ 2 := by
      rw [hs12_sq]
      dsimp [B1, B2, B3, dot5, v12_sq]
      linear_combination 25 * hsz
    constructor
    · nlinarith only [h_decomp, h_dot_lo, hs12_le, hs12_nn]
    · nlinarith only [h_decomp, h_dot_hi, hs12_le, hs12_nn]
  · have hB0_eq : B0 = ![1, 5, 1] := by
      ext i; fin_cases i <;> simp [B0, B1, B2, B3]
    refine ⟨hB0_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [B1, DB0] using hasDerivAt_const (0 : ℝ) (5 * Real.sin 0 + Real.cos 0)
    · simpa [B1, DB0] using (Real.hasDerivAt_cos 0).const_add (5 * Real.sin 0)
    · simpa [B1, DB0] using ((Real.hasDerivAt_sin 0).const_mul 5).add_const (Real.cos 0)
    · simpa [B2, DB0] using (Real.hasDerivAt_sin 0).add_const (5 * Real.cos 0)
    · simpa [B2, DB0] using hasDerivAt_const (0 : ℝ) (Real.sin 0 + 5 * Real.cos 0)
    · simpa [B2, DB0] using ((Real.hasDerivAt_cos 0).const_mul 5).const_add (Real.sin 0)
    · simpa [B3, DB0] using (Real.hasDerivAt_cos 0).const_add (Real.sin 0)
    · simpa [B3, DB0] using (Real.hasDerivAt_sin 0).add_const (Real.cos 0)
    · simpa [B3, DB0] using hasDerivAt_const (0 : ℝ) (Real.sin 0 + Real.cos 0)
    · rw [hB0_eq]; dsimp [vec3Dot, ξ0]; norm_num
    · simp [Fin.sum_univ_three, ξ0, DB0]

/-- Linear-null field `B(x, y, z) = (x, y, -2 z)`:
1. On a sphere of radius `R > 0`, `B · n = R (1 - 3 cos^2 θ)` vanishes at `cos^2 θ = 1/3`.
2. Along the positive `z`-axis, `z(s) = z_0 (1 - 2 v_0 s)^2`, `ξ_z(s) = v_0 / (1 - 2 v_0 s)`
   is an exact Hamilton ray for `h_+ = -2 z ξ_z^2` reaching the null `z = 0` at finite time
   `s_* = 1 / (2 v_0)`. -/
theorem linear_null_characteristic_latitude_and_hamilton_ray
    (R θ z0 v0 : ℝ) (hR : 0 < R) (hz0 : 0 < z0) (hv0 : 0 < v0) :
    (let x : ℝ := R * Real.sin θ
     let z : ℝ := R * Real.cos θ
     (x * (x / R) + (-2 * z) * (z / R) = R * (1 - 3 * Real.cos θ ^ 2))) ∧
    (∀ s : ℝ, s < 1 / (2 * v0) →
      let zf : ℝ → ℝ := fun t => z0 * (1 - 2 * v0 * t) ^ 2
      let ξf : ℝ → ℝ := fun t => v0 / (1 - 2 * v0 * t)
      HasDerivAt zf (-4 * zf s * ξf s) s ∧
      HasDerivAt ξf (2 * ξf s ^ 2) s ∧
      (-2 * zf s * ξf s ^ 2 = -2 * z0 * v0 ^ 2)) ∧
    (z0 * (1 - 2 * v0 * (1 / (2 * v0))) ^ 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hsc := Real.sin_sq_add_cos_sq θ
    have h1 : R * Real.sin θ * (R * Real.sin θ / R) + (-2 * (R * Real.cos θ)) * (R * Real.cos θ / R) =
        R * (Real.sin θ ^ 2 - 2 * Real.cos θ ^ 2) := by
      field_simp [hR.ne']; ring
    rw [h1]
    linear_combination R * hsc
  · intro s hs
    have h1m_pos : 0 < 1 - 2 * v0 * s := by
      have : 2 * v0 * s < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * v0)).mp hs |> fun h => by linarith
      linarith
    have h_lin : HasDerivAt (fun t : ℝ => 1 - 2 * v0 * t) (-(2 * v0)) s := by
      have h1 := ((hasDerivAt_id s).const_mul (2 * v0)).const_sub (1 : ℝ)
      simpa only [mul_one, id_eq] using h1
    refine ⟨?_, ?_, ?_⟩
    · have hd := (HasDerivAt.pow h_lin 2).const_mul z0
      have hv : z0 * ((2 : ℕ) * (1 - 2 * v0 * s) ^ (2 - 1) * -(2 * v0)) =
          -4 * (z0 * (1 - 2 * v0 * s) ^ 2) * (v0 / (1 - 2 * v0 * s)) := by
        field_simp [h1m_pos.ne']; norm_num; ring
      rwa [hv] at hd
    · have hd := (HasDerivAt.inv h_lin h1m_pos.ne').const_mul v0
      have hv : v0 * (-(-(2 * v0)) / (1 - 2 * v0 * s) ^ 2) = 2 * (v0 / (1 - 2 * v0 * s)) ^ 2 := by
        field_simp [h1m_pos.ne']
      have heq : (fun t : ℝ => v0 / (1 - 2 * v0 * t)) = (fun t : ℝ => v0 * (1 - 2 * v0 * t)⁻¹) := by
        ext t; exact div_eq_mul_inv v0 _
      rw [heq]
      rwa [hv] at hd
    · field_simp [h1m_pos.ne']
  · field_simp [hv0.ne']; ring

/-! ### Section 4: Scalar Yee Strip Bounds (`12 -> 7` & `D < √5/2`), Exact Schur Transfer,
    and Periodic Stein Certificate Soundness + `ℚ(φ)` Sign Decision -/

/-- Staggered-averaging coefficient bound `|d_τ| ≤ |B_0| e_τ`:
for all `a, b, z ∈ [0, 1]`, `z (a (1 - b) + b (1 - a)) + (1 - z) (1 - a) (1 - b) ≤ 1`. -/
theorem yee_staggered_averaging_unit_bound (a b z : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    z * (a * (1 - b) + b * (1 - a)) + (1 - z) * (1 - a) * (1 - b) ≤ 1 := by
  have h_id :
      1 - (z * (a * (1 - b) + b * (1 - a)) + (1 - z) * (1 - a) * (1 - b)) =
        z * ((1 - a) * (1 - b) + a * b) + (1 - z) * (a + b * (1 - a)) := by
    ring
  have h1 : 0 ≤ z * ((1 - a) * (1 - b) + a * b) := by
    apply mul_nonneg hz0
    nlinarith
  have h2 : 0 ≤ (1 - z) * (a + b * (1 - a)) := by
    apply mul_nonneg (by linarith)
    nlinarith
  linarith [h_id, h1, h2]

/-- Elementary rational bounds on `exp(1/4)`, `exp(1/2)`, `cosh(1/4)^2`, and `cosh(1/2)^2`
derived purely from Mathlib's `Real.exp_bound` (zero external approximations). -/
theorem rational_exp_cosh_strip_bounds :
    Real.exp (1 / 4) < 4 / 3 ∧
    Real.exp (1 / 2) < 5 / 3 ∧
    Real.cosh (1 / 4) ^ 2 < 213 / 200 ∧
    Real.cosh (1 / 2) ^ 2 < 9 / 7 := by
  -- Use `Real.exp_bound` with `n = 5` (order 5 Taylor remainder)
  have h_exp_up : ∀ x : ℝ, |x| ≤ 1 →
      Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + |x| ^ 5 * (6 / (5 * 120)) := by
    intro x hx
    have hb := Real.exp_bound hx (by norm_num : 0 < 5)
    have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    norm_num [Nat.factorial] at hb
    linarith only [(abs_le.mp hb).2]
  have he14 : Real.exp (1 / 4) < 4 / 3 := by
    have h := h_exp_up (1 / 4) (by norm_num)
    norm_num at h; linarith only [h]
  have he12 : Real.exp (1 / 2) < 5 / 3 := by
    have h := h_exp_up (1 / 2) (by norm_num)
    norm_num at h; linarith only [h]
  have hem12 : Real.exp (-(1 / 2)) < 61 / 100 := by
    have h := h_exp_up (-(1 / 2)) (by norm_num)
    norm_num at h; linarith only [h]
  have he1 : Real.exp 1 < 273 / 100 := by
    have h := h_exp_up 1 (by norm_num)
    norm_num at h; linarith only [h]
  have hem1 : Real.exp (-1) < 39 / 100 := by
    have h := h_exp_up (-1) (by norm_num)
    norm_num at h; linarith only [h]
  have hc14 : Real.cosh (1 / 4) ^ 2 < 213 / 200 := by
    have h_id : Real.cosh (1 / 4) ^ 2 = (1 + Real.cosh (1 / 2)) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (1 / 4) * Real.exp (1 / 4) = Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (-(1 / 4)) * Real.exp (-(1 / 4)) = Real.exp (-(1 / 2)) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [h1, h2, h3]
    have h_c12 : Real.cosh (1 / 2) < 113 / 100 := by
      rw [Real.cosh_eq]
      have h12 : Real.exp (1 / 2) < 165 / 100 := by
        have h := h_exp_up (1 / 2) (by norm_num); norm_num at h; linarith
      linarith [h12, hem12]
    linarith [h_id, h_c12]
  have hc12 : Real.cosh (1 / 2) ^ 2 < 9 / 7 := by
    have h_id : Real.cosh (1 / 2) ^ 2 = (1 + Real.cosh 1) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have h2 : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [h1, h2, h3]
    have hc1 : Real.cosh 1 < 11 / 7 := by
      rw [Real.cosh_eq]; linarith [he1, hem1]
    linarith [h_id, hc1]
  exact ⟨he14, he12, hc14, hc12⟩

/-- Elementary bound `sinh(x) ≤ x cosh(x)` for `x ≥ 0` (by convexity / derivative of
`x cosh(x) - sinh(x)`). -/
lemma sinh_le_mul_cosh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
    intro t
    have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 := h1.sub (Real.hasDerivAt_sinh t)
    have hv : 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
    simpa only [id_eq] using hv ▸ h2
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hg_deriv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
  have h0 : g 0 ≤ g x := hg_mono (Set.self_mem_Ici) hx hx
  dsimp [g] at h0
  simp only [zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- Scalar loss and prefactor bounds for the stabilized Yee strip-12 (`loss ≤ 177/784`,
`1 - loss ≥ 607/784`, `exp(τ/2) / (1 - loss) < 2`) and sharpened strip-7
(`loss ≤ 641769/1960000` for `τ ≤ 1/2`, `loss ≤ 270/2401` for `1/2 ≤ τ ≤ 1`,
`exp(τ/2) / (1 - loss) < 2` across all `τ ∈ [0, 1]`).

These bounds are proved purely for the scalar expression `loss` defined below; connecting `loss`
to a weighted stabilized Yee operator (`Re(A_{+,τ}) ≥ (1 - loss) a_0 I`) is an external caller
premise not proved in this file. -/
theorem yee_strip12_and_sharpened_strip7_coercivity_prefactor_two
    (b h r Q τ : ℝ)
    (hb : 0 ≤ b) (hh : 0 < h) (hr : 0 < r) (hQ_r : Real.sqrt Q ≤ r)
    (hQ_grid : Real.sqrt Q ≤ 2 * Real.sqrt 2 / h)
    (hτ_nn : 0 ≤ τ) (hτ_le1 : τ ≤ 1) :
    let ct : ℝ := Real.cosh (τ / 2)
    let u : ℝ := 2 * Real.sinh (τ / 2) / (h * r)
    let loss : ℝ := (1 + b ^ 2 * ct ^ 2) * u ^ 2 + 2 * b * ct * u * (Real.sqrt Q / r)
    (τ ≤ h * r / (12 * (1 + b)) →
      loss ≤ 177 / 784 ∧ Real.exp (τ / 2) / (1 - loss) < 2) ∧
    (τ ≤ h * r / (7 * (1 + b)) →
      (τ ≤ 1 / 2 → loss ≤ 641769 / 1960000 ∧ Real.exp (τ / 2) / (1 - loss) < 2) ∧
      (1 / 2 ≤ τ → loss ≤ 270 / 2401 ∧ Real.exp (τ / 2) / (1 - loss) < 2)) := by
  intro ct u loss
  have ⟨he14, he12, hc14, hc12⟩ := rational_exp_cosh_strip_bounds
  have hct_pos : 0 < ct := Real.cosh_pos _
  have hct_ge1 : 1 ≤ ct := Real.one_le_cosh _
  have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by linarith))) (by positivity)
  have h1pb_pos : 0 < 1 + b := by linarith
  have hfrac_b : (1 + b ^ 2 * ct ^ 2) / (1 + b) ^ 2 ≤ ct ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 + b) ^ 2 * ct ^ 2 - (1 + b ^ 2 * ct ^ 2) = (ct ^ 2 - 1) + 2 * b * ct ^ 2 := by ring
    nlinarith [hct_ge1, hb]
  have h_b_ratio : b / (1 + b) ≤ 1 := by
    rw [div_le_one h1pb_pos]; linarith
  have h_b_quad : b / (1 + b) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - b)]
  have h_u_bound : ∀ D : ℝ, 0 < D → τ ≤ h * r / (D * (1 + b)) → u ≤ ct / (D * (1 + b)) := by
    intro D hD hτD
    have hsh : 2 * Real.sinh (τ / 2) ≤ τ * ct := by
      have := sinh_le_mul_cosh (τ / 2) (by linarith)
      linarith
    have h1 : u ≤ τ * ct / (h * r) := div_le_div_of_nonneg_right hsh (by positivity)
    have h2 : τ * ct / (h * r) ≤ ct / (D * (1 + b)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : τ * (D * (1 + b)) ≤ h * r := (le_div_iff₀ (by positivity)).mp hτD
      nlinarith [h3, hct_pos]
    linarith [h1, h2]
  have h_cosh_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.cosh x ≤ Real.cosh y := by
    intro x y hx hxy
    have hd : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh
    have hm : MonotoneOn Real.cosh (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hd t).deriv]
          exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa [interior_Ici] using ht)))
    exact hm hx (le_trans hx hxy) hxy
  have hct_le_half : ct ^ 2 < 9 / 7 := by
    have hle : ct ≤ Real.cosh (1 / 2) := h_cosh_mono (τ / 2) (1 / 2) (by linarith) (by linarith)
    nlinarith [hle, hc12, hct_pos]
  have hct_le_quarter : τ ≤ 1 / 2 → ct ^ 2 < 213 / 200 := by
    intro hτ12
    have hle : ct ≤ Real.cosh (1 / 4) := h_cosh_mono (τ / 2) (1 / 4) (by linarith) (by linarith)
    nlinarith [hle, hc14, hct_pos]
  have hrt2_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hloss_core : ∀ D : ℝ, 0 < D → τ ≤ h * r / (D * (1 + b)) →
      loss ≤ ct ^ 4 / D ^ 2 + (2 * b / (1 + b)) * (ct ^ 2 / D) * (Real.sqrt Q / r) := by
    intro D hD hτD
    have huD := h_u_bound D hD hτD
    have hterm1 : (1 + b ^ 2 * ct ^ 2) * u ^ 2 ≤ ct ^ 4 / D ^ 2 := by
      have hu2 : u ^ 2 ≤ ct ^ 2 / (D ^ 2 * (1 + b) ^ 2) := by
        have h1 : u * u ≤ (ct / (D * (1 + b))) * (ct / (D * (1 + b))) :=
          mul_self_le_mul_self hu_nn huD
        have h2 : (ct / (D * (1 + b))) * (ct / (D * (1 + b))) = ct ^ 2 / (D ^ 2 * (1 + b) ^ 2) := by
          field_simp [hD.ne', h1pb_pos.ne']
        linarith only [h1, h2, sq u]
      have hmul : (1 + b ^ 2 * ct ^ 2) * u ^ 2 ≤ (1 + b ^ 2 * ct ^ 2) * (ct ^ 2 / (D ^ 2 * (1 + b) ^ 2)) :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      have hrw : (1 + b ^ 2 * ct ^ 2) * (ct ^ 2 / (D ^ 2 * (1 + b) ^ 2)) =
          ((1 + b ^ 2 * ct ^ 2) / (1 + b) ^ 2) * (ct ^ 2 / D ^ 2) := by
        field_simp [hD.ne', h1pb_pos.ne']
      rw [hrw] at hmul
      have hfin := mul_le_mul_of_nonneg_right hfrac_b (by positivity : 0 ≤ ct ^ 2 / D ^ 2)
      linarith only [hmul, hfin, show ct ^ 2 * (ct ^ 2 / D ^ 2) = ct ^ 4 / D ^ 2 by ring]
    have hterm2 : 2 * b * ct * u * (Real.sqrt Q / r) ≤
        (2 * b / (1 + b)) * (ct ^ 2 / D) * (Real.sqrt Q / r) := by
      have hmul : 2 * b * ct * u ≤ 2 * b * ct * (ct / (D * (1 + b))) :=
        mul_le_mul_of_nonneg_left huD (by positivity)
      have hrw : 2 * b * ct * (ct / (D * (1 + b))) = (2 * b / (1 + b)) * (ct ^ 2 / D) := by
        field_simp [hD.ne', h1pb_pos.ne']
      rw [hrw] at hmul
      exact mul_le_mul_of_nonneg_right hmul (div_nonneg (Real.sqrt_nonneg _) hr.le)
    dsimp [loss]
    linarith only [hterm1, hterm2]
  constructor
  · -- Strip-12
    intro hτ12
    have hlc := hloss_core 12 (by norm_num) hτ12
    have hQr_le1 : Real.sqrt Q / r ≤ 1 := (div_le_one hr).mpr hQ_r
    have hloss12 : loss ≤ 177 / 784 := by
      have h1 : ct ^ 4 / 12 ^ 2 < (9 / 7) ^ 2 / 144 := by
        have : ct ^ 4 < (9 / 7) ^ 2 := by nlinarith only [hct_le_half, hct_pos]
        linarith only [this]
      have h2 : (2 * b / (1 + b)) * (ct ^ 2 / 12) * (Real.sqrt Q / r) ≤ 2 * (9 / 7 / 12) * 1 := by
        have ha : (2 * b / (1 + b)) * (ct ^ 2 / 12) ≤ 2 * (9 / 7 / 12) := by
          have h2b : 2 * b / (1 + b) ≤ 2 := by
            have : 2 * b / (1 + b) = 2 * (b / (1 + b)) := by ring
            linarith only [this, h_b_ratio]
          have h2b_nn : 0 ≤ 2 * b / (1 + b) := by positivity
          have hct2_nn : 0 ≤ ct ^ 2 / 12 := by positivity
          nlinarith only [h2b, hct_le_half, h2b_nn, hct2_nn]
        exact mul_le_mul ha hQr_le1 (div_nonneg (Real.sqrt_nonneg _) hr.le) (by norm_num)
      linarith only [hlc, h1, h2]
    refine ⟨hloss12, ?_⟩
    by_cases hhalf : τ ≤ 1 / 2
    · have hexp : Real.exp (τ / 2) < 4 / 3 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith only [hhalf])) he14
      rw [div_lt_iff₀ (by linarith only [hloss12] : 0 < 1 - loss)]
      linarith only [hexp, hloss12]
    · push Not at hhalf
      have hQr_hi : Real.sqrt Q / r ≤ Real.sqrt 2 / (3 * (1 + b)) := by
        have hr_lo : 6 * (1 + b) / h ≤ r := by
          have : 1 / 2 ≤ h * r / (12 * (1 + b)) := le_trans hhalf.le hτ12
          rw [le_div_iff₀ (by positivity)] at this
          rw [div_le_iff₀ hh]; linarith only [this]
        have h1 : Real.sqrt Q / r ≤ (2 * Real.sqrt 2 / h) / (6 * (1 + b) / h) :=
          div_le_div₀ (by positivity) hQ_grid (by positivity) hr_lo
        have h2 : (2 * Real.sqrt 2 / h) / (6 * (1 + b) / h) = Real.sqrt 2 / (3 * (1 + b)) := by
          field_simp [hh.ne', h1pb_pos.ne']; ring
        linarith only [h1, h2]
      have hloss_hi : loss ≤ 15 / 392 := by
        have h1 : ct ^ 4 / 12 ^ 2 < (9 / 7) ^ 2 / 144 := by
          have : ct ^ 4 < (9 / 7) ^ 2 := by nlinarith only [hct_le_half, hct_pos]
          linarith only [this]
        have h2 : (2 * b / (1 + b)) * (ct ^ 2 / 12) * (Real.sqrt Q / r) ≤ 3 / 112 := by
          have ha : (2 * b / (1 + b)) * (ct ^ 2 / 12) * (Real.sqrt Q / r) ≤
              (2 * b / (1 + b)) * (ct ^ 2 / 12) * (Real.sqrt 2 / (3 * (1 + b))) :=
            mul_le_mul_of_nonneg_left hQr_hi (by positivity)
          have hb_eq : (2 * b / (1 + b)) * (ct ^ 2 / 12) * (Real.sqrt 2 / (3 * (1 + b))) =
              (b / (1 + b) ^ 2) * (ct ^ 2 * Real.sqrt 2 / 18) := by
            field_simp [h1pb_pos.ne']; ring
          rw [hb_eq] at ha
          have hc : (b / (1 + b) ^ 2) * (ct ^ 2 * Real.sqrt 2 / 18) ≤ (1 / 4) * ((9 / 7) * (3 / 2) / 18) := by
            apply mul_le_mul h_b_quad _ (by positivity) (by norm_num)
            have : ct ^ 2 * Real.sqrt 2 ≤ (9 / 7) * (3 / 2) :=
              mul_le_mul hct_le_half.le hrt2_lt.le (Real.sqrt_nonneg _) (by norm_num)
            linarith only [this]
          linarith only [ha, hc]
        linarith only [hlc, h1, h2]
      have hexp : Real.exp (τ / 2) < 5 / 3 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith only [hτ_le1])) he12
      rw [div_lt_iff₀ (by linarith only [hloss_hi] : 0 < 1 - loss)]
      linarith only [hexp, hloss_hi]
  · -- Sharpened Strip-7
    intro hτ7
    have hlc := hloss_core 7 (by norm_num) hτ7
    have hQr_le1 : Real.sqrt Q / r ≤ 1 := (div_le_one hr).mpr hQ_r
    constructor
    · intro hhalf
      have hct4 := hct_le_quarter hhalf
      have hloss7_lo : loss ≤ 641769 / 1960000 := by
        have h1 : ct ^ 4 / 7 ^ 2 < (213 / 200) ^ 2 / 49 := by
          have : ct ^ 4 < (213 / 200) ^ 2 := by nlinarith only [hct4, hct_pos]
          linarith only [this]
        have h2 : (2 * b / (1 + b)) * (ct ^ 2 / 7) * (Real.sqrt Q / r) ≤ 2 * (213 / 200 / 7) * 1 := by
          have ha : (2 * b / (1 + b)) * (ct ^ 2 / 7) ≤ 2 * (213 / 200 / 7) := by
            have h2b : 2 * b / (1 + b) ≤ 2 := by
              have : 2 * b / (1 + b) = 2 * (b / (1 + b)) := by ring
              linarith only [this, h_b_ratio]
            have h2b_nn : 0 ≤ 2 * b / (1 + b) := by positivity
            have hct2_nn : 0 ≤ ct ^ 2 / 7 := by positivity
            nlinarith only [h2b, hct4, h2b_nn, hct2_nn]
          exact mul_le_mul ha hQr_le1 (div_nonneg (Real.sqrt_nonneg _) hr.le) (by norm_num)
        linarith only [hlc, h1, h2]
      refine ⟨hloss7_lo, ?_⟩
      have hexp : Real.exp (τ / 2) < 4 / 3 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith only [hhalf])) he14
      rw [div_lt_iff₀ (by linarith only [hloss7_lo] : 0 < 1 - loss)]
      linarith only [hexp, hloss7_lo]
    · intro hhalf
      have hQr_hi : Real.sqrt Q / r ≤ 4 * Real.sqrt 2 / (7 * (1 + b)) := by
        have hr_lo : 7 * (1 + b) / (2 * h) ≤ r := by
          have : 1 / 2 ≤ h * r / (7 * (1 + b)) := le_trans hhalf hτ7
          rw [le_div_iff₀ (by positivity)] at this
          rw [div_le_iff₀ (by positivity)]; linarith only [this]
        have h1 : Real.sqrt Q / r ≤ (2 * Real.sqrt 2 / h) / (7 * (1 + b) / (2 * h)) :=
          div_le_div₀ (by positivity) hQ_grid (by positivity) hr_lo
        have h2 : (2 * Real.sqrt 2 / h) / (7 * (1 + b) / (2 * h)) = 4 * Real.sqrt 2 / (7 * (1 + b)) := by
          field_simp [hh.ne', h1pb_pos.ne']; ring
        linarith only [h1, h2]
      have hloss7_hi : loss ≤ 270 / 2401 := by
        have h1 : ct ^ 4 / 7 ^ 2 < (9 / 7) ^ 2 / 49 := by
          have : ct ^ 4 < (9 / 7) ^ 2 := by nlinarith only [hct_le_half, hct_pos]
          linarith only [this]
        have h2 : (2 * b / (1 + b)) * (ct ^ 2 / 7) * (Real.sqrt Q / r) ≤ 27 / 343 := by
          have ha : (2 * b / (1 + b)) * (ct ^ 2 / 7) * (Real.sqrt Q / r) ≤
              (2 * b / (1 + b)) * (ct ^ 2 / 7) * (4 * Real.sqrt 2 / (7 * (1 + b))) :=
            mul_le_mul_of_nonneg_left hQr_hi (by positivity)
          have hb_eq : (2 * b / (1 + b)) * (ct ^ 2 / 7) * (4 * Real.sqrt 2 / (7 * (1 + b))) =
              (b / (1 + b) ^ 2) * (8 * ct ^ 2 * Real.sqrt 2 / 49) := by
            field_simp [h1pb_pos.ne']; ring
          rw [hb_eq] at ha
          have hc : (b / (1 + b) ^ 2) * (8 * ct ^ 2 * Real.sqrt 2 / 49) ≤
              (1 / 4) * (8 * (9 / 7) * (3 / 2) / 49) := by
            apply mul_le_mul h_b_quad _ (by positivity) (by norm_num)
            have : ct ^ 2 * Real.sqrt 2 ≤ (9 / 7) * (3 / 2) :=
              mul_le_mul hct_le_half.le hrt2_lt.le (Real.sqrt_nonneg _) (by norm_num)
            linarith only [this]
          linarith only [ha, hc]
        linarith only [hlc, h1, h2]
      refine ⟨hloss7_hi, ?_⟩
      have hexp : Real.exp (τ / 2) < 5 / 3 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith only [hτ_le1])) he12
      rw [div_lt_iff₀ (by linarith only [hloss7_hi] : 0 < 1 - loss)]
      linarith only [hexp, hloss7_hi]

/-- Scalar expression negativity witness for `0 < D < √5 / 2`: choosing `b > 0` sufficiently large
makes `τ = 2 / (D (1 + b)) ≤ 1` and drives `4 - (2 sinh(τ/2))^2 - b (2 sinh(τ/2)) √(1 + 4 cosh(τ/2)^2)`
strictly negative. Identifying this scalar expression with `λ_min(Re A_{+,τ})` at a concrete
lattice mode `(θ_x = π, θ_y = 0, θ_z = 0, B_0 = (1, 0, 0), h = 1, η = 1, α = 0)` is an external
caller premise not proved in this file. -/
theorem yee_strip_breakdown_below_sqrt5_div_2 (D : ℝ) (hD_pos : 0 < D) (hD_lt : D < Real.sqrt 5 / 2) :
    ∃ b : ℝ, 0 < b ∧
      let τ : ℝ := 2 / (D * (1 + b))
      τ ≤ 1 ∧
      (4 - (2 * Real.sinh (τ / 2)) ^ 2 -
        b * (2 * Real.sinh (τ / 2)) * Real.sqrt (1 + 4 * Real.cosh (τ / 2) ^ 2)) < 0 := by
  have hgap : 0 < Real.sqrt 5 - 2 * D := by linarith only [hD_lt]
  -- Choose `b > max(2/D, 2 D / (√5 - 2 D))`
  let b : ℝ := max (2 / D) (2 * D / (Real.sqrt 5 - 2 * D)) + 1
  have hb_pos : 0 < b := by
    have hmax_nn : 0 ≤ max (2 / D) (2 * D / (Real.sqrt 5 - 2 * D)) :=
      le_trans (by positivity : (0 : ℝ) ≤ 2 / D) (le_max_left _ _)
    dsimp [b]; linarith only [hmax_nn]
  have hb_gt1 : 2 / D < b := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)
  have hb_gt2 : 2 * D / (Real.sqrt 5 - 2 * D) < b :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨b, hb_pos, ?_, ?_⟩
  · have h1pb : 0 < 1 + b := by linarith only [hb_pos]
    rw [div_le_one (by positivity)]
    have h2lt : 2 < D * b := by
      have h := (div_lt_iff₀ hD_pos).mp hb_gt1
      linarith only [h]
    nlinarith only [hD_pos, h2lt]
  · set τ : ℝ := 2 / (D * (1 + b))
    have hτ_pos : 0 < τ := by positivity
    -- `sinh(u) ≥ u` for `u ≥ 0`
    have hsh_ge : τ ≤ 2 * Real.sinh (τ / 2) := by
      have h_ge : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sinh x := by
        intro x hx
        let g : ℝ → ℝ := fun t => Real.sinh t - t
        have hd : ∀ t : ℝ, HasDerivAt g (Real.cosh t - 1) t := fun t =>
          (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        have hm : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hd t).continuousAt.continuousWithinAt)
            (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
            (fun t _ => by rw [(hd t).deriv]; linarith only [Real.one_le_cosh t])
        have h0 := hm (Set.self_mem_Ici) hx hx
        dsimp [g] at h0; simp only [Real.sinh_zero, sub_self] at h0; linarith only [h0]
      have := h_ge (τ / 2) (by linarith only [hτ_pos])
      linarith only [this]
    have hrt_ge : Real.sqrt 5 ≤ Real.sqrt (1 + 4 * Real.cosh (τ / 2) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hc1 : 1 ≤ Real.cosh (τ / 2) := Real.one_le_cosh _
      nlinarith only [hc1]
    have hprod : 4 < b * τ * Real.sqrt 5 := by
      have h_lt : 2 * D < b * (Real.sqrt 5 - 2 * D) := (div_lt_iff₀ hgap).mp hb_gt2
      have h_lhs : 4 * (D * (1 + b)) < 2 * b * Real.sqrt 5 := by linarith only [h_lt]
      have h_eq : b * τ * Real.sqrt 5 = (2 * b * Real.sqrt 5) / (D * (1 + b)) := by
        dsimp [τ]; ring
      rw [h_eq, lt_div_iff₀ (by positivity)]
      linarith only [h_lhs]
    have hmon : b * τ * Real.sqrt 5 ≤
        b * (2 * Real.sinh (τ / 2)) * Real.sqrt (1 + 4 * Real.cosh (τ / 2) ^ 2) := by
      have h1 : b * τ ≤ b * (2 * Real.sinh (τ / 2)) := mul_le_mul_of_nonneg_left hsh_ge hb_pos.le
      have hnn1 : 0 ≤ b * (2 * Real.sinh (τ / 2)) := le_trans (by positivity) h1
      exact mul_le_mul h1 hrt_ge (Real.sqrt_nonneg _) hnn1
    have hsq_nn : 0 ≤ (2 * Real.sinh (τ / 2)) ^ 2 := sq_nonneg _
    linarith only [hprod, hmon, hsq_nn]

/-- Exact boundary-layer Schur transfer identity, `α ≠ 0` interior-row vanishing corollary, and
concrete 2x2 counterexample:
1. If `D_I A_II + D_B A_BI = α D_I` and `D_I A_IB + D_B A_BB = α D_B` (i.e. `D A = α D`)
   and `x_I` solves the interior equation `A_II x_I + A_IB g = 0`, then
   `α (D_I x_I + D_B g) = D_B (A_BI x_I + A_BB g)`.
2. Whenever `α ≠ 0`, any row `i` of `D` with `D_B i = 0` (strictly interior divergence cell)
   satisfies `(D_I x_I + D_B g) i = 0`.
3. Concrete 2x2 counterexample (`A = [[2, -1], [-1, 2]]`, `D = [1, 1]`, `A_+ = A + D^T D = 3 I`,
   `g = 1`, `x_I = 1/2`, `x_{+,I} = 0`): verifies `D A = 1 · D`, the interior lift equation
   `2 * (1/2) + (-1) * 1 = 0`, nonzero lifted divergence `D E_A(1) = 1 * (1/2) + 1 * 1 = 3/2 ≠ 0`,
   unpenalized Schur complement `S_A = 2 - (-1) * (1/2) * (-1) = 3/2`, stabilized matrix
   `A_+ = A + D^T D = [[3, 0], [0, 3]]` with lift `3 * 0 + 0 * 1 = 0`, and stabilized Schur
   complement `S_{A+} = 3 - 0 * (1/3) * 0 = 3 ≠ 3/2`. -/
theorem schur_transfer_boundary_layer_identity_and_counterexample
    {m I B : Type*} [Fintype m] [Fintype I] [Fintype B]
    (α : ℝ)
    (A_II : Matrix I I ℝ) (A_IB : Matrix I B ℝ)
    (A_BI : Matrix B I ℝ) (A_BB : Matrix B B ℝ)
    (D_I : Matrix m I ℝ) (D_B : Matrix m B ℝ)
    (hDA_I : D_I * A_II + D_B * A_BI = α • D_I)
    (hDA_B : D_I * A_IB + D_B * A_BB = α • D_B)
    (g : B → ℝ) (x_I : I → ℝ)
    (h_lift : A_II *ᵥ x_I + A_IB *ᵥ g = 0) :
    α • (D_I *ᵥ x_I + D_B *ᵥ g) = D_B *ᵥ (A_BI *ᵥ x_I + A_BB *ᵥ g) ∧
    (α ≠ 0 → ∀ i : m, (∀ j : B, D_B i j = 0) → (D_I *ᵥ x_I + D_B *ᵥ g) i = 0) ∧
    -- Concrete 2x2 witness (`α = 1`, `A = [[2, -1], [-1, 2]]`, `D = [1, 1]`, `g = 1`, `x_I = 1/2`)
    (let A_ii : ℝ := 2
     let A_ib : ℝ := -1
     let A_bi : ℝ := -1
     let A_bb : ℝ := 2
     let d_i : ℝ := 1
     let d_b : ℝ := 1
     let g0 : ℝ := 1
     let x0 : ℝ := 1 / 2
     let Ap_ii : ℝ := A_ii + d_i * d_i
     let Ap_ib : ℝ := A_ib + d_i * d_b
     let Ap_bi : ℝ := A_bi + d_b * d_i
     let Ap_bb : ℝ := A_bb + d_b * d_b
     let xp0 : ℝ := 0
     let S_A : ℝ := A_bb - A_bi * (1 / A_ii) * A_ib
     let S_Ap : ℝ := Ap_bb - Ap_bi * (1 / Ap_ii) * Ap_ib
     -- D A = 1 · D
     (d_i * A_ii + d_b * A_bi = 1 * d_i ∧ d_i * A_ib + d_b * A_bb = 1 * d_b) ∧
     -- Unpenalized harmonic lift equation, nonzero lifted divergence, and Schur complement
     (A_ii * x0 + A_ib * g0 = 0 ∧
      d_i * x0 + d_b * g0 = 3 / 2 ∧ d_i * x0 + d_b * g0 ≠ 0 ∧
      A_bi * x0 + A_bb * g0 = S_A * g0 ∧ S_A = 3 / 2) ∧
     -- Stabilized matrix A_+ = A + D^T D = 3 I, its lift, and Schur complement S_{A+} = 3 ≠ S_A
     (Ap_ii = 3 ∧ Ap_ib = 0 ∧ Ap_bi = 0 ∧ Ap_bb = 3 ∧
      Ap_ii * xp0 + Ap_ib * g0 = 0 ∧
      Ap_bi * xp0 + Ap_bb * g0 = S_Ap * g0 ∧ S_Ap = 3 ∧ S_Ap ≠ S_A)) := by
  have hid : α • (D_I *ᵥ x_I + D_B *ᵥ g) = D_B *ᵥ (A_BI *ᵥ x_I + A_BB *ᵥ g) := by
    have h1 : (D_I * A_II + D_B * A_BI) *ᵥ x_I + (D_I * A_IB + D_B * A_BB) *ᵥ g =
        (α • D_I) *ᵥ x_I + (α • D_B) *ᵥ g := by
      rw [hDA_I, hDA_B]
    have h_lhs :
        (D_I * A_II + D_B * A_BI) *ᵥ x_I + (D_I * A_IB + D_B * A_BB) *ᵥ g =
          D_I *ᵥ (A_II *ᵥ x_I + A_IB *ᵥ g) + D_B *ᵥ (A_BI *ᵥ x_I + A_BB *ᵥ g) := by
      simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    rw [h_lhs, h_lift, Matrix.mulVec_zero, zero_add] at h1
    simpa only [Matrix.smul_mulVec, smul_add] using h1.symm
  refine ⟨hid, ?_, by norm_num⟩
  intro hα i hDB_row
  have hi := congrFun hid i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
  have hzero : ∑ j : B, D_B i j * (A_BI *ᵥ x_I + A_BB *ᵥ g) j = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hDB_row j, zero_mul]
  rw [hzero] at hi
  exact (mul_eq_zero.mp hi).resolve_left hα

/-- Exact sign ordering in `ℚ(φ)` (`φ = (1 + √5) / 2`): for integers `(u, v) ≠ (0, 0)`,
`u^2 ≠ 5 v^2`, so sign separation followed by integer squaring is zero-error and exact. -/
theorem quad_field_phi_no_rational_sqrt5 (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) :
    u ^ 2 ≠ 5 * v ^ 2 := by
  have hnat_imp : ∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → a ^ 2 ≠ 5 * b ^ 2 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro b hab heq
      have h5a : 5 ∣ a := by
        have h5a2 : 5 ∣ a ^ 2 := ⟨b ^ 2, heq⟩
        exact Nat.prime_five.dvd_of_dvd_pow h5a2
      rcases h5a with ⟨a', rfl⟩
      have h5b2 : 5 ∣ b ^ 2 := ⟨a' ^ 2, by nlinarith only [heq]⟩
      have h5b : 5 ∣ b := Nat.prime_five.dvd_of_dvd_pow h5b2
      rcases h5b with ⟨b', rfl⟩
      have heq' : a' ^ 2 = 5 * b' ^ 2 := by nlinarith only [heq]
      have ha_pos : 0 < a' := by
        by_contra h0
        have ha'0 : a' = 0 := by omega
        subst ha'0
        have hb'0 : b' = 0 := by nlinarith only [heq']
        subst hb'0
        rcases hab with h | h <;> exact h (by norm_num)
      exact ih a' (by omega) b' (Or.inl (by omega)) heq'
  intro heq
  apply hnat_imp u.natAbs v.natAbs
  · rcases huv with h | h
    · exact Or.inl (Int.natAbs_ne_zero.mpr h)
    · exact Or.inr (Int.natAbs_ne_zero.mpr h)
  · have hu : (u.natAbs : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
    have hv : (v.natAbs : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
    have hcast : ((u.natAbs ^ 2 : ℕ) : ℤ) = ((5 * v.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hu, hv]; exact heq
    exact Int.ofNat.inj hcast

/-- Exact sign-decision equivalence for `u + v √5` (`u, v ∈ ℤ`):
1. `u + v √5 = 0 ↔ u = 0 ∧ v = 0`,
2. When `0 < u` and `v < 0`, `0 < u + v √5 ↔ 5 * v^2 < u^2` (and `< 0 ↔ u^2 < 5 * v^2`),
3. When `u < 0` and `0 < v`, `0 < u + v √5 ↔ u^2 < 5 * v^2` (and `< 0 ↔ 5 * v^2 < u^2`). -/
theorem quad_field_sqrt5_sign_iff (u v : ℤ) :
    ((u : ℝ) + (v : ℝ) * Real.sqrt 5 = 0 ↔ u = 0 ∧ v = 0) ∧
    (0 < u → v < 0 →
      (0 < (u : ℝ) + (v : ℝ) * Real.sqrt 5 ↔ 5 * v ^ 2 < u ^ 2) ∧
      ((u : ℝ) + (v : ℝ) * Real.sqrt 5 < 0 ↔ u ^ 2 < 5 * v ^ 2)) ∧
    (u < 0 → 0 < v →
      (0 < (u : ℝ) + (v : ℝ) * Real.sqrt 5 ↔ u ^ 2 < 5 * v ^ 2) ∧
      ((u : ℝ) + (v : ℝ) * Real.sqrt 5 < 0 ↔ 5 * v ^ 2 < u ^ 2)) := by
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hrew_pos : ((v : ℝ) * Real.sqrt 5) ^ 2 = 5 * (v : ℝ) ^ 2 := by rw [mul_pow, h5sq]; ring
  have hrew_neg : (-(v : ℝ) * Real.sqrt 5) ^ 2 = 5 * (v : ℝ) ^ 2 := by
    rw [mul_pow, neg_sq, h5sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hzero
      by_contra hne
      have huv : u ≠ 0 ∨ v ≠ 0 := by
        by_cases hu : u = 0
        · exact Or.inr fun hv => hne ⟨hu, hv⟩
        · exact Or.inl hu
      have hne_sq := quad_field_phi_no_rational_sqrt5 u v huv
      have hreal : ((u : ℝ) ^ 2) = 5 * (v : ℝ) ^ 2 := by
        have h1 : (u : ℝ) = -(v : ℝ) * Real.sqrt 5 := by linarith only [hzero]
        rw [h1, hrew_neg]
      exact hne_sq (by exact_mod_cast hreal)
    · rintro ⟨rfl, rfl⟩; simp
  · intro hu hv
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    have hvR : (v : ℝ) < 0 := by exact_mod_cast hv
    have hmv_pos : 0 < -(v : ℝ) * Real.sqrt 5 := by nlinarith only [hvR, hrt5_pos]
    constructor
    · constructor
      · intro hpos
        have hlt : -(v : ℝ) * Real.sqrt 5 < (u : ℝ) := by linarith only [hpos]
        have hsq : (-(v : ℝ) * Real.sqrt 5) ^ 2 < (u : ℝ) ^ 2 := by nlinarith only [hlt, hmv_pos, huR]
        rw [hrew_neg] at hsq
        exact_mod_cast hsq
      · intro hlt
        have hltR : 5 * (v : ℝ) ^ 2 < (u : ℝ) ^ 2 := by exact_mod_cast hlt
        have hsq : (-(v : ℝ) * Real.sqrt 5) ^ 2 < (u : ℝ) ^ 2 := by linarith only [hrew_neg, hltR]
        nlinarith only [hsq, huR, hmv_pos]
    · constructor
      · intro hneg
        have hlt : (u : ℝ) < -(v : ℝ) * Real.sqrt 5 := by linarith only [hneg]
        have hsq : (u : ℝ) ^ 2 < (-(v : ℝ) * Real.sqrt 5) ^ 2 := by nlinarith only [hlt, huR, hmv_pos]
        rw [hrew_neg] at hsq
        exact_mod_cast hsq
      · intro hlt
        have hltR : (u : ℝ) ^ 2 < 5 * (v : ℝ) ^ 2 := by exact_mod_cast hlt
        have hsq : (u : ℝ) ^ 2 < (-(v : ℝ) * Real.sqrt 5) ^ 2 := by linarith only [hrew_neg, hltR]
        nlinarith only [hsq, huR, hmv_pos]
  · intro hu hv
    have huR : (u : ℝ) < 0 := by exact_mod_cast hu
    have hvR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hmu_pos : 0 < -(u : ℝ) := by linarith only [huR]
    have hvrt_pos : 0 < (v : ℝ) * Real.sqrt 5 := mul_pos hvR hrt5_pos
    have hrew_u : (-(u : ℝ)) ^ 2 = (u : ℝ) ^ 2 := by ring
    constructor
    · constructor
      · intro hpos
        have hlt : -(u : ℝ) < (v : ℝ) * Real.sqrt 5 := by linarith only [hpos]
        have hsq : (-(u : ℝ)) ^ 2 < ((v : ℝ) * Real.sqrt 5) ^ 2 := by nlinarith only [hlt, hmu_pos, hvrt_pos]
        rw [hrew_pos, hrew_u] at hsq
        exact_mod_cast hsq
      · intro hlt
        have hltR : (u : ℝ) ^ 2 < 5 * (v : ℝ) ^ 2 := by exact_mod_cast hlt
        have hsq : (-(u : ℝ)) ^ 2 < ((v : ℝ) * Real.sqrt 5) ^ 2 := by
          linarith only [hrew_pos, hrew_u, hltR]
        nlinarith only [hsq, hmu_pos, hvrt_pos]
    · constructor
      · intro hneg
        have hlt : (v : ℝ) * Real.sqrt 5 < -(u : ℝ) := by linarith only [hneg]
        have hsq : ((v : ℝ) * Real.sqrt 5) ^ 2 < (-(u : ℝ)) ^ 2 := by nlinarith only [hlt, hmu_pos, hvrt_pos]
        rw [hrew_pos, hrew_u] at hsq
        exact_mod_cast hsq
      · intro hlt
        have hltR : 5 * (v : ℝ) ^ 2 < (u : ℝ) ^ 2 := by exact_mod_cast hlt
        have hsq : ((v : ℝ) * Real.sqrt 5) ^ 2 < (-(u : ℝ)) ^ 2 := by
          linarith only [hrew_pos, hrew_u, hltR]
        nlinarith only [hsq, hmu_pos, hvrt_pos]

/-- Concrete `2 × 2` hyperbolic matrices `E = [[2, 1], [1, 1]]`, `E^{-1} = [[1, -1], [-1, 2]]`,
and symplectic swap `J_0 = [[0, 1], [-1, 0]]`. -/
def steinE : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
def steinEInv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 2]
def steinJ0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Signed integer power `E^q` for `q : ℤ` (`E^n` for `n ≥ 0`, `(E^{-1})^n` for `q = -n`). -/
def steinEPow : ℤ → Matrix (Fin 2) (Fin 2) ℝ
  | Int.ofNat n => steinE ^ n
  | Int.negSucc n => steinEInv ^ (n + 1)

lemma steinE_mul_inv : steinE * steinEInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, steinE, steinEInv] <;> norm_num

lemma steinEInv_mul : steinEInv * steinE = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, steinE, steinEInv] <;> norm_num

lemma steinE_transpose : steinEᵀ = steinE := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [steinE]

lemma steinEInv_transpose : steinEInvᵀ = steinEInv := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [steinEInv]

lemma steinJ0_conj_E : steinJ0ᵀ * steinE * steinJ0 = steinEInv := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, steinJ0, steinE, steinEInv]

lemma steinJ0_conj_EInv : steinJ0ᵀ * steinEInv * steinJ0 = steinE := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, steinJ0, steinE, steinEInv]

lemma steinJ0_mul_transpose : steinJ0ᵀ * steinJ0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, steinJ0]

lemma steinJ0_transpose_mul : steinJ0 * steinJ0ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, steinJ0]

lemma steinEPow_transpose (q : ℤ) : (steinEPow q)ᵀ = steinEPow q := by
  cases q with
  | ofNat n =>
    dsimp [steinEPow]
    induction n with
    | zero => simp
    | succ k ih =>
      nth_rw 1 [pow_succ]
      rw [Matrix.transpose_mul, ih, steinE_transpose, ← pow_succ']
  | negSucc n =>
    dsimp [steinEPow]
    induction n + 1 with
    | zero => simp
    | succ k ih =>
      nth_rw 1 [pow_succ]
      rw [Matrix.transpose_mul, ih, steinEInv_transpose, ← pow_succ']

lemma steinEPow_add_one (q : ℤ) : steinEPow (q + 1) = steinEPow q * steinE := by
  cases q with
  | ofNat n =>
    change steinE ^ (n + 1) = steinE ^ n * steinE
    rw [pow_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) = steinEInv ^ 1 * steinE
      rw [pow_one, steinEInv_mul]
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [h1]
      dsimp [steinEPow]
      rw [pow_succ steinEInv (m + 1), Matrix.mul_assoc, steinEInv_mul, Matrix.mul_one]

lemma steinEPow_sub_one (q : ℤ) : steinEPow (q - 1) = steinEPow q * steinEInv := by
  cases q with
  | ofNat n =>
    cases n with
    | zero =>
      change steinEInv ^ 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) * steinEInv
      rw [pow_one, Matrix.one_mul]
    | succ m =>
      have h1 : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [h1]
      change steinE ^ m = steinE ^ (m + 1) * steinEInv
      rw [pow_succ steinE m, Matrix.mul_assoc, steinE_mul_inv, Matrix.mul_one]
  | negSucc n =>
    have h1 : Int.negSucc n - 1 = Int.negSucc (n + 1) := by rfl
    rw [h1]
    dsimp [steinEPow]
    rw [pow_succ]

lemma steinEPow_mul_neg (q : ℤ) : steinEPow q * steinEPow (-q) = 1 := by
  cases q with
  | ofNat n =>
    cases n with
    | zero => simp [steinEPow]
    | succ m =>
      change steinE ^ (m + 1) * steinEInv ^ (m + 1) = 1
      induction m + 1 with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc steinE steinEInv,
          steinE_mul_inv, Matrix.one_mul, ih]
  | negSucc n =>
    change steinEInv ^ (n + 1) * steinE ^ (n + 1) = 1
    induction n + 1 with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc steinEInv steinE,
        steinEInv_mul, Matrix.one_mul, ih]

lemma steinEPow_add (p q : ℤ) : steinEPow (p + q) = steinEPow p * steinEPow q := by
  induction q using Int.induction_on with
  | zero => simp [steinEPow]
  | succ k ih =>
    rw [← add_assoc, steinEPow_add_one, ih, steinEPow_add_one, Matrix.mul_assoc]
  | pred k ih =>
    rw [show p + (-(k : ℤ) - 1) = p + -(k : ℤ) - 1 by ring, steinEPow_sub_one, ih,
      steinEPow_sub_one, Matrix.mul_assoc]

lemma steinJ0_conj_EPow (q : ℤ) : steinJ0ᵀ * steinEPow q * steinJ0 = steinEPow (-q) := by
  cases q with
  | ofNat n =>
    cases n with
    | zero => simp [steinEPow, steinJ0_mul_transpose]
    | succ m =>
      change steinJ0ᵀ * steinE ^ (m + 1) * steinJ0 = steinEInv ^ (m + 1)
      induction m + 1 with
      | zero => simp [steinJ0_mul_transpose]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        calc steinJ0ᵀ * (steinE ^ k * steinE) * steinJ0
            = (steinJ0ᵀ * steinE ^ k * steinJ0) * (steinJ0ᵀ * steinE * steinJ0) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc steinJ0 steinJ0ᵀ, steinJ0_transpose_mul, Matrix.one_mul]
          _ = steinJ0ᵀ * steinE ^ k * steinJ0 * steinEInv := by rw [steinJ0_conj_E]
  | negSucc n =>
    change steinJ0ᵀ * steinEInv ^ (n + 1) * steinJ0 = steinE ^ (n + 1)
    induction n + 1 with
    | zero => simp [steinJ0_mul_transpose]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc steinJ0ᵀ * (steinEInv ^ k * steinEInv) * steinJ0
          = (steinJ0ᵀ * steinEInv ^ k * steinJ0) * (steinJ0ᵀ * steinEInv * steinJ0) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc steinJ0 steinJ0ᵀ, steinJ0_transpose_mul, Matrix.one_mul]
        _ = steinJ0ᵀ * steinEInv ^ k * steinJ0 * steinE := by rw [steinJ0_conj_EInv]

/-- Strict positive-definiteness of `a • E^{-2 q}` for every `a > 0` and `q : ℤ`:
`x^T (a • E^{-2 q}) x = a ‖E^{-q} x‖_2^2 > 0` for every nonzero `x ∈ ℝ^2`. -/
theorem stein_congruence_strictly_positive (a : ℝ) (ha : 0 < a) (q : ℤ) (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < dotProduct x ((a • steinEPow (-(2 * q))) *ᵥ x) := by
  have hfac : steinEPow (-(2 * q)) = (steinEPow (-q))ᵀ * steinEPow (-q) := by
    rw [steinEPow_transpose, ← steinEPow_add]
    congr 1; ring
  have hdot :
      dotProduct x ((a • steinEPow (-(2 * q))) *ᵥ x) =
        a * dotProduct (steinEPow (-q) *ᵥ x) (steinEPow (-q) *ᵥ x) := by
    rw [hfac, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]
  have hy_ne : steinEPow (-q) *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    have h1 := congrArg (fun v => steinEPow q *ᵥ v) hzero
    rw [Matrix.mulVec_mulVec, steinEPow_mul_neg, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hnorm_pos : 0 < dotProduct (steinEPow (-q) *ᵥ x) (steinEPow (-q) *ᵥ x) := by
    set y := steinEPow (-q) *ᵥ x
    have hsum : dotProduct y y = y 0 ^ 2 + y 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, pow_two]
    rw [hsum]
    by_contra hle
    push Not at hle
    have hy0 : y 0 = 0 := by nlinarith only [hle, sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy1 : y 1 = 0 := by nlinarith only [hle, sq_nonneg (y 0), sq_nonneg (y 1)]
    apply hy_ne
    ext i; fin_cases i <;> assumption
  exact mul_pos ha hnorm_pos

/-- Symbolic-exponent one-step periodic Stein residual identities over `{E, E^{-1}, ρ J_0}`:
1. Forward step (`A = E`, `q_{j+1} = q_j + 1`, `a_j > a_{j+1}`):
   `a_j E^{-2 q_j} - E^T (a_{j+1} E^{-2 (q_j + 1)}) E = (a_j - a_{j+1}) E^{-2 q_j} > 0`.
2. Inverse step (`A = E^{-1}`, `q_{j+1} = q_j - 1`, `a_j > a_{j+1}`):
   `a_j E^{-2 q_j} - (E^{-1})^T (a_{j+1} E^{-2 (q_j - 1)}) E^{-1} = (a_j - a_{j+1}) E^{-2 q_j} > 0`.
3. Symplectic swap step (`A = ρ J_0`, `q_{j+1} = -q_j`, `a_j > ρ^2 a_{j+1}`):
   `a_j E^{-2 q_j} - (ρ J_0)^T (a_{j+1} E^{-2 (-q_j)}) (ρ J_0) = (a_j - ρ^2 a_{j+1}) E^{-2 q_j} > 0`.

Specializes directly to the canonical cycle `E^k E^{-k} (J_0 / 2)` with `q_j = min(j, 2k - j)`,
`a_j = 4k - j`, giving exact residuals `E^{-2 q_j}` and `k I`. -/
theorem periodic_stein_generalized_holonomy_step_sound (a_cur a_next ρ : ℝ) (q : ℤ) :
    (a_cur • steinEPow (-(2 * q)) -
      steinEᵀ * (a_next • steinEPow (-(2 * (q + 1)))) * steinE =
      (a_cur - a_next) • steinEPow (-(2 * q))) ∧
    (a_cur • steinEPow (-(2 * q)) -
      steinEInvᵀ * (a_next • steinEPow (-(2 * (q - 1)))) * steinEInv =
      (a_cur - a_next) • steinEPow (-(2 * q))) ∧
    (a_cur • steinEPow (-(2 * q)) -
      (ρ • steinJ0)ᵀ * (a_next • steinEPow (-(2 * (-q)))) * (ρ • steinJ0) =
      (a_cur - ρ ^ 2 * a_next) • steinEPow (-(2 * q))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [steinE_transpose, Matrix.mul_smul, Matrix.smul_mul]
    have hpow : steinE * steinEPow (-(2 * (q + 1))) * steinE = steinEPow (-(2 * q)) := by
      have h1 : steinE = steinEPow 1 := by simp [steinEPow]
      rw [h1, ← steinEPow_add, ← steinEPow_add]
      congr 1; ring
    rw [hpow, sub_smul]
  · rw [steinEInv_transpose, Matrix.mul_smul, Matrix.smul_mul]
    have hpow : steinEInv * steinEPow (-(2 * (q - 1))) * steinEInv = steinEPow (-(2 * q)) := by
      have h1 : steinEInv = steinEPow (-1) := by change steinEInv = steinEInv ^ 1; rw [pow_one]
      rw [h1, ← steinEPow_add, ← steinEPow_add]
      congr 1; ring
    rw [hpow, sub_smul]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_smul, steinJ0_conj_EPow]
    have hneg : -(-(2 * -q)) = -(2 * q) := by ring
    rw [hneg]
    have hsc : ρ * ρ * a_next = ρ ^ 2 * a_next := by ring
    rw [hsc, sub_smul]

/-- End-to-end canonical periodic Stein cycle strict positivity for `E^k E^{-k} (J_0 / 2)`:
for every `k ≥ 1`, defining `q_j = min(j, 2k - j)` and `N_j = (4k - j) • E^{-2 q_j}` (`0 ≤ j ≤ 2k`),
every `N_j` is strictly positive definite, every forward/inverse step residual equals
`E^{-2 q_j} > 0`, and the wraparound swap residual `N_{2k} - (J_0/2)^T N_0 (J_0/2) = k • I > 0`. -/
theorem canonical_stein_cycle_strict_positivity (k : ℕ) (hk : 1 ≤ k) :
    let q : ℕ → ℤ := fun j => ((min j (2 * k - j) : ℕ) : ℤ)
    let N : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun j =>
      ((4 * k - j : ℕ) : ℝ) • steinEPow (-(2 * q j))
    (∀ j ≤ 2 * k, ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (N j *ᵥ x)) ∧
    (∀ j < k,
      N j - steinEᵀ * N (j + 1) * steinE = steinEPow (-(2 * q j)) ∧
      ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x ((N j - steinEᵀ * N (j + 1) * steinE) *ᵥ x)) ∧
    (∀ j, k ≤ j → j < 2 * k →
      N j - steinEInvᵀ * N (j + 1) * steinEInv = steinEPow (-(2 * q j)) ∧
      ∀ x : Fin 2 → ℝ, x ≠ 0 →
        0 < dotProduct x ((N j - steinEInvᵀ * N (j + 1) * steinEInv) *ᵥ x)) ∧
    (N (2 * k) - ((1 / 2 : ℝ) • steinJ0)ᵀ * N 0 * ((1 / 2 : ℝ) • steinJ0) =
        (k : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ∀ x : Fin 2 → ℝ, x ≠ 0 →
        0 < dotProduct x ((N (2 * k) - ((1 / 2 : ℝ) • steinJ0)ᵀ * N 0 * ((1 / 2 : ℝ) • steinJ0)) *ᵥ x)) := by
  intro q N
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj x hx
    have ha_pos : (0 : ℝ) < ((4 * k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k - j)
    exact stein_congruence_strictly_positive _ ha_pos (q j) x hx
  · intro j hj
    have hq_next : q (j + 1) = q j + 1 := by
      dsimp [q]
      have h1 : min j (2 * k - j) = j := Nat.min_eq_left (by omega)
      have h2 : min (j + 1) (2 * k - (j + 1)) = j + 1 := Nat.min_eq_left (by omega)
      rw [h1, h2]; push_cast; ring
    have ha_diff : ((4 * k - j : ℕ) : ℝ) - ((4 * k - (j + 1) : ℕ) : ℝ) = 1 := by
      have hnat : 4 * k - j = (4 * k - (j + 1)) + 1 := by omega
      rw [hnat]; push_cast; ring
    have hstep := (periodic_stein_generalized_holonomy_step_sound
      ((4 * k - j : ℕ) : ℝ) ((4 * k - (j + 1) : ℕ) : ℝ) (1 / 2) (q j)).1
    have hres : N j - steinEᵀ * N (j + 1) * steinE = steinEPow (-(2 * q j)) := by
      dsimp [N]
      rw [hq_next, hstep, ha_diff, one_smul]
    refine ⟨hres, fun x hx => ?_⟩
    rw [hres]
    simpa [one_smul] using stein_congruence_strictly_positive 1 (by norm_num) (q j) x hx
  · intro j hkj hj2k
    have hq_next : q (j + 1) = q j - 1 := by
      dsimp [q]
      have h1 : min j (2 * k - j) = 2 * k - j := Nat.min_eq_right (by omega)
      have h2 : min (j + 1) (2 * k - (j + 1)) = 2 * k - (j + 1) := Nat.min_eq_right (by omega)
      have hnat : 2 * k - j = (2 * k - (j + 1)) + 1 := by omega
      rw [h1, h2, hnat]; push_cast; ring
    have ha_diff : ((4 * k - j : ℕ) : ℝ) - ((4 * k - (j + 1) : ℕ) : ℝ) = 1 := by
      have hnat : 4 * k - j = (4 * k - (j + 1)) + 1 := by omega
      rw [hnat]; push_cast; ring
    have hstep := (periodic_stein_generalized_holonomy_step_sound
      ((4 * k - j : ℕ) : ℝ) ((4 * k - (j + 1) : ℕ) : ℝ) (1 / 2) (q j)).2.1
    have hres : N j - steinEInvᵀ * N (j + 1) * steinEInv = steinEPow (-(2 * q j)) := by
      dsimp [N]
      rw [hq_next, hstep, ha_diff, one_smul]
    refine ⟨hres, fun x hx => ?_⟩
    rw [hres]
    simpa [one_smul] using stein_congruence_strictly_positive 1 (by norm_num) (q j) x hx
  · have hq0 : q 0 = 0 := by dsimp [q]; simp
    have hq2k : q (2 * k) = 0 := by dsimp [q]; simp
    have ha2k : ((4 * k - 2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by
      have : 4 * k - 2 * k = 2 * k := by omega
      rw [this]; push_cast; ring
    have ha0 : ((4 * k - 0 : ℕ) : ℝ) = 4 * (k : ℝ) := by simp
    have hstep := (periodic_stein_generalized_holonomy_step_sound
      (2 * (k : ℝ)) (4 * (k : ℝ)) (1 / 2) 0).2.2
    have hres : N (2 * k) - ((1 / 2 : ℝ) • steinJ0)ᵀ * N 0 * ((1 / 2 : ℝ) • steinJ0) =
        (k : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      change ((4 * k - 2 * k : ℕ) : ℝ) • steinEPow (-(2 * q (2 * k))) -
          ((1 / 2 : ℝ) • steinJ0)ᵀ * (((4 * k - 0 : ℕ) : ℝ) • steinEPow (-(2 * q 0))) *
            ((1 / 2 : ℝ) • steinJ0) =
        (k : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      rw [hq2k, hq0, ha2k, ha0]
      have hneg0 : -(0 : ℤ) = 0 := by norm_num
      rw [hneg0] at hstep
      rw [hstep]
      have hpow0 : steinEPow (-(2 * (0 : ℤ))) = 1 := by simp [steinEPow]
      rw [hpow0]
      congr 1; ring
    refine ⟨hres, fun x hx => ?_⟩
    rw [hres]
    have hpos := stein_congruence_strictly_positive (k : ℝ) hk_pos 0 x hx
    have hpow0 : steinEPow (-(2 * (0 : ℤ))) = 1 := by simp [steinEPow]
    rwa [hpow0] at hpos

/-- Symbolic step generator in a holonomy-closed periodic Stein word over `{E, E^{-1}, ρ J_0}`. -/
inductive SteinWordOp where
  | forwardE : SteinWordOp
  | inverseE : SteinWordOp
  | swapJ0 : ℝ → SteinWordOp

/-- Concrete `2 × 2` matrix semantics of a symbolic periodic Stein step. -/
def steinWordMatrix : SteinWordOp → Matrix (Fin 2) (Fin 2) ℝ
  | .forwardE => steinE
  | .inverseE => steinEInv
  | .swapJ0 ρ => ρ • steinJ0

/-- Signed integer exponent update induced by a symbolic periodic Stein step. -/
def steinWordNextQ (q : ℤ) : SteinWordOp → ℤ
  | .forwardE => q + 1
  | .inverseE => q - 1
  | .swapJ0 _ => -q

/-- Strict scalar contraction predicate matching `periodic_stein_generalized_holonomy_step_sound`. -/
def steinWordScalarContracts (a_cur a_next : ℝ) : SteinWordOp → Prop
  | .forwardE => a_next < a_cur
  | .inverseE => a_next < a_cur
  | .swapJ0 ρ => ρ ^ 2 * a_next < a_cur

/-- Cyclic soundness for arbitrary holonomy-closed periodic Stein words of period `p ≥ 1`:
given any `p`-step sequence of generators `op : Fin p → SteinWordOp`, positive scalar weights
`a : Fin p → ℝ`, and signed integer exponents `q : ℕ → ℤ` obeying the step transition
`q (j + 1) = steinWordNextQ (q j) (op ⟨j, hj⟩)`, holonomy closure `q p = q 0`, and strict cyclic
scalar contraction at every phase `j < p` (wrapping `(j + 1) % p`), the periodic Lyapunov matrices
`N j = a j • E^{-2 q j}` are strictly positive definite at every phase and satisfy strict periodic
Stein contraction `0 < x^T (N j - A_j^T N_{(j+1) % p} A_j) x` for every `j : Fin p` and `x ≠ 0`. -/
theorem periodic_stein_word_cycle_sound
    (p : ℕ) (hp : 0 < p)
    (op : Fin p → SteinWordOp)
    (a : Fin p → ℝ) (q : ℕ → ℤ)
    (ha_pos : ∀ j : Fin p, 0 < a j)
    (hq_step : ∀ (j : ℕ) (hj : j < p), q (j + 1) = steinWordNextQ (q j) (op ⟨j, hj⟩))
    (hq_closed : q p = q 0)
    (h_contract : ∀ (j : Fin p),
      steinWordScalarContracts (a j) (a ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩) (op j)) :
    let N : Fin p → Matrix (Fin 2) (Fin 2) ℝ := fun j => a j • steinEPow (-(2 * q j.1))
    (∀ j : Fin p, ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (N j *ᵥ x)) ∧
    (∀ j : Fin p, ∀ x : Fin 2 → ℝ, x ≠ 0 →
      let next : Fin p := ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩
      let A : Matrix (Fin 2) (Fin 2) ℝ := steinWordMatrix (op j)
      0 < dotProduct x ((N j - Aᵀ * N next * A) *ᵥ x)) := by
  intro N
  constructor
  · intro j x hx
    exact stein_congruence_strictly_positive (a j) (ha_pos j) (q j.1) x hx
  · intro j x hx next A
    have hq_next : q next.1 = steinWordNextQ (q j.1) (op j) := by
      have hstep := hq_step j.1 j.2
      by_cases hlast : j.1 + 1 < p
      · have hmod : (j.1 + 1) % p = j.1 + 1 := Nat.mod_eq_of_lt hlast
        simpa [next, hmod] using hstep
      · have heq : j.1 + 1 = p := by omega
        have hmod : (j.1 + 1) % p = 0 := by rw [heq, Nat.mod_self]
        simpa [next, hmod, heq, hq_closed] using hstep
    have hc := h_contract j
    cases hop : op j with
    | forwardE =>
      rw [hop] at hq_next hc
      dsimp only [steinWordNextQ] at hq_next
      dsimp only [steinWordScalarContracts] at hc
      have hid := (periodic_stein_generalized_holonomy_step_sound (a j) (a next) 0 (q j.1)).1
      have hres : N j - Aᵀ * N next * A = (a j - a next) • steinEPow (-(2 * q j.1)) := by
        dsimp only [N, A]
        rw [hop]
        dsimp only [steinWordMatrix]
        rw [hq_next, hid]
      rw [hres]
      exact stein_congruence_strictly_positive (a j - a next) (by linarith only [hc]) (q j.1) x hx
    | inverseE =>
      rw [hop] at hq_next hc
      dsimp only [steinWordNextQ] at hq_next
      dsimp only [steinWordScalarContracts] at hc
      have hid := (periodic_stein_generalized_holonomy_step_sound (a j) (a next) 0 (q j.1)).2.1
      have hres : N j - Aᵀ * N next * A = (a j - a next) • steinEPow (-(2 * q j.1)) := by
        dsimp only [N, A]
        rw [hop]
        dsimp only [steinWordMatrix]
        rw [hq_next, hid]
      rw [hres]
      exact stein_congruence_strictly_positive (a j - a next) (by linarith only [hc]) (q j.1) x hx
    | swapJ0 ρ =>
      rw [hop] at hq_next hc
      dsimp only [steinWordNextQ] at hq_next
      dsimp only [steinWordScalarContracts] at hc
      have hid := (periodic_stein_generalized_holonomy_step_sound (a j) (a next) ρ (q j.1)).2.2
      have hres : N j - Aᵀ * N next * A = (a j - ρ ^ 2 * a next) • steinEPow (-(2 * q j.1)) := by
        dsimp only [N, A]
        rw [hop]
        dsimp only [steinWordMatrix]
        rw [hq_next, hid]
      rw [hres]
      exact stein_congruence_strictly_positive (a j - ρ ^ 2 * a next) (by linarith only [hc])
        (q j.1) x hx

end Mhd.Frontiers.Rank1KypSosDampingStripStein
