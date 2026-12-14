import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems: Gyroscopic Strong-Skew KYP Lifting, Exact Sharp Peano
  `W^{4,inf}` Bounds, and Zero-Integral 4-Knot `j = 2` Compact Repair Splines

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (Gyroscopic Off-Diagonal Strong-Skew KYP Enhancement vs. Symmetric-Interval
   Commutator Pinning Collapse)**
   - Exact commutator identity `[C, J] = [[2 g, c2 - c1], [c2 - c1, -2 g]]` for any symmetric
     `2 x 2` matrix `C = [[c1, g], [g, c2]]`.
   - Exact zero-skew optimum `t_op(0) = 4 / 3` for the parametric `6 x 6` channel
     `gyroKypBlock6 1 1 c1 c2 g 0 2 (1/2) 0 (-1) t` (both universal lower bound `4 / 3 ≤ t` across
     all symmetric `C` and exact PSD attainment at `c1 = 2, c2 = 1, g = 0, t = 4 / 3`).
   - Concrete finite-skew (`omega = 5`) strictly positive definite `6 x 6` gyroscopic KYP matrix
     `gyroWitnessKyp6 = gyroKypBlock6 1 1 (21/20) (21/20) (1/20) 5 2 (1/2) 0 (-1) (13/10)`
     strictly beating the zero-skew optimum (`13 / 10 < 4 / 3`, refuting monotone skew degradation).
   - Exact strong-skew limit `t_inf = (37 + sqrt 601) / 48` (`24 t_inf^2 - 37 t_inf + 8 = 0`,
     `1 < t_inf < 4 / 3 < 576 / 407`) derived directly from `gyroKypBlock6` PSD:
     - exact lower bound `t_inf ≤ t` for all equal-diagonal `c1 = c2` at any `omega : ℝ`;
     - quantitative asymptotic lower bound `|c1 - c2| ≤ 9 / (2 |omega|)` and
       `t_inf - 15 / (2 |omega|) ≤ t` for arbitrary symmetric `C = [[c1, g], [g, c2]]` at any
       `omega ≠ 0`;
     - uniform high-skew upper bound: for every `eps > 0`, there exists a threshold `omega0 > 0`
       such that for EVERY `omega : ℝ` with `omega0 ≤ |omega|`, there exist `(c, g)` making
       `gyroKypBlock6 1 1 c c g omega 2 (1/2) 0 (-1) (t_inf + eps)` strictly positive definite.
   - Universal symmetric-interval `[-omega, +omega]` commutator pinning theorem: for every
     `alpha, kappa > 0` with `4 alpha^2 kappa^2 > 1`, every `omega : ℝ`, and every symmetric
     `2 x 2` storage `C` whose Schur upper-left blocks `S(+omega)` and `S(-omega)` are both PSD,
     `4 omega^2 ((c1 - c2)^2 + 4 g^2) ≤ (4 alpha^2 kappa^2 - 1)^2`.
   - `gyroscopic_strong_skew_enhancement_and_symmetric_interval_collapse`

2. **Section 2 (Exact Sharp Peano-Kernel `W^{4,inf}` Bounds `(1/1920, 1/120, 1/10, 1/2)`,
   Simultaneous Degree-4 Polynomial Attainment, and `(S23)` Lipschitz Tightening)**
   - Sharp uniform `L^1` bounds on the centered Peano kernels across all `x ∈ [0, 1/2]`
     (via pointwise dominance `|K_0(x, t)| ≤ K_0(0, t)` on `x ∈ [0, 3/10]` and a direct closed-form
     `L^1` upper bound on `x ∈ [3/10, 1/2]`, plus exact `L^1` maximization at `x = 1/2` for
     `K_1, K_2`), yielding the sharp bounds `|f(x)| ≤ M / 1920`, `|f'(x)| ≤ M / 120`,
     `|f''(x)| ≤ M / 10`, `|f'''(x)| ≤ M / 2` for every `W^{4,inf}` centered even (`f'(0) = f'''(0) = 0`) zero-endpoint
     (`f(1/2) = 0`) zero-integral (`∫_0^{1/2} f = 0`) perturbation `f` whose third derivative is
     absolutely continuous (`f3 x = ∫_0^x u`) with integrable weak fourth derivative `u` obeying
     `∀ᵐ t ∂volume.restrict [0, 1/2], |u t| ≤ M` (matching `q(t) = f(|t - 1/2|)` on `[0, 1]`).
   - Simultaneous attainment of all four sharp constants by the single degree-4 polynomial
     `q_*(t) = (M / 24) (t^4 - 2 t^3 + (6/5) t^2 - (1/5) t)` (with true 4-step `HasDerivAt` chain).
   - Exact `(S23)` spatial Lipschitz polynomial comparison `L_M^{sharp}(M) < L_M^{baseline}(M)` for
     all `M > 0` (taking the `(S23)` Lipschitz formula and base-mask ceilings `(6 + B1, 12 + E2)`
     as external premises), exact checkpoint `L_{480}^{sharp} = 46409` vs. `L_{480}^{baseline} = 483704`,
     and exact asymptotic `M^3` leading-coefficient ratio `104329 / 1984` (`~= 52.585x`).
   - `sharp_peano_constants_simultaneous_attainment_and_lipschitz_tightening`

3. **Section 3 (Zero-Integral 4-Knot `j = 2` Compact `W^{4,inf}` Repair Spline Beating
   the `120` and Almost-Everywhere `L^inf` Quartic Dual Lower Bound)**
   - Exact 4-fold integration-by-parts equivalence (`↔`) for any `C^3` profile `(r, r1, r2, r3)`
     with absolutely continuous third derivative `r3 t = ∫_0^t u` (`IntervalIntegrable u` on `[0,1]`)
     and left-endpoint data `r(0) = r'(0) = r'''(0) = 0, r''(0) = 1`, showing that the right-endpoint
     vanishing and zero-integral conditions `r(1) = r'(1) = r''(1) = r'''(1) = 0, ∫_0^1 r = 0` hold
     if and only if `∫_0^1 t^k u(t) dt = δ_{k, 1}` (`k = 0..4`).
   - Degree-8 zero-integral polynomial competitor (`uPolyZeroInt`) satisfying all five moments and
     achieving `|uPolyZeroInt 0| = 300`.
   - Almost-everywhere `L^inf` quartic dual lower bound: for EVERY `IntervalIntegrable` `u`
     satisfying the five moments and `∀ᵐ t ∂volume.restrict (Set.Icc 0 1), |u t| ≤ M`,
     `M ≥ 12130400 / 119221 > 10174 / 100`.
   - Explicit `C^3` zero-integral repair profile `repairSpline50R` (and derivatives
     `repairSpline50R1, repairSpline50R2, repairSpline50R3`) on `ℝ` (compactly supported in `[0, 1]`
     when restricted to `[0, ∞)`) integrated from the
     5-piece piecewise-constant fourth derivative `repairSplineU50` on knots
     `(7/50, 22/50, 36/50, 46/50)`, proved to satisfy all 8 endpoint conditions, `∫_0^1 r = 0`,
     exact vanishing on `[1, ∞)` (compact support on `[0, 1]` within `[0, ∞)`), `HasDerivAt`
     smoothness everywhere on `ℝ`, and global Lipschitz / `L^inf` fourth-derivative ceiling
     `1687825 / 15939 < 1059 / 10 < 120` (comparison to the non-zero-integral `120` polynomial
     repair and its `+7920 |b| delta^3` global compensating bump is an external context note).
   - `zero_integral_j2_repair_spline_and_ae_quartic_dual_lower_bound`
-/

namespace Mhd
namespace GyroscopicKypPeanoSplineFrontiers

open scoped BigOperators Matrix

/-! ## Section 1: (Gyroscopic Strong-Skew KYP vs. Symmetric-Interval Collapse) -/

/-- Canonical `2 x 2` skew generator `J = [[0, -1], [1, 0]]`. -/
def skewJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, -1], ![1, 0]]

/-- General symmetric `2 x 2` storage matrix `C = [[c1, g], [g, c2]]`. -/
def symC2 (c1 c2 g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![c1, g], ![g, c2]]

/-- Schur upper-left `2 x 2` block `S(omega) = 4 alpha C - I - kappa^{-2} C^2 + 2 omega [C, J]`. -/
noncomputable def schurBlock2 (alpha kappa c1 c2 g omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let C := symC2 c1 c2 g
  (4 * alpha) • C - (1 : Matrix (Fin 2) (Fin 2) ℝ) - (kappa ^ 2)⁻¹ • (C * C) +
    (2 * omega) • (C * skewJ2 - skewJ2 * C)

/-- Parametric `6 x 6` gyroscopic KYP epigraph block matrix
`[[4 alpha C - I + 2 omega [C, J], -C, diag(ep1, ep2)], [-C, kappa^2 I, diag(ed1, ed2)], [diag(ep1, ep2), diag(ed1, ed2), t I]]`. -/
noncomputable def gyroKypBlock6 (alpha kappaSq c1 c2 g omega ep1 ep2 ed1 ed2 t : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let C := symC2 c1 c2 g
  let A11 := (4 * alpha) • C - (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * omega) • (C * skewJ2 - skewJ2 * C)
  ![![A11 0 0, A11 0 1, -C 0 0, -C 0 1, ep1, 0],
    ![A11 1 0, A11 1 1, -C 1 0, -C 1 1, 0, ep2],
    ![-C 0 0, -C 0 1, kappaSq, 0, ed1, 0],
    ![-C 1 0, -C 1 1, 0, kappaSq, 0, ed2],
    ![ep1, 0, ed1, 0, t, 0],
    ![0, ep2, 0, ed2, 0, t]]

/-- Exact finite-skew (`omega = 5`) `6 x 6` gyroscopic KYP epigraph matrix at
`alpha = 1, kappa^2 = 1, C = [[21/20, 1/20], [1/20, 21/20]], E_p = diag(2, 1/2), E_d = diag(0, -1),
t = 13/10`. -/
noncomputable def gyroWitnessKyp6 : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![21 / 5, 1 / 5, -21 / 20, -1 / 20, 2, 0],
    ![1 / 5, 11 / 5, -1 / 20, -21 / 20, 0, 1 / 2],
    ![-21 / 20, -1 / 20, 1, 0, 0, 0],
    ![-1 / 20, -21 / 20, 0, 1, 0, -1],
    ![2, 0, 0, 0, 13 / 10, 0],
    ![0, 1 / 2, 0, -1, 0, 13 / 10]]

private lemma gyroWitnessKyp6_eq_block :
    gyroWitnessKyp6 = gyroKypBlock6 1 1 (21 / 20) (21 / 20) (1 / 20) 5 2 (1 / 2) 0 (-1) (13 / 10) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gyroWitnessKyp6, gyroKypBlock6, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma symC2_commutator (c1 c2 g : ℝ) :
    symC2 c1 c2 g * skewJ2 - skewJ2 * symC2 c1 c2 g =
      ![![2 * g, c2 - c1], ![c2 - c1, -(2 * g)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma gyroWitnessKyp6_spd :
    ∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v (gyroWitnessKyp6.mulVec v) := by
  intro v hv
  set v0 := v 0
  set v1 := v 1
  set v2 := v 2
  set v3 := v 3
  set v4 := v 4
  set v5 := v 5
  set y0 := v0 + (1 / 21) * v1 - (1 / 4) * v2 - (1 / 84) * v3 + (10 / 21) * v4
  set y1 := v1 - (11 / 23) * v3 - (1 / 23) * v4 + (21 / 92) * v5
  set y2 := v2 - (1 / 59) * v3 + (40 / 59) * v4
  set y3 := v3 - (9 / 338) * v4 - (2065 / 1352) * v5
  set y4 := v4 + (5 / 14) * v5
  set y5 := v5
  have hquad :
      dotProduct v (gyroWitnessKyp6.mulVec v) =
        (21 / 5) * y0 ^ 2 + (46 / 21) * y1 ^ 2 + (59 / 80) * y2 ^ 2 +
          (676 / 1357) * y3 ^ 2 + (7 / 1690) * y4 ^ 2 + (13 / 560) * y5 ^ 2 := by
    have hL :
        dotProduct v (gyroWitnessKyp6.mulVec v) =
          v0 * (21 / 5 * v0 + 1 / 5 * v1 + (-21 / 20) * v2 + (-1 / 20) * v3 + 2 * v4) +
          v1 * (1 / 5 * v0 + 11 / 5 * v1 + (-1 / 20) * v2 + (-21 / 20) * v3 + 1 / 2 * v5) +
          v2 * ((-21 / 20) * v0 + (-1 / 20) * v1 + v2) +
          v3 * ((-1 / 20) * v0 + (-21 / 20) * v1 + v3 + (-1) * v5) +
          v4 * (2 * v0 + 13 / 10 * v4) +
          v5 * (1 / 2 * v1 + (-1) * v3 + 13 / 10 * v5) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, v0, v1, v2, v3, v4, v5]
      have h00 : gyroWitnessKyp6 0 0 = 21 / 5 := rfl
      have h01 : gyroWitnessKyp6 0 1 = 1 / 5 := rfl
      have h02 : gyroWitnessKyp6 0 2 = -21 / 20 := rfl
      have h03 : gyroWitnessKyp6 0 3 = -1 / 20 := rfl
      have h04 : gyroWitnessKyp6 0 4 = 2 := rfl
      have h05 : gyroWitnessKyp6 0 5 = 0 := rfl
      have h10 : gyroWitnessKyp6 1 0 = 1 / 5 := rfl
      have h11 : gyroWitnessKyp6 1 1 = 11 / 5 := rfl
      have h12 : gyroWitnessKyp6 1 2 = -1 / 20 := rfl
      have h13 : gyroWitnessKyp6 1 3 = -21 / 20 := rfl
      have h14 : gyroWitnessKyp6 1 4 = 0 := rfl
      have h15 : gyroWitnessKyp6 1 5 = 1 / 2 := rfl
      have h20 : gyroWitnessKyp6 2 0 = -21 / 20 := rfl
      have h21 : gyroWitnessKyp6 2 1 = -1 / 20 := rfl
      have h22 : gyroWitnessKyp6 2 2 = 1 := rfl
      have h23 : gyroWitnessKyp6 2 3 = 0 := rfl
      have h24 : gyroWitnessKyp6 2 4 = 0 := rfl
      have h25 : gyroWitnessKyp6 2 5 = 0 := rfl
      have h30 : gyroWitnessKyp6 3 0 = -1 / 20 := rfl
      have h31 : gyroWitnessKyp6 3 1 = -21 / 20 := rfl
      have h32 : gyroWitnessKyp6 3 2 = 0 := rfl
      have h33 : gyroWitnessKyp6 3 3 = 1 := rfl
      have h34 : gyroWitnessKyp6 3 4 = 0 := rfl
      have h35 : gyroWitnessKyp6 3 5 = -1 := rfl
      have h40 : gyroWitnessKyp6 4 0 = 2 := rfl
      have h41 : gyroWitnessKyp6 4 1 = 0 := rfl
      have h42 : gyroWitnessKyp6 4 2 = 0 := rfl
      have h43 : gyroWitnessKyp6 4 3 = 0 := rfl
      have h44 : gyroWitnessKyp6 4 4 = 13 / 10 := rfl
      have h45 : gyroWitnessKyp6 4 5 = 0 := rfl
      have h50 : gyroWitnessKyp6 5 0 = 0 := rfl
      have h51 : gyroWitnessKyp6 5 1 = 1 / 2 := rfl
      have h52 : gyroWitnessKyp6 5 2 = 0 := rfl
      have h53 : gyroWitnessKyp6 5 3 = -1 := rfl
      have h54 : gyroWitnessKyp6 5 4 = 0 := rfl
      have h55 : gyroWitnessKyp6 5 5 = 13 / 10 := rfl
      rw [h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15,
        h20, h21, h22, h23, h24, h25, h30, h31, h32, h33, h34, h35,
        h40, h41, h42, h43, h44, h45, h50, h51, h52, h53, h54, h55]
      ring
    rw [hL]
    simp only [y0, y1, y2, y3, y4, y5]
    ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have hsq_z : ∀ (c x : ℝ), 0 < c → c * x ^ 2 ≤ 0 → x = 0 := fun c x hc h =>
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg x))
  have h0 : 0 ≤ (21 / 5 : ℝ) * y0 ^ 2 := by positivity
  have h1 : 0 ≤ (46 / 21 : ℝ) * y1 ^ 2 := by positivity
  have h2 : 0 ≤ (59 / 80 : ℝ) * y2 ^ 2 := by positivity
  have h3 : 0 ≤ (676 / 1357 : ℝ) * y3 ^ 2 := by positivity
  have h4 : 0 ≤ (7 / 1690 : ℝ) * y4 ^ 2 := by positivity
  have h5 : 0 ≤ (13 / 560 : ℝ) * y5 ^ 2 := by positivity
  have hy0 : y0 = 0 := hsq_z (21 / 5) y0 (by norm_num) (by linarith)
  have hy1 : y1 = 0 := hsq_z (46 / 21) y1 (by norm_num) (by linarith)
  have hy2 : y2 = 0 := hsq_z (59 / 80) y2 (by norm_num) (by linarith)
  have hy3 : y3 = 0 := hsq_z (676 / 1357) y3 (by norm_num) (by linarith)
  have hy4 : y4 = 0 := hsq_z (7 / 1690) y4 (by norm_num) (by linarith)
  have hy5 : y5 = 0 := hsq_z (13 / 560) y5 (by norm_num) (by linarith)
  dsimp only [y0, y1, y2, y3, y4, y5] at hy0 hy1 hy2 hy3 hy4 hy5
  apply hv
  ext i
  fin_cases i
  · show v0 = 0; linarith [hy0, hy1, hy2, hy3, hy4, hy5]
  · show v1 = 0; linarith [hy1, hy3, hy4, hy5]
  · show v2 = 0; linarith [hy2, hy3, hy4, hy5]
  · show v3 = 0; linarith [hy3, hy4, hy5]
  · show v4 = 0; linarith [hy4, hy5]
  · show v5 = 0; linarith [hy5]

private lemma strong_skew_lower_bound (t c beta : ℝ) (ht : 1 < t)
    (h1 : 4 / t ≤ 4 * c + 2 * beta - 1 - c ^ 2)
    (h2 : (c - 1 / 2) ^ 2 / (t - 1) ≤ 4 * c - 2 * beta - 1 - c ^ 2) :
    0 ≤ 24 * t ^ 2 - 37 * t + 8 ∧ (37 + Real.sqrt 601) / 48 ≤ t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hsum : 4 / t + (c - 1 / 2) ^ 2 / (t - 1) ≤ 2 * (4 * c - 1 - c ^ 2) := by linarith
  have hclear : 4 * (t - 1) + t * (c - 1 / 2) ^ 2 ≤ 2 * (4 * c - 1 - c ^ 2) * t * (t - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hsum (mul_pos ht0 ht1).le
    have hL : (4 / t + (c - 1 / 2) ^ 2 / (t - 1)) * (t * (t - 1)) =
        4 * (t - 1) + t * (c - 1 / 2) ^ 2 := by
      field_simp
    linarith
  have hquad_nonneg : 0 ≤ 24 * t ^ 2 - 37 * t + 8 := by
    have h2t1 : 0 < 2 * t - 1 := by linarith
    have hid :
        (2 * t - 1) * (2 * (4 * c - 1 - c ^ 2) * t * (t - 1) - (4 * (t - 1) + t * (c - 1 / 2) ^ 2)) =
          (t - 1) * (24 * t ^ 2 - 37 * t + 8) / 2 -
            t * ((2 * t - 1) * c - (4 * t - 7 / 2)) ^ 2 := by ring
    have hprod : 0 ≤ (t - 1) * (24 * t ^ 2 - 37 * t + 8) / 2 := by
      have hsq : 0 ≤ t * ((2 * t - 1) * c - (4 * t - 7 / 2)) ^ 2 := by positivity
      nlinarith
    nlinarith
  refine ⟨hquad_nonneg, ?_⟩
  have hsq : 601 ≤ (48 * t - 37) ^ 2 := by nlinarith
  have hpos : 0 ≤ 48 * t - 37 := by linarith
  have hrt : Real.sqrt 601 ≤ 48 * t - 37 := by
    calc Real.sqrt 601 ≤ Real.sqrt ((48 * t - 37) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 48 * t - 37 := Real.sqrt_sq hpos
  linarith

private lemma psd2_det_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : M 0 1 = M 1 0)
    (hpsd : ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x (M.mulVec x)) :
    0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have h00 : 0 ≤ M 0 0 := by
    have h := hpsd ![1, 0]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    exact h
  have h11 : 0 ≤ M 1 1 := by
    have h := hpsd ![0, 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    exact h
  refine ⟨h00, h11, ?_⟩
  by_cases h0 : M 0 0 = 0
  · have hcross : M 0 1 = 0 := by
      by_contra hne
      have h := hpsd ![-(M 1 1 + 1) / (2 * M 0 1), 1]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0] at h
      rw [← hsym] at h
      have hsimpl :
          (-1 + -M 1 1) / (2 * M 0 1) * M 0 1 + (M 0 1 * ((-1 + -M 1 1) / (2 * M 0 1)) + M 1 1) =
            -1 := by
        field_simp
        ring
      linarith
    rw [h0, hcross]; norm_num
  · have hpos : 0 < M 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
    have h := hpsd ![-M 0 1, M 0 0]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym] at h
    have hfac :
        -M 1 0 * (M 0 0 * -M 1 0 + M 1 0 * M 0 0) + M 0 0 * (M 1 0 * -M 1 0 + M 1 1 * M 0 0) =
          M 0 0 * (M 0 0 * M 1 1 - M 1 0 ^ 2) := by ring
    rw [hsym]
    nlinarith

private lemma symmetric_interval_commutator_pinning
    (alpha kappa c1 c2 g omega : ℝ) (halpha : 0 < alpha) (hkappa : 0 < kappa)
    (hgap : 1 < 4 * alpha ^ 2 * kappa ^ 2)
    (hplus : ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 alpha kappa c1 c2 g omega).mulVec x))
    (hminus : ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 alpha kappa c1 c2 g (-omega)).mulVec x)) :
    4 * omega ^ 2 * ((c1 - c2) ^ 2 + 4 * g ^ 2) ≤ (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 := by
  have hsymP : schurBlock2 alpha kappa c1 c2 g omega 0 1 =
      schurBlock2 alpha kappa c1 c2 g omega 1 0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hsymM : schurBlock2 alpha kappa c1 c2 g (-omega) 0 1 =
      schurBlock2 alpha kappa c1 c2 g (-omega) 1 0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  obtain ⟨hp00, hp11, hdetP⟩ := psd2_det_nonneg _ hsymP hplus
  obtain ⟨hm00, hm11, hdetM⟩ := psd2_det_nonneg _ hsymM hminus
  set a00 := 4 * alpha * c1 - 1 - (kappa ^ 2)⁻¹ * (c1 ^ 2 + g ^ 2)
  set a11 := 4 * alpha * c2 - 1 - (kappa ^ 2)⁻¹ * (c2 ^ 2 + g ^ 2)
  set a01 := 4 * alpha * g - (kappa ^ 2)⁻¹ * g * (c1 + c2)
  set b0 := 4 * omega * g
  set b1 := 2 * omega * (c2 - c1)
  have hP00 : schurBlock2 alpha kappa c1 c2 g omega 0 0 = a00 + b0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two, a00, b0]; ring
  have hP11 : schurBlock2 alpha kappa c1 c2 g omega 1 1 = a11 - b0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two, a11, b0]; ring
  have hP01 : schurBlock2 alpha kappa c1 c2 g omega 0 1 = a01 + b1 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two, a01, b1]; ring
  have hM00 : schurBlock2 alpha kappa c1 c2 g (-omega) 0 0 = a00 - b0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two, a00, b0]; ring
  have hM11 : schurBlock2 alpha kappa c1 c2 g (-omega) 1 1 = a11 + b0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two, a11, b0]; ring
  have hM01 : schurBlock2 alpha kappa c1 c2 g (-omega) 0 1 = a01 - b1 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two, a01, b1]; ring
  rw [hP00] at hp00 hdetP
  rw [hP11] at hp11 hdetP
  rw [hP01] at hdetP
  rw [hM00] at hm00 hdetM
  rw [hM11] at hm11 hdetM
  rw [hM01] at hdetM
  have hsum_det : b0 ^ 2 + b1 ^ 2 ≤ a00 * a11 - a01 ^ 2 := by nlinarith
  have hamgm : a00 * a11 - a01 ^ 2 ≤ ((a00 + a11) / 2) ^ 2 := by
    nlinarith [sq_nonneg (a00 - a11), sq_nonneg a01]
  have htr_nonneg : 0 ≤ (a00 + a11) / 2 := by linarith
  have hk2 : 0 < kappa ^ 2 := by positivity
  have htr_upper : (a00 + a11) / 2 ≤ 4 * alpha ^ 2 * kappa ^ 2 - 1 := by
    have hid :
        (4 * alpha ^ 2 * kappa ^ 2 - 1) - (a00 + a11) / 2 =
          (kappa ^ 2)⁻¹ * ((c1 - 2 * alpha * kappa ^ 2) ^ 2 +
            (c2 - 2 * alpha * kappa ^ 2) ^ 2 + 2 * g ^ 2) / 2 := by
      simp only [a00, a11]
      field_simp
      ring
    have hrhs : 0 ≤ (kappa ^ 2)⁻¹ * ((c1 - 2 * alpha * kappa ^ 2) ^ 2 +
        (c2 - 2 * alpha * kappa ^ 2) ^ 2 + 2 * g ^ 2) / 2 := by positivity
    linarith
  have hsq_tr : ((a00 + a11) / 2) ^ 2 ≤ (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 :=
    pow_le_pow_left₀ htr_nonneg htr_upper 2
  have hb_eq : b0 ^ 2 + b1 ^ 2 = 4 * omega ^ 2 * ((c1 - c2) ^ 2 + 4 * g ^ 2) := by
    simp only [b0, b1]; ring
  have _ := halpha
  have _ := hgap
  linarith

private lemma gyroKypBlock6_quad_expand (c1 c2 g omega t : ℝ) (v : Fin 6 → ℝ) :
    dotProduct v ((gyroKypBlock6 1 1 c1 c2 g omega 2 (1 / 2) 0 (-1) t).mulVec v) =
      (4 * c1 - 1 + 4 * omega * g) * (v 0) ^ 2 +
      2 * (4 * g + 2 * omega * (c2 - c1)) * v 0 * v 1 +
      (4 * c2 - 1 - 4 * omega * g) * (v 1) ^ 2 -
      2 * c1 * v 0 * v 2 - 2 * g * v 0 * v 3 - 2 * g * v 1 * v 2 - 2 * c2 * v 1 * v 3 +
      (v 2) ^ 2 + (v 3) ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
      t * (v 4) ^ 2 + t * (v 5) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, gyroKypBlock6, symC2, skewJ2,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
  ring

/-- Exact zero-skew attainment: `gyroKypBlock6 1 1 2 1 0 0 2 (1/2) 0 (-1) (4/3)` is PSD via an
explicit sum of 5 squares. -/
private lemma zero_skew_attainment :
    ∀ v : Fin 6 → ℝ,
      0 ≤ dotProduct v ((gyroKypBlock6 1 1 2 1 0 0 2 (1 / 2) 0 (-1) (4 / 3)).mulVec v) := by
  intro v
  rw [gyroKypBlock6_quad_expand]
  have hid :
      (4 * (2 : ℝ) - 1 + 4 * 0 * 0) * (v 0) ^ 2 +
      2 * (4 * 0 + 2 * 0 * (1 - 2)) * v 0 * v 1 +
      (4 * 1 - 1 - 4 * 0 * 0) * (v 1) ^ 2 -
      2 * 2 * v 0 * v 2 - 2 * 0 * v 0 * v 3 - 2 * 0 * v 1 * v 2 - 2 * 1 * v 1 * v 3 +
      (v 2) ^ 2 + (v 3) ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
      (4 / 3) * (v 4) ^ 2 + (4 / 3) * (v 5) ^ 2 =
        (v 2 - 2 * v 0) ^ 2 + (4 / 3) * (v 4 + (3 / 2) * v 0) ^ 2 +
        (v 3 - v 1 - v 5) ^ 2 + (1 / 3) * (v 5 - (3 / 2) * v 1) ^ 2 + (5 / 4) * (v 1) ^ 2 := by
    ring
  rw [hid]
  positivity

/-- Direct channel inequalities and `1 < t` derived from PSD feasibility of
`gyroKypBlock6 1 1 c1 c2 g omega 2 (1/2) 0 (-1) t` for ANY `(c1, c2, g, omega, t)`. -/
private lemma gyroKypBlock6_channel_inequalities (c1 c2 g omega t : ℝ)
    (hpsd : ∀ v : Fin 6 → ℝ,
      0 ≤ dotProduct v ((gyroKypBlock6 1 1 c1 c2 g omega 2 (1 / 2) 0 (-1) t).mulVec v)) :
    1 < t ∧
    4 / t ≤ 4 * c1 + 4 * omega * g - 1 - c1 ^ 2 - g ^ 2 ∧
    (c2 - 1 / 2) ^ 2 / (t - 1) ≤ 4 * c2 - 4 * omega * g - 1 - c2 ^ 2 - g ^ 2 ∧
    (∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 1 1 c1 c2 g omega).mulVec x)) := by
  have hschur : ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 1 1 c1 c2 g omega).mulVec x) := by
    intro x
    have h := hpsd ![x 0, x 1, c1 * x 0 + g * x 1, g * x 0 + c2 * x 1, 0, 0]
    rw [gyroKypBlock6_quad_expand] at h
    have heq :
        dotProduct x ((schurBlock2 1 1 c1 c2 g omega).mulVec x) =
          (4 * c1 - 1 + 4 * omega * g) * (x 0) ^ 2 +
          2 * (4 * g + 2 * omega * (c2 - c1)) * x 0 * x 1 +
          (4 * c2 - 1 - 4 * omega * g) * (x 1) ^ 2 -
          2 * c1 * x 0 * (c1 * x 0 + g * x 1) - 2 * g * x 0 * (g * x 0 + c2 * x 1) -
          2 * g * x 1 * (c1 * x 0 + g * x 1) - 2 * c2 * x 1 * (g * x 0 + c2 * x 1) +
          (c1 * x 0 + g * x 1) ^ 2 + (g * x 0 + c2 * x 1) ^ 2 +
          4 * x 0 * 0 + x 1 * 0 - 2 * (g * x 0 + c2 * x 1) * 0 + t * 0 ^ 2 + t * 0 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, schurBlock2, symC2, skewJ2,
        Matrix.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
      norm_num; ring
    simpa only [heq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
  have ht_ge1 : 1 ≤ t := by
    have h := hpsd ![0, 0, 0, 1, 0, 1]
    rw [gyroKypBlock6_quad_expand] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linarith
  have ht_gt1 : 1 < t := by
    by_contra hle
    have ht1 : t = 1 := le_antisymm (not_lt.mp hle) ht_ge1
    subst ht1
    -- Test v = ![1, 0, 0, s, 0, s] -> forces g = 0!
    have hg0 : g = 0 := by
      by_contra hgnz
      let s := (4 * c1 - 1 + 4 * omega * g + 1) / (2 * g)
      have h := hpsd ![1, 0, 0, s, 0, s]
      rw [gyroKypBlock6_quad_expand] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      have hsimp :
          (4 * c1 - 1 + 4 * omega * g) * 1 ^ 2 + 2 * (4 * g + 2 * omega * (c2 - c1)) * 1 * 0 +
          (4 * c2 - 1 - 4 * omega * g) * 0 ^ 2 - 2 * c1 * 1 * 0 - 2 * g * 1 * s - 2 * g * 0 * 0 -
          2 * c2 * 0 * s + 0 ^ 2 + s ^ 2 + 4 * 1 * 0 + 0 * s - 2 * s * s + 1 * 0 ^ 2 + 1 * s ^ 2 =
            -1 := by
        simp only [s]; field_simp [hgnz]; ring
      linarith
    -- Now with g = 0, channel-1 test v = ![1, 0, c1, 0, -2, 0] gives 3 - (c1 - 2)^2 - 4 >= 0!
    have h := hpsd ![1, 0, c1, 0, -2, 0]
    rw [gyroKypBlock6_quad_expand, hg0] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    nlinarith [sq_nonneg (c1 - 2)]
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  have hch1 : 4 / t ≤ 4 * c1 + 4 * omega * g - 1 - c1 ^ 2 - g ^ 2 := by
    have h := hpsd ![t, 0, c1 * t, g * t, -2, 0]
    rw [gyroKypBlock6_quad_expand] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have hfac :
        (4 * c1 - 1 + 4 * omega * g) * t ^ 2 + 2 * (4 * g + 2 * omega * (c2 - c1)) * t * 0 +
        (4 * c2 - 1 - 4 * omega * g) * 0 ^ 2 - 2 * c1 * t * (c1 * t) - 2 * g * t * (g * t) -
        2 * g * 0 * (c1 * t) - 2 * c2 * 0 * (g * t) + (c1 * t) ^ 2 + (g * t) ^ 2 +
        4 * t * (-2) + 0 * 0 - 2 * (g * t) * 0 + t * (-2) ^ 2 + t * 0 ^ 2 =
          t * (t * (4 * c1 + 4 * omega * g - 1 - c1 ^ 2 - g ^ 2) - 4) := by ring
    rw [hfac] at h
    have hinner : 4 ≤ t * (4 * c1 + 4 * omega * g - 1 - c1 ^ 2 - g ^ 2) := by nlinarith
    exact (div_le_iff₀ ht_pos).mpr (by linarith)
  have hch2 : (c2 - 1 / 2) ^ 2 / (t - 1) ≤ 4 * c2 - 4 * omega * g - 1 - c2 ^ 2 - g ^ 2 := by
    have h := hpsd ![0, 2 * (t - 1), 2 * g * (t - 1), 2 * c2 * (t - 1) + (2 * c2 - 1), 0, 2 * c2 - 1]
    rw [gyroKypBlock6_quad_expand] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have hfac :
        (4 * c1 - 1 + 4 * omega * g) * 0 ^ 2 +
        2 * (4 * g + 2 * omega * (c2 - c1)) * 0 * (2 * (t - 1)) +
        (4 * c2 - 1 - 4 * omega * g) * (2 * (t - 1)) ^ 2 -
        2 * c1 * 0 * (2 * g * (t - 1)) -
        2 * g * 0 * (2 * c2 * (t - 1) + (2 * c2 - 1)) -
        2 * g * (2 * (t - 1)) * (2 * g * (t - 1)) -
        2 * c2 * (2 * (t - 1)) * (2 * c2 * (t - 1) + (2 * c2 - 1)) +
        (2 * g * (t - 1)) ^ 2 + (2 * c2 * (t - 1) + (2 * c2 - 1)) ^ 2 +
        4 * 0 * 0 + 2 * (t - 1) * (2 * c2 - 1) -
        2 * (2 * c2 * (t - 1) + (2 * c2 - 1)) * (2 * c2 - 1) +
        t * 0 ^ 2 + t * (2 * c2 - 1) ^ 2 =
          4 * (t - 1) * ((t - 1) * (4 * c2 - 4 * omega * g - 1 - c2 ^ 2 - g ^ 2) -
            (c2 - 1 / 2) ^ 2) := by ring
    rw [hfac] at h
    have hinner : (c2 - 1 / 2) ^ 2 ≤ (t - 1) * (4 * c2 - 4 * omega * g - 1 - c2 ^ 2 - g ^ 2) := by
      nlinarith
    exact (div_le_iff₀ ht1_pos).mpr (by linarith)
  exact ⟨ht_gt1, hch1, hch2, hschur⟩

/-- Exact zero-skew lower bound: for EVERY symmetric `C = [[c1, g], [g, c2]]`, PSD feasibility of
`gyroKypBlock6 1 1 c1 c2 g 0 2 (1/2) 0 (-1) t` forces `4 / 3 ≤ t`. -/
private lemma zero_skew_lower_bound (c1 c2 g t : ℝ)
    (hpsd : ∀ v : Fin 6 → ℝ,
      0 ≤ dotProduct v ((gyroKypBlock6 1 1 c1 c2 g 0 2 (1 / 2) 0 (-1) t).mulVec v)) :
    4 / 3 ≤ t := by
  obtain ⟨ht_gt1, hch1, _, _⟩ := gyroKypBlock6_channel_inequalities c1 c2 g 0 t hpsd
  have h1 : 4 / t ≤ 3 := by nlinarith [sq_nonneg (c1 - 2), sq_nonneg g]
  have h2 : 4 ≤ 3 * t := by
    have := (div_le_iff₀ (by linarith : 0 < t)).mp h1
    linarith
  linarith

/-- Schur upper-left block diagonal-difference and trace bounds for any `omega ≠ 0`:
`(c2 - 2)^2 ≤ 6` and `|c1 - c2| ≤ 9 / (2 * |omega|)`. -/
private lemma schurBlock2_diag_diff_bound (c1 c2 g omega : ℝ) (hom : omega ≠ 0)
    (hschur : ∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 1 1 c1 c2 g omega).mulVec x)) :
    (c2 - 2) ^ 2 ≤ 6 ∧ |c1 - c2| ≤ 9 / (2 * |omega|) := by
  have hsym : schurBlock2 1 1 c1 c2 g omega 0 1 = schurBlock2 1 1 c1 c2 g omega 1 0 := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  obtain ⟨hp00, hp11, hdet⟩ := psd2_det_nonneg _ hsym hschur
  have hS00 : schurBlock2 1 1 c1 c2 g omega 0 0 = 4 * c1 - 1 - c1 ^ 2 - g ^ 2 + 4 * omega * g := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hS11 : schurBlock2 1 1 c1 c2 g omega 1 1 = 4 * c2 - 1 - c2 ^ 2 - g ^ 2 - 4 * omega * g := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hS01 : schurBlock2 1 1 c1 c2 g omega 0 1 = g * (4 - c1 - c2) + 2 * omega * (c2 - c1) := by
    simp [schurBlock2, symC2, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [hS00] at hp00 hdet
  rw [hS11] at hp11 hdet
  rw [hS01] at hdet
  set s0 := 4 * c1 - 1 - c1 ^ 2 - g ^ 2 + 4 * omega * g
  set s1 := 4 * c2 - 1 - c2 ^ 2 - g ^ 2 - 4 * omega * g
  have htr_id : s0 + s1 = 6 - (c1 - 2) ^ 2 - (c2 - 2) ^ 2 - 2 * g ^ 2 := by
    simp only [s0, s1]; ring
  have htr : (c1 - 2) ^ 2 + (c2 - 2) ^ 2 + 2 * g ^ 2 ≤ 6 := by linarith
  have hc2_sq : (c2 - 2) ^ 2 ≤ 6 := by linarith [sq_nonneg (c1 - 2), sq_nonneg g]
  have hs_sum_le : s0 + s1 ≤ 6 := by linarith [sq_nonneg (c1 - 2), sq_nonneg (c2 - 2), sq_nonneg g]
  have hS01_sq : (g * (4 - c1 - c2) + 2 * omega * (c2 - c1)) ^ 2 ≤ 9 := by
    have ham : 4 * (s0 * s1) ≤ (s0 + s1) ^ 2 := by
      have : (s0 + s1) ^ 2 - 4 * (s0 * s1) = (s0 - s1) ^ 2 := by ring
      linarith [sq_nonneg (s0 - s1)]
    have hsq36 : (s0 + s1) ^ 2 ≤ 36 := by
      have : 0 ≤ s0 + s1 := by linarith
      nlinarith
    linarith
  have hS01_abs : |g * (4 - c1 - c2) + 2 * omega * (c2 - c1)| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith
  have ha01_abs : |g * (4 - c1 - c2)| ≤ 6 := by
    have h1 : 4 * |g * (4 - c1 - c2)| ≤ 4 * g ^ 2 + (4 - c1 - c2) ^ 2 := by
      have hsq : 0 ≤ (2 * |g| - |4 - c1 - c2|) ^ 2 := sq_nonneg _
      have hab : |g * (4 - c1 - c2)| = |g| * |4 - c1 - c2| := abs_mul g (4 - c1 - c2)
      have hsg : |g| ^ 2 = g ^ 2 := sq_abs g
      have hsc : |4 - c1 - c2| ^ 2 = (4 - c1 - c2) ^ 2 := sq_abs (4 - c1 - c2)
      linarith
    have h2 : (4 - c1 - c2) ^ 2 ≤ 2 * (c1 - 2) ^ 2 + 2 * (c2 - 2) ^ 2 := by
      have hid : 2 * (c1 - 2) ^ 2 + 2 * (c2 - 2) ^ 2 - (4 - c1 - c2) ^ 2 = (c1 - c2) ^ 2 := by ring
      linarith [sq_nonneg (c1 - c2)]
    linarith
  have hom_pos : 0 < |omega| := abs_pos.mpr hom
  have hdiff_mul : 2 * |omega| * |c1 - c2| ≤ 9 := by
    have htri : |2 * omega * (c2 - c1)| ≤
        |g * (4 - c1 - c2) + 2 * omega * (c2 - c1)| + |g * (4 - c1 - c2)| := by
      calc |2 * omega * (c2 - c1)|
          = |(g * (4 - c1 - c2) + 2 * omega * (c2 - c1)) - g * (4 - c1 - c2)| := by ring_nf
        _ ≤ |g * (4 - c1 - c2) + 2 * omega * (c2 - c1)| + |g * (4 - c1 - c2)| :=
            abs_sub (g * (4 - c1 - c2) + 2 * omega * (c2 - c1)) (g * (4 - c1 - c2))
    have habs_eq : |2 * omega * (c2 - c1)| = 2 * |omega| * |c1 - c2| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    linarith
  refine ⟨hc2_sq, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Quantitative asymptotic strong-skew lower bound directly from `gyroKypBlock6` PSD for ANY
arbitrary symmetric `C = [[c1, g], [g, c2]]` and ANY `omega ≠ 0`:
`|c1 - c2| ≤ 9 / (2 * |omega|)` and `(37 + sqrt 601) / 48 - 15 / (2 * |omega|) ≤ t`. -/
private lemma gyroKypBlock6_general_asymptotic_lower_bound (c1 c2 g omega t : ℝ) (hom : omega ≠ 0)
    (hpsd : ∀ v : Fin 6 → ℝ,
      0 ≤ dotProduct v ((gyroKypBlock6 1 1 c1 c2 g omega 2 (1 / 2) 0 (-1) t).mulVec v)) :
    |c1 - c2| ≤ 9 / (2 * |omega|) ∧
    (37 + Real.sqrt 601) / 48 - 15 / (2 * |omega|) ≤ t := by
  obtain ⟨ht_gt1, hch1, hch2, hschur⟩ := gyroKypBlock6_channel_inequalities c1 c2 g omega t hpsd
  obtain ⟨hc2_sq, hdiff⟩ := schurBlock2_diag_diff_bound c1 c2 g omega hom hschur
  have hom_pos : 0 < |omega| := abs_pos.mpr hom
  refine ⟨hdiff, ?_⟩
  set t_inf := (37 + Real.sqrt 601) / 48
  by_cases hbig : t_inf ≤ t
  · have : 0 ≤ 15 / (2 * |omega|) := by positivity
    linarith
  · push Not at hbig
    have hrt_lt : Real.sqrt 601 < 25 := by
      calc Real.sqrt 601 < Real.sqrt ((25 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 25 := Real.sqrt_sq (by norm_num)
    have hrt_gt : (24 : ℝ) < Real.sqrt 601 := by
      calc (24 : ℝ) = Real.sqrt ((24 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 601 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrt2 : Real.sqrt 601 ^ 2 = 601 := Real.sq_sqrt (by norm_num)
    have ht_lt_43 : t < 4 / 3 := by
      have : t_inf < 4 / 3 := by simp only [t_inf]; linarith
      linarith
    have hc2_bd : |4 - 2 * c2| ≤ 6 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hpert : (4 - 2 * c2) * (c1 - c2) - (c1 - c2) ^ 2 ≤ 27 / |omega| := by
      have h1 : (4 - 2 * c2) * (c1 - c2) ≤ |4 - 2 * c2| * |c1 - c2| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |4 - 2 * c2| * |c1 - c2| ≤ 6 * (9 / (2 * |omega|)) :=
        mul_le_mul hc2_bd hdiff (abs_nonneg _) (by norm_num)
      have h3 : 6 * (9 / (2 * |omega|)) = 27 / |omega| := by ring
      linarith [sq_nonneg (c1 - c2)]
    have hsum : 4 / t + (c2 - 1 / 2) ^ 2 / (t - 1) ≤ 2 * (4 * c2 - 1 - c2 ^ 2) + 27 / |omega| := by
      have hid : 4 * c1 - 1 - c1 ^ 2 = (4 * c2 - 1 - c2 ^ 2) + (4 - 2 * c2) * (c1 - c2) - (c1 - c2) ^ 2 := by
        ring
      linarith [sq_nonneg g]
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < t - 1 := by linarith
    have h2t1 : 0 < 2 * t - 1 := by linarith
    have hclear : 4 * (t - 1) + t * (c2 - 1 / 2) ^ 2 ≤
        (2 * (4 * c2 - 1 - c2 ^ 2) + 27 / |omega|) * t * (t - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hsum (mul_pos ht0 ht1).le
      have hL : (4 / t + (c2 - 1 / 2) ^ 2 / (t - 1)) * (t * (t - 1)) =
          4 * (t - 1) + t * (c2 - 1 / 2) ^ 2 := by field_simp
      linarith
    have hquad_pert : 0 ≤ 24 * t ^ 2 - 37 * t + 8 + (54 / |omega|) * t * (2 * t - 1) := by
      have hid :
          (2 * t - 1) * ((2 * (4 * c2 - 1 - c2 ^ 2) + 27 / |omega|) * t * (t - 1) -
            (4 * (t - 1) + t * (c2 - 1 / 2) ^ 2)) =
          (t - 1) * (24 * t ^ 2 - 37 * t + 8 + (54 / |omega|) * t * (2 * t - 1)) / 2 -
            t * ((2 * t - 1) * c2 - (4 * t - 7 / 2)) ^ 2 := by ring
      have hnonneg : 0 ≤ (t - 1) * (24 * t ^ 2 - 37 * t + 8 + (54 / |omega|) * t * (2 * t - 1)) / 2 := by
        nlinarith [sq_nonneg ((2 * t - 1) * c2 - (4 * t - 7 / 2))]
      nlinarith
    have ht_prod : t * (2 * t - 1) ≤ 20 / 9 := by nlinarith
    have h54 : (54 / |omega|) * t * (2 * t - 1) ≤ 120 / |omega| := by
      have h1 : (54 / |omega|) * (t * (2 * t - 1)) ≤ (54 / |omega|) * (20 / 9) :=
        mul_le_mul_of_nonneg_left ht_prod (by positivity)
      have h2 : (54 / |omega|) * (20 / 9) = 120 / |omega| := by ring
      linarith
    have hq_fac : 24 * t ^ 2 - 37 * t + 8 = 24 * (t - t_inf) * (t - (37 - Real.sqrt 601) / 48) := by
      simp only [t_inf]; nlinarith
    have hfactor_ge : 2 / 3 ≤ t - (37 - Real.sqrt 601) / 48 := by linarith
    have hlin : 16 * (t_inf - t) ≤ -(24 * t ^ 2 - 37 * t + 8) := by
      rw [hq_fac]
      have hpos : 0 ≤ 24 * (t_inf - t) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hfactor_ge hpos
      linarith
    have h120 : 120 / |omega| = 16 * (15 / (2 * |omega|)) := by ring
    linarith

/-- Pure scalar Schur identity for equal-diagonal `gyroKypBlock6` over `v0..v5 : ℝ`. -/
private lemma gyroKypBlock6_schur_identity (c g omega t a00 a01 a11 v0 v1 v2 v3 v4 v5 : ℝ)
    (ht_pos : 0 < t) (ht1_pos : 0 < t - 1) (ha00 : 0 < a00)
    (ha00_eq : 4 * c - 1 + 4 * omega * g - c ^ 2 - 4 / t - t / (t - 1) * g ^ 2 = a00)
    (ha11_eq : 4 * c - 1 - 4 * omega * g - c ^ 2 - g ^ 2 - (c - 1 / 2) ^ 2 / (t - 1) = a11)
    (ha01_eq : 4 * g - c * g - g * (t * c - 1 / 2) / (t - 1) = a01) :
    (4 * c - 1 + 4 * omega * g) * v0 ^ 2 +
    2 * (4 * g + 2 * omega * (c - c)) * v0 * v1 +
    (4 * c - 1 - 4 * omega * g) * v1 ^ 2 -
    2 * c * v0 * v2 - 2 * g * v0 * v3 - 2 * g * v1 * v2 - 2 * c * v1 * v3 +
    v2 ^ 2 + v3 ^ 2 + 4 * v0 * v4 + v1 * v5 - 2 * v3 * v5 +
    t * v4 ^ 2 + t * v5 ^ 2 =
      (v2 - c * v0 - g * v1) ^ 2 + t * (v4 + (2 / t) * v0) ^ 2 +
      (v3 - g * v0 - c * v1 - v5) ^ 2 +
      (t - 1) * (v5 + (1 / (t - 1)) * (-g * v0 + (1 / 2 - c) * v1)) ^ 2 +
      a00 * (v0 + (a01 / a00) * v1) ^ 2 + ((a00 * a11 - a01 ^ 2) / a00) * v1 ^ 2 := by
  have hquad2 :
      a00 * (v0 + (a01 / a00) * v1) ^ 2 + ((a00 * a11 - a01 ^ 2) / a00) * v1 ^ 2 =
        a00 * v0 ^ 2 + 2 * a01 * v0 * v1 + a11 * v1 ^ 2 := by
    field_simp [ha00.ne']; ring
  rw [add_assoc _ (a00 * _) _, hquad2, ← ha00_eq, ← ha11_eq, ← ha01_eq]
  have hsq4 : t * (v4 + (2 / t) * v0) ^ 2 = t * v4 ^ 2 + 4 * v0 * v4 + (4 / t) * v0 ^ 2 := by
    field_simp [ht_pos.ne']; ring
  have hsq5 : (t - 1) * (v5 + (1 / (t - 1)) * (-g * v0 + (1 / 2 - c) * v1)) ^ 2 =
      (t - 1) * v5 ^ 2 + 2 * (-g * v0 + (1 / 2 - c) * v1) * v5 +
      (1 / (t - 1)) * (-g * v0 + (1 / 2 - c) * v1) ^ 2 := by
    field_simp [ht1_pos.ne']; ring
  rw [hsq4, hsq5]
  have hc0 : (4 * c - 1 + 4 * omega * g - c ^ 2 - 4 / t - t / (t - 1) * g ^ 2) +
      4 / t + g ^ 2 / (t - 1) = 4 * c - 1 + 4 * omega * g - c ^ 2 - g ^ 2 := by
    field_simp [ht1_pos.ne']; ring
  have hc1 : 2 * (4 * g - c * g - g * (t * c - 1 / 2) / (t - 1)) -
      2 * g * (1 / 2 - c) / (t - 1) = 2 * (4 * g - 2 * c * g) := by
    field_simp [ht1_pos.ne']; ring
  have hc2 : (4 * c - 1 - 4 * omega * g - c ^ 2 - g ^ 2 - (c - 1 / 2) ^ 2 / (t - 1)) +
      (1 / 2 - c) ^ 2 / (t - 1) = 4 * c - 1 - 4 * omega * g - c ^ 2 - g ^ 2 := by
    field_simp [ht1_pos.ne']; ring
  have hL :
      (v2 - c * v0 - g * v1) ^ 2 + (t * v4 ^ 2 + 4 * v0 * v4 + 4 / t * v0 ^ 2) +
      (v3 - g * v0 - c * v1 - v5) ^ 2 +
      ((t - 1) * v5 ^ 2 + 2 * (-g * v0 + (1 / 2 - c) * v1) * v5 +
        1 / (t - 1) * (-g * v0 + (1 / 2 - c) * v1) ^ 2) +
      ((4 * c - 1 + 4 * omega * g - c ^ 2 - 4 / t - t / (t - 1) * g ^ 2) * v0 ^ 2 +
        2 * (4 * g - c * g - g * (t * c - 1 / 2) / (t - 1)) * v0 * v1 +
        (4 * c - 1 - 4 * omega * g - c ^ 2 - g ^ 2 - (c - 1 / 2) ^ 2 / (t - 1)) * v1 ^ 2) =
      ((4 * c - 1 + 4 * omega * g - c ^ 2 - 4 / t - t / (t - 1) * g ^ 2) + 4 / t + g ^ 2 / (t - 1)) * v0 ^ 2 +
      (2 * (4 * g - c * g - g * (t * c - 1 / 2) / (t - 1)) - 2 * g * (1 / 2 - c) / (t - 1)) * (v0 * v1) +
      ((4 * c - 1 - 4 * omega * g - c ^ 2 - g ^ 2 - (c - 1 / 2) ^ 2 / (t - 1)) + (1 / 2 - c) ^ 2 / (t - 1)) * v1 ^ 2 +
      ((c ^ 2 + g ^ 2) * v0 ^ 2 + 4 * c * g * v0 * v1 + (c ^ 2 + g ^ 2) * v1 ^ 2 -
        2 * c * v0 * v2 - 2 * g * v0 * v3 - 2 * g * v1 * v2 - 2 * c * v1 * v3 +
        v2 ^ 2 + v3 ^ 2 + 4 * v0 * v4 + v1 * v5 - 2 * v3 * v5 + t * v4 ^ 2 + t * v5 ^ 2) := by
    ring
  rw [hL, hc0, hc1, hc2]
  ring

/-- Modular SPD completion for equal-diagonal `gyroKypBlock6 1 1 c c g omega 2 (1/2) 0 (-1) t`:
given `1 < t`, `0 < a00`, `0 < a00 * a11 - a01^2`, and exact Schur identities, the `6 x 6` matrix
is strictly positive definite. -/
private lemma gyroKypBlock6_spd_from_schur (c g omega t t_inf beta d0 d1 K a00 a01 a11 : ℝ)
    (ht_pos : 0 < t) (ht1_pos : 0 < t - 1) (ht_inf_pos : 0 < t_inf) (ht_inf_1_pos : 0 < t_inf - 1)
    (h2om_g : 4 * omega * g = 2 * beta)
    (hbal1 : 4 * c - 1 - c ^ 2 + 2 * beta = 4 / t_inf)
    (hbal2 : 4 * c - 1 - c ^ 2 - 2 * beta = (c - 1 / 2) ^ 2 / (t_inf - 1))
    (hd0_def : d0 = 4 / t_inf - 4 / t)
    (hd1_def : d1 = (c - 1 / 2) ^ 2 * (1 / (t_inf - 1) - 1 / (t - 1)))
    (hK_def : K = 4 - c - (t * c - 1 / 2) / (t - 1))
    (ha00_def : a00 = d0 - (t / (t - 1)) * g ^ 2)
    (ha11_def : a11 = d1 - g ^ 2)
    (ha01_def : a01 = g * K)
    (ha00 : 0 < a00) (hdet : 0 < a00 * a11 - a01 ^ 2) :
    ∀ v : Fin 6 → ℝ, v ≠ 0 →
      0 < dotProduct v ((gyroKypBlock6 1 1 c c g omega 2 (1 / 2) 0 (-1) t).mulVec v) := by
  have _ := ht_inf_pos
  have _ := ht_inf_1_pos
  have ha00_eq : 4 * c - 1 + 4 * omega * g - c ^ 2 - 4 / t - t / (t - 1) * g ^ 2 = a00 := by
    rw [h2om_g, ha00_def, hd0_def]; linarith
  have ha11_eq : 4 * c - 1 - 4 * omega * g - c ^ 2 - g ^ 2 - (c - 1 / 2) ^ 2 / (t - 1) = a11 := by
    rw [h2om_g, ha11_def, hd1_def]
    have h1 : 4 * c - 1 - 2 * beta - c ^ 2 = (c - 1 / 2) ^ 2 / (t_inf - 1) := by linarith
    have h2 : (c - 1 / 2) ^ 2 / (t_inf - 1) - (c - 1 / 2) ^ 2 / (t - 1) =
        (c - 1 / 2) ^ 2 * (1 / (t_inf - 1) - 1 / (t - 1)) := by ring
    linarith
  have ha01_eq : 4 * g - c * g - g * (t * c - 1 / 2) / (t - 1) = a01 := by
    rw [ha01_def, hK_def]; ring
  intro v hv
  rw [gyroKypBlock6_quad_expand,
    gyroKypBlock6_schur_identity c g omega t a00 a01 a11 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      ht_pos ht1_pos ha00 ha00_eq ha11_eq ha01_eq]
  by_contra hle
  push Not at hle
  have hsq_z : ∀ (coeff x : ℝ), 0 < coeff → coeff * x ^ 2 ≤ 0 → x = 0 := fun coeff x hc h =>
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (sq_nonneg x))
  have h0 : 0 ≤ (v 2 - c * v 0 - g * v 1) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ t * (v 4 + (2 / t) * v 0) ^ 2 := by positivity
  have h2 : 0 ≤ (v 3 - g * v 0 - c * v 1 - v 5) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (t - 1) * (v 5 + (1 / (t - 1)) * (-g * v 0 + (1 / 2 - c) * v 1)) ^ 2 := by positivity
  have h4 : 0 ≤ a00 * (v 0 + (a01 / a00) * v 1) ^ 2 := by positivity
  have h5 : 0 ≤ ((a00 * a11 - a01 ^ 2) / a00) * (v 1) ^ 2 := by positivity
  have hv1 : v 1 = 0 := hsq_z _ _ (div_pos hdet ha00) (by linarith)
  have hv0' : v 0 + (a01 / a00) * v 1 = 0 := hsq_z _ _ ha00 (by linarith)
  have hv0 : v 0 = 0 := by rw [hv1, mul_zero, add_zero] at hv0'; exact hv0'
  have hu2 : v 2 - c * v 0 - g * v 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hu4 : v 4 + (2 / t) * v 0 = 0 := hsq_z _ _ ht_pos (by linarith)
  have hu3 : v 3 - g * v 0 - c * v 1 - v 5 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hu5 : v 5 + (1 / (t - 1)) * (-g * v 0 + (1 / 2 - c) * v 1) = 0 := hsq_z _ _ ht1_pos (by linarith)
  simp only [hv0, hv1] at hu2 hu4 hu3 hu5
  have hv2 : v 2 = 0 := by linarith
  have hv4 : v 4 = 0 := by linarith
  have hv5 : v 5 = 0 := by linarith
  have hv3 : v 3 = 0 := by linarith
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Parameter-choice helper avoiding nested `let`-expansion in `gyroKypBlock6_approaching_family`.
Returns a uniform threshold `omega0 > 0` such that for EVERY `omega` with `omega0 ≤ |omega|`,
`g = beta / (2 * omega)` satisfies `4 * omega * g = 2 * beta` and keeps the `2 x 2` Schur block SPD. -/
private lemma choose_large_omega_schur (t beta d0 d1 K : ℝ)
    (ht_pos : 0 < t) (ht1_pos : 0 < t - 1) (hd0_pos : 0 < d0) (hd1_pos : 0 < d1) :
    ∃ omega0 : ℝ, 0 < omega0 ∧ ∀ omega : ℝ, omega0 ≤ |omega| →
      ∃ g : ℝ, 4 * omega * g = 2 * beta ∧
        0 < d0 - (t / (t - 1)) * g ^ 2 ∧
        0 < (d0 - (t / (t - 1)) * g ^ 2) * (d1 - g ^ 2) - (g * K) ^ 2 := by
  let M := max (2 * t / ((t - 1) * d0)) (max (2 / d1) (4 * K ^ 2 / (d0 * d1))) + 1
  have hM_pos : 0 < M := by
    have h1 : 0 < 2 * t / ((t - 1) * d0) := by positivity
    have h2 : 2 * t / ((t - 1) * d0) ≤ max (2 * t / ((t - 1) * d0)) (max (2 / d1) (4 * K ^ 2 / (d0 * d1))) :=
      le_max_left _ _
    dsimp only [M]; linarith
  let omega0 := (|beta| + 1) * Real.sqrt M + 1
  have hom0_pos : 0 < omega0 := by dsimp only [omega0]; positivity
  refine ⟨omega0, hom0_pos, ?_⟩
  intro omega hom_ge
  have hom_ne : omega ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hom_ge; linarith
  let g := beta / (2 * omega)
  have h2om_g : 4 * omega * g = 2 * beta := by
    dsimp only [g]; field_simp [hom_ne]; ring
  have hg2_le : g ^ 2 ≤ 1 / (4 * M) := by
    have hge : |beta| * Real.sqrt M ≤ |omega| := by
      have : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
      have h0 : |beta| * Real.sqrt M ≤ omega0 := by dsimp only [omega0]; nlinarith
      linarith
    have hsq : beta ^ 2 * M ≤ omega ^ 2 := by
      have h1 : (|beta| * Real.sqrt M) ^ 2 ≤ |omega| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      rw [mul_pow, sq_abs, sq_abs, Real.sq_sqrt hM_pos.le] at h1
      exact h1
    dsimp only [g]
    have h2om_sq_pos : 0 < (2 * omega) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hom_ne)
    rw [div_pow, div_le_div_iff₀ h2om_sq_pos (by positivity)]
    nlinarith
  have hg2_d0 : (t / (t - 1)) * g ^ 2 < d0 / 2 := by
    have hM1 : 2 * t / ((t - 1) * d0) < M := by
      have := le_max_left (2 * t / ((t - 1) * d0)) (max (2 / d1) (4 * K ^ 2 / (d0 * d1)))
      dsimp only [M]; linarith
    have h1 : (t / (t - 1)) * g ^ 2 ≤ (t / (t - 1)) * (1 / (4 * M)) :=
      mul_le_mul_of_nonneg_left hg2_le (by positivity)
    have h2 : (t / (t - 1)) * (1 / (4 * M)) < d0 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hM1' : 2 * t < M * ((t - 1) * d0) := (div_lt_iff₀ (by positivity)).mp hM1
      rw [div_mul_eq_mul_div, div_lt_iff₀ ht1_pos]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hg2_d1 : g ^ 2 < d1 / 2 := by
    have hM2 : 2 / d1 < M := by
      have := le_trans (le_max_left (2 / d1) (4 * K ^ 2 / (d0 * d1)))
        (le_max_right (2 * t / ((t - 1) * d0)) _)
      dsimp only [M]; linarith
    have h2 : 1 / (4 * M) < d1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hM2' : 2 < M * d1 := (div_lt_iff₀ hd1_pos).mp hM2
      linarith
    exact lt_of_le_of_lt hg2_le h2
  have hg2_K : K ^ 2 * g ^ 2 < (d0 / 2) * (d1 / 2) := by
    have hM3 : 4 * K ^ 2 / (d0 * d1) < M := by
      have := le_trans (le_max_right (2 / d1) (4 * K ^ 2 / (d0 * d1)))
        (le_max_right (2 * t / ((t - 1) * d0)) _)
      dsimp only [M]; linarith
    have h1 : K ^ 2 * g ^ 2 ≤ K ^ 2 * (1 / (4 * M)) :=
      mul_le_mul_of_nonneg_left hg2_le (sq_nonneg K)
    have h2 : K ^ 2 * (1 / (4 * M)) < (d0 / 2) * (d1 / 2) := by
      have hM3' : 4 * K ^ 2 < M * (d0 * d1) := (div_lt_iff₀ (by positivity)).mp hM3
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      calc K ^ 2 ≤ 4 * K ^ 2 := by linarith [sq_nonneg K]
        _ < M * (d0 * d1) := hM3'
        _ = (d0 / 2) * (d1 / 2) * (4 * M) := by ring
    exact lt_of_le_of_lt h1 h2
  have ha00' : d0 / 2 < d0 - (t / (t - 1)) * g ^ 2 := by linarith
  have ha11' : d1 / 2 < d1 - g ^ 2 := by linarith
  have ha00 : 0 < d0 - (t / (t - 1)) * g ^ 2 := by linarith
  have hdet : 0 < (d0 - (t / (t - 1)) * g ^ 2) * (d1 - g ^ 2) - (g * K) ^ 2 := by
    have hprod : (d0 / 2) * (d1 / 2) < (d0 - (t / (t - 1)) * g ^ 2) * (d1 - g ^ 2) :=
      mul_lt_mul'' ha00' ha11' (by positivity) (by positivity)
    have hsq : (g * K) ^ 2 = K ^ 2 * g ^ 2 := by ring
    linarith
  exact ⟨g, h2om_g, ha00, hdet⟩

/-- Uniform high-skew upper bound: for EVERY `eps > 0`, there exists a threshold `omega0 > 0`
such that for EVERY `omega : ℝ` with `omega0 ≤ |omega|`, there exist `(c, g)` making
`gyroKypBlock6 1 1 c c g omega 2 (1/2) 0 (-1) ((37 + sqrt 601) / 48 + eps)` strictly SPD. -/
private lemma gyroKypBlock6_approaching_family (eps : ℝ) (heps : 0 < eps) :
    ∃ omega0 : ℝ, 0 < omega0 ∧ ∀ omega : ℝ, omega0 ≤ |omega| →
      ∃ c g : ℝ,
        ∀ v : Fin 6 → ℝ, v ≠ 0 →
          0 < dotProduct v
            ((gyroKypBlock6 1 1 c c g omega 2 (1 / 2) 0 (-1) ((37 + Real.sqrt 601) / 48 + eps)).mulVec v) := by
  let t_inf := (37 + Real.sqrt 601) / 48
  have hrt2 : Real.sqrt 601 ^ 2 = 601 := Real.sq_sqrt (by norm_num)
  have hrt_gt : (24 : ℝ) < Real.sqrt 601 := by
    calc (24 : ℝ) = Real.sqrt ((24 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 601 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt_lt : Real.sqrt 601 < 25 := by
    calc Real.sqrt 601 < Real.sqrt ((25 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 25 := Real.sqrt_sq (by norm_num)
  have ht_inf_gt1 : 1 < t_inf := by dsimp only [t_inf]; linarith
  have hquad0 : 24 * t_inf ^ 2 - 37 * t_inf + 8 = 0 := by dsimp only [t_inf]; nlinarith
  let t := t_inf + eps
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht1_pos : 0 < t - 1 := by dsimp only [t]; linarith
  have ht_inf_pos : 0 < t_inf := by linarith
  have ht_inf_1_pos : 0 < t_inf - 1 := by linarith
  let c := (4 * t_inf - 7 / 2) / (2 * t_inf - 1)
  have h2t_inf_1 : 0 < 2 * t_inf - 1 := by linarith
  have hc_gt_half : 1 / 2 < c := by
    dsimp only [c]; rw [lt_div_iff₀ h2t_inf_1]; linarith
  let beta := (4 / t_inf - (4 * c - 1 - c ^ 2)) / 2
  have hbal1 : 4 * c - 1 - c ^ 2 + 2 * beta = 4 / t_inf := by dsimp only [beta]; ring
  have hbal2 : 4 * c - 1 - c ^ 2 - 2 * beta = (c - 1 / 2) ^ 2 / (t_inf - 1) := by
    have hsum_eq : 2 * (4 * c - 1 - c ^ 2) = 4 / t_inf + (c - 1 / 2) ^ 2 / (t_inf - 1) := by
      have hmul : (2 * t_inf - 1) ^ 2 * (t_inf * (t_inf - 1)) *
          (2 * (4 * c - 1 - c ^ 2) - (4 / t_inf + (c - 1 / 2) ^ 2 / (t_inf - 1))) =
          (t_inf - 1) * (2 * t_inf - 1) * (24 * t_inf ^ 2 - 37 * t_inf + 8) / 2 := by
        dsimp only [c]
        field_simp [h2t_inf_1.ne', ht_inf_pos.ne', ht_inf_1_pos.ne']
        ring
      rw [hquad0] at hmul
      have hnz : (2 * t_inf - 1) ^ 2 * (t_inf * (t_inf - 1)) ≠ 0 := by positivity
      have hzero : 2 * (4 * c - 1 - c ^ 2) - (4 / t_inf + (c - 1 / 2) ^ 2 / (t_inf - 1)) = 0 :=
        (mul_eq_zero.mp (by rw [hmul]; ring)).resolve_left hnz
      linarith
    dsimp only [beta]; linarith
  let d0 := 4 / t_inf - 4 / t
  let d1 := (c - 1 / 2) ^ 2 * (1 / (t_inf - 1) - 1 / (t - 1))
  have hd0_pos : 0 < d0 := by
    dsimp only [d0]; rw [sub_pos]
    exact div_lt_div_of_pos_left (by norm_num) ht_inf_pos (by dsimp only [t]; linarith)
  have hd1_pos : 0 < d1 := by
    dsimp only [d1]
    have hc_sq : 0 < (c - 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
    have hdiff : 0 < 1 / (t_inf - 1) - 1 / (t - 1) := by
      rw [sub_pos]; exact div_lt_div_of_pos_left (by norm_num) ht_inf_1_pos (by dsimp only [t]; linarith)
    exact mul_pos hc_sq hdiff
  let K := 4 - c - (t * c - 1 / 2) / (t - 1)
  obtain ⟨omega0, hom0_pos, hfor_all⟩ :=
    choose_large_omega_schur t beta d0 d1 K ht_pos ht1_pos hd0_pos hd1_pos
  refine ⟨omega0, hom0_pos, ?_⟩
  intro omega hom_ge
  obtain ⟨g, h2om_g, ha00, hdet⟩ := hfor_all omega hom_ge
  exact ⟨c, g,
    gyroKypBlock6_spd_from_schur c g omega t t_inf beta d0 d1 K
      (d0 - (t / (t - 1)) * g ^ 2) (g * K) (d1 - g ^ 2)
      ht_pos ht1_pos ht_inf_pos ht_inf_1_pos h2om_g hbal1 hbal2 rfl rfl rfl rfl rfl rfl ha00 hdet⟩

/-- **Main Theorem**:
1. Exact commutator `[symC2 c1 c2 g, skewJ2] = [[2 g, c2 - c1], [c2 - c1, -2 g]]`.
2. Exact zero-skew optimum `t_op(0) = 4 / 3` for `gyroKypBlock6 1 1 c1 c2 g 0 2 (1/2) 0 (-1) t`:
   universal lower bound `4 / 3 ≤ t` across all symmetric `C`, and exact PSD attainment at
   `c1 = 2, c2 = 1, g = 0, t = 4 / 3`.
3. Concrete finite-skew (`omega = 5`) strictly SPD witness
   `gyroWitnessKyp6 = gyroKypBlock6 1 1 (21/20) (21/20) (1/20) 5 2 (1/2) 0 (-1) (13/10)`
   strictly beating the zero-skew optimum (`13 / 10 < 4 / 3`).
4. Exact strong-skew limit `t_inf = (37 + sqrt 601) / 48` (`24 t_inf^2 - 37 t_inf + 8 = 0`,
   `1 < t_inf < 4 / 3 < 576 / 407`):
   - universal lower bound `t_inf ≤ t` directly from `gyroKypBlock6` PSD for all equal-diagonal
     `c1 = c2` at any `omega : ℝ`;
   - quantitative asymptotic lower bound `|c1 - c2| ≤ 9 / (2 |omega|)` and
     `t_inf - 15 / (2 |omega|) ≤ t` directly from `gyroKypBlock6` PSD for arbitrary symmetric `C`
     at any `omega ≠ 0`;
   - uniform high-skew upper bound: for every `eps > 0`, there exists `omega0 > 0` such that
     for EVERY `omega : ℝ` with `omega0 ≤ |omega|`, there exist `(c, g)` with
     `gyroKypBlock6 1 1 c c g omega 2 (1/2) 0 (-1) (t_inf + eps)` strictly SPD (together with the
     asymptotic lower bound, establishing `lim_{|omega| → ∞} t_op(omega) = t_inf`).
5. Universal symmetric-interval `[-omega, +omega]` commutator pinning law
   `4 omega^2 ((c1 - c2)^2 + 4 g^2) ≤ (4 alpha^2 kappa^2 - 1)^2`. -/
theorem gyroscopic_strong_skew_enhancement_and_symmetric_interval_collapse :
    (∀ c1 c2 g : ℝ,
      symC2 c1 c2 g * skewJ2 - skewJ2 * symC2 c1 c2 g =
        ![![2 * g, c2 - c1], ![c2 - c1, -(2 * g)]]) ∧
    ((∀ c1 c2 g t : ℝ,
      (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v ((gyroKypBlock6 1 1 c1 c2 g 0 2 (1 / 2) 0 (-1) t).mulVec v)) →
      4 / 3 ≤ t) ∧
     (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v ((gyroKypBlock6 1 1 2 1 0 0 2 (1 / 2) 0 (-1) (4 / 3)).mulVec v))) ∧
    (gyroWitnessKyp6 = gyroKypBlock6 1 1 (21 / 20) (21 / 20) (1 / 20) 5 2 (1 / 2) 0 (-1) (13 / 10) ∧
     (13 / 10 : ℝ) < 4 / 3 ∧
     ∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v (gyroWitnessKyp6.mulVec v)) ∧
    (let t_inf := (37 + Real.sqrt 601) / 48;
      (24 * t_inf ^ 2 - 37 * t_inf + 8 = 0 ∧ 1 < t_inf ∧ t_inf < 4 / 3 ∧ (4 : ℝ) / 3 < 576 / 407) ∧
      (∀ c g omega t : ℝ,
        (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v ((gyroKypBlock6 1 1 c c g omega 2 (1 / 2) 0 (-1) t).mulVec v)) →
        t_inf ≤ t) ∧
      (∀ c1 c2 g omega t : ℝ, omega ≠ 0 →
        (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v ((gyroKypBlock6 1 1 c1 c2 g omega 2 (1 / 2) 0 (-1) t).mulVec v)) →
        |c1 - c2| ≤ 9 / (2 * |omega|) ∧ t_inf - 15 / (2 * |omega|) ≤ t) ∧
      (∀ eps : ℝ, 0 < eps → ∃ omega0 : ℝ, 0 < omega0 ∧
        ∀ omega : ℝ, omega0 ≤ |omega| → ∃ c g : ℝ,
          ∀ v : Fin 6 → ℝ, v ≠ 0 →
            0 < dotProduct v ((gyroKypBlock6 1 1 c c g omega 2 (1 / 2) 0 (-1) (t_inf + eps)).mulVec v))) ∧
    (∀ alpha kappa c1 c2 g omega : ℝ,
      0 < alpha → 0 < kappa → 1 < 4 * alpha ^ 2 * kappa ^ 2 →
      (∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 alpha kappa c1 c2 g omega).mulVec x)) →
      (∀ x : Fin 2 → ℝ, 0 ≤ dotProduct x ((schurBlock2 alpha kappa c1 c2 g (-omega)).mulVec x)) →
      4 * omega ^ 2 * ((c1 - c2) ^ 2 + 4 * g ^ 2) ≤ (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2) := by
  refine ⟨symC2_commutator, ⟨zero_skew_lower_bound, zero_skew_attainment⟩,
    ⟨gyroWitnessKyp6_eq_block, by norm_num, gyroWitnessKyp6_spd⟩,
    ⟨?_, ?_, gyroKypBlock6_general_asymptotic_lower_bound, gyroKypBlock6_approaching_family⟩,
    symmetric_interval_commutator_pinning⟩
  · have hrt2 : Real.sqrt 601 ^ 2 = 601 := Real.sq_sqrt (by norm_num)
    have hrt_gt : (24 : ℝ) < Real.sqrt 601 := by
      have h : (24 : ℝ) ^ 2 < 601 := by norm_num
      calc (24 : ℝ) = Real.sqrt ((24 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 601 := Real.sqrt_lt_sqrt (by norm_num) h
    have hrt_lt : Real.sqrt 601 < 25 := by
      have h : (601 : ℝ) < 25 ^ 2 := by norm_num
      calc Real.sqrt 601 < Real.sqrt ((25 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
        _ = 25 := Real.sqrt_sq (by norm_num)
    refine ⟨?_, by linarith, by linarith, by norm_num⟩
    nlinarith
  · intro c g omega t hpsd
    obtain ⟨ht_gt1, hch1, hch2, _⟩ := gyroKypBlock6_channel_inequalities c c g omega t hpsd
    exact (strong_skew_lower_bound t c (2 * omega * g) ht_gt1
      (by nlinarith [sq_nonneg g]) (by nlinarith [sq_nonneg g])).2

/-! ## Section 2: (Exact Sharp Peano Constants & `(S23)` Lipschitz Tightening) -/

/-- Exact centered Peano weight `g(t) = (1 / 2 - t)^3 (3 / 2 + t)` on `[0, 1 / 2]`. -/
noncomputable def peanoG (t : ℝ) : ℝ :=
  (1 / 2 - t) ^ 3 * (3 / 2 + t)

/-- Centered Peano kernel `K_0(x, t)` for `f(x) = q(1 / 2 + x)` on `x, t ∈ [0, 1 / 2]`. -/
noncomputable def peanoK0 (x t : ℝ) : ℝ :=
  (1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 +
    if t ≤ x then (x - t) ^ 3 / 6 else 0

/-- Centered Peano kernel `K_1(x, t)` for `f'(x) = q'(1 / 2 + x)` on `x, t ∈ [0, 1 / 2]`. -/
noncomputable def peanoK1 (x t : ℝ) : ℝ :=
  -(x * peanoG t) + if t ≤ x then (x - t) ^ 2 / 2 else 0

/-- Centered Peano kernel `K_2(x, t)` for `f''(x) = q''(1 / 2 + x)` on `x, t ∈ [0, 1 / 2]`. -/
noncomputable def peanoK2 (x t : ℝ) : ℝ :=
  -peanoG t + if t ≤ x then (x - t) else 0

/-- Simultaneous degree-4 extremal polynomial `q_*(t) = (M / 24) (t^4 - 2 t^3 + (6/5) t^2 - (1/5) t)`. -/
noncomputable def qStar (M t : ℝ) : ℝ :=
  M / 24 * (t ^ 4 - 2 * t ^ 3 + (6 / 5) * t ^ 2 - (1 / 5) * t)

noncomputable def qStar1 (M t : ℝ) : ℝ :=
  M / 24 * (4 * t ^ 3 - 6 * t ^ 2 + (12 / 5) * t - 1 / 5)

noncomputable def qStar2 (M t : ℝ) : ℝ :=
  M / 24 * (12 * t ^ 2 - 12 * t + 12 / 5)

noncomputable def qStar3 (M t : ℝ) : ℝ :=
  M / 24 * (24 * t - 12)

/-- `(S23)` Lipschitz function `L_M` given derivative ceilings `(B1, E2)`. -/
noncomputable def lipschitzFromCeilings (B1 E2 : ℝ) : ℝ :=
  (9 + 14 * B1) * (1 + B1) ^ 2 + 2 * (3 / 2 + 2 * B1) * E2 * (1 + B1)

private lemma hasDerivAt_const_sub_id (c t : ℝ) :
    HasDerivAt (fun s : ℝ => c - s) (-1) t :=
  ((hasDerivAt_const t c).sub (hasDerivAt_id' t)).congr_deriv (by ring)

private lemma hasDerivAt_qStar_chain (M t : ℝ) :
    HasDerivAt (qStar M) (qStar1 M t) t ∧
    HasDerivAt (qStar1 M) (qStar2 M t) t ∧
    HasDerivAt (qStar2 M) (qStar3 M t) t ∧
    HasDerivAt (qStar3 M) M t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qStar
    have h := (((((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 3 t).const_mul (2 : ℝ))).add
      ((hasDerivAt_pow 2 t).const_mul (6 / 5 : ℝ))).sub
      ((hasDerivAt_id t).const_mul (1 / 5 : ℝ))).const_mul (M / 24))
    exact h.congr_deriv (by unfold qStar1; ring)
  · unfold qStar1
    have h := (((((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).sub
      ((hasDerivAt_pow 2 t).const_mul (6 : ℝ))).add
      ((hasDerivAt_id t).const_mul (12 / 5 : ℝ))).sub
      (hasDerivAt_const t (1 / 5 : ℝ))).const_mul (M / 24)
    exact h.congr_deriv (by unfold qStar2; ring)
  · unfold qStar2
    have h := ((((hasDerivAt_pow 2 t).const_mul (12 : ℝ)).sub
      ((hasDerivAt_id t).const_mul (12 : ℝ))).add
      (hasDerivAt_const t (12 / 5 : ℝ))).const_mul (M / 24)
    exact h.congr_deriv (by unfold qStar3; ring)
  · unfold qStar3
    have h := (((hasDerivAt_id t).const_mul (24 : ℝ)).sub
      (hasDerivAt_const t (12 : ℝ))).const_mul (M / 24)
    exact h.congr_deriv (by ring)

private lemma peanoK2_dominance (x t : ℝ) (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    |peanoK2 x t| ≤ peanoK2 (1 / 2) t := by
  have h12 : peanoK2 (1 / 2) t = (1 / 2 - t) - peanoG t := by
    simp only [peanoK2, ht, ↓reduceIte]; ring
  rw [h12, abs_le]
  have hpos_diff : 0 ≤ (1 / 2 - t) - 2 * peanoG t := by
    have hfac : (1 / 2 - t) - 2 * peanoG t =
        (1 - 2 * t) / 8 * (1 + 10 * t * (1 - t) + 6 * t ^ 2 * (1 - 4 / 3 * t)) := by
      simp [peanoG]; ring
    rw [hfac]
    have h1 : 0 ≤ 1 - 2 * t := by linarith
    have h2 : 0 ≤ 1 - t := by linarith
    have h3 : 0 ≤ 1 - 4 / 3 * t := by linarith
    positivity
  have hge_neg : -peanoG t ≤ peanoK2 x t := by
    simp only [peanoK2]
    split_ifs with htx
    · linarith
    · linarith
  have hle_top : peanoK2 x t ≤ (1 / 2 - t) - peanoG t := by
    simp only [peanoK2]
    split_ifs with htx
    · linarith
    · linarith
  exact ⟨by linarith, hle_top⟩

private lemma peanoK1_dominance (x t : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    |peanoK1 x t| ≤ peanoK1 (1 / 2) t := by
  have h12 : peanoK1 (1 / 2) t = (1 / 2 - t) ^ 2 / 2 - (1 / 2) * peanoG t := by
    simp only [peanoK1, ht, ↓reduceIte]; ring
  rw [h12, abs_le]
  have hK1_nonneg : 0 ≤ (1 / 2 - t) ^ 2 / 2 - (1 / 2) * peanoG t := by
    have hfac : (1 / 2 - t) ^ 2 / 2 - (1 / 2) * peanoG t =
        (1 / 2 - t) ^ 2 * (1 / 2 + t) ^ 2 / 2 := by
      simp [peanoG]; ring
    rw [hfac]; positivity
  constructor
  · -- Prove -(K1(1/2, t)) ≤ K1(x, t), i.e. 0 ≤ K1(1/2, t) + K1(x, t).
    simp only [peanoK1]
    split_ifs with htx
    · have hu0 : 0 ≤ 1 / 2 - t := by linarith
      have hu1 : 1 / 2 - t ≤ 1 / 2 := by linarith
      have h2u : 0 ≤ 2 - (1 / 2 - t) := by linarith
      have hsos :
          ((1 / 2 - t) ^ 2 / 2 - (1 / 2) * peanoG t) + (-(x * peanoG t) + (x - t) ^ 2 / 2) =
            ((x - t) - (1 / 2 - t) ^ 3 * (2 - (1 / 2 - t))) ^ 2 / 2 +
              (1 / 2 - t) ^ 2 * (1 - (1 / 2 - t)) ^ 2 *
                ((1 - (1 / 2 - t)) ^ 2 + (1 / 2 - t) ^ 3 * (2 - (1 / 2 - t))) / 2 := by
        simp only [peanoG]; ring
      have hnn : 0 ≤ ((x - t) - (1 / 2 - t) ^ 3 * (2 - (1 / 2 - t))) ^ 2 / 2 +
          (1 / 2 - t) ^ 2 * (1 - (1 / 2 - t)) ^ 2 *
            ((1 - (1 / 2 - t)) ^ 2 + (1 / 2 - t) ^ 3 * (2 - (1 / 2 - t))) / 2 := by
        positivity
      linarith
    · push Not at htx
      have hxle : x ≤ t := htx.le
      have hGnn : 0 ≤ peanoG t := by
        simp only [peanoG]
        have h1 : 0 ≤ 1 / 2 - t := by linarith
        have h2 : 0 ≤ 3 / 2 + t := by linarith
        positivity
      have hmono : (1 / 2 + x) * peanoG t ≤ (1 / 2 + t) * peanoG t := by nlinarith
      have hrem : (1 / 2 - t) ^ 2 / 2 - (1 / 2 + t) * peanoG t =
          (1 / 2 - t) ^ 2 / 2 * ((1 / 2 - t / 2) ^ 2 + 11 / 4 * t ^ 2 + 2 * t ^ 3) := by
        simp only [peanoG]; ring
      have hnn : 0 ≤ (1 / 2 - t) ^ 2 / 2 * ((1 / 2 - t / 2) ^ 2 + 11 / 4 * t ^ 2 + 2 * t ^ 3) := by
        positivity
      linarith
  · -- Prove K1(x, t) ≤ K1(1/2, t).
    simp only [peanoK1]
    split_ifs with htx
    · have hfac :
          ((1 / 2 - t) ^ 2 / 2 - (1 / 2) * peanoG t) - (-(x * peanoG t) + (x - t) ^ 2 / 2) =
            (1 - 2 * x) / 32 * (16 * t ^ 4 - 24 * t ^ 2 + 8 * x + 1) := by
        simp only [peanoG]; ring
      have hpoly : 16 * t ^ 4 - 24 * t ^ 2 + 8 * t + 1 =
          (1 - 2 * t) * (1 + 10 * t * (1 - t) + 6 * t ^ 2 * (1 - 4 / 3 * t)) := by ring
      have h1 : 0 ≤ 1 - 2 * t := by linarith
      have h2 : 0 ≤ 1 - t := by linarith
      have h3 : 0 ≤ 1 - 4 / 3 * t := by linarith
      have hpnn : 0 ≤ 16 * t ^ 4 - 24 * t ^ 2 + 8 * t + 1 := by
        rw [hpoly]; positivity
      have hx_ge : 0 ≤ 16 * t ^ 4 - 24 * t ^ 2 + 8 * x + 1 := by linarith
      have h12x : 0 ≤ 1 - 2 * x := by linarith
      have hdiff_nn : 0 ≤ (1 - 2 * x) / 32 * (16 * t ^ 4 - 24 * t ^ 2 + 8 * x + 1) := by
        positivity
      linarith
    · have hGnn : 0 ≤ peanoG t := by
        simp only [peanoG]
        have h1 : 0 ≤ 1 / 2 - t := by linarith
        have h2 : 0 ≤ 3 / 2 + t := by linarith
        positivity
      nlinarith

private lemma peanoK0_dominance_low (x t : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3 / 10)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    |peanoK0 x t| ≤ peanoK0 0 t := by
  have h0 : peanoK0 0 t = (1 / 48 + t / 8) * (1 / 2 - t) ^ 3 := by
    simp only [peanoK0]
    split_ifs with ht_le
    · have : t = 0 := le_antisymm ht_le ht0
      subst this; ring
    · ring
  rw [h0, abs_le]
  have h12t : 0 ≤ 1 / 2 - t := by linarith
  have h32t : 0 ≤ 3 / 2 + t := by linarith
  constructor
  · -- Prove 0 ≤ K0(0, t) + K0(x, t).
    simp only [peanoK0]
    split_ifs with htx
    · by_cases hx23 : x ≤ 23 / 100
      · have hbase : 0 ≤ 1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t) := by
          have hx2 : x ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := by nlinarith
          have h1 : 0 ≤ 1 / 24 - 3 / 4 * x ^ 2 := by nlinarith
          have h2 : 0 ≤ 1 / 4 - x ^ 2 / 2 := by nlinarith
          have hid : 1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t) =
              (1 / 24 - 3 / 4 * x ^ 2) + t * (1 / 4 - x ^ 2 / 2) := by ring
          rw [hid]; positivity
        have hc : 0 ≤ (x - t) ^ 3 / 6 := by
          have : 0 ≤ x - t := by linarith
          positivity
        have hb : 0 ≤ (1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 := by
          positivity
        linarith
      · push Not at hx23
        by_cases ht13 : 13 / 100 ≤ t
        · have hbase : 0 ≤ 1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t) := by
            have hx2 : x ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by nlinarith
            have h1 : 0 ≤ 1 / 4 - x ^ 2 / 2 := by nlinarith
            have hid : 1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t) =
                (1 / 24 - 3 / 4 * x ^ 2) + t * (1 / 4 - x ^ 2 / 2) := by ring
            rw [hid]; nlinarith
          have hc : 0 ≤ (x - t) ^ 3 / 6 := by
            have : 0 ≤ x - t := by linarith
            positivity
          have hb : 0 ≤ (1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 := by
            positivity
          linarith
        · push Not at ht13
          have hband : ∀ a b : ℝ, a ≤ x → x ≤ b → t ≤ a →
              (1 / 24 + t / 4 - b ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 + (a - t) ^ 3 / 6 ≤
                (1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 + (x - t) ^ 3 / 6 := by
            intro a b hax hxb hta
            have h1 : x ^ 2 ≤ b ^ 2 := by nlinarith
            have h2 : (a - t) ^ 3 ≤ (x - t) ^ 3 :=
              pow_le_pow_left₀ (by linarith) (by linarith) 3
            have h3 : 0 ≤ (1 / 2 - t) ^ 3 := by positivity
            have h4 : 0 ≤ (b ^ 2 - x ^ 2) / 2 * (3 / 2 + t) * (1 / 2 - t) ^ 3 := by
              have hbx : 0 ≤ b ^ 2 - x ^ 2 := by linarith
              positivity
            linarith
          have hquart : ∀ c0 c1 c2 c3 c4 : ℝ,
              0 ≤ c0 → 0 ≤ c3 → c4 ≤ 0 → c2 + c4 * (13 / 100 : ℝ) ^ 2 ≤ 0 →
              0 ≤ c0 + c1 * (13 / 100) + (c2 + c4 * (13 / 100 : ℝ) ^ 2) * (13 / 100) ^ 2 →
              0 ≤ c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
            intro c0 c1 c2 c3 c4 hc0 hc3 hc4 hconc hend
            set T : ℝ := 13 / 100
            have hT0 : 0 < T := by norm_num [T]
            have htT : t ≤ T := ht13.le
            have ht2T2 : t ^ 2 ≤ T ^ 2 := by nlinarith
            have hc4_step : c4 * T ^ 2 * t ^ 2 ≤ c4 * t ^ 4 := by
              have h : 0 ≤ (-c4) * t ^ 2 * (T ^ 2 - t ^ 2) := by
                have : 0 ≤ -c4 := by linarith
                have : 0 ≤ T ^ 2 - t ^ 2 := by linarith
                positivity
              linarith
            have hc3_step : 0 ≤ c3 * t ^ 3 := by positivity
            have hquad_nn : 0 ≤ c0 + c1 * t + (c2 + c4 * T ^ 2) * t ^ 2 := by
              have hid : c0 + c1 * t + (c2 + c4 * T ^ 2) * t ^ 2 =
                  c0 * (1 - t / T) +
                    (c0 + c1 * T + (c2 + c4 * T ^ 2) * T ^ 2) * (t / T) +
                    (-(c2 + c4 * T ^ 2)) * t * (T - t) := by
                field_simp
                ring
              rw [hid]
              have h1 : 0 ≤ 1 - t / T := by
                have : t / T ≤ 1 := (div_le_one hT0).mpr htT
                linarith
              have h2 : 0 ≤ t / T := by positivity
              have h3 : 0 ≤ -(c2 + c4 * T ^ 2) := by linarith
              have h4 : 0 ≤ T - t := by linarith
              positivity
            linarith
          by_cases hx26 : x ≤ 26 / 100
          · have hstep := hband (23 / 100) (26 / 100) hx23.le hx26 (by linarith)
            have hexp :
                (1 / 24 + t / 4 - (26 / 100 : ℝ) ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 +
                  (23 / 100 - t) ^ 3 / 6 =
                  337 / 375000 + 147 / 20000 * t + (-607 / 10000) * t ^ 2 +
                    (1 / 6) * t ^ 3 + (-1081 / 5000) * t ^ 4 := by ring
            have hpoly := hquart (337 / 375000) (147 / 20000) (-607 / 10000) (1 / 6) (-1081 / 5000)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            linarith
          · push Not at hx26
            by_cases hx28 : x ≤ 28 / 100
            · have hstep := hband (26 / 100) (28 / 100) hx26.le hx28 (by linarith)
              have hexp :
                  (1 / 24 + t / 4 - (28 / 100 : ℝ) ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 +
                    (26 / 100 - t) ^ 3 / 6 =
                    2363 / 3000000 + 27 / 5000 * t + (-269 / 5000) * t ^ 2 +
                      (1 / 6) * t ^ 3 + (-527 / 2500) * t ^ 4 := by ring
              have hpoly := hquart (2363 / 3000000) (27 / 5000) (-269 / 5000) (1 / 6) (-527 / 2500)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              linarith
            · push Not at hx28
              have hstep := hband (28 / 100) (3 / 10) hx28.le hx (by linarith)
              have hexp :
                  (1 / 24 + t / 4 - (3 / 10 : ℝ) ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 +
                    (28 / 100 - t) ^ 3 / 6 =
                    859 / 2000000 + 29 / 5000 * t + (-21 / 400) * t ^ 2 +
                      (1 / 6) * t ^ 3 + (-41 / 200) * t ^ 4 := by ring
              have hpoly := hquart (859 / 2000000) (29 / 5000) (-21 / 400) (1 / 6) (-41 / 200)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              linarith
    · push Not at htx
      have hbase : 0 ≤ 1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t) := by
        have h1 : 0 ≤ 1 / 4 - x ^ 2 / 2 := by nlinarith
        have h2 : 1 / 24 + x / 4 - x ^ 2 / 2 * (3 / 2 + x) =
            (1 - 9 * x ^ 2) / 24 + x * (1 / 4 - 3 / 8 * x - x ^ 2 / 2) := by ring
        have h3 : 0 ≤ 1 - 9 * x ^ 2 := by nlinarith
        have h4 : 0 ≤ 1 / 4 - 3 / 8 * x - x ^ 2 / 2 := by nlinarith
        nlinarith
      have hb : 0 ≤ (1 / 24 + t / 4 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 := by positivity
      linarith
  · -- Prove K0(x, t) ≤ K0(0, t).
    simp only [peanoK0]
    split_ifs with htx
    · set r := x - t with hr_def
      have hr0 : 0 ≤ r := by rw [hr_def]; linarith
      have hr_le_x : r ≤ x := by rw [hr_def]; linarith
      have h12t_ge : 1 / 5 + r ≤ 1 / 2 - t := by rw [hr_def]; linarith
      have hpow : (1 / 5 + r) ^ 3 ≤ (1 / 2 - t) ^ 3 :=
        pow_le_pow_left₀ (by linarith) h12t_ge 3
      have hmain : r ^ 3 / 6 ≤ 3 / 4 * r ^ 2 * (1 / 5 + r) ^ 3 := by
        have hid : 3 / 4 * r ^ 2 * (1 / 5 + r) ^ 3 - r ^ 3 / 6 =
            r ^ 2 * (3 / 4 * r ^ 3 + 9 / 20 * (r - 23 / 270) ^ 2 + 443 / 162000) := by ring
        have hnn : 0 ≤ r ^ 2 * (3 / 4 * r ^ 3 + 9 / 20 * (r - 23 / 270) ^ 2 + 443 / 162000) := by
          positivity
        linarith
      have hstep1 : 3 / 4 * r ^ 2 * (1 / 5 + r) ^ 3 ≤ x ^ 2 / 2 * (3 / 2 + t) * (1 / 2 - t) ^ 3 := by
        have hx2 : r ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hr0 hr_le_x 2
        have ha : 3 / 4 * r ^ 2 ≤ x ^ 2 / 2 * (3 / 2 + t) := by
          have h1 : 3 / 4 * r ^ 2 ≤ 3 / 4 * x ^ 2 := by linarith
          have h2 : 0 ≤ x ^ 2 / 2 * t := by positivity
          linarith
        have h0' : 0 ≤ (1 / 5 + r) ^ 3 := by positivity
        have h0'' : 0 ≤ x ^ 2 / 2 * (3 / 2 + t) := by positivity
        exact mul_le_mul ha hpow h0' h0''
      linarith
    · have hsub : 0 ≤ x ^ 2 / 2 * (3 / 2 + t) * (1 / 2 - t) ^ 3 := by positivity
      linarith

private lemma peanoK0_nonpos_high (x t : ℝ) (hx_lo : 3 / 10 ≤ x) (hx_hi : x ≤ 1 / 2)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    peanoK0 x t ≤ 0 := by
  simp only [peanoK0]
  split_ifs with htx
  · set p := 1 / 2 - x with hp_def
    set u := 1 / 2 - t with hu_def
    have hp0 : 0 ≤ p := by rw [hp_def]; linarith
    have hp_hi : p ≤ 1 / 5 := by rw [hp_def]; linarith
    have hpu : p ≤ u := by rw [hp_def, hu_def]; linarith
    have hu_hi : u ≤ 1 / 2 := by rw [hu_def]; linarith
    have hfac :
        -((1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3 + (x - t) ^ 3 / 6) =
          p * (p ^ 2 / 6 - p * u / 2 + u ^ 2 * (1 - u) ^ 2 / 2 + p * u ^ 3 * (1 - u / 2)) := by
      simp only [p, u]; ring
    have hQ : 0 ≤ p ^ 2 / 6 - p * u / 2 + u ^ 2 * (1 - u) ^ 2 / 2 + p * u ^ 3 * (1 - u / 2) := by
      by_cases hu5 : u ≤ 1 / 5
      · have hdiff :
            (p ^ 2 / 6 - p * u / 2 + u ^ 2 * (1 - u) ^ 2 / 2 + p * u ^ 3 * (1 - u / 2)) -
              u ^ 2 * ((1 - 3 * u) ^ 2 - 3 * u ^ 3) / 6 =
              (u - p) * (u * (1 / 2 - u ^ 2 + u ^ 3 / 2) - (p + u) / 6) := by ring
        have h1 : 0 ≤ u - p := by linarith
        have hu0 : 0 ≤ u := le_trans hp0 hpu
        have h2 : 0 ≤ u * (1 / 2 - u ^ 2 + u ^ 3 / 2) - (p + u) / 6 := by
          have hu2 : u ^ 2 ≤ 1 / 25 := by
            have := pow_le_pow_left₀ hu0 hu5 2; norm_num at this; exact this
          have hu3 : 0 ≤ u ^ 3 := by positivity
          have hlo : 1 / 2 - 1 / 25 ≤ 1 / 2 - u ^ 2 + u ^ 3 / 2 := by linarith
          have hmul : u * (1 / 2 - 1 / 25) ≤ u * (1 / 2 - u ^ 2 + u ^ 3 / 2) :=
            mul_le_mul_of_nonneg_left hlo hu0
          linarith
        have h3 : 0 ≤ (1 - 3 * u) ^ 2 - 3 * u ^ 3 := by
          have h13u : 2 / 5 ≤ 1 - 3 * u := by linarith
          have hsq : (2 / 5 : ℝ) ^ 2 ≤ (1 - 3 * u) ^ 2 := pow_le_pow_left₀ (by norm_num) h13u 2
          have hu3 : u ^ 3 ≤ (1 / 5) ^ 3 := pow_le_pow_left₀ hu0 hu5 3
          norm_num at hsq hu3
          linarith
        have h4 : 0 ≤ u ^ 2 * ((1 - 3 * u) ^ 2 - 3 * u ^ 3) / 6 := by positivity
        have h5 : 0 ≤ (u - p) * (u * (1 / 2 - u ^ 2 + u ^ 3 / 2) - (p + u) / 6) := by positivity
        linarith
      · push Not at hu5
        have hdiff :
            (p ^ 2 / 6 - p * u / 2 + u ^ 2 * (1 - u) ^ 2 / 2 + p * u ^ 3 * (1 - u / 2)) -
              (60 * ((u - 1 / 2) ^ 2 - 1 / 8) ^ 2 + 1 / 16) / 150 =
              (1 / 5 - p) * (u * (1 / 2 - u ^ 2 + u ^ 3 / 2) - (p + 1 / 5) / 6) := by ring
        have h1 : 0 ≤ 1 / 5 - p := by linarith
        have hu0 : 0 ≤ u := le_trans hp0 hpu
        have h2 : 0 ≤ u * (1 / 2 - u ^ 2 + u ^ 3 / 2) - (p + 1 / 5) / 6 := by
          have h_inner : 5 / 16 ≤ 1 / 2 - u ^ 2 + u ^ 3 / 2 := by
            have hid : (1 / 2 - u ^ 2 + u ^ 3 / 2) - 5 / 16 =
                (1 / 2 - u) * (3 / 8 + 3 / 4 * u - u ^ 2 / 2) := by ring
            have h12u : 0 ≤ 1 / 2 - u := by linarith
            have hu2 : u ^ 2 ≤ 1 / 4 := by
              have := pow_le_pow_left₀ hu0 hu_hi 2; norm_num at this; exact this
            have h38 : 0 ≤ 3 / 8 + 3 / 4 * u - u ^ 2 / 2 := by linarith
            have hnn : 0 ≤ (1 / 2 - u) * (3 / 8 + 3 / 4 * u - u ^ 2 / 2) := by positivity
            linarith
          have hu_tight : 1 / 15 ≤ u * (1 / 2 - u ^ 2 + u ^ 3 / 2) := by
            by_cases hu3 : u ≤ 3 / 10
            · have hu2 : u ^ 2 ≤ 9 / 100 := by
                have := pow_le_pow_left₀ hu0 hu3 2; norm_num at this; exact this
              have hu3' : 0 ≤ u ^ 3 := by positivity
              have hlo : (41 / 100 : ℝ) ≤ 1 / 2 - u ^ 2 + u ^ 3 / 2 := by linarith
              have hmul := mul_le_mul hu5.le hlo (by norm_num) hu0
              linarith
            · push Not at hu3
              have hmul := mul_le_mul hu3.le h_inner (by norm_num) hu0
              linarith
          linarith
        have h3 : 0 ≤ (60 * ((u - 1 / 2) ^ 2 - 1 / 8) ^ 2 + 1 / 16) / 150 := by positivity
        have h4 : 0 ≤ (1 / 5 - p) * (u * (1 / 2 - u ^ 2 + u ^ 3 / 2) - (p + 1 / 5) / 6) := by positivity
        linarith
    have hprod : 0 ≤ p * (p ^ 2 / 6 - p * u / 2 + u ^ 2 * (1 - u) ^ 2 / 2 + p * u ^ 3 * (1 - u / 2)) := by
      positivity
    rw [← hu_def] at hfac
    linarith
  · have hcoef : 1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t) ≤ 0 := by
      have hx2 : (9 / 100 : ℝ) ≤ x ^ 2 := by nlinarith
      nlinarith
    have h12t : 0 ≤ (1 / 2 - t) ^ 3 := by
      have : 0 ≤ 1 / 2 - t := by linarith
      positivity
    nlinarith

private lemma peano_integrals :
    (∫ t in (0 : ℝ)..(1 / 2), peanoK0 0 t) = 1 / 1920 ∧
    (∫ t in (0 : ℝ)..(1 / 2), peanoK1 (1 / 2) t) = 1 / 120 ∧
    (∫ t in (0 : ℝ)..(1 / 2), peanoK2 (1 / 2) t) = 1 / 10 := by
  refine ⟨?_, ?_, ?_⟩
  · have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        peanoK0 0 t = (1 / 48 + t / 8) * (1 / 2 - t) ^ 3 := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      simp only [peanoK0]
      split_ifs with h
      · have : t = 0 := le_antisymm h ht.1; subst this; ring
      · ring
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t => t / 384 - t ^ 3 / 48 + t ^ 4 / 24 - t ^ 5 / 40
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F ((1 / 48 + t / 8) * (1 / 2 - t) ^ 3) t := by
      intro t _
      have h := (((hasDerivAt_id t).div_const (384 : ℝ)).sub
        ((hasDerivAt_pow 3 t).div_const (48 : ℝ))).add
        ((hasDerivAt_pow 4 t).div_const (24 : ℝ)) |>.sub
        ((hasDerivAt_pow 5 t).div_const (40 : ℝ))
      exact h.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ => (1 / 48 + t / 8) * (1 / 2 - t) ^ 3)
        MeasureTheory.volume 0 (1 / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]; norm_num
  · have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        peanoK1 (1 / 2) t = (1 / 2 - t) ^ 2 * (1 / 2 + t) ^ 2 / 2 := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      simp only [peanoK1, peanoG, ht.2, ↓reduceIte]; ring
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t => t / 32 - t ^ 3 / 12 + t ^ 5 / 10
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F ((1 / 2 - t) ^ 2 * (1 / 2 + t) ^ 2 / 2) t := by
      intro t _
      have h := (((hasDerivAt_id t).div_const (32 : ℝ)).sub
        ((hasDerivAt_pow 3 t).div_const (12 : ℝ))).add
        ((hasDerivAt_pow 5 t).div_const (10 : ℝ))
      exact h.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ => (1 / 2 - t) ^ 2 * (1 / 2 + t) ^ 2 / 2)
        MeasureTheory.volume 0 (1 / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]; norm_num
  · have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        peanoK2 (1 / 2) t = (1 / 2 - t) - peanoG t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      simp only [peanoK2, ht.2, ↓reduceIte]; ring
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun t => 5 * t / 16 - t ^ 3 / 2 + t ^ 5 / 5
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F ((1 / 2 - t) - peanoG t) t := by
      intro t _
      have h := ((((hasDerivAt_id t).const_mul (5 : ℝ)).div_const (16 : ℝ)).sub
        ((hasDerivAt_pow 3 t).div_const (2 : ℝ))).add
        ((hasDerivAt_pow 5 t).div_const (5 : ℝ))
      exact h.congr_deriv (by unfold peanoG; ring)
    have hint : IntervalIntegrable (fun t : ℝ => (1 / 2 - t) - peanoG t)
        MeasureTheory.volume 0 (1 / 2) :=
      Continuous.intervalIntegrable (by unfold peanoG; fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]; norm_num

private lemma peanoK0_integral_exact (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..(1 / 2), peanoK0 x t) = (x ^ 2 - 1 / 4) * (x ^ 2 - 1 / 20) / 24 := by
  have hbase_int :
      (∫ t in (0 : ℝ)..(1 / 2), (1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3) =
        1 / 1920 - x ^ 2 / 80 := by
    let F : ℝ → ℝ := fun t =>
      (t / 384 - t ^ 3 / 48 + t ^ 4 / 24 - t ^ 5 / 40) -
        x ^ 2 / 2 * (3 * t / 16 - t ^ 2 / 2 + t ^ 3 / 2 - t ^ 5 / 5)
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F ((1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3) t := by
      intro t _
      have hA := ((((hasDerivAt_id t).div_const (384 : ℝ)).sub
        ((hasDerivAt_pow 3 t).div_const (48 : ℝ))).add
        ((hasDerivAt_pow 4 t).div_const (24 : ℝ))).sub
        ((hasDerivAt_pow 5 t).div_const (40 : ℝ))
      have hB := ((((((hasDerivAt_id t).const_mul (3 : ℝ)).div_const (16 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
        ((hasDerivAt_pow 3 t).div_const (2 : ℝ))).sub
        ((hasDerivAt_pow 5 t).div_const (5 : ℝ))).const_mul (x ^ 2 / 2)
      exact (hA.sub hB).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ => (1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3)
        MeasureTheory.volume 0 (1 / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F]; ring
  have hplus_int : (∫ t in (0 : ℝ)..(1 / 2), (if t ≤ x then (x - t) ^ 3 / 6 else 0)) = x ^ 4 / 24 := by
    have hint1 : IntervalIntegrable (fun t : ℝ => if t ≤ x then (x - t) ^ 3 / 6 else 0)
        MeasureTheory.volume 0 x := by
      apply (Continuous.intervalIntegrable (u := fun t : ℝ => (x - t) ^ 3 / 6) (by fun_prop) 0 x).congr
      intro t ht
      rw [Set.uIoc_of_le hx0] at ht
      simp [ht.2]
    have hint2 : IntervalIntegrable (fun t : ℝ => if t ≤ x then (x - t) ^ 3 / 6 else 0)
        MeasureTheory.volume x (1 / 2) := by
      apply (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
      intro t ht
      rw [Set.uIoc_of_le hx] at ht
      have : ¬ t ≤ x := not_le.mpr ht.1
      simp [this]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hleft : (∫ t in (0 : ℝ)..x, (if t ≤ x then (x - t) ^ 3 / 6 else 0)) =
        ∫ t in (0 : ℝ)..x, (x - t) ^ 3 / 6 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [Set.uIoc_of_le hx0] at ht
      simp [ht.2]
    have hright : (∫ t in x..(1 / 2), (if t ≤ x then (x - t) ^ 3 / 6 else 0)) = 0 := by
      have : (∫ t in x..(1 / 2), (if t ≤ x then (x - t) ^ 3 / 6 else 0)) =
          ∫ _ in x..(1 / 2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx] at ht
        have : ¬ t ≤ x := not_le.mpr ht.1
        simp [this]
      rw [this, intervalIntegral.integral_zero]
    rw [hleft, hright, add_zero]
    let G : ℝ → ℝ := fun t => -((x - t) ^ 4 / 24)
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G ((x - t) ^ 3 / 6) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => x - s) (-1) t := hasDerivAt_const_sub_id x t
      have hpow : HasDerivAt (fun s : ℝ => (x - s) ^ 4) (4 * (x - t) ^ 3 * (-1)) t :=
        hlin.pow 4
      exact ((hpow.div_const (24 : ℝ)).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [G]; ring
  have hsplit : (∫ t in (0 : ℝ)..(1 / 2), peanoK0 x t) =
      (∫ t in (0 : ℝ)..(1 / 2), (1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3) +
        (∫ t in (0 : ℝ)..(1 / 2), (if t ≤ x then (x - t) ^ 3 / 6 else 0)) := by
    apply intervalIntegral.integral_add
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have hint1 : IntervalIntegrable (fun t : ℝ => if t ≤ x then (x - t) ^ 3 / 6 else 0)
          MeasureTheory.volume 0 x := by
        apply (Continuous.intervalIntegrable (u := fun t : ℝ => (x - t) ^ 3 / 6) (by fun_prop) 0 x).congr
        intro t ht; rw [Set.uIoc_of_le hx0] at ht; simp [ht.2]
      have hint2 : IntervalIntegrable (fun t : ℝ => if t ≤ x then (x - t) ^ 3 / 6 else 0)
          MeasureTheory.volume x (1 / 2) := by
        apply (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
        intro t ht; rw [Set.uIoc_of_le hx] at ht; simp [not_le.mpr ht.1]
      exact hint1.trans hint2
  rw [hsplit, hbase_int, hplus_int]
  ring

private lemma peano_l1_universal_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..(1 / 2), |peanoK0 x t|) ≤ 1 / 1920 ∧
    (∫ t in (0 : ℝ)..(1 / 2), |peanoK1 x t|) ≤ 1 / 120 ∧
    (∫ t in (0 : ℝ)..(1 / 2), |peanoK2 x t|) ≤ 1 / 10 := by
  have hint_piece : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun t : ℝ => if t ≤ x then f t else 0) MeasureTheory.volume 0 (1 / 2) := by
    intro f hf
    have h1 : IntervalIntegrable (fun t : ℝ => if t ≤ x then f t else 0) MeasureTheory.volume 0 x := by
      apply (hf.intervalIntegrable 0 x).congr
      intro t ht; rw [Set.uIoc_of_le hx0] at ht; simp [ht.2]
    have h2 : IntervalIntegrable (fun t : ℝ => if t ≤ x then f t else 0) MeasureTheory.volume x (1 / 2) := by
      apply (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
      intro t ht; rw [Set.uIoc_of_le hx] at ht; simp [not_le.mpr ht.1]
    exact h1.trans h2
  have hK0_int : IntervalIntegrable (peanoK0 x) MeasureTheory.volume 0 (1 / 2) := by
    unfold peanoK0
    exact (Continuous.intervalIntegrable (by fun_prop) _ _).add (hint_piece _ (by fun_prop))
  have hK1_int : IntervalIntegrable (peanoK1 x) MeasureTheory.volume 0 (1 / 2) := by
    unfold peanoK1
    exact (Continuous.intervalIntegrable (by unfold peanoG; fun_prop) _ _).add
      (hint_piece _ (by fun_prop))
  have hK2_int : IntervalIntegrable (peanoK2 x) MeasureTheory.volume 0 (1 / 2) := by
    unfold peanoK2
    exact (Continuous.intervalIntegrable (by unfold peanoG; fun_prop) _ _).add
      (hint_piece _ (by fun_prop))
  have hK0_0_int : IntervalIntegrable (peanoK0 0) MeasureTheory.volume 0 (1 / 2) := by
    apply (Continuous.intervalIntegrable (u := fun t : ℝ => (1 / 48 + t / 8) * (1 / 2 - t) ^ 3)
      (by fun_prop) 0 (1 / 2)).congr
    intro t ht; rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    simp [peanoK0, not_le.mpr ht.1]
  have hK1_12_int : IntervalIntegrable (peanoK1 (1 / 2)) MeasureTheory.volume 0 (1 / 2) := by
    apply (Continuous.intervalIntegrable (u := fun t : ℝ => (1 / 2 - t) ^ 2 * (1 / 2 + t) ^ 2 / 2)
      (by fun_prop) 0 (1 / 2)).congr
    intro t ht; rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    simp only [peanoK1, peanoG, ht.2, ↓reduceIte]; ring
  have hK2_12_int : IntervalIntegrable (peanoK2 (1 / 2)) MeasureTheory.volume 0 (1 / 2) := by
    apply (Continuous.intervalIntegrable (u := fun t : ℝ => (1 / 2 - t) - peanoG t)
      (by unfold peanoG; fun_prop) 0 (1 / 2)).congr
    intro t ht; rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    simp only [peanoK2, ht.2, ↓reduceIte]; ring
  obtain ⟨hI0, hI1, hI2⟩ := peano_integrals
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx3 : x ≤ 3 / 10
    · calc (∫ t in (0 : ℝ)..(1 / 2), |peanoK0 x t|)
          ≤ ∫ t in (0 : ℝ)..(1 / 2), peanoK0 0 t := by
            apply intervalIntegral.integral_mono_on (by norm_num) hK0_int.abs hK0_0_int
            intro t ht; exact peanoK0_dominance_low x t hx0 hx3 ht.1 ht.2
        _ = 1 / 1920 := hI0
    · push Not at hx3
      have heq : (∫ t in (0 : ℝ)..(1 / 2), |peanoK0 x t|) =
          -(∫ t in (0 : ℝ)..(1 / 2), peanoK0 x t) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        exact abs_of_nonpos (peanoK0_nonpos_high x t hx3.le hx ht.1 ht.2)
      rw [heq, peanoK0_integral_exact x hx0 hx]
      nlinarith [sq_nonneg (x ^ 2 - 3 / 20)]
  · calc (∫ t in (0 : ℝ)..(1 / 2), |peanoK1 x t|)
        ≤ ∫ t in (0 : ℝ)..(1 / 2), peanoK1 (1 / 2) t := by
          apply intervalIntegral.integral_mono_on (by norm_num) hK1_int.abs hK1_12_int
          intro t ht; exact peanoK1_dominance x t hx0 hx ht.1 ht.2
      _ = 1 / 120 := hI1
  · calc (∫ t in (0 : ℝ)..(1 / 2), |peanoK2 x t|)
        ≤ ∫ t in (0 : ℝ)..(1 / 2), peanoK2 (1 / 2) t := by
          apply intervalIntegral.integral_mono_on (by norm_num) hK2_int.abs hK2_12_int
          intro t ht; exact peanoK2_dominance x t hx0 hx ht.1 ht.2
      _ = 1 / 10 := hI2

/-- Fubini integration-by-parts identity for any `C^1` weight `p` and any `IntervalIntegrable`
weak derivative `u`:
`∫ t in a..b, p'(t) * (∫ s in a..t, u s) = p(b) * (∫ s in a..b, u s) - ∫ s in a..b, p(s) * u s`. -/
private lemma integral_mul_primitive_eq (p p' u : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hp : ∀ x ∈ Set.Icc a b, HasDerivAt p (p' x) x)
    (hp' : ContinuousOn p' (Set.Icc a b))
    (hu : IntervalIntegrable u MeasureTheory.volume a b) :
    (∫ t in a..b, p' t * (∫ s in a..t, u s)) =
      p b * (∫ s in a..b, u s) - (∫ s in a..b, p s * u s) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc a b)
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ≤ q.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hp'_int : MeasureTheory.Integrable p' μ :=
    hp'.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hu_int : MeasureTheory.Integrable u μ := hu.1
  have hprod : MeasureTheory.Integrable (fun q : ℝ × ℝ => p' q.1 * u q.2) (μ.prod μ) :=
    hp'_int.mul_prod hu_int
  have hF_int :
      MeasureTheory.Integrable (S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2)) (μ.prod μ) :=
    hprod.indicator hS
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
    (f := fun t s => S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2) (t, s)) hF_int
  have hL : (∫ t, (∫ s, S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2) (t, s) ∂μ) ∂μ) =
      ∫ t in a..b, p' t * (∫ s in a..t, u s) := by
    rw [intervalIntegral.integral_of_le hab]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have hEq : (fun s => S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2) (t, s)) =
        (Set.Iic t).indicator (fun s => p' t * u s) := by
      ext s; by_cases h : s ≤ t <;> simp [S, Set.indicator, h]
    rw [hEq, MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
    have hI : Set.Iic t ∩ Set.Ioc a b = Set.Ioc a t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans ht.2⟩
    rw [hI, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le ht.1.le]
  have hR : (∫ s, (∫ t, S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2) (t, s) ∂μ) ∂μ) =
      p b * (∫ s in a..b, u s) - (∫ s in a..b, p s * u s) := by
    have h1 : (∫ s, (∫ t, S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2) (t, s) ∂μ) ∂μ) =
        ∫ s in a..b, (p b - p s) * u s := by
      rw [intervalIntegral.integral_of_le hab]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      have hEq : (fun t => S.indicator (fun q : ℝ × ℝ => p' q.1 * u q.2) (t, s)) =
          (Set.Ici s).indicator (fun t => p' t * u s) := by
        ext t; by_cases h : s ≤ t <;> simp [S, Set.indicator, h]
      rw [hEq, MeasureTheory.integral_indicator measurableSet_Ici,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
      have hI : Set.Ici s ∩ Set.Ioc a b = Set.Icc s b := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]; constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hs.1.trans_le h1, h2⟩
      rw [hI, MeasureTheory.integral_mul_const, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hs.2]
      have hftc : (∫ t in s..b, p' t) = p b - p s := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          rw [Set.uIcc_of_le hs.2] at hx
          exact hp x ⟨hs.1.le.trans hx.1, hx.2⟩
        · exact (hp'.mono (by
            rw [Set.uIcc_of_le hs.2]; intro x hx; exact ⟨hs.1.le.trans hx.1, hx.2⟩)).intervalIntegrable
      rw [hftc]
    rw [h1]
    have hpu : IntervalIntegrable (fun s => p s * u s) MeasureTheory.volume a b := by
      have hp_cont : ContinuousOn p (Set.Icc a b) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
      exact hu.continuousOn_mul (by rwa [Set.uIcc_of_le hab])
    have hsub : (fun s => (p b - p s) * u s) = fun s => p b * u s - p s * u s := by
      ext s; ring
    rw [hsub, intervalIntegral.integral_sub (hu.const_mul _) hpu, intervalIntegral.integral_const_mul]
  rw [← hL, ← hR]
  exact hswap

/-- Canonical `C^3` global extension of any interval-local `W^{4,inf}` profile `(f, f1, f2, f3)`
satisfying `HasDerivWithinAt` on a closed interval `[a, b]` (`a ≤ b`) and `f3 x = f3 a + ∫_a^x u`:
zero-extending `u` outside `[a, b]` and integrating four times from `a` yields globally `HasDerivAt`
functions `(g, g1, g2, g3)` on `ℝ` agreeing identically with `(f, f1, f2, f3)` on `[a, b]`. -/
private lemma extend_W4_from_Icc {a b : ℝ} (hab : a ≤ b)
    (f f1 f2 f3 u : ℝ → ℝ)
    (hf1 : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f (f1 x) (Set.Icc a b) x)
    (hf2 : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f1 (f2 x) (Set.Icc a b) x)
    (hf3 : ∀ x ∈ Set.Icc a b, HasDerivWithinAt f2 (f3 x) (Set.Icc a b) x)
    (hf3_ac : ∀ x ∈ Set.Icc a b, f3 x = f3 a + ∫ t in a..x, u t)
    (hu : IntervalIntegrable u MeasureTheory.volume a b) :
    ∃ g g1 g2 g3 : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt g (g1 x) x) ∧
      (∀ x : ℝ, HasDerivAt g1 (g2 x) x) ∧
      (∀ x : ℝ, HasDerivAt g2 (g3 x) x) ∧
      (∀ x ∈ Set.Icc a b, g x = f x ∧ g1 x = f1 x ∧ g2 x = f2 x ∧ g3 x = f3 x) := by
  let uExt : ℝ → ℝ := Set.indicator (Set.Icc a b) u
  have hu_Icc : MeasureTheory.IntegrableOn u (Set.Icc a b) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hu
  have huExt_glob : MeasureTheory.Integrable uExt MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hu_Icc
  let g3 : ℝ → ℝ := fun x => f3 a + ∫ t in a..x, uExt t
  have hg3_cont : Continuous g3 :=
    continuous_const.add (intervalIntegral.continuous_primitive (fun c d => huExt_glob.intervalIntegrable) a)
  let g2 : ℝ → ℝ := fun x => f2 a + ∫ t in a..x, g3 t
  have hg2_deriv : ∀ x : ℝ, HasDerivAt g2 (g3 x) x := fun x =>
    ((intervalIntegral.integral_hasDerivAt_right (hg3_cont.intervalIntegrable (μ := MeasureTheory.volume) a x)
      (hg3_cont.stronglyMeasurableAtFilter _ _) hg3_cont.continuousAt).const_add (f2 a)).congr_deriv (by ring)
  have hg2_cont : Continuous g2 := continuous_iff_continuousAt.mpr (fun x => (hg2_deriv x).continuousAt)
  let g1 : ℝ → ℝ := fun x => f1 a + ∫ t in a..x, g2 t
  have hg1_deriv : ∀ x : ℝ, HasDerivAt g1 (g2 x) x := fun x =>
    ((intervalIntegral.integral_hasDerivAt_right (hg2_cont.intervalIntegrable (μ := MeasureTheory.volume) a x)
      (hg2_cont.stronglyMeasurableAtFilter _ _) hg2_cont.continuousAt).const_add (f1 a)).congr_deriv (by ring)
  have hg1_cont : Continuous g1 := continuous_iff_continuousAt.mpr (fun x => (hg1_deriv x).continuousAt)
  let g : ℝ → ℝ := fun x => f a + ∫ t in a..x, g1 t
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g1 x) x := fun x =>
    ((intervalIntegral.integral_hasDerivAt_right (hg1_cont.intervalIntegrable (μ := MeasureTheory.volume) a x)
      (hg1_cont.stronglyMeasurableAtFilter _ _) hg1_cont.continuousAt).const_add (f a)).congr_deriv (by ring)
  have hstep : ∀ (h h' gh' : ℝ → ℝ),
      (∀ x ∈ Set.Icc a b, HasDerivWithinAt h (h' x) (Set.Icc a b) x) →
      Continuous gh' →
      (∀ x ∈ Set.Icc a b, gh' x = h' x) →
      ∀ x ∈ Set.Icc a b, h a + ∫ t in a..x, gh' t = h x := by
    intro h h' gh' hdh hgh'_cont hagree x hx
    have hcongr : (∫ t in a..x, gh' t) = ∫ t in a..x, h' t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht
      exact hagree t ⟨ht.1, ht.2.trans hx.2⟩
    have hh_cont : ContinuousOn h (Set.Icc a x) :=
      fun t ht => ((hdh t ⟨ht.1, ht.2.trans hx.2⟩).continuousWithinAt).mono
        (fun s hs => ⟨hs.1, hs.2.trans hx.2⟩)
    have hh_deriv : ∀ t ∈ Set.Ioo a x, HasDerivAt h (h' t) t := fun t ht =>
      (hdh t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivAt (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hx.2))
    have hh'_int : IntervalIntegrable h' MeasureTheory.volume a x := by
      refine (hgh'_cont.intervalIntegrable (μ := MeasureTheory.volume) a x).congr ?_
      intro t ht; rw [Set.uIoc_of_le hx.1] at ht
      exact hagree t ⟨ht.1.le, ht.2.trans hx.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hh_cont hh_deriv hh'_int
    linarith
  have hg3_eq : ∀ x ∈ Set.Icc a b, g3 x = f3 x := by
    intro x hx
    have hcongr : (∫ t in a..x, uExt t) = ∫ t in a..x, u t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht
      exact Set.indicator_of_mem (show t ∈ Set.Icc a b from ⟨ht.1, ht.2.trans hx.2⟩) u
    dsimp only [g3]; rw [hcongr, ← hf3_ac x hx]
  have hg2_eq : ∀ x ∈ Set.Icc a b, g2 x = f2 x := hstep f2 f3 g3 hf3 hg3_cont hg3_eq
  have hg1_eq : ∀ x ∈ Set.Icc a b, g1 x = f1 x := hstep f1 f2 g2 hf2 hg2_cont hg2_eq
  have hg_eq : ∀ x ∈ Set.Icc a b, g x = f x := hstep f f1 g1 hf1 hg1_cont hg1_eq
  exact ⟨g, g1, g2, g3, hg_deriv, hg1_deriv, hg2_deriv,
    fun x hx => ⟨hg_eq x hx, hg1_eq x hx, hg2_eq x hx, hg3_eq x hx⟩⟩

private lemma peano_taylor_representation
    (f f1 f2 f3 u : ℝ → ℝ)
    (hf1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (f1 x) x)
    (hf2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f1 (f2 x) x)
    (hf3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f2 (f3 x) x)
    (hf3_ac : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), f3 x = f3 0 + ∫ t in (0 : ℝ)..x, u t)
    (hu : IntervalIntegrable u MeasureTheory.volume 0 (1 / 2))
    (h1_0 : f1 0 = 0) (h3_0 : f3 0 = 0) (hf_end : f (1 / 2) = 0)
    (hf_int : (∫ x in (0 : ℝ)..(1 / 2), f x) = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      f x = (∫ t in (0 : ℝ)..(1 / 2), peanoK0 x t * u t) ∧
      f1 x = (∫ t in (0 : ℝ)..(1 / 2), peanoK1 x t * u t) ∧
      f2 x = (∫ t in (0 : ℝ)..(1 / 2), peanoK2 x t * u t) ∧
      f3 x = (∫ t in (0 : ℝ)..x, u t) := by
  have hu_sub : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), IntervalIntegrable u MeasureTheory.volume 0 x :=
    fun x hx => hu.mono_set (by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]; intro s hs; exact ⟨hs.1, hs.2.trans hx.2⟩)
  have hf3_cont : ContinuousOn f3 (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hprim : ContinuousOn (fun x => f3 0 + ∫ t in (0 : ℝ)..x, u t) (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine continuousOn_const.add ?_
      have hIntOn : MeasureTheory.IntegrableOn u (Set.uIcc (0 : ℝ) (1 / 2)) MeasureTheory.volume := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hu
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        intervalIntegral.continuousOn_primitive_interval hIntOn
    exact hprim.congr hf3_ac
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)) :=
    fun s hs => (hf1 s hs).continuousAt.continuousWithinAt
  have htay3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), f3 x = ∫ t in (0 : ℝ)..x, u t := by
    intro x hx; rw [hf3_ac x hx, h3_0, zero_add]
  have htay2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      f2 x = f2 0 + ∫ t in (0 : ℝ)..x, (x - t) * u t := by
    intro x hx
    have hf3_int : IntervalIntegrable f3 MeasureTheory.volume 0 x :=
      (hf3_cont.mono (fun s hs => ⟨hs.1, hs.2.trans hx.2⟩)).intervalIntegrable_of_Icc hx.1
    have hftc : (∫ t in (0 : ℝ)..x, f3 t) = f2 x - f2 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hf3_int
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht; exact hf3 t ⟨ht.1, ht.2.trans hx.2⟩
    have hibp := integral_mul_primitive_eq (fun t => -(x - t)) (fun _ => 1) u 0 x hx.1
      (fun t _ => ((hasDerivAt_const_sub_id x t).neg).congr_deriv (by ring))
      continuousOn_const (hu_sub x hx)
    have hlhs : (∫ t in (0 : ℝ)..x, (1 : ℝ) * ∫ s in (0 : ℝ)..t, u s) = ∫ t in (0 : ℝ)..x, f3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht; dsimp only
      rw [one_mul, htay3 t ⟨ht.1, ht.2.trans hx.2⟩]
    have hrhs : (∫ s in (0 : ℝ)..x, -(x - s) * u s) = -(∫ s in (0 : ℝ)..x, (x - s) * u s) := by
      rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro s _; ring
    simp only [sub_self, neg_zero, zero_mul, zero_sub] at hibp
    rw [hlhs, hrhs] at hibp
    linarith
  have htay1 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      f1 x = x * f2 0 + ∫ t in (0 : ℝ)..x, (x - t) ^ 2 / 2 * u t := by
    intro x hx
    let G : ℝ → ℝ := fun t => f1 t + (x - t) * f2 t
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G ((x - t) * f3 t) t := by
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht
      have htI : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hx.2⟩
      exact ((hf2 t htI).add ((hasDerivAt_const_sub_id x t).mul (hf3 t htI))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ => (x - t) * f3 t) MeasureTheory.volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hx.1]
      exact (continuousOn_const.sub continuousOn_id).mul
        (hf3_cont.mono (fun s hs => ⟨hs.1, hs.2.trans hx.2⟩))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    simp only [G, sub_self, zero_mul, add_zero, sub_zero, h1_0, zero_add] at hftc
    have hibp := integral_mul_primitive_eq (fun t => -((x - t) ^ 2 / 2)) (fun t => x - t) u 0 x hx.1
      (fun t _ => (((hasDerivAt_const_sub_id x t).pow 2).div_const 2).neg.congr_deriv (by ring))
      (continuousOn_const.sub continuousOn_id) (hu_sub x hx)
    have hlhs : (∫ t in (0 : ℝ)..x, (x - t) * ∫ s in (0 : ℝ)..t, u s) =
        ∫ t in (0 : ℝ)..x, (x - t) * f3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht; dsimp only
      rw [htay3 t ⟨ht.1, ht.2.trans hx.2⟩]
    have hrhs : (∫ s in (0 : ℝ)..x, -((x - s) ^ 2 / 2) * u s) =
        -(∫ s in (0 : ℝ)..x, (x - s) ^ 2 / 2 * u s) := by
      rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro s _; ring
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, zero_mul, zero_sub] at hibp
    rw [hlhs, hrhs] at hibp
    linarith
  have htay0 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      f x = f 0 + x ^ 2 / 2 * f2 0 + ∫ t in (0 : ℝ)..x, (x - t) ^ 3 / 6 * u t := by
    intro x hx
    let G : ℝ → ℝ := fun t => f t + (x - t) * f1 t + (x - t) ^ 2 / 2 * f2 t
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G ((x - t) ^ 2 / 2 * f3 t) t := by
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht
      have htI : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hx.2⟩
      have hlin := hasDerivAt_const_sub_id x t
      have hsq : HasDerivAt (fun s : ℝ => (x - s) ^ 2 / 2) (-(x - t)) t :=
        ((hlin.pow 2).div_const 2).congr_deriv (by ring)
      exact (((hf1 t htI).add (hlin.mul (hf2 t htI))).add (hsq.mul (hf3 t htI))).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t : ℝ => (x - t) ^ 2 / 2 * f3 t) MeasureTheory.volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hx.1]
      exact (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2).mul
        (hf3_cont.mono (fun s hs => ⟨hs.1, hs.2.trans hx.2⟩))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
    simp only [G, sub_self, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      sub_zero, h1_0, mul_zero] at hftc
    have hibp := integral_mul_primitive_eq (fun t => -((x - t) ^ 3 / 6))
      (fun t => (x - t) ^ 2 / 2) u 0 x hx.1
      (fun t _ => (((hasDerivAt_const_sub_id x t).pow 3).div_const 6).neg.congr_deriv (by ring))
      (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2) (hu_sub x hx)
    have hlhs : (∫ t in (0 : ℝ)..x, (x - t) ^ 2 / 2 * ∫ s in (0 : ℝ)..t, u s) =
        ∫ t in (0 : ℝ)..x, (x - t) ^ 2 / 2 * f3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le hx.1] at ht; dsimp only
      rw [htay3 t ⟨ht.1, ht.2.trans hx.2⟩]
    have hrhs : (∫ s in (0 : ℝ)..x, -((x - s) ^ 3 / 6) * u s) =
        -(∫ s in (0 : ℝ)..x, (x - s) ^ 3 / 6 * u s) := by
      rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro s _; ring
    simp only [sub_self, zero_pow (by norm_num : 3 ≠ 0), zero_div, neg_zero, zero_mul, zero_sub] at hibp
    rw [hlhs, hrhs] at hibp
    linarith
  have hIBP_int :
      (∫ x in (0 : ℝ)..(1 / 2), f x) =
        f 0 / 2 + f2 0 / 48 + ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 4 / 24 * u t := by
    let H : ℝ → ℝ := fun t =>
      (1 / 2 - t) * f t + (1 / 2 - t) ^ 2 / 2 * f1 t + (1 / 2 - t) ^ 3 / 6 * f2 t
    have hH : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt H (-f t + (1 / 2 - t) ^ 3 / 6 * f3 t) t := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have hlin := hasDerivAt_const_sub_id (1 / 2) t
      have h2 : HasDerivAt (fun s : ℝ => (1 / 2 - s) ^ 2 / 2) (-(1 / 2 - t)) t :=
        ((hlin.pow 2).div_const 2).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ => (1 / 2 - s) ^ 3 / 6) (-((1 / 2 - t) ^ 2 / 2)) t :=
        ((hlin.pow 3).div_const 6).congr_deriv (by ring)
      exact (((hlin.mul (hf1 t ht)).add (h2.mul (hf2 t ht))).add (h3.mul (hf3 t ht))).congr_deriv (by ring)
    have hint_negf : IntervalIntegrable (fun t : ℝ => -f t) MeasureTheory.volume 0 (1 / 2) :=
      (hf_cont.intervalIntegrable_of_Icc (by norm_num)).neg
    have hint_f3 : IntervalIntegrable (fun t : ℝ => (1 / 2 - t) ^ 3 / 6 * f3 t)
        MeasureTheory.volume 0 (1 / 2) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (((continuousOn_const.sub continuousOn_id).pow 3).div_const 6).mul hf3_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hint_negf.add hint_f3)
    rw [intervalIntegral.integral_add hint_negf hint_f3, intervalIntegral.integral_neg] at hftc
    simp only [H, sub_self, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero, h1_0, mul_zero] at hftc
    have hibp := integral_mul_primitive_eq (fun t => -((1 / 2 - t) ^ 4 / 24))
      (fun t => (1 / 2 - t) ^ 3 / 6) u 0 (1 / 2) (by norm_num)
      (fun t _ => (((hasDerivAt_const_sub_id (1 / 2) t).pow 4).div_const 24).neg.congr_deriv (by ring))
      (((continuousOn_const.sub continuousOn_id).pow 3).div_const 6) hu
    have hlhs : (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 3 / 6 * ∫ s in (0 : ℝ)..t, u s) =
        ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 3 / 6 * f3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht; dsimp only
      rw [htay3 t ht]
    have hrhs : (∫ s in (0 : ℝ)..(1 / 2), -((1 / 2 - s) ^ 4 / 24) * u s) =
        -(∫ s in (0 : ℝ)..(1 / 2), (1 / 2 - s) ^ 4 / 24 * u s) := by
      rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro s _; ring
    simp only [sub_self, zero_pow (by norm_num : 4 ≠ 0), zero_div, neg_zero, zero_mul, zero_sub] at hibp
    rw [hlhs, hrhs] at hibp
    linarith
  have h12_eq := htay0 (1 / 2) ⟨by norm_num, le_rfl⟩
  rw [hf_end] at h12_eq
  rw [hf_int] at hIBP_int
  have hint_u3 : IntervalIntegrable (fun t : ℝ => (1 / 2 - t) ^ 3 / 6 * u t)
      MeasureTheory.volume 0 (1 / 2) :=
    hu.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hint_u4 : IntervalIntegrable (fun t : ℝ => (1 / 2 - t) ^ 4 / 24 * u t)
      MeasureTheory.volume 0 (1 / 2) :=
    hu.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hf2_0 : f2 0 = ∫ t in (0 : ℝ)..(1 / 2), (-peanoG t) * u t := by
    have hlin : f2 0 = 24 * (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 4 / 24 * u t) -
        12 * (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 3 / 6 * u t) := by linarith
    rw [hlin, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_u4.const_mul 24) (hint_u3.const_mul 12)]
    apply intervalIntegral.integral_congr
    intro t _; simp only [peanoG]; ring
  have hf0_eq : f 0 = ∫ t in (0 : ℝ)..(1 / 2), ((1 / 48 + t / 8) * (1 / 2 - t) ^ 3) * u t := by
    have hlin : f 0 = (1 / 2) * (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 3 / 6 * u t) -
        3 * (∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) ^ 4 / 24 * u t) := by linarith
    rw [hlin, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_u3.const_mul (1 / 2)) (hint_u4.const_mul 3)]
    apply intervalIntegral.integral_congr
    intro t _; ring
  intro x hx
  have htrunc : ∀ (g : ℝ → ℝ), Continuous g →
      (∫ t in (0 : ℝ)..x, g t * u t) =
        ∫ t in (0 : ℝ)..(1 / 2), (if t ≤ x then g t else 0) * u t := by
    intro g hg
    have hint1 : IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t)
        MeasureTheory.volume 0 x :=
      ((hu_sub x hx).continuousOn_mul hg.continuousOn).congr
        (fun t ht => by rw [Set.uIoc_of_le hx.1] at ht; simp [ht.2])
    have hint2 : IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t)
        MeasureTheory.volume x (1 / 2) :=
      (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
        (fun t ht => by rw [Set.uIoc_of_le hx.2] at ht; simp [not_le.mpr ht.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hL : (∫ t in (0 : ℝ)..x, (if t ≤ x then g t else 0) * u t) = ∫ t in (0 : ℝ)..x, g t * u t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht; rw [Set.uIoc_of_le hx.1] at ht; simp [ht.2]
    have hR : (∫ t in x..(1 / 2), (if t ≤ x then g t else 0) * u t) = 0 := by
      have : (∫ t in x..(1 / 2), (if t ≤ x then g t else 0) * u t) =
          ∫ _ in x..(1 / 2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht; rw [Set.uIoc_of_le hx.2] at ht; simp [not_le.mpr ht.1]
      rw [this, intervalIntegral.integral_zero]
    rw [hL, hR, add_zero]
  have hint_trunc : ∀ (g : ℝ → ℝ), Continuous g →
      IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t)
        MeasureTheory.volume 0 (1 / 2) := by
    intro g hg
    have h1 : IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t)
        MeasureTheory.volume 0 x :=
      ((hu_sub x hx).continuousOn_mul hg.continuousOn).congr
        (fun t ht => by rw [Set.uIoc_of_le hx.1] at ht; simp [ht.2])
    have h2 : IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t)
        MeasureTheory.volume x (1 / 2) :=
      (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
        (fun t ht => by rw [Set.uIoc_of_le hx.2] at ht; simp [not_le.mpr ht.1])
    exact h1.trans h2
  have hint_negG : IntervalIntegrable (fun t : ℝ => (-peanoG t) * u t) MeasureTheory.volume 0 (1 / 2) :=
    hu.continuousOn_mul (Continuous.continuousOn (by unfold peanoG; fun_prop))
  have hint_f0 : IntervalIntegrable (fun t : ℝ => ((1 / 48 + t / 8) * (1 / 2 - t) ^ 3) * u t)
      MeasureTheory.volume 0 (1 / 2) :=
    hu.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  refine ⟨?_, ?_, ?_, htay3 x hx⟩
  · rw [htay0 x hx, hf0_eq, hf2_0, htrunc (fun t => (x - t) ^ 3 / 6) (by fun_prop),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint_f0 (hint_negG.const_mul (x ^ 2 / 2)),
      ← intervalIntegral.integral_add (hint_f0.add (hint_negG.const_mul (x ^ 2 / 2)))
        (hint_trunc (fun t => (x - t) ^ 3 / 6) (by fun_prop))]
    apply intervalIntegral.integral_congr
    intro t _; simp only [peanoK0, peanoG]; ring
  · rw [htay1 x hx, hf2_0, htrunc (fun t => (x - t) ^ 2 / 2) (by fun_prop),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint_negG.const_mul x)
        (hint_trunc (fun t => (x - t) ^ 2 / 2) (by fun_prop))]
    apply intervalIntegral.integral_congr
    intro t _; simp only [peanoK1]; ring
  · rw [htay2 x hx, hf2_0, htrunc (fun t => x - t) (by fun_prop),
      ← intervalIntegral.integral_add hint_negG (hint_trunc (fun t => x - t) (by fun_prop))]
    apply intervalIntegral.integral_congr
    intro t _; simp only [peanoK2]; ring

/-- **Main Theorem**: Global sharp Peano-kernel `W^{4,inf}` bounds `(1/1920, 1/120, 1/10, 1/2)`
for every centered `W^{4,inf}` even zero-endpoint zero-integral perturbation `f` on `[0, 1 / 2]`
(i.e. `C^3` with absolutely continuous third derivative `f3 x = ∫_0^x u` and integrable weak fourth
derivative `u` satisfying `∀ᵐ t ∂volume.restrict [0, 1/2], |u t| ≤ M`), simultaneous attainment by
the single degree-4 polynomial `q_*(t) = (M / 24) (t^4 - 2 t^3 + (6/5) t^2 - (1/5) t)`, and strict
algebraic tightening of the `(S23)` Lipschitz polynomial `lipschitzFromCeilings` for all `M > 0`
(the link from the spatial Lipschitz bound to `lipschitzFromCeilings (6 + B1) (12 + E2)` is an
external premise). -/
theorem sharp_peano_constants_simultaneous_attainment_and_lipschitz_tightening :
    (∀ (f f1 f2 f3 u : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f (f1 x) (Set.Icc (0 : ℝ) (1 / 2)) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f1 (f2 x) (Set.Icc (0 : ℝ) (1 / 2)) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f2 (f3 x) (Set.Icc (0 : ℝ) (1 / 2)) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), f3 x = f3 0 + ∫ t in (0 : ℝ)..x, u t) →
      IntervalIntegrable u MeasureTheory.volume 0 (1 / 2) →
      f1 0 = 0 → f3 0 = 0 → f (1 / 2) = 0 →
      (∫ x in (0 : ℝ)..(1 / 2), f x) = 0 →
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (1 / 2)), |u t| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
        |f x| ≤ M / 1920 ∧ |f1 x| ≤ M / 120 ∧ |f2 x| ≤ M / 10 ∧ |f3 x| ≤ M / 2) ∧
    (∀ M : ℝ, 0 ≤ M →
      qStar M 0 = 0 ∧ qStar M 1 = 0 ∧
      (∀ t : ℝ, qStar M (1 - t) = qStar M t) ∧
      (∫ t in (0 : ℝ)..1, qStar M t) = 0 ∧
      (∀ t : ℝ, HasDerivAt (qStar M) (qStar1 M t) t ∧
        HasDerivAt (qStar1 M) (qStar2 M t) t ∧
        HasDerivAt (qStar2 M) (qStar3 M t) t ∧
        HasDerivAt (qStar3 M) M t) ∧
      qStar M (1 / 2) = M / 1920 ∧ |qStar1 M 0| = M / 120 ∧
      qStar2 M 0 = M / 10 ∧ |qStar3 M 0| = M / 2) ∧
    ((∀ M : ℝ, 0 < M →
      lipschitzFromCeilings (6 + M / 120) (12 + M / 10) <
        lipschitzFromCeilings (6 + 19 * M / 480) (12 + 13 * M / 80)) ∧
      lipschitzFromCeilings (6 + 480 / 120) (12 + 480 / 10) = 46409 ∧
      lipschitzFromCeilings (6 + 19 * 480 / 480) (12 + 13 * 480 / 80) = 483704 ∧
      (14 * ((19 : ℝ) / 480) ^ 3 + 4 * ((19 : ℝ) / 480) ^ 2 * (13 / 80)) /
        (14 * ((1 : ℝ) / 120) ^ 3 + 4 * ((1 : ℝ) / 120) ^ 2 * (1 / 10)) = 104329 / 1984) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f f1 f2 f3 u M hM hf1 hf2 hf3 hf3_ac hu h10 h30 hfend hfint hub x hx
    obtain ⟨g, g1, g2, g3, hg1, hg2, hg3, hagree⟩ :=
      extend_W4_from_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) f f1 f2 f3 u hf1 hf2 hf3 hf3_ac hu
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
    have h12I : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have hg3_ac : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), g3 t = g3 0 + ∫ s in (0 : ℝ)..t, u s := by
      intro t ht
      rw [(hagree t ht).2.2.2, (hagree 0 h0I).2.2.2]
      exact hf3_ac t ht
    have hg1_0 : g1 0 = 0 := by rw [(hagree 0 h0I).2.1, h10]
    have hg3_0 : g3 0 = 0 := by rw [(hagree 0 h0I).2.2.2, h30]
    have hgend : g (1 / 2) = 0 := by rw [(hagree (1 / 2) h12I).1, hfend]
    have hgint : (∫ s in (0 : ℝ)..(1 / 2), g s) = 0 := by
      have heq : (∫ s in (0 : ℝ)..(1 / 2), g s) = ∫ s in (0 : ℝ)..(1 / 2), f s := by
        apply intervalIntegral.integral_congr
        intro s hs; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
        exact (hagree s hs).1
      rw [heq, hfint]
    obtain ⟨hgx, hg1x, hg2x, hg3x⟩ :=
      peano_taylor_representation g g1 g2 g3 u (fun t _ => hg1 t) (fun t _ => hg2 t)
        (fun t _ => hg3 t) hg3_ac hu hg1_0 hg3_0 hgend hgint x hx
    have hfx : f x = ∫ t in (0 : ℝ)..(1 / 2), peanoK0 x t * u t := by rw [← (hagree x hx).1, hgx]
    have hf1x : f1 x = ∫ t in (0 : ℝ)..(1 / 2), peanoK1 x t * u t := by rw [← (hagree x hx).2.1, hg1x]
    have hf2x : f2 x = ∫ t in (0 : ℝ)..(1 / 2), peanoK2 x t * u t := by rw [← (hagree x hx).2.2.1, hg2x]
    have hf3x : f3 x = ∫ t in (0 : ℝ)..x, u t := by rw [← (hagree x hx).2.2.2, hg3x]
    obtain ⟨hL0, hL1, hL2⟩ := peano_l1_universal_bounds x hx.1 hx.2
    have hub_ioc : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (1 / 2)), |u t| ≤ M :=
      MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hub
    have hbound : ∀ (K : ℝ → ℝ) (C : ℝ),
        IntervalIntegrable (fun t : ℝ => K t * u t) MeasureTheory.volume 0 (1 / 2) →
        IntervalIntegrable (fun t : ℝ => |K t|) MeasureTheory.volume 0 (1 / 2) →
        (∫ t in (0 : ℝ)..(1 / 2), |K t|) ≤ C →
        |∫ t in (0 : ℝ)..(1 / 2), K t * u t| ≤ M * C := by
      intro K C hKu hKa hC
      calc |∫ t in (0 : ℝ)..(1 / 2), K t * u t|
          ≤ ∫ t in (0 : ℝ)..(1 / 2), |K t * u t| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ t in (0 : ℝ)..(1 / 2), M * |K t| := by
            rw [intervalIntegral.integral_of_le (by norm_num),
              intervalIntegral.integral_of_le (by norm_num)]
            apply MeasureTheory.integral_mono_ae hKu.abs.1 (hKa.const_mul M).1
            filter_upwards [hub_ioc] with t ht
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
        _ = M * ∫ t in (0 : ℝ)..(1 / 2), |K t| := intervalIntegral.integral_const_mul _ _
        _ ≤ M * C := mul_le_mul_of_nonneg_left hC hM
    have hu_sub : IntervalIntegrable u MeasureTheory.volume 0 x :=
      hu.mono_set (by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]; intro s hs; exact ⟨hs.1, hs.2.trans hx.2⟩)
    have hint_piece : ∀ g : ℝ → ℝ, Continuous g →
        IntervalIntegrable (fun t : ℝ => if t ≤ x then g t else 0) MeasureTheory.volume 0 (1 / 2) := by
      intro g hg
      have h1 : IntervalIntegrable (fun t : ℝ => if t ≤ x then g t else 0) MeasureTheory.volume 0 x :=
        (hg.intervalIntegrable 0 x).congr (fun t ht => by rw [Set.uIoc_of_le hx.1] at ht; simp [ht.2])
      have h2 : IntervalIntegrable (fun t : ℝ => if t ≤ x then g t else 0) MeasureTheory.volume x (1 / 2) :=
        (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
          (fun t ht => by rw [Set.uIoc_of_le hx.2] at ht; simp [not_le.mpr ht.1])
      exact h1.trans h2
    have hint_piece_u : ∀ g : ℝ → ℝ, Continuous g →
        IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t) MeasureTheory.volume 0 (1 / 2) := by
      intro g hg
      have h1 : IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t) MeasureTheory.volume 0 x :=
        (hu_sub.continuousOn_mul hg.continuousOn).congr
          (fun t ht => by rw [Set.uIoc_of_le hx.1] at ht; simp [ht.2])
      have h2 : IntervalIntegrable (fun t : ℝ => (if t ≤ x then g t else 0) * u t) MeasureTheory.volume x (1 / 2) :=
        (Continuous.intervalIntegrable (u := fun _ : ℝ => (0 : ℝ)) (by fun_prop) x (1 / 2)).congr
          (fun t ht => by rw [Set.uIoc_of_le hx.2] at ht; simp [not_le.mpr ht.1])
      exact h1.trans h2
    have hK0_i : IntervalIntegrable (peanoK0 x) MeasureTheory.volume 0 (1 / 2) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _).add (hint_piece _ (by fun_prop))
    have hK1_i : IntervalIntegrable (peanoK1 x) MeasureTheory.volume 0 (1 / 2) :=
      (Continuous.intervalIntegrable (by unfold peanoG; fun_prop) _ _).add (hint_piece _ (by fun_prop))
    have hK2_i : IntervalIntegrable (peanoK2 x) MeasureTheory.volume 0 (1 / 2) :=
      (Continuous.intervalIntegrable (by unfold peanoG; fun_prop) _ _).add (hint_piece _ (by fun_prop))
    have hK0u_i : IntervalIntegrable (fun t => peanoK0 x t * u t) MeasureTheory.volume 0 (1 / 2) := by
      have heq : (fun t => peanoK0 x t * u t) =
          (fun t => ((1 / 48 + t / 8 - x ^ 2 / 2 * (3 / 2 + t)) * (1 / 2 - t) ^ 3) * u t +
            (if t ≤ x then (x - t) ^ 3 / 6 else 0) * u t) := by
        ext t; simp only [peanoK0]; ring
      rw [heq]
      exact (hu.continuousOn_mul (Continuous.continuousOn (by fun_prop))).add (hint_piece_u _ (by fun_prop))
    have hK1u_i : IntervalIntegrable (fun t => peanoK1 x t * u t) MeasureTheory.volume 0 (1 / 2) := by
      have heq : (fun t => peanoK1 x t * u t) =
          (fun t => (-(x * peanoG t)) * u t + (if t ≤ x then (x - t) ^ 2 / 2 else 0) * u t) := by
        ext t; simp only [peanoK1]; ring
      rw [heq]
      exact (hu.continuousOn_mul (Continuous.continuousOn (by unfold peanoG; fun_prop))).add (hint_piece_u _ (by fun_prop))
    have hK2u_i : IntervalIntegrable (fun t => peanoK2 x t * u t) MeasureTheory.volume 0 (1 / 2) := by
      have heq : (fun t => peanoK2 x t * u t) =
          (fun t => (-peanoG t) * u t + (if t ≤ x then x - t else 0) * u t) := by
        ext t; simp only [peanoK2]; ring
      rw [heq]
      exact (hu.continuousOn_mul (Continuous.continuousOn (by unfold peanoG; fun_prop))).add (hint_piece_u _ (by fun_prop))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfx]; simpa [div_eq_mul_inv] using hbound (peanoK0 x) (1 / 1920) hK0u_i hK0_i.abs hL0
    · rw [hf1x]; simpa [div_eq_mul_inv] using hbound (peanoK1 x) (1 / 120) hK1u_i hK1_i.abs hL1
    · rw [hf2x]; simpa [div_eq_mul_inv] using hbound (peanoK2 x) (1 / 10) hK2u_i hK2_i.abs hL2
    · rw [hf3x]
      have hsub_set : Set.Ioc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) (1 / 2) :=
        fun s hs => ⟨hs.1.le, hs.2.trans hx.2⟩
      have hub_sub : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) x), |u t| ≤ M :=
        MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hsub_set le_rfl) hub
      calc |∫ t in (0 : ℝ)..x, u t|
          ≤ ∫ t in (0 : ℝ)..x, |u t| := intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ _ in (0 : ℝ)..x, M := by
            rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
            exact MeasureTheory.integral_mono_ae hu_sub.abs.1 (intervalIntegrable_const (c := M)).1 hub_sub
        _ = M * x := by rw [intervalIntegral.integral_const]; simp [mul_comm]
        _ ≤ M / 2 := by nlinarith [hx.2]
  · intro M hM
    refine ⟨by simp only [qStar]; ring, by simp only [qStar]; ring, fun t => by simp only [qStar]; ring, ?_,
      hasDerivAt_qStar_chain M, ?_, ?_, ?_, ?_⟩
    · let F : ℝ → ℝ := fun t => M / 24 * (t ^ 5 / 5 - t ^ 4 / 2 + 2 * t ^ 3 / 5 - t ^ 2 / 10)
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (qStar M t) t := by
        intro t _
        have h := (((((hasDerivAt_pow 5 t).div_const (5 : ℝ)).sub
          ((hasDerivAt_pow 4 t).div_const (2 : ℝ))).add
          (((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const (5 : ℝ))).sub
          ((hasDerivAt_pow 2 t).div_const (10 : ℝ))).const_mul (M / 24)
        exact h.congr_deriv (by unfold qStar; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by unfold qStar; fun_prop) _ _)]
      simp only [F]; ring
    · simp only [qStar]; ring
    · simp only [qStar1]
      have : M / 24 * (4 * (0 : ℝ) ^ 3 - 6 * 0 ^ 2 + 12 / 5 * 0 - 1 / 5) = -(M / 120) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
    · simp only [qStar2]; ring
    · simp only [qStar3]
      have : M / 24 * (24 * (0 : ℝ) - 12) = -(M / 2) := by ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
  · refine ⟨?_, by simp [lipschitzFromCeilings]; norm_num,
      by simp [lipschitzFromCeilings]; norm_num, by norm_num⟩
    intro M hM
    simp only [lipschitzFromCeilings]
    have hB : 6 + M / 120 < 6 + 19 * M / 480 := by linarith
    have hE : 12 + M / 10 < 12 + 13 * M / 80 := by linarith
    have h1 : (0 : ℝ) < 1 + (6 + M / 120) := by linarith
    have h2 : (0 : ℝ) < 9 + 14 * (6 + M / 120) := by linarith
    have h3 : (0 : ℝ) < 3 / 2 + 2 * (6 + M / 120) := by linarith
    have h4 : (0 : ℝ) < 12 + M / 10 := by linarith
    nlinarith [sq_nonneg M]

/-! ## Section 3: (Zero-Integral 4-Knot `j = 2` Compact Repair & A.E. Quartic Dual) -/

/-- Unique degree-4 fourth derivative `u_poly` of the degree-8 zero-integral `j = 2` compact
repair polynomial (`||u_poly||_∞ = 300`). -/
noncomputable def uPolyZeroInt (t : ℝ) : ℝ :=
  -12600 * t ^ 4 + 26880 * t ^ 3 - 18900 * t ^ 2 + 4800 * t - 300

/-- Exact `den = 50` quartic dual test polynomial
`p_4(t) = (t - 7/50)(t - 22/50)(t - 36/50)(t - 46/50)`. -/
noncomputable def dualQuartic50 (t : ℝ) : ℝ :=
  (t - 7 / 50) * (t - 22 / 50) * (t - 36 / 50) * (t - 46 / 50)

/-- Exact 5-piece piecewise-constant zero-integral `j = 2` repair fourth derivative on
`[0, 7/50, 22/50, 36/50, 46/50, 1]` with `||u50||_∞ = 1687825 / 15939 < 105.9 < 120`. -/
noncomputable def repairSplineU50 (t : ℝ) : ℝ :=
  if t < 7 / 50 then -(1687825 / 15939 : ℝ)
  else if t < 22 / 50 then (406745475 / 4101383 : ℝ)
  else if t < 36 / 50 then -(65156968475 / 657712692 : ℝ)
  else if t < 46 / 50 then (2268896725 / 22679748 : ℝ)
  else -(379075 / 4214 : ℝ)

private lemma poly_monomial_integral (a b : ℝ) (k : ℕ) :
    (∫ t in a..b, t ^ k) = (b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1) := by
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t => t ^ (k + 1) / ((k : ℝ) + 1)
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (t ^ k) t := by
    intro t _
    have h := (hasDerivAt_pow (k + 1) t).div_const ((k : ℝ) + 1)
    exact h.congr_deriv (by push_cast; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F]; ring

private lemma uPolyZeroInt_moments :
    (∫ t in (0 : ℝ)..1, uPolyZeroInt t) = 0 ∧
    (∫ t in (0 : ℝ)..1, t * uPolyZeroInt t) = 1 ∧
    (∫ t in (0 : ℝ)..1, t ^ 2 * uPolyZeroInt t) = 0 ∧
    (∫ t in (0 : ℝ)..1, t ^ 3 * uPolyZeroInt t) = 0 ∧
    (∫ t in (0 : ℝ)..1, t ^ 4 * uPolyZeroInt t) = 0 ∧
    |uPolyZeroInt 0| = 300 := by
  have hpow : ∀ k : ℕ, (∫ t in (0 : ℝ)..1, t ^ k * uPolyZeroInt t) =
      -12600 / ((k : ℝ) + 5) + 26880 / ((k : ℝ) + 4) - 18900 / ((k : ℝ) + 3) +
        4800 / ((k : ℝ) + 2) - 300 / ((k : ℝ) + 1) := by
    intro k
    have heq : (fun t : ℝ => t ^ k * uPolyZeroInt t) =
        fun t => (-12600 : ℝ) * t ^ (k + 4) + 26880 * t ^ (k + 3) +
          (-18900 : ℝ) * t ^ (k + 2) + 4800 * t ^ (k + 1) + (-300 : ℝ) * t ^ k := by
      ext t; simp only [uPolyZeroInt]; ring
    rw [heq]
    have hi : ∀ m : ℕ, ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => c * t ^ m) MeasureTheory.volume 0 1 :=
      fun m c => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add
        ((((hi (k + 4) _).add (hi (k + 3) _)).add (hi (k + 2) _)).add (hi (k + 1) _)) (hi k _),
      intervalIntegral.integral_add
        (((hi (k + 4) _).add (hi (k + 3) _)).add (hi (k + 2) _)) (hi (k + 1) _),
      intervalIntegral.integral_add ((hi (k + 4) _).add (hi (k + 3) _)) (hi (k + 2) _),
      intervalIntegral.integral_add (hi (k + 4) _) (hi (k + 3) _)]
    simp only [intervalIntegral.integral_const_mul, poly_monomial_integral]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (hpow 0).trans (by norm_num)
  · simpa using (hpow 1).trans (by norm_num)
  · simpa using (hpow 2).trans (by norm_num)
  · simpa using (hpow 3).trans (by norm_num)
  · simpa using (hpow 4).trans (by norm_num)
  · simp [uPolyZeroInt]

private lemma dualQuartic50_l1_exact :
    (∫ t in (0 : ℝ)..1, |dualQuartic50 t|) = 119221 / 25000000 := by
  let P : ℝ → ℝ := fun t =>
    t ^ 5 / 5 - 111 * t ^ 4 / 200 + 349 * t ^ 3 / 625 - 15163 * t ^ 2 / 62500 + 15939 * t / 390625
  have hP : ∀ a b : ℝ, (∫ t in a..b, dualQuartic50 t) = P b - P a := by
    intro a b
    have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt P (dualQuartic50 t) t := by
      intro t _
      have h := (((((hasDerivAt_pow 5 t).div_const (5 : ℝ)).sub
        (((hasDerivAt_pow 4 t).const_mul (111 : ℝ)).div_const (200 : ℝ))).add
        (((hasDerivAt_pow 3 t).const_mul (349 : ℝ)).div_const (625 : ℝ))).sub
        (((hasDerivAt_pow 2 t).const_mul (15163 : ℝ)).div_const (62500 : ℝ))).add
        (((hasDerivAt_id t).const_mul (15939 : ℝ)).div_const (390625 : ℝ))
      exact h.congr_deriv (by unfold dualQuartic50; ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by unfold dualQuartic50; fun_prop) _ _)
  have habs_int : ∀ a b : ℝ, IntervalIntegrable (fun t => |dualQuartic50 t|) MeasureTheory.volume a b :=
    fun a b => (Continuous.intervalIntegrable (by unfold dualQuartic50; fun_prop) a b).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals (habs_int 0 (7 / 50)) (habs_int (7 / 50) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (habs_int (7 / 50) (22 / 50)) (habs_int (22 / 50) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (habs_int (22 / 50) (36 / 50)) (habs_int (36 / 50) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (habs_int (36 / 50) (46 / 50)) (habs_int (46 / 50) 1)]
  have h1 : (∫ t in (0 : ℝ)..(7 / 50), |dualQuartic50 t|) = ∫ t in (0 : ℝ)..(7 / 50), dualQuartic50 t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 7 / 50)] at ht
    apply abs_of_nonneg; simp only [dualQuartic50]
    have a1 : t - 7 / 50 ≤ 0 := by linarith [ht.2]
    have a2 : t - 22 / 50 ≤ 0 := by linarith [ht.2]
    have a3 : t - 36 / 50 ≤ 0 := by linarith [ht.2]
    have a4 : t - 46 / 50 ≤ 0 := by linarith [ht.2]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a1 a2, mul_nonneg_of_nonpos_of_nonpos a3 a4]
  have h2 : (∫ t in (7 / 50 : ℝ)..(22 / 50), |dualQuartic50 t|) =
      -(∫ t in (7 / 50 : ℝ)..(22 / 50), dualQuartic50 t) := by
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le (by norm_num : (7 / 50 : ℝ) ≤ 22 / 50)] at ht
    apply abs_of_nonpos; simp only [dualQuartic50]
    have a1 : 0 ≤ t - 7 / 50 := by linarith [ht.1]
    have a2 : t - 22 / 50 ≤ 0 := by linarith [ht.2]
    have a3 : t - 36 / 50 ≤ 0 := by linarith [ht.2]
    have a4 : t - 46 / 50 ≤ 0 := by linarith [ht.2]
    have p12 : (t - 7 / 50) * (t - 22 / 50) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a1 a2
    have p34 : 0 ≤ (t - 36 / 50) * (t - 46 / 50) := mul_nonneg_of_nonpos_of_nonpos a3 a4
    nlinarith
  have h3 : (∫ t in (22 / 50 : ℝ)..(36 / 50), |dualQuartic50 t|) =
      ∫ t in (22 / 50 : ℝ)..(36 / 50), dualQuartic50 t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le (by norm_num : (22 / 50 : ℝ) ≤ 36 / 50)] at ht
    apply abs_of_nonneg; simp only [dualQuartic50]
    have a1 : 0 ≤ t - 7 / 50 := by linarith [ht.1]
    have a2 : 0 ≤ t - 22 / 50 := by linarith [ht.1]
    have a3 : t - 36 / 50 ≤ 0 := by linarith [ht.2]
    have a4 : t - 46 / 50 ≤ 0 := by linarith [ht.2]
    have p12 : 0 ≤ (t - 7 / 50) * (t - 22 / 50) := mul_nonneg a1 a2
    have p34 : 0 ≤ (t - 36 / 50) * (t - 46 / 50) := mul_nonneg_of_nonpos_of_nonpos a3 a4
    nlinarith
  have h4 : (∫ t in (36 / 50 : ℝ)..(46 / 50), |dualQuartic50 t|) =
      -(∫ t in (36 / 50 : ℝ)..(46 / 50), dualQuartic50 t) := by
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le (by norm_num : (36 / 50 : ℝ) ≤ 46 / 50)] at ht
    apply abs_of_nonpos; simp only [dualQuartic50]
    have a1 : 0 ≤ t - 7 / 50 := by linarith [ht.1]
    have a2 : 0 ≤ t - 22 / 50 := by linarith [ht.1]
    have a3 : 0 ≤ t - 36 / 50 := by linarith [ht.1]
    have a4 : t - 46 / 50 ≤ 0 := by linarith [ht.2]
    have p123 : 0 ≤ (t - 7 / 50) * (t - 22 / 50) * (t - 36 / 50) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos p123 a4
  have h5 : (∫ t in (46 / 50 : ℝ)..1, |dualQuartic50 t|) =
      ∫ t in (46 / 50 : ℝ)..1, dualQuartic50 t := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [Set.uIcc_of_le (by norm_num : (46 / 50 : ℝ) ≤ 1)] at ht
    apply abs_of_nonneg; simp only [dualQuartic50]
    have a1 : 0 ≤ t - 7 / 50 := by linarith [ht.1]
    have a2 : 0 ≤ t - 22 / 50 := by linarith [ht.1]
    have a3 : 0 ≤ t - 36 / 50 := by linarith [ht.1]
    have a4 : 0 ≤ t - 46 / 50 := by linarith [ht.1]
    positivity
  rw [h1, h2, h3, h4, h5, hP, hP, hP, hP, hP]
  simp only [P]; norm_num

private lemma dual_quartic_ae_lower_bound (u : ℝ → ℝ) (M : ℝ)
    (hu : IntervalIntegrable u MeasureTheory.volume 0 1)
    (hm0 : (∫ t in (0 : ℝ)..1, u t) = 0)
    (hm1 : (∫ t in (0 : ℝ)..1, t * u t) = 1)
    (hm2 : (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0)
    (hm3 : (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0)
    (hm4 : (∫ t in (0 : ℝ)..1, t ^ 4 * u t) = 0)
    (hbound : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), |u t| ≤ M) :
    12130400 / 119221 ≤ M := by
  have hint_k : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ => t ^ k * u t) MeasureTheory.volume 0 1 := by
    intro k
    exact hu.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hpair : (∫ t in (0 : ℝ)..1, dualQuartic50 t * u t) = -(15163 / 31250 : ℝ) := by
    have heq : (fun t : ℝ => dualQuartic50 t * u t) =
        fun t => (1 : ℝ) * (t ^ 4 * u t) + (-(111 / 50 : ℝ)) * (t ^ 3 * u t) +
          (1047 / 625 : ℝ) * (t ^ 2 * u t) + (-(15163 / 31250 : ℝ)) * (t * u t) +
          (15939 / 390625 : ℝ) * u t := by
      ext t; simp only [dualQuartic50]; ring
    rw [heq]
    have h4 := (hint_k 4).const_mul (1 : ℝ)
    have h3 := (hint_k 3).const_mul (-(111 / 50 : ℝ))
    have h2 := (hint_k 2).const_mul (1047 / 625 : ℝ)
    have h1 : IntervalIntegrable (fun t : ℝ => (-(15163 / 31250 : ℝ)) * (t * u t))
        MeasureTheory.volume 0 1 := by
      simpa [pow_one] using (hint_k 1).const_mul (-(15163 / 31250 : ℝ))
    have h0 := hu.const_mul (15939 / 390625 : ℝ)
    rw [intervalIntegral.integral_add (((h4.add h3).add h2).add h1) h0,
      intervalIntegral.integral_add ((h4.add h3).add h2) h1,
      intervalIntegral.integral_add (h4.add h3) h2,
      intervalIntegral.integral_add h4 h3]
    simp only [intervalIntegral.integral_const_mul, hm0, hm1, hm2, hm3, hm4]
    norm_num
  have hpu : IntervalIntegrable (fun t => dualQuartic50 t * u t) MeasureTheory.volume 0 1 :=
    hu.continuousOn_mul (Continuous.continuousOn (by unfold dualQuartic50; fun_prop))
  have hp_abs : IntervalIntegrable (fun t => |dualQuartic50 t|) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by unfold dualQuartic50; fun_prop) 0 1).abs
  have hineq : |∫ t in (0 : ℝ)..1, dualQuartic50 t * u t| ≤
      M * ∫ t in (0 : ℝ)..1, |dualQuartic50 t| := by
    calc |∫ t in (0 : ℝ)..1, dualQuartic50 t * u t|
        ≤ ∫ t in (0 : ℝ)..1, |dualQuartic50 t * u t| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, M * |dualQuartic50 t| := by
          apply intervalIntegral.integral_mono_ae_restrict (by norm_num) hpu.abs (hp_abs.const_mul M)
          filter_upwards [hbound] with t ht
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = M * ∫ t in (0 : ℝ)..1, |dualQuartic50 t| := intervalIntegral.integral_const_mul _ _
  rw [hpair, dualQuartic50_l1_exact] at hineq
  norm_num at hineq
  linarith

private lemma repairSplineU50_moments_and_bound :
    (∀ k : ℕ, k < 5 →
      (∫ t in (0 : ℝ)..1, t ^ k * repairSplineU50 t) = if k = 1 then 1 else 0) ∧
    (∀ t : ℝ, |repairSplineU50 t| ≤ 1687825 / 15939) ∧
    (1687825 / 15939 : ℝ) < 1059 / 10 := by
  have hpiece_int : ∀ (a b c : ℝ) (k : ℕ), a ≤ b →
      (∀ t ∈ Set.Ioo a b, repairSplineU50 t = c) →
      IntervalIntegrable (fun t : ℝ => t ^ k * repairSplineU50 t) MeasureTheory.volume a b ∧
        (∫ t in a..b, t ^ k * repairSplineU50 t) =
          c * ((b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1)) := by
    intro a b c k hab hconst
    have hEq : Set.EqOn (fun t : ℝ => t ^ k * repairSplineU50 t) (fun t : ℝ => c * t ^ k) (Set.Ioo a b) := by
      intro t ht; dsimp only; rw [hconst t ht]; ring
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc a b →
        t ^ k * repairSplineU50 t = c * t ^ k := by
      have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ b :=
        MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
      filter_upwards [hne] with t htb ht
      rw [Set.uIoc_of_le hab] at ht
      exact hEq ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hc_int : IntervalIntegrable (fun t : ℝ => c * t ^ k) MeasureTheory.volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine ⟨hc_int.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (hae.mono fun t ht hmem => (ht hmem).symm)), ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
      poly_monomial_integral]
  refine ⟨?_, ?_, by norm_num⟩
  · intro k hk
    obtain ⟨hi1, he1⟩ := hpiece_int 0 (7 / 50) (-(1687825 / 15939)) k (by norm_num) (by
      intro t ht; simp [repairSplineU50, ht.2])
    obtain ⟨hi2, he2⟩ := hpiece_int (7 / 50) (22 / 50) (406745475 / 4101383) k (by norm_num) (by
      intro t ht; have h1 : ¬ t < 7 / 50 := not_lt.mpr ht.1.le
      simp [repairSplineU50, h1, ht.2])
    obtain ⟨hi3, he3⟩ := hpiece_int (22 / 50) (36 / 50) (-(65156968475 / 657712692)) k (by norm_num) (by
      intro t ht; have h1 : ¬ t < 7 / 50 := by linarith [ht.1]
      have h2 : ¬ t < 22 / 50 := not_lt.mpr ht.1.le
      simp [repairSplineU50, h1, h2, ht.2])
    obtain ⟨hi4, he4⟩ := hpiece_int (36 / 50) (46 / 50) (2268896725 / 22679748) k (by norm_num) (by
      intro t ht; have h1 : ¬ t < 7 / 50 := by linarith [ht.1]
      have h2 : ¬ t < 22 / 50 := by linarith [ht.1]
      have h3 : ¬ t < 36 / 50 := not_lt.mpr ht.1.le
      simp [repairSplineU50, h1, h2, h3, ht.2])
    obtain ⟨hi5, he5⟩ := hpiece_int (46 / 50) 1 (-(379075 / 4214)) k (by norm_num) (by
      intro t ht; have h1 : ¬ t < 7 / 50 := by linarith [ht.1]
      have h2 : ¬ t < 22 / 50 := by linarith [ht.1]
      have h3 : ¬ t < 36 / 50 := by linarith [ht.1]
      have h4 : ¬ t < 46 / 50 := not_lt.mpr ht.1.le
      simp [repairSplineU50, h1, h2, h3, h4])
    have hi45 := hi4.trans hi5
    have hi35 := hi3.trans hi45
    have hi25 := hi2.trans hi35
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi25,
      ← intervalIntegral.integral_add_adjacent_intervals hi2 hi35,
      ← intervalIntegral.integral_add_adjacent_intervals hi3 hi45,
      ← intervalIntegral.integral_add_adjacent_intervals hi4 hi5,
      he1, he2, he3, he4, he5]
    interval_cases k <;> norm_num
  · intro t
    unfold repairSplineU50
    split_ifs <;> norm_num

/-- Zero-extended fourth derivative of the 5-piece compact repair spline (`repairSplineU50` on
`[0, 1]` and `0` outside `[0, 1]`). -/
noncomputable def repairSpline50UExt (t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ 1 then repairSplineU50 t else 0

/-- Integrated `C^3` repair spline third derivative `r'''(t) = ∫_0^t u_ext(s) ds` on `ℝ`
(supported on `[0, 1]` when restricted to the half-line `[0, ∞)`). -/
noncomputable def repairSpline50R3 (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, repairSpline50UExt s

/-- Integrated `C^3` repair spline second derivative `r''(t) = 1 + ∫_0^t r'''(s) ds` on `ℝ`
(its restriction to `[0, ∞)` is supported on `[0, 1]`; for `t < 0`, `r''(t) = 1`). -/
noncomputable def repairSpline50R2 (t : ℝ) : ℝ :=
  1 + ∫ s in (0 : ℝ)..t, repairSpline50R3 s

/-- Integrated `C^3` repair spline first derivative `r'(t) = ∫_0^t r''(s) ds` on `ℝ`
(its restriction to `[0, ∞)` is supported on `[0, 1]`; for `t < 0`, `r'(t) = t`). -/
noncomputable def repairSpline50R1 (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, repairSpline50R2 s

/-- Integrated `C^3` zero-integral `j = 2` repair spline `r(t) = ∫_0^t r'(s) ds` on `ℝ`,
matching `r(0)=r'(0)=r'''(0)=0, r''(0)=1`, vanishing identically with all derivatives on `[1, ∞)`
(so its restriction to `[0, ∞)` is compactly supported in `[0, 1]`, while on `t < 0` it equals
`t^2 / 2`), and having `∫_0^1 r(t) dt = 0`. -/
noncomputable def repairSpline50R (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, repairSpline50R1 s

/-- Exact unitriangular 4-fold integration-by-parts equivalence (`↔`) for ANY `C^3` profile
`(r, r1, r2, r3)` on `[0, 1]` with absolutely continuous third derivative `r3 t = r3 0 + ∫_0^t u`
and `IntervalIntegrable u` on `[0, 1]`. -/
private lemma four_fold_ibp_zero_integral_moments_iff
    (r r1 r2 r3 u : ℝ → ℝ)
    (hr1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r (r1 t) t)
    (hr2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r1 (r2 t) t)
    (hr3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt r2 (r3 t) t)
    (hr3_ac : ∀ t ∈ Set.Icc (0 : ℝ) 1, r3 t = r3 0 + ∫ s in (0 : ℝ)..t, u s)
    (hu : IntervalIntegrable u MeasureTheory.volume 0 1)
    (h00 : r 0 = 0) (h01 : r1 0 = 0) (h02 : r2 0 = 1) (h03 : r3 0 = 0) :
    (r 1 = 0 ∧ r1 1 = 0 ∧ r2 1 = 0 ∧ r3 1 = 0 ∧ (∫ t in (0 : ℝ)..1, r t) = 0) ↔
    ((∫ t in (0 : ℝ)..1, u t) = 0 ∧
     (∫ t in (0 : ℝ)..1, t * u t) = 1 ∧
     (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0 ∧
     (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0 ∧
     (∫ t in (0 : ℝ)..1, t ^ 4 * u t) = 0) := by
  have hr3_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, r3 t = ∫ s in (0 : ℝ)..t, u s := by
    intro t ht; rw [hr3_ac t ht, h03, zero_add]
  have hr3_cont : ContinuousOn r3 (Set.Icc (0 : ℝ) 1) := by
    have hIntOn : MeasureTheory.IntegrableOn u (Set.uIcc (0 : ℝ) 1) MeasureTheory.volume := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hu
    have hprim : ContinuousOn (fun x => ∫ s in (0 : ℝ)..x, u s) (Set.Icc (0 : ℝ) 1) := by
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        intervalIntegral.continuousOn_primitive_interval hIntOn
    exact hprim.congr hr3_eq
  have hr_cont : ContinuousOn r (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hr1 t ht).continuousAt.continuousWithinAt
  have hr_int : IntervalIntegrable r MeasureTheory.volume 0 1 :=
    hr_cont.intervalIntegrable_of_Icc (by norm_num)
  have hm0 : (∫ t in (0 : ℝ)..1, u t) = r3 1 := (hr3_eq 1 ⟨by norm_num, le_rfl⟩).symm
  have h1_ibp : (∫ t in (0 : ℝ)..1, t * u t) = r3 1 - (r2 1 - 1) := by
    have hibp := integral_mul_primitive_eq (fun t => t) (fun _ => 1) u 0 1 (by norm_num)
      (fun t _ => hasDerivAt_id' t) continuousOn_const hu
    have hlhs : (∫ t in (0 : ℝ)..1, (1 : ℝ) * ∫ s in (0 : ℝ)..t, u s) = ∫ t in (0 : ℝ)..1, r3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; dsimp only
      rw [one_mul, hr3_eq t ht]
    have hftc : (∫ t in (0 : ℝ)..1, r3 t) = r2 1 - r2 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hr3 t (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht))
        (hr3_cont.intervalIntegrable_of_Icc (by norm_num))
    rw [hlhs, hftc, h02, one_mul, hm0] at hibp
    linarith
  have h2_ibp : (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = r3 1 - 2 * r2 1 + 2 * r1 1 := by
    have hibp := integral_mul_primitive_eq (fun t => t ^ 2) (fun t => 2 * t) u 0 1 (by norm_num)
      (fun t _ => (hasDerivAt_pow 2 t).congr_deriv (by ring))
      (continuousOn_const.mul continuousOn_id) hu
    have hlhs : (∫ t in (0 : ℝ)..1, 2 * t * ∫ s in (0 : ℝ)..t, u s) = ∫ t in (0 : ℝ)..1, 2 * t * r3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; dsimp only
      rw [hr3_eq t ht]
    let G : ℝ → ℝ := fun t => 2 * t * r2 t - 2 * r1 t
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (2 * t * r3 t) t := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ((((hasDerivAt_id' t).const_mul 2).mul (hr3 t ht)).sub ((hr2 t ht).const_mul 2)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (((continuousOn_const.mul continuousOn_id).mul hr3_cont).intervalIntegrable_of_Icc (by norm_num))
    simp only [G, zero_mul, h01, mul_zero, sub_zero] at hftc
    rw [hlhs, hftc, one_pow, one_mul, hm0] at hibp
    linarith
  have h3_ibp : (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = r3 1 - 3 * r2 1 + 6 * r1 1 - 6 * r 1 := by
    have hibp := integral_mul_primitive_eq (fun t => t ^ 3) (fun t => 3 * t ^ 2) u 0 1 (by norm_num)
      (fun t _ => (hasDerivAt_pow 3 t).congr_deriv (by ring))
      (continuousOn_const.mul (continuousOn_id.pow 2)) hu
    have hlhs : (∫ t in (0 : ℝ)..1, 3 * t ^ 2 * ∫ s in (0 : ℝ)..t, u s) =
        ∫ t in (0 : ℝ)..1, 3 * t ^ 2 * r3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; dsimp only
      rw [hr3_eq t ht]
    let G : ℝ → ℝ := fun t => 3 * t ^ 2 * r2 t - 6 * t * r1 t + 6 * r t
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (3 * t ^ 2 * r3 t) t := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact (((((hasDerivAt_pow 2 t).const_mul 3).mul (hr3 t ht)).sub
        (((hasDerivAt_id' t).const_mul 6).mul (hr2 t ht))).add
        ((hr1 t ht).const_mul 6)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (((continuousOn_const.mul (continuousOn_id.pow 2)).mul hr3_cont).intervalIntegrable_of_Icc (by norm_num))
    simp only [G, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, h00, sub_zero, add_zero] at hftc
    rw [hlhs, hftc, one_pow, one_mul, hm0] at hibp
    linarith
  have h4_ibp : (∫ t in (0 : ℝ)..1, t ^ 4 * u t) =
      r3 1 - 4 * r2 1 + 12 * r1 1 - 24 * r 1 + 24 * (∫ t in (0 : ℝ)..1, r t) := by
    have hibp := integral_mul_primitive_eq (fun t => t ^ 4) (fun t => 4 * t ^ 3) u 0 1 (by norm_num)
      (fun t _ => (hasDerivAt_pow 4 t).congr_deriv (by ring))
      (continuousOn_const.mul (continuousOn_id.pow 3)) hu
    have hlhs : (∫ t in (0 : ℝ)..1, 4 * t ^ 3 * ∫ s in (0 : ℝ)..t, u s) =
        ∫ t in (0 : ℝ)..1, 4 * t ^ 3 * r3 t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; dsimp only
      rw [hr3_eq t ht]
    let G : ℝ → ℝ := fun t => 4 * t ^ 3 * r2 t - 12 * t ^ 2 * r1 t + 24 * t * r t
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (4 * t ^ 3 * r3 t + 24 * r t) t := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact (((((hasDerivAt_pow 3 t).const_mul 4).mul (hr3 t ht)).sub
        (((hasDerivAt_pow 2 t).const_mul 12).mul (hr2 t ht))).add
        (((hasDerivAt_id' t).const_mul 24).mul (hr1 t ht))).congr_deriv (by ring)
    have hint3 : IntervalIntegrable (fun t : ℝ => 4 * t ^ 3 * r3 t) MeasureTheory.volume 0 1 :=
      ((continuousOn_const.mul (continuousOn_id.pow 3)).mul hr3_cont).intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hint3.add (hr_int.const_mul 24))
    rw [intervalIntegral.integral_add hint3 (hr_int.const_mul 24), intervalIntegral.integral_const_mul] at hftc
    simp only [G, one_pow, mul_one, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, sub_zero, add_zero] at hftc
    rw [hlhs, one_pow, one_mul, hm0] at hibp
    linarith
  constructor
  · rintro ⟨h10, h11, h12, h13, hint0⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hi0, hi1, hi2, hi3, hi4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit `C^3` repair profile theorem for `repairSpline50R` (compactly supported in `[0, 1]`
when restricted to the nonnegative half-line `[0, ∞)`): integrating `repairSpline50UExt` four times
yields a globally `C^3` profile on `ℝ` whose third derivative is globally `1687825 / 15939`-Lipschitz
with weak derivative `repairSplineU50` on `[0, 1]`, satisfying all 8 endpoint conditions,
`∫_0^1 r = 0`, and vanishing identically with all three derivatives on `[1, ∞)`. -/
private lemma repairSpline50_compact_profile :
    (∀ t : ℝ, HasDerivAt repairSpline50R (repairSpline50R1 t) t ∧
      HasDerivAt repairSpline50R1 (repairSpline50R2 t) t ∧
      HasDerivAt repairSpline50R2 (repairSpline50R3 t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, repairSpline50R3 t = ∫ s in (0 : ℝ)..t, repairSplineU50 s) ∧
    (∀ a b : ℝ, a ≤ b → |repairSpline50R3 b - repairSpline50R3 a| ≤ (1687825 / 15939) * (b - a)) ∧
    (repairSpline50R 0 = 0 ∧ repairSpline50R1 0 = 0 ∧ repairSpline50R2 0 = 1 ∧ repairSpline50R3 0 = 0) ∧
    (∀ t : ℝ, 1 ≤ t →
      repairSpline50R t = 0 ∧ repairSpline50R1 t = 0 ∧ repairSpline50R2 t = 0 ∧ repairSpline50R3 t = 0) ∧
    (∫ t in (0 : ℝ)..1, repairSpline50R t) = 0 := by
  have hu_bound : ∀ t : ℝ, |repairSpline50UExt t| ≤ 1687825 / 15939 := by
    intro t
    unfold repairSpline50UExt
    split_ifs
    · exact repairSplineU50_moments_and_bound.2.1 t
    · norm_num
  have hu50_meas : Measurable repairSplineU50 := by
    unfold repairSplineU50
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have huExt_meas : Measurable repairSpline50UExt := by
    have hset : MeasurableSet {t : ℝ | 0 ≤ t ∧ t ≤ 1} := measurableSet_Icc
    exact Measurable.ite hset hu50_meas measurable_const
  have huExt_int : ∀ a b : ℝ, IntervalIntegrable repairSpline50UExt MeasureTheory.volume a b := by
    intro a b
    have h1 : MeasureTheory.IntegrableOn repairSpline50UExt (Set.Ioc a b) MeasureTheory.volume := by
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (C := (1687825 / 15939 : ℝ)) (by simp))
        huExt_meas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      exact hu_bound t
    have h2 : MeasureTheory.IntegrableOn repairSpline50UExt (Set.Ioc b a) MeasureTheory.volume := by
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (C := (1687825 / 15939 : ℝ)) (by simp))
        huExt_meas.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs]
      exact hu_bound t
    exact ⟨h1, h2⟩
  have hR3_lip : ∀ a b : ℝ, a ≤ b →
      |repairSpline50R3 b - repairSpline50R3 a| ≤ (1687825 / 15939) * (b - a) := by
    intro a b hab
    have hsub : repairSpline50R3 b - repairSpline50R3 a = ∫ s in a..b, repairSpline50UExt s := by
      unfold repairSpline50R3
      have h := intervalIntegral.integral_add_adjacent_intervals (huExt_int 0 a) (huExt_int a b)
      linarith
    rw [hsub]
    calc |∫ s in a..b, repairSpline50UExt s|
        ≤ ∫ s in a..b, |repairSpline50UExt s| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _ in a..b, (1687825 / 15939 : ℝ) :=
          intervalIntegral.integral_mono_on hab (huExt_int a b).abs intervalIntegrable_const
            (fun s _ => hu_bound s)
      _ = (1687825 / 15939) * (b - a) := by rw [intervalIntegral.integral_const]; simp [mul_comm]
  have hR3_cont : Continuous repairSpline50R3 := by
    refine Metric.continuous_iff.mpr ?_
    intro x eps heps
    refine ⟨eps / (1687825 / 15939 + 1), by positivity, ?_⟩
    intro y hy
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · have h1 := hR3_lip x y hxy
      have h2 : y - x < eps / (1687825 / 15939 + 1) := by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hy
      have h3 : (1687825 / 15939) * (y - x) < eps := by
        have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1687825 / 15939 + 1)).mp h2
        nlinarith
      linarith
    · have h1 := hR3_lip y x hyx
      rw [abs_sub_comm] at h1
      have h2 : x - y < eps / (1687825 / 15939 + 1) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hy; exact hy
      have h3 : (1687825 / 15939) * (x - y) < eps := by
        have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 1687825 / 15939 + 1)).mp h2
        nlinarith
      linarith
  have hR2_deriv : ∀ t : ℝ, HasDerivAt repairSpline50R2 (repairSpline50R3 t) t := by
    intro t
    have h := intervalIntegral.integral_hasDerivAt_right (hR3_cont.intervalIntegrable 0 t)
      (hR3_cont.stronglyMeasurableAtFilter _ _) hR3_cont.continuousAt
    exact (h.const_add 1).congr_deriv (by ring)
  have hR2_cont : Continuous repairSpline50R2 :=
    continuous_iff_continuousAt.mpr (fun t => (hR2_deriv t).continuousAt)
  have hR1_deriv : ∀ t : ℝ, HasDerivAt repairSpline50R1 (repairSpline50R2 t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right (hR2_cont.intervalIntegrable 0 t)
      (hR2_cont.stronglyMeasurableAtFilter _ _) hR2_cont.continuousAt
  have hR1_cont : Continuous repairSpline50R1 :=
    continuous_iff_continuousAt.mpr (fun t => (hR1_deriv t).continuousAt)
  have hR_deriv : ∀ t : ℝ, HasDerivAt repairSpline50R (repairSpline50R1 t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right (hR1_cont.intervalIntegrable 0 t)
      (hR1_cont.stronglyMeasurableAtFilter _ _) hR1_cont.continuousAt
  have hR3_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, repairSpline50R3 t = ∫ s in (0 : ℝ)..t, repairSplineU50 s := by
    intro t ht
    unfold repairSpline50R3
    apply intervalIntegral.integral_congr
    intro s hs; rw [Set.uIcc_of_le ht.1] at hs
    have hs1 : 0 ≤ s ∧ s ≤ 1 := ⟨hs.1, hs.2.trans ht.2⟩
    simp [repairSpline50UExt, hs1]
  have h0 : repairSpline50R 0 = 0 ∧ repairSpline50R1 0 = 0 ∧
      repairSpline50R2 0 = 1 ∧ repairSpline50R3 0 = 0 := by
    simp [repairSpline50R, repairSpline50R1, repairSpline50R2, repairSpline50R3]
  have hu50_int : IntervalIntegrable repairSplineU50 MeasureTheory.volume 0 1 := by
    refine (huExt_int 0 1).congr ?_
    intro s hs; rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    simp [repairSpline50UExt, hs.1.le, hs.2]
  have hm := repairSplineU50_moments_and_bound.1
  have h1_and_int :
      repairSpline50R 1 = 0 ∧ repairSpline50R1 1 = 0 ∧ repairSpline50R2 1 = 0 ∧
      repairSpline50R3 1 = 0 ∧ (∫ t in (0 : ℝ)..1, repairSpline50R t) = 0 := by
    refine (four_fold_ibp_zero_integral_moments_iff repairSpline50R repairSpline50R1
      repairSpline50R2 repairSpline50R3 repairSplineU50
      (fun t _ => hR_deriv t) (fun t _ => hR1_deriv t) (fun t _ => hR2_deriv t)
      (fun t ht => by rw [h0.2.2.2, zero_add]; exact hR3_on t ht)
      hu50_int h0.1 h0.2.1 h0.2.2.1 h0.2.2.2).mpr ?_
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hm 0 (by norm_num)
    · simpa using hm 1 (by norm_num)
    · simpa using hm 2 (by norm_num)
    · simpa using hm 3 (by norm_num)
    · simpa using hm 4 (by norm_num)
  have hvanish : ∀ t : ℝ, 1 ≤ t →
      repairSpline50R t = 0 ∧ repairSpline50R1 t = 0 ∧
      repairSpline50R2 t = 0 ∧ repairSpline50R3 t = 0 := by
    have hR3_van : ∀ t : ℝ, 1 ≤ t → repairSpline50R3 t = 0 := by
      intro t ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (huExt_int 0 1) (huExt_int 1 t)
      have htail : (∫ s in (1 : ℝ)..t, repairSpline50UExt s) = 0 := by
        have : (∫ s in (1 : ℝ)..t, repairSpline50UExt s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with s hs
          rw [Set.uIoc_of_le ht] at hs
          have hgt : ¬ (0 ≤ s ∧ s ≤ 1) := by intro h; linarith [hs.1, h.2]
          simp [repairSpline50UExt, hgt]
        rw [this, intervalIntegral.integral_zero]
      unfold repairSpline50R3 at *
      linarith [h1_and_int.2.2.2.1]
    have hR2_van : ∀ t : ℝ, 1 ≤ t → repairSpline50R2 t = 0 := by
      intro t ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hR3_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hR3_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
      have htail : (∫ s in (1 : ℝ)..t, repairSpline50R3 s) = 0 := by
        have : (∫ s in (1 : ℝ)..t, repairSpline50R3 s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs; rw [Set.uIcc_of_le ht] at hs; exact hR3_van s hs.1
        rw [this, intervalIntegral.integral_zero]
      unfold repairSpline50R2 at *
      linarith [h1_and_int.2.2.1]
    have hR1_van : ∀ t : ℝ, 1 ≤ t → repairSpline50R1 t = 0 := by
      intro t ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hR2_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hR2_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
      have htail : (∫ s in (1 : ℝ)..t, repairSpline50R2 s) = 0 := by
        have : (∫ s in (1 : ℝ)..t, repairSpline50R2 s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs; rw [Set.uIcc_of_le ht] at hs; exact hR2_van s hs.1
        rw [this, intervalIntegral.integral_zero]
      unfold repairSpline50R1 at *
      linarith [h1_and_int.2.1]
    have hR_van : ∀ t : ℝ, 1 ≤ t → repairSpline50R t = 0 := by
      intro t ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hR1_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hR1_cont.intervalIntegrable (μ := MeasureTheory.volume) 1 t)
      have htail : (∫ s in (1 : ℝ)..t, repairSpline50R1 s) = 0 := by
        have : (∫ s in (1 : ℝ)..t, repairSpline50R1 s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs; rw [Set.uIcc_of_le ht] at hs; exact hR1_van s hs.1
        rw [this, intervalIntegral.integral_zero]
      unfold repairSpline50R at *
      linarith [h1_and_int.1]
    intro t ht
    exact ⟨hR_van t ht, hR1_van t ht, hR2_van t ht, hR3_van t ht⟩
  exact ⟨fun t => ⟨hR_deriv t, hR1_deriv t, hR2_deriv t⟩, hR3_on, hR3_lip, h0, hvanish, h1_and_int.2.2.2.2⟩

/-- **Main Theorem**:
1. True `W^{4,inf}` / AC-`r3` four-fold integration-by-parts equivalence (`↔`) between the right-endpoint
   vanishing + zero-integral conditions and the five moments `∫_0^1 t^k u(t) dt = δ_{k, 1}`.
2. Exact degree-8 polynomial competitor (`uPolyZeroInt`) achieving all five moments with `|u(0)| = 300`.
3. Universal almost-everywhere `L^inf` quartic dual lower bound `M ≥ 12130400 / 119221 > 101.74`.
4. Explicit `C^3` zero-integral `j = 2` repair profile
   `(repairSpline50R, repairSpline50R1, repairSpline50R2, repairSpline50R3)` on `ℝ` (whose
   restriction to `[0, ∞)` is compactly supported in `[0, 1]`, while on `t < 0` it integrates to
   `t^2 / 2`) constructed directly from the 5-piece piecewise-constant fourth derivative
   `repairSplineU50`, verifying full `C^3` derivatives everywhere on `ℝ`, all 8 endpoint conditions,
   `∫_0^1 r = 0`, exact vanishing on `[1, ∞)`, global `1687825 / 15939`-Lipschitz third derivative,
   and `||repairSplineU50||_∞ ≤ 1687825 / 15939 < 105.9 < 120` (comparison to the non-zero-integral
   `120` polynomial repair and its `+7920 |b| delta^3` global compensating bump is an external
   context note). -/
theorem zero_integral_j2_repair_spline_and_ae_quartic_dual_lower_bound :
    (∀ (r r1 r2 r3 u : ℝ → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt r (r1 t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt r1 (r2 t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt r2 (r3 t) (Set.Icc (0 : ℝ) 1) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, r3 t = r3 0 + ∫ s in (0 : ℝ)..t, u s) →
      IntervalIntegrable u MeasureTheory.volume 0 1 →
      r 0 = 0 → r1 0 = 0 → r2 0 = 1 → r3 0 = 0 →
      ((r 1 = 0 ∧ r1 1 = 0 ∧ r2 1 = 0 ∧ r3 1 = 0 ∧ (∫ t in (0 : ℝ)..1, r t) = 0) ↔
       ((∫ t in (0 : ℝ)..1, u t) = 0 ∧ (∫ t in (0 : ℝ)..1, t * u t) = 1 ∧
        (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0 ∧ (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0 ∧
        (∫ t in (0 : ℝ)..1, t ^ 4 * u t) = 0))) ∧
    ((∫ t in (0 : ℝ)..1, uPolyZeroInt t) = 0 ∧
      (∫ t in (0 : ℝ)..1, t * uPolyZeroInt t) = 1 ∧
      (∫ t in (0 : ℝ)..1, t ^ 2 * uPolyZeroInt t) = 0 ∧
      (∫ t in (0 : ℝ)..1, t ^ 3 * uPolyZeroInt t) = 0 ∧
      (∫ t in (0 : ℝ)..1, t ^ 4 * uPolyZeroInt t) = 0 ∧
      |uPolyZeroInt 0| = 300) ∧
    (∀ (u : ℝ → ℝ) (M : ℝ),
      IntervalIntegrable u MeasureTheory.volume 0 1 →
      (∫ t in (0 : ℝ)..1, u t) = 0 → (∫ t in (0 : ℝ)..1, t * u t) = 1 →
      (∫ t in (0 : ℝ)..1, t ^ 2 * u t) = 0 → (∫ t in (0 : ℝ)..1, t ^ 3 * u t) = 0 →
      (∫ t in (0 : ℝ)..1, t ^ 4 * u t) = 0 →
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), |u t| ≤ M) →
      (10174 / 100 : ℝ) < 12130400 / 119221 ∧ 12130400 / 119221 ≤ M) ∧
    ((∀ k : ℕ, k < 5 →
        (∫ t in (0 : ℝ)..1, t ^ k * repairSplineU50 t) = if k = 1 then 1 else 0) ∧
      (∀ t : ℝ, |repairSplineU50 t| ≤ 1687825 / 15939) ∧
      (1687825 / 15939 : ℝ) < 1059 / 10 ∧ (1059 / 10 : ℝ) < 120 ∧
      (∀ t : ℝ, HasDerivAt repairSpline50R (repairSpline50R1 t) t ∧
        HasDerivAt repairSpline50R1 (repairSpline50R2 t) t ∧
        HasDerivAt repairSpline50R2 (repairSpline50R3 t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, repairSpline50R3 t = ∫ s in (0 : ℝ)..t, repairSplineU50 s) ∧
      (∀ a b : ℝ, a ≤ b → |repairSpline50R3 b - repairSpline50R3 a| ≤ (1687825 / 15939) * (b - a)) ∧
      (repairSpline50R 0 = 0 ∧ repairSpline50R1 0 = 0 ∧ repairSpline50R2 0 = 1 ∧ repairSpline50R3 0 = 0) ∧
      (∀ t : ℝ, 1 ≤ t →
        repairSpline50R t = 0 ∧ repairSpline50R1 t = 0 ∧ repairSpline50R2 t = 0 ∧ repairSpline50R3 t = 0) ∧
      (∫ t in (0 : ℝ)..1, repairSpline50R t) = 0) := by
  refine ⟨?_, uPolyZeroInt_moments, ?_, ?_⟩
  · intro r r1 r2 r3 u hr1 hr2 hr3 hr3_ac hu h00 h01 h02 h03
    obtain ⟨g, g1, g2, g3, hg1, hg2, hg3, hagree⟩ :=
      extend_W4_from_Icc (by norm_num : (0 : ℝ) ≤ 1) r r1 r2 r3 u hr1 hr2 hr3 hr3_ac hu
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hg3_ac : ∀ t ∈ Set.Icc (0 : ℝ) 1, g3 t = g3 0 + ∫ s in (0 : ℝ)..t, u s := by
      intro t ht
      rw [(hagree t ht).2.2.2, (hagree 0 h0I).2.2.2]
      exact hr3_ac t ht
    have hiff := four_fold_ibp_zero_integral_moments_iff g g1 g2 g3 u
      (fun t _ => hg1 t) (fun t _ => hg2 t) (fun t _ => hg3 t) hg3_ac hu
      (by rw [(hagree 0 h0I).1, h00]) (by rw [(hagree 0 h0I).2.1, h01])
      (by rw [(hagree 0 h0I).2.2.1, h02]) (by rw [(hagree 0 h0I).2.2.2, h03])
    have hint_eq : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..1, r t :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact (hagree t ht).1)
    rw [(hagree 1 h1I).1, (hagree 1 h1I).2.1, (hagree 1 h1I).2.2.1, (hagree 1 h1I).2.2.2, hint_eq] at hiff
    exact hiff
  · intro u M hu h0 h1 h2 h3 h4 hbd
    exact ⟨by norm_num, dual_quartic_ae_lower_bound u M hu h0 h1 h2 h3 h4 hbd⟩
  · obtain ⟨hm, hb, hlt⟩ := repairSplineU50_moments_and_bound
    obtain ⟨hd, hr3, hlip, h0, hvan, hint⟩ := repairSpline50_compact_profile
    exact ⟨hm, hb, hlt, by norm_num, hd, hr3, hlip, h0, hvan, hint⟩

end GyroscopicKypPeanoSplineFrontiers
end Mhd
