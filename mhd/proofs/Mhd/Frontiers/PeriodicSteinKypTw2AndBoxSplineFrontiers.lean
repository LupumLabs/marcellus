import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mhd.Frontiers.GyroscopicKypPeanoSplineFrontiers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# and Frontier Mechanized Theorems

Machine-checked real-algebraic and matrix-analytic theorems covering and four
in-house frontier breakthroughs with zero `sorry` and zero
external axioms:

1. **Section 1**:
   - Pointwise skew-symmetry identity for the cross-product multiplication matrix `[B]_x`
     (algebraic basis for formal skew-symmetry of `H_B = C X_B C` and symmetry of `A_B = i C X_B C`).
   - Exact multiplicative-distance nonexpansion of the Stieltjes continued-fraction map
     `f_b(x) = 1 / (b + x)` (T1.6), conditional scalar boundary-flux lower bound
     `F >= 2 / 2025 > 0` under explicit bracket hypotheses on `m_*` and `P` (T1.7),
     and exact polynomial-damping Hilbert-Schmidt / parity-gap constants (T1.5, T1.5b).
2. **Section 2 (&)**:
   - Arithmetic certificate evaluating the Chebyshev recurrence `2 U_{m-1}(5)` (`2, 20, 198, 1960`)
     referenced in the baseline `track2_relative_fixed.cpp`.
   - `3 x 3` path-vs-triangle skew-drift conditioning separation: explicit
     matrices `W, J_3, S, A_K, M = W^T W` proving `-(A_K^T M + M A_K) = 2 M` and exact Rayleigh
     bounds `(2 - sqrt 3) ||v||^2 <= v^T M v <= (2 + sqrt 3) ||v||^2` (`kappa_2(M) = 7 + 4 sqrt 3 < 14`),
     while every Lyapunov-feasible symmetric `P` with `P_{02} = 0` obeys `(K^2 + 4)/16 < lam_max / lam_min`.
   - **(Relabeling-Invariant Treewidth-2 Total Feasibility Collapse in `d = 4`)**:
     For unimodular `W_4` (`det W_4 = -1`) and two-frequency `J_4 = diag(J_2, 2 J_2)`,
     `S_4 = W_4^{-1} J_4 W_4` admits the uniform `K_4` (treewidth-3) metric `M_4 = W_4^T W_4`
     satisfying `-(A_K^T M_4 + M_4 A_K) = 2 M_4` for all `K`, whereas by exact Frobenius
     orthogonality `<D, J_4 D - D J_4>_F = 0` and commutator coercivity
     `||J_4 D - D J_4||_F^2 >= ||D_perp||_F^2`, for EVERY `|K| >= 24` and EVERY pair `i != j`
     (hence EVERY treewidth-`<= 2` graph under ANY vertex relabeling), NO SPD metric with
     `P_{ij} = 0` can satisfy `||Q_D||_F^2 < 4 (tr D)^2` (total infeasibility).
3. **Section 3 (Track 3A)**:
   - Exact period-2, 3D transient-growth nonnormal cyclic Stein witness (`T_j = A_j / 6`,
     `P_j = N_j / 1320`, `R = U^T U`, row-0 Gershgorin margin `-1`), strict `I/3 < P_j < 16 I`
     Sylvester minors, rank-2 PSD dual surplus `140 V V^T` refuting every constant SPD metric `P`,
     and exact two-parameter periodic Stein solution `(S12)` on `1 - a^2 <= b < 1 + a^2`.
4. **Section 4 (Track 3B &)**:
   - Exact asymmetric-band KYP crossing `F_{7/5}(c, 4/3) = -(27/5)(c - 7/6)^2` (`rho_* = 7/5`)
     and scalar plateau `F_{342/65}(c, 576/407) = -(7326/845)(c - 19/12)^2` (`rho_0 = 342/65`).
   - Sharp storage anisotropy pinning (Theorem G2) and rank-1 boundary witness `Omega = 47/16`.
   - **(Universal All-Finite-`W > 0` Full `6 x 6` KYP Impossibility & Strict Positive Gap at
     `rho_* = 7/5` & Exact `875 / 27456` Leading Coefficient)**: For EVERY finite `W > 0`, there
     exists a strict positive margin `delta(W) > 0` such that for ALL `t <= 4/3 + delta(W)`
     (including `t <= 1`, ruled out directly on the full `6 x 6` block `gyroKypBlock6`, and
     `t in (1, 4/3 + delta(W)]`, ruled out via exact Schur equivalence and two overlapping coercive
     3-square SOS quadratic duals on `(0, 1]` and `[1/2, +oo)`), NO symmetric `C = [[c1, g], [g, c2]]`
     makes both `gyroKypBlock6 ... W ... t` and `gyroKypBlock6 ... ((7/5) W) ... t` PSD, establishing
     `v_W(7/5) >= 4/3 + delta(W) > 4/3` strictly for every finite `W > 0`. Moreover, directly from
     the `t`-dependent Schur KYP matrix `kypSchurAt`: every `t_2 in [0, 875 / 27456)` is infeasible
     for all sufficiently large `W`, and every `t_2 > 875 / 27456` is strictly feasible for all
     sufficiently large `W`; the conditional asymptotic Schur scalar bound forces `t_2 >= 875 / 27456`
     with equality iff both the slack vanishes and `x_2 = 0`.
5. **Section 5**:
   - Exact symbolic `4 x 4` physical descriptor determinant `det(M(r)) = d(r)`, exact imaginary-axis
     real/imaginary split, false-Hopf refutation of the mistranscribed prompt formula at
     `(6/5, 4, 1/2, 1, 1)` (`p_supplied(i) = 0` vs. physical `d(i) = 7/6 != 0`), all-`lambda`
     no-finite-Hopf exclusion across upstream/transonic/subcritical regimes, exact subcritical
     `(1, 3)` four-root IVT witness directly from `shockDescriptorD` (`384 d(r) = 7 r^4 + 94 r^3 + 26 r^2 - 104 r - 40`),
     and exact `s = 19/15` sonic cubic IVT proof of three distinct real roots with finite inertia `(1, 2)`
     for all `k, l, A > 0` and `0 < a < 1`.
6. **Section 6 (&)**:
   - Arithmetic constant certificate for `T2.3`/`T2.5` ratios (`6`, `69`, `25/108`) and
     quantified two-stage `(T2-G2)` bound: for `0 <= C_0 <= 150`, `0 <= C_2 <= 16/3`, and any
     `beta_h > 0` with `1 / beta_h^2 <= ((1 + C_2) C_0)^2 + C_2^2`, `beta_h^2 > 10^{-6}`.
   - **(Exact `gamma = 0` Uniform `beta_h >= 1/18` for Concrete Conforming `Q_4 / Q_2^{disc}`
     on the Identical 2-Cell Thin-Layer Cube)**: Explicit 1D conforming no-slip `Q_4` bubble
     (`b_0, b_1, b_2`), `Q_2` shifted-Legendre (`L_0, L_1, L_2`), continuous interface hat (`g_eps`),
     and cell-local 4-mode `z` basis functions (`thinLayerPhiL`, `thinLayerPhiR`) with antiderivative-verified
     exact matrix assembly (`Q_1, G_1, M_1, K_1, D_{1,nc}, M4_L, M4_R, K_4, G4_L, G4_R, D4_L, D4_R,
     D1Full`); concrete 189-DOF conforming no-slip piecewise-`Q_4` velocity space
     `ConformingTwoCellQ4` with explicit 3D tensor-product field reconstructions (`evalField`,
     `evalDiv`, `evalGradSq`), proved globally `C^0`-continuous across `z = eps`, pointwise zero
     on all 6 outer faces of `[0, 1]^3`, cellwise `HasDerivAt`-verified, and satisfying two-cell
     iterated integration-by-parts identities with exact interface trace cancellation against all
     `C^1(ℝ^3)` test functions, together with exact FTC Lebesgue `intervalIntegral` transfer theorems equating
     `physicalCubeIntegral` on `(0, 1)^3` to `twoCellL2Inner`, `conformingDivB`, and
     `conformingH1Inner`; an unconditional 3-component thick-cell `K_2` Fortin lift
     `conformingThickLift` proving `T2-L2`'s `C_2 <= 16/3` directly on `ConformingTwoCellQ4`
     (`C_2^2 <= 1900/81 < 256/9`); and unconditional end-to-end theorem
     `conforming_q4_q2_uniform_infsup_one_eighteenth` proving conformity, exact physical
     divergence pairing `int_Omega (div u) p = int_Omega q p`, `int_Omega |grad u|^2 <= (8522/27) int_Omega q^2`,
     and `(1/18) sqrt(int_Omega |grad u|^2) sqrt(int_Omega q^2) <= int_Omega (div u) q` uniformly
     for every `eps in (0, 1/2]` and every mean-zero `q in Q_2^{disc}` with zero external hypotheses.
7. **Section 7 (&)**:
   - Explicit polynomial definitions, `HasDerivAt` proofs, endpoint jets, exact antiderivative
     integrals for the `w_0`, `V`, and `U`, machine-checked `ContDiff R 3` global `C^3`
     regularity of the piecewise constant-extended glued ramps `boxVGlued` and `boxUGlued`,
     and the conditional scalar algebraic corollary deriving `(T3.11)` from `(T3.10)`.
   - **(Exact Rational `5 / 64` Non-Convexity Witness for Conducting-Box `flow2`)**:
     For `w_+ = 5 z + 5 z^2`, `w_- = 7 z - 5 z^2`, and midpoint `w_0 = 6 z = (w_+ + w_-)/2`,
     exact zero-negative-monomial two-cone barycentric proofs give `M_2(w_+) <= 625/64` and
     `M_2(w_-) <= 805/64` while `M_2(w_0) >= 45/4 = 720/64 > 715/64 = (625/64 + 805/64)/2`.
-/

namespace Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers

open Matrix

set_option autoImplicit false

noncomputable section

/-! ## Section 1: Hall Skew-Symmetry & Stieltjes Chain Bounds -/

/-- Exact pointwise cross-product skew-symmetry `u · (B × v) = -(B × u) · v`, underlying
T1.1's convention repair that `H_B = C X_B C` is formally skew-symmetric and
`A_B = i C X_B C` is symmetric. -/
theorem beltrami_hall_cross_skew (b1 b2 b3 u1 u2 u3 v1 v2 v3 : ℝ) :
    u1 * (b2 * v3 - b3 * v2) + u2 * (b3 * v1 - b1 * v3) + u3 * (b1 * v2 - b2 * v1) =
      -((b2 * u3 - b3 * u2) * v1 + (b3 * u1 - b1 * u3) * v2 + (b1 * u2 - b2 * u1) * v3) := by
  ring

/-- core lemma: for any `b ≥ 0`, `x, y > 0`, and `k ≥ 1`, the Stieltjes
continued-fraction map `f_b(x) = 1 / (b + x)` does not expand multiplicative relative distance. -/
theorem stieltjes_multiplicative_nonexpansion {b x y k : ℝ}
    (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y) (hk : 1 ≤ k)
    (hlo : x ≤ k * y) (hhi : y ≤ k * x) :
    (1 / (b + x)) ≤ k * (1 / (b + y)) ∧ (1 / (b + y)) ≤ k * (1 / (b + x)) := by
  have hbx : 0 < b + x := by linarith
  have hby : 0 < b + y := by linarith
  have h1 : b + y ≤ k * (b + x) := by nlinarith
  have h2 : b + x ≤ k * (b + y) := by nlinarith
  constructor
  · rw [div_le_iff₀ hbx]
    calc
      1 = (b + y) * (1 / (b + y)) := by field_simp
      _ ≤ (k * (b + x)) * (1 / (b + y)) := by
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k * (1 / (b + y)) * (b + x) := by ring
  · rw [div_le_iff₀ hby]
    calc
      1 = (b + x) * (1 / (b + x)) := by field_simp
      _ ≤ (k * (b + y)) * (1 / (b + x)) := by
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = k * (1 / (b + x)) * (b + y) := by ring

/-- Conditional scalar estimate used in the baseline Theorem T1.7: for any reals `m_star ≥ 2/5` and
`P ≥ 1/9`, `(m_star^2 / 2) * P^2 ≥ 2 / 2025`. The identification of this scalar product with the
limiting Green boundary flux and the resulting obstruction to self-adjoint extensions belong to the
separate analytic argument in the baseline T1.7. -/
theorem stieltjes_critical_flux_lower_bound {m_star P : ℝ}
    (hm : (2 : ℝ) / 5 ≤ m_star) (hP : (1 : ℝ) / 9 ≤ P) :
    (2 : ℝ) / 2025 ≤ m_star ^ 2 / 2 * P ^ 2 := by
  have hm2 : ((2 : ℝ) / 5) ^ 2 ≤ m_star ^ 2 := by nlinarith
  have hP2 : ((1 : ℝ) / 9) ^ 2 ≤ P ^ 2 := by nlinarith
  nlinarith

/-- Cor. T1.5 and Thm. T1.5b exact rational constants: uniform polynomial parity-gap
denominator `2 * 12^16 = 369768517790072832` and prescribed-extension Hilbert-Schmidt resolvent
bound `6912 * (18652240 / 2187) < 7680^2`. -/
theorem stieltjes_poly_damping_constants :
    (2 : ℕ) * 12 ^ 16 = 369768517790072832 ∧
      (6912 : ℝ) * (18652240 / 2187) < (7680 : ℝ) ^ 2 ∧
      (211991 : ℝ) / 663552 < 1 / 2 := by
  norm_num

/-! ## Section 2: & Chebyshev Hall Norms and Treewidth-2 Collapse -/

/-- Chebyshev polynomials of the second kind `U_j(t)` powering -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 2 * t
  | n + 2, t => 2 * t * chebU (n + 1) t - chebU n t

/-- Arithmetic certificate evaluating the Chebyshev recurrence `2 U_{m-1}(5)` at `m = 1, 2, 3, 4`
(yielding `2, 20, 198, 1960` referenced by `track2_relative_fixed.cpp`). -/
theorem tangential_global_norm_denominators :
    2 * chebU 0 5 = 2 ∧
      2 * chebU 1 5 = 20 ∧
      2 * chebU 2 5 = 198 ∧
      2 * chebU 3 5 = 1960 := by
  simp [chebU]
  norm_num

/-- scalar Schur-ratio and condition-number estimate: given the scalar Schur
inequality `(K^2 + 4)(c^2 + f^2) < 4 f (a + d)` with `f > 0`, establishes the ratio lower bound
`(K^2 + 4)/4 < (a + d)/f` together with the explicit triangle-metric constant `7 + 4 √3 < 14`. -/
theorem path_vs_triangle_d3 (K c f a d : ℝ) (hf : 0 < f)
    (hschur : (K ^ 2 + 4) * (c ^ 2 + f ^ 2) < 4 * f * (a + d)) :
    (K ^ 2 + 4) / 4 < (a + d) / f ∧
      (7 + 4 * Real.sqrt 3 < 14) := by
  constructor
  · have h1 : (K ^ 2 + 4) * f ^ 2 ≤ (K ^ 2 + 4) * (c ^ 2 + f ^ 2) := by
      have : 0 ≤ K ^ 2 + 4 := by positivity
      nlinarith [sq_nonneg c]
    have h2 : (K ^ 2 + 4) * f ^ 2 < 4 * f * (a + d) := lt_of_le_of_lt h1 hschur
    have h3 : (K ^ 2 + 4) * f < 4 * (a + d) := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num) hf]
    linarith
  · have hsq : Real.sqrt 3 < (26 : ℝ) / 15 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith

/-- explicit `3 × 3` unimodular basis `W`, skew block `J_3`, nonnormal generator
`S = W^{-1} J_3 W`, triangle metric `M = W^T W`, and drift operator `A_K = -I + K S`. -/
def t24W : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 1, 1]
def t24WInv : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -1, 1; 1, 0, 0; 0, 1, 0]
def t24J3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]
def t24S : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 1; 0, 0, -1; 0, 1, 0]
def t24M : Matrix (Fin 3) (Fin 3) ℝ := t24Wᵀ * t24W
def t24A (K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := -(1 : Matrix (Fin 3) (Fin 3) ℝ) + K • t24S

/-- **(Matrix Path-vs-Triangle Conditioning Separation)**:
1. `t24W * t24S = t24J3 * t24W` and for every `K : ℝ`, the triangle metric `M = W^T W` satisfies
   `-(A_K^T M + M A_K) = 2 M` and exact spectral bounds
   `(2 - √3) ‖v‖^2 ≤ v^T M v ≤ (2 + √3) ‖v‖^2` with condition number `(2 + √3)/(2 - √3) = 7 + 4 √3 < 14`.
2. For every `K : ℝ`, every symmetric `P` with missing edge `P 0 2 = 0`, every spectral bracket
   `0 < λ_min`, `λ_min ‖v‖^2 ≤ v^T P v ≤ λ_max ‖v‖^2`, and Lyapunov feasibility
   `∀ v ≠ 0, 0 < v^T (-(A_K^T P + P A_K)) v`, the condition ratio obeys `(K^2 + 4) / 16 < λ_max / λ_min`. -/
theorem t24_path_vs_triangle_matrix_separation :
    t24W * t24S = t24J3 * t24W ∧
      (∀ K : ℝ, -((t24A K)ᵀ * t24M + t24M * t24A K) = (2 : ℝ) • t24M) ∧
      (∀ v : Fin 3 → ℝ,
        (2 - Real.sqrt 3) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤
            (∑ i : Fin 3, ∑ j : Fin 3, v i * t24M i j * v j) ∧
          (∑ i : Fin 3, ∑ j : Fin 3, v i * t24M i j * v j) ≤
            (2 + Real.sqrt 3) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ∧
      ((2 + Real.sqrt 3) / (2 - Real.sqrt 3) = 7 + 4 * Real.sqrt 3 ∧ 7 + 4 * Real.sqrt 3 < 14) ∧
      (∀ (K lmin lmax : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ),
        0 < lmin → Pᵀ = P → P 0 2 = 0 →
        (∀ v : Fin 3 → ℝ,
          lmin * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ (∑ i : Fin 3, ∑ j : Fin 3, v i * P i j * v j) ∧
          (∑ i : Fin 3, ∑ j : Fin 3, v i * P i j * v j) ≤ lmax * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) →
        (∀ v : Fin 3 → ℝ, v ≠ 0 →
          0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * (-((t24A K)ᵀ * P + P * t24A K)) i j * v j) →
        (K ^ 2 + 4) / 16 < lmax / lmin) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [t24W, t24S, t24J3, Matrix.mul_apply, Fin.sum_univ_three]
  · intro K
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [t24A, t24S, t24M, t24W, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro v
    have hM : (∑ i : Fin 3, ∑ j : Fin 3, v i * t24M i j * v j) =
        v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 0 * v 1 + 2 * v 0 * v 2 + 2 * v 1 * v 2 := by
      simp [t24M, t24W, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [hM]
    constructor
    · have hid : (v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 0 * v 1 + 2 * v 0 * v 2 + 2 * v 1 * v 2) -
          (2 - Real.sqrt 3) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
          (Real.sqrt 3 - 1) * (v 0 + ((1 + Real.sqrt 3) / 2) * (v 1 + v 2)) ^ 2 +
          ((Real.sqrt 3 - 1) / 2) * (v 1 - v 2) ^ 2 := by
        ring_nf; rw [hsq3', hsq3]; ring
      have hnn : 0 ≤ (Real.sqrt 3 - 1) * (v 0 + ((1 + Real.sqrt 3) / 2) * (v 1 + v 2)) ^ 2 +
          ((Real.sqrt 3 - 1) / 2) * (v 1 - v 2) ^ 2 := by
        have h1 : 0 ≤ Real.sqrt 3 - 1 := by linarith
        positivity
      linarith
    · have hid : (2 + Real.sqrt 3) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (v 0 ^ 2 + 2 * v 1 ^ 2 + 2 * v 2 ^ 2 + 2 * v 0 * v 1 + 2 * v 0 * v 2 + 2 * v 1 * v 2) =
          (Real.sqrt 3 + 1) * (v 0 - ((Real.sqrt 3 - 1) / 2) * (v 1 + v 2)) ^ 2 +
          ((Real.sqrt 3 + 1) / 2) * (v 1 - v 2) ^ 2 := by
        ring_nf; rw [hsq3', hsq3]; ring
      have hnn : 0 ≤ (Real.sqrt 3 + 1) * (v 0 - ((Real.sqrt 3 - 1) / 2) * (v 1 + v 2)) ^ 2 +
          ((Real.sqrt 3 + 1) / 2) * (v 1 - v 2) ^ 2 := by
        have h1 : 0 ≤ Real.sqrt 3 + 1 := by linarith
        positivity
      linarith
  · have hne : 2 - Real.sqrt 3 ≠ 0 := by linarith
    rw [div_eq_iff hne]
    nlinarith only [hsq3]
  · have hsq : Real.sqrt 3 < (26 : ℝ) / 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · intro K lmin lmax P hlmin hsym hP02 hspec hlyap
    have hp10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hsym 0) 1
    have hp20 : P 2 0 = 0 := by
      have : P 2 0 = P 0 2 := by simpa using congrFun (congrFun hsym 0) 2
      linarith
    have hp21 : P 2 1 = P 1 2 := by simpa using congrFun (congrFun hsym 1) 2
    let f : ℝ := P 0 0
    let c : ℝ := P 0 1 - P 0 0
    let a : ℝ := P 0 0 - 2 * P 0 1 + P 1 1
    let d : ℝ := P 0 0 + P 2 2
    have hf_ge : lmin ≤ f := by
      have h := (hspec ![1, 0, 0]).1
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      dsimp only [f]; linarith
    have hf_pos : 0 < f := lt_of_lt_of_le hlmin hf_ge
    have ha_le : a ≤ 2 * lmax := by
      have h := (hspec ![-1, 1, 0]).2
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      dsimp only [a]; rw [hp10] at h; linarith
    have hd_le : d ≤ 2 * lmax := by
      have h := (hspec ![-1, 0, 1]).2
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      dsimp only [d]; rw [hP02, hp20] at h; linarith
    let v1 : Fin 3 → ℝ := ![-2 * f - (2 * c + K * f), 2 * f, 0]
    let v2 : Fin 3 → ℝ := ![-2 * f - (K * c - 2 * f), 0, 2 * f]
    have hv1_ne : v1 ≠ 0 := by
      intro h0; have := congrFun h0 1
      simp only [v1, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at this; linarith
    have hv2_ne : v2 ≠ 0 := by
      intro h0; have := congrFun h0 2
      simp only [v2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at this; linarith
    have hq1 := hlyap v1 hv1_ne
    have hq2 := hlyap v2 hv2_ne
    have hsum_id :
        (∑ i : Fin 3, ∑ j : Fin 3, v1 i * (-((t24A K)ᵀ * P + P * t24A K)) i j * v1 j) +
        (∑ i : Fin 3, ∑ j : Fin 3, v2 i * (-((t24A K)ᵀ * P + P * t24A K)) i j * v2 j) =
        2 * f * (4 * f * (a + d) - (K ^ 2 + 4) * (c ^ 2 + f ^ 2)) := by
      simp [Fin.sum_univ_three, v1, v2, t24A, t24S, Matrix.mul_apply]
      rw [hp10, hP02, hp20, hp21]
      dsimp only [f, c, a, d]
      ring
    have hschur : (K ^ 2 + 4) * (c ^ 2 + f ^ 2) < 4 * f * (a + d) := by
      nlinarith only [hq1, hq2, hsum_id, hf_pos]
    have hratio := (path_vs_triangle_d3 K c f a d hf_pos hschur).1
    have had_le : (a + d) / f ≤ 4 * lmax / lmin := by
      rw [div_le_div_iff₀ hf_pos hlmin]
      have h1 : a + d ≤ 4 * lmax := by linarith
      have hlmax_nn : 0 ≤ lmax := by
        have h0 := (hspec ![1, 0, 0]).1
        have h2 := (hspec ![1, 0, 0]).2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h2
        norm_num at h0 h2
        linarith
      nlinarith only [h1, hf_ge, hlmin, hlmax_nn]
    have hlt : (K ^ 2 + 4) / 4 < 4 * lmax / lmin := lt_of_lt_of_le hratio had_le
    have h4 : 4 * lmax / lmin = 4 * (lmax / lmin) := mul_div_assoc 4 lmax lmin
    linarith

/-- unimodular `4 × 4` basis matrix `W_4` (`det W_4 = -1`) whose top `2 × 4` block `U` and
bottom `2 × 4` block `V` satisfy `(U^T U)_{ij} ≥ 1` and `(V^T V)_{ij} ≥ 1` for EVERY pair `i, j`. -/
def tw2W4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
     0, 0, 0, 1;
     1, 2, 1, 1;
     1, 1, 0, 0]

/-- Exact integer inverse of `tw2W4`. -/
def tw2W4Inv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ 1,  0, -1,  1;
     -1,  0,  1,  0;
      1, -1,  0, -1;
      0,  1,  0,  0]

/-- Non-degenerate two-frequency skew matrix `J_4 = diag(J_2, 2 J_2)`. -/
def tw2J4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1,  0,  0;
     1,  0,  0,  0;
     0,  0,  0, -2;
     0,  0,  2,  0]

/-- Nonnormal `4 × 4` integer generator `S_4 = W_4^{-1} J_4 W_4`. -/
def tw2S4 : Matrix (Fin 4) (Fin 4) ℝ := tw2W4Inv * tw2J4 * tw2W4

/-- Uniform treewidth-3 (`K_4`) SPD metric `M_4 = W_4^T W_4`. -/
def tw2M4 : Matrix (Fin 4) (Fin 4) ℝ := tw2W4ᵀ * tw2W4

/-- Frobenius inner product of two `4 × 4` real matrices. -/
def frobInner4 (A B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, A i j * B i j

/-- Squared Frobenius norm of a `4 × 4` real matrix. -/
def frobSq4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := frobInner4 A A

/-- Trace of a `4 × 4` real matrix. -/
def trace4 (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

/-- Projection `D_0 = diag(a, a, b, b)` of a `4 × 4` matrix formed by averaging the two diagonal
entries within each `2 × 2` frequency block (`a = (D 0 0 + D 1 1) / 2`, `b = (D 2 2 + D 3 3) / 2`)
and zeroing all off-diagonal entries. -/
def commProj4 (D : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := (D 0 0 + D 1 1) / 2
  let b := (D 2 2 + D 3 3) / 2
  !![a, 0, 0, 0;
     0, a, 0, 0;
     0, 0, b, 0;
     0, 0, 0, b]

/-- Part 1: Unimodularity `W_4 W_4^{-1} = I_4`, similarity `W_4 S_4 = J_4 W_4`, and exact
skew-cancellation `S_4^T M_4 + M_4 S_4 = 0`, so `M_4 = W_4^T W_4` is a uniform `K_4` (treewidth-3)
Lyapunov metric with `-(A_K^T M_4 + M_4 A_K) = 2 M_4` for ALL `K ∈ ℝ`. -/
theorem unimodular_tw3_uniform_metric (K : ℝ) :
    tw2W4 * tw2W4Inv = (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      tw2W4 * tw2S4 = tw2J4 * tw2W4 ∧
      tw2S4ᵀ * tw2M4 + tw2M4 * tw2S4 = 0 ∧
      -((-1 + K • tw2S4)ᵀ * tw2M4 + tw2M4 * (-1 + K • tw2S4)) = (2 : ℝ) • tw2M4 := by
  have hinv : tw2W4 * tw2W4Inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tw2W4, tw2W4Inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hsim : tw2W4 * tw2S4 = tw2J4 * tw2W4 := by
    unfold tw2S4
    calc
      tw2W4 * (tw2W4Inv * tw2J4 * tw2W4) =
          (tw2W4 * tw2W4Inv) * tw2J4 * tw2W4 := by simp [Matrix.mul_assoc]
      _ = tw2J4 * tw2W4 := by rw [hinv, Matrix.one_mul]
  have hskew : tw2S4ᵀ * tw2M4 + tw2M4 * tw2S4 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tw2S4, tw2M4, tw2W4, tw2W4Inv, tw2J4, Matrix.mul_apply, Fin.sum_univ_four]
      <;> norm_num
  refine ⟨hinv, hsim, hskew, ?_⟩
  ext i j
  have hsk := congrFun (congrFun hskew i) j
  simp only [Matrix.add_apply, Matrix.zero_apply] at hsk
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_add, Matrix.transpose_neg,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]
  calc
    -(-tw2M4 i j + K * (tw2S4ᵀ * tw2M4) i j + (-tw2M4 i j + K * (tw2M4 * tw2S4) i j)) =
        2 * tw2M4 i j - K * ((tw2S4ᵀ * tw2M4) i j + (tw2M4 * tw2S4) i j) := by ring
    _ = 2 * tw2M4 i j := by rw [hsk]; ring

/-- Part 2: Exact Frobenius orthogonality `<D, J_4 D - D J_4>_F = 0` and exact commutator
coercivity `||J_4 D - D J_4||_F^2 ≥ ||D - commProj4 D||_F^2` for EVERY real symmetric `4 × 4`
matrix `D`. -/
theorem frob_orthogonality_and_commutator_coercivity
    (D : Matrix (Fin 4) (Fin 4) ℝ) (hsym : Dᵀ = D) (K : ℝ) :
    frobSq4 ((2 : ℝ) • D + K • (tw2J4 * D - D * tw2J4)) =
        4 * frobSq4 D + K ^ 2 * frobSq4 (tw2J4 * D - D * tw2J4) ∧
      frobSq4 (D - commProj4 D) ≤ frobSq4 (tw2J4 * D - D * tw2J4) := by
  have h01 : D 1 0 = D 0 1 := by simpa using congrFun (congrFun hsym 0) 1
  have h02 : D 2 0 = D 0 2 := by simpa using congrFun (congrFun hsym 0) 2
  have h03 : D 3 0 = D 0 3 := by simpa using congrFun (congrFun hsym 0) 3
  have h12 : D 2 1 = D 1 2 := by simpa using congrFun (congrFun hsym 1) 2
  have h13 : D 3 1 = D 1 3 := by simpa using congrFun (congrFun hsym 1) 3
  have h23 : D 3 2 = D 2 3 := by simpa using congrFun (congrFun hsym 2) 3
  constructor
  · simp only [frobSq4, frobInner4, Fin.sum_univ_four, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, tw2J4, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h01, h02, h03, h12, h13, h23]
    ring
  · have hid : frobSq4 (tw2J4 * D - D * tw2J4) - frobSq4 (D - commProj4 D) =
        (3 / 2) * (D 0 0 - D 1 1) ^ 2 + 6 * D 0 1 ^ 2 +
        (15 / 2) * (D 2 2 - D 3 3) ^ 2 + 30 * D 2 3 ^ 2 +
        8 * (D 0 2 - D 1 3) ^ 2 + 8 * (D 0 3 + D 1 2) ^ 2 := by
      simp [frobSq4, frobInner4, commProj4, Fin.sum_univ_four, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, tw2J4]
      rw [h01, h02, h03, h12, h13, h23]
      ring
    have hnn : (0 : ℝ) ≤
        (3 / 2) * (D 0 0 - D 1 1) ^ 2 + 6 * D 0 1 ^ 2 +
        (15 / 2) * (D 2 2 - D 3 3) ^ 2 + 30 * D 2 3 ^ 2 +
        8 * (D 0 2 - D 1 3) ^ 2 + 8 * (D 0 3 + D 1 2) ^ 2 := by positivity
    linarith

/-- Helper Cauchy-Schwarz bound for a bilinear form `(W^T E W)_{ij}` in terms of column norms
squared and `frobSq4 E`. -/
private theorem bilinear_sq_le_col_norms_frobSq4 (E : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 4 → ℝ) :
    (∑ r : Fin 4, ∑ s : Fin 4, u r * E r s * v s) ^ 2 ≤
      (∑ r : Fin 4, u r ^ 2) * (∑ s : Fin 4, v s ^ 2) * frobSq4 E := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
    (f := fun p => u p.1 * v p.2) (g := fun p => E p.1 p.2)
  have h1 : (∑ p : Fin 4 × Fin 4, (u p.1 * v p.2) * E p.1 p.2) =
      ∑ r : Fin 4, ∑ s : Fin 4, u r * E r s * v s := by
    rw [Fintype.sum_prod_type]
    congr 1; ext r; congr 1; ext s; ring
  have h2 : (∑ p : Fin 4 × Fin 4, (u p.1 * v p.2) ^ 2) =
      (∑ r : Fin 4, u r ^ 2) * (∑ s : Fin 4, v s ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    congr 1; ext r; congr 1; ext s; ring
  have h3 : (∑ p : Fin 4 × Fin 4, E p.1 p.2 ^ 2) = frobSq4 E := by
    rw [Fintype.sum_prod_type]
    simp [frobSq4, frobInner4, sq]
  rw [h1, h2, h3] at hcs
  exact hcs

/-- **Main Theorem (Relabeling-Invariant Treewidth-2 Total Feasibility Collapse in `d = 4`)**:
For EVERY `K` with `|K| ≥ 24`, EVERY pair of indices `i, j : Fin 4` (covering ALL 6 off-diagonal
edges of `K_4`, hence EVERY treewidth-`≤ 2` graph under ANY vertex relabeling), and EVERY real
symmetric `4 × 4` matrix `D` with `a = (D 0 0 + D 1 1)/2 ≥ 0`, `b = (D 2 2 + D 3 3)/2 ≥ 0`,
`tr(D) > 0`, and `||2 D + K (J_4 D - D J_4)||_F^2 < 4 (tr D)^2` (which holds whenever
`Q_D = 2 D + K (J_4 D - D J_4) ≻ 0`), the transformed metric `P = W_4^T D W_4` CANNOT vanish at
`(i, j)`: `(W_4^T D W_4) i j ≠ 0`. -/
theorem relabeling_invariant_tw2_total_infeasibility
    (K : ℝ) (hK : 24 ≤ |K|) (i j : Fin 4)
    (D : Matrix (Fin 4) (Fin 4) ℝ) (hsym : Dᵀ = D)
    (ha : 0 ≤ (D 0 0 + D 1 1) / 2) (hb : 0 ≤ (D 2 2 + D 3 3) / 2)
    (htr : 0 < trace4 D)
    (hQ : frobSq4 ((2 : ℝ) • D + K • (tw2J4 * D - D * tw2J4)) ≤ 4 * (trace4 D) ^ 2) :
    (tw2W4ᵀ * D * tw2W4) i j ≠ 0 := by
  intro hzero
  obtain ⟨horth, hcoerc⟩ := frob_orthogonality_and_commutator_coercivity D hsym K
  have hD_pos : 0 < frobSq4 D := by
    have hdiag_sq : (trace4 D) ^ 2 ≤ 4 * (D 0 0 ^ 2 + D 1 1 ^ 2 + D 2 2 ^ 2 + D 3 3 ^ 2) := by
      unfold trace4
      nlinarith [sq_nonneg (D 0 0 - D 1 1), sq_nonneg (D 0 0 - D 2 2), sq_nonneg (D 0 0 - D 3 3),
        sq_nonneg (D 1 1 - D 2 2), sq_nonneg (D 1 1 - D 3 3), sq_nonneg (D 2 2 - D 3 3)]
    have hdiag_le : D 0 0 ^ 2 + D 1 1 ^ 2 + D 2 2 ^ 2 + D 3 3 ^ 2 ≤ frobSq4 D := by
      unfold frobSq4 frobInner4
      simp only [Fin.sum_univ_four]
      nlinarith [mul_self_nonneg (D 0 1), mul_self_nonneg (D 0 2), mul_self_nonneg (D 0 3),
        mul_self_nonneg (D 1 0), mul_self_nonneg (D 1 2), mul_self_nonneg (D 1 3),
        mul_self_nonneg (D 2 0), mul_self_nonneg (D 2 1), mul_self_nonneg (D 2 3),
        mul_self_nonneg (D 3 0), mul_self_nonneg (D 3 1), mul_self_nonneg (D 3 2)]
    nlinarith
  have hK2_perp : K ^ 2 * frobSq4 (D - commProj4 D) < 4 * (trace4 D) ^ 2 := by
    have h1 : K ^ 2 * frobSq4 (D - commProj4 D) ≤ K ^ 2 * frobSq4 (tw2J4 * D - D * tw2J4) :=
      mul_le_mul_of_nonneg_left hcoerc (sq_nonneg K)
    linarith
  -- Decompose (W^T D W)_{ij} = (W^T D_0 W)_{ij} + (W^T (D - D_0) W)_{ij} = 0
  have hsplit : (tw2W4ᵀ * commProj4 D * tw2W4) i j =
      -(tw2W4ᵀ * (D - commProj4 D) * tw2W4) i j := by
    have hsum : tw2W4ᵀ * commProj4 D * tw2W4 + tw2W4ᵀ * (D - commProj4 D) * tw2W4 =
        tw2W4ᵀ * D * tw2W4 := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
    have hij := congrFun (congrFun hsum i) j
    simp only [Matrix.add_apply] at hij
    linarith
  -- Every entry of W^T D_0 W is ≥ a + b = trace4 D / 2
  have hD0_ge : trace4 D / 2 ≤ (tw2W4ᵀ * commProj4 D * tw2W4) i j := by
    have htr_eq : trace4 D / 2 = (D 0 0 + D 1 1) / 2 + (D 2 2 + D 3 3) / 2 := by
      unfold trace4; ring
    rw [htr_eq]
    fin_cases i <;> fin_cases j <;>
      simp [tw2W4, commProj4, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  -- Column squared norms of W_4 are all ≤ 6
  have hcol_le : ∀ k : Fin 4, (∑ r : Fin 4, (tw2W4 r k) ^ 2) ≤ 6 := by
    intro k
    fin_cases k <;> (simp [tw2W4, Fin.sum_univ_four]; norm_num)
  have hcol_nonneg : ∀ k : Fin 4, (0 : ℝ) ≤ ∑ r : Fin 4, (tw2W4 r k) ^ 2 := fun k =>
    Finset.sum_nonneg fun r _ => sq_nonneg _
  -- Bound ((W^T (D - D_0) W)_{ij})^2 ≤ 36 * frobSq4 (D - D_0)
  have hquad_eq : (tw2W4ᵀ * (D - commProj4 D) * tw2W4) i j =
      ∑ r : Fin 4, ∑ s : Fin 4, tw2W4 r i * (D - commProj4 D) r s * tw2W4 s j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hcs := bilinear_sq_le_col_norms_frobSq4 (D - commProj4 D) (fun r => tw2W4 r i)
    (fun s => tw2W4 s j)
  rw [← hquad_eq] at hcs
  have hprod_le : (∑ r : Fin 4, (tw2W4 r i) ^ 2) * (∑ s : Fin 4, (tw2W4 s j) ^ 2) ≤ 36 := by
    nlinarith [hcol_le i, hcol_le j, hcol_nonneg i, hcol_nonneg j]
  have hperp_nn : 0 ≤ frobSq4 (D - commProj4 D) := by
    simp only [frobSq4, frobInner4]
    exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => mul_self_nonneg _
  have hsq_le : ((tw2W4ᵀ * commProj4 D * tw2W4) i j) ^ 2 ≤
      36 * frobSq4 (D - commProj4 D) := by
    rw [hsplit, neg_sq]
    exact le_trans hcs (mul_le_mul_of_nonneg_right hprod_le hperp_nn)
  have htr_sq_le : (trace4 D) ^ 2 / 4 ≤ 36 * frobSq4 (D - commProj4 D) := by
    have h1 : (trace4 D / 2) ^ 2 ≤ ((tw2W4ᵀ * commProj4 D * tw2W4) i j) ^ 2 := by
      nlinarith
    nlinarith
  -- Multiply by K^2 ≥ 576: 576 * tr^2 / 4 = 144 * tr^2 ≤ 36 * K^2 * ||D_perp||_F^2 < 144 * tr^2
  have hK2 : (576 : ℝ) ≤ K ^ 2 := by
    have hsq : (24 : ℝ) ^ 2 ≤ |K| ^ 2 := by nlinarith
    rw [sq_abs] at hsq
    norm_num at hsq
    exact hsq
  have hlow : 144 * (trace4 D) ^ 2 ≤ 36 * (K ^ 2 * frobSq4 (D - commProj4 D)) := by
    have : 576 * ((trace4 D) ^ 2 / 4) ≤ K ^ 2 * (36 * frobSq4 (D - commProj4 D)) := by
      nlinarith [sq_nonneg (trace4 D)]
    linarith
  linarith

/-- Quadratic form helper for `4 × 4` real matrices. -/
def quad4 (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) : ℝ :=
  ∑ r : Fin 4, ∑ s : Fin 4, v r * M r s * v s

/-- Helper: congruence preserves `quad4`: `quad4 (Bᵀ * M * B) w = quad4 M (B *ᵥ w)`. -/
private theorem quad4_congruence (M B : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ) :
    quad4 (Bᵀ * M * B) w = quad4 M (B *ᵥ w) := by
  unfold quad4
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Helper: any symmetric PSD `4 × 4` matrix obeys `R r s ^ 2 ≤ R r r * R s s` and hence
`frobSq4 R ≤ (trace4 R) ^ 2`. -/
private theorem frobSq4_le_trace4_sq_of_psd (R : Matrix (Fin 4) (Fin 4) ℝ) (hRsym : Rᵀ = R)
    (hRpsd : ∀ v : Fin 4 → ℝ, 0 ≤ quad4 R v) :
    frobSq4 R ≤ (trace4 R) ^ 2 := by
  have hdiag : ∀ r : Fin 4, 0 ≤ R r r := by
    intro r
    have h := hRpsd (Pi.single r 1)
    unfold quad4 at h
    simpa [Pi.single_apply] using h
  have h2x2 : ∀ r s : Fin 4, R r s ^ 2 ≤ R r r * R s s := by
    intro r s
    by_cases hrs : r = s
    · subst hrs; linarith
    · have hsr : R s r = R r s := by simpa using congrFun (congrFun hRsym r) s
      have hquad : ∀ t : ℝ, 0 ≤ R r r * t ^ 2 + 2 * R r s * t + R s s := by
        intro t
        let v : Fin 4 → ℝ := fun k => t * (if k = r then (1 : ℝ) else 0) + (if k = s then (1 : ℝ) else 0)
        have h := hRpsd v
        have heq : quad4 R v = R r r * t ^ 2 + 2 * R r s * t + R s s := by
          unfold quad4
          dsimp only [v]
          fin_cases r <;> fin_cases s <;>
            simp_all [Fin.sum_univ_four] <;> ring
        linarith
      by_cases hrr : R r r = 0
      · by_cases h0 : R r s = 0
        · rw [h0, hrr]; norm_num
        · have hbad := hquad (-(R s s + 1) / (2 * R r s))
          rw [hrr] at hbad
          have hcancel : 2 * R r s * (-(R s s + 1) / (2 * R r s)) = -(R s s + 1) := by
            field_simp [h0]
          linarith
      · have hrr_pos : 0 < R r r := lt_of_le_of_ne (hdiag r) (Ne.symm hrr)
        have hmin := hquad (-R r s / R r r)
        have hmul : 0 ≤ R r r * (R r r * (-R r s / R r r) ^ 2 + 2 * R r s * (-R r s / R r r) + R s s) :=
          mul_nonneg (le_of_lt hrr_pos) hmin
        have hid : R r r * (R r r * (-R r s / R r r) ^ 2 + 2 * R r s * (-R r s / R r r) + R s s) =
            R r r * R s s - R r s ^ 2 := by
          field_simp [hrr]; ring
        linarith
  have hsum : frobSq4 R ≤ ∑ r : Fin 4, ∑ s : Fin 4, R r r * R s s := by
    unfold frobSq4 frobInner4
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
    have := h2x2 r s
    nlinarith
  have htr_eq : (∑ r : Fin 4, ∑ s : Fin 4, R r r * R s s) = (trace4 R) ^ 2 := by
    unfold trace4
    simp only [Fin.sum_univ_four]
    ring
  linarith

/-- **End-to-End SPD Missing-Edge Lyapunov Infeasibility Theorem**:
Start directly from ANY real symmetric positive definite `4 × 4` matrix `P` (`Pᵀ = P`,
`∀ v ≠ 0, 0 < quad4 P v`) with ANY missing off-diagonal entry `P i j = 0` (`i ≠ j`), which holds
for EVERY graph of treewidth `≤ 2` on 4 vertices under EVERY vertex relabeling.
Then for EVERY real `K` with `24 ≤ |K|`, the unit-damped skew-drift system
`A_K = -I_4 + K • S_4` CANNOT satisfy `A_Kᵀ P + P A_K ≼ 0` (i.e. `-(A_Kᵀ P + P A_K)` CANNOT be
positive semidefinite). -/
theorem spd_missing_edge_lyapunov_infeasibility
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hPsym : Pᵀ = P)
    (hPspd : ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < quad4 P v)
    (i j : Fin 4) (_hij : i ≠ j) (hPij : P i j = 0)
    (K : ℝ) (hK : 24 ≤ |K|) :
    let A_K : Matrix (Fin 4) (Fin 4) ℝ := -(1 : Matrix (Fin 4) (Fin 4) ℝ) + K • tw2S4
    ¬ (∀ v : Fin 4 → ℝ, 0 ≤ quad4 (-(A_Kᵀ * P + P * A_K)) v) := by
  intro A_K hQpsd
  have hW_inv_right : tw2W4 * tw2W4Inv = 1 := (unimodular_tw3_uniform_metric 0).1
  have hW_inv_left : tw2W4Inv * tw2W4 = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [tw2W4, tw2W4Inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  let D : Matrix (Fin 4) (Fin 4) ℝ := tw2W4Invᵀ * P * tw2W4Inv
  have hDsym : Dᵀ = D := by
    dsimp only [D]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPsym,
      Matrix.mul_assoc]
  have hP_eq : tw2W4ᵀ * D * tw2W4 = P := by
    dsimp only [D]
    calc tw2W4ᵀ * (tw2W4Invᵀ * P * tw2W4Inv) * tw2W4
        = (tw2W4ᵀ * tw2W4Invᵀ) * P * (tw2W4Inv * tw2W4) := by
            simp only [Matrix.mul_assoc]
      _ = (tw2W4Inv * tw2W4)ᵀ * P * (tw2W4Inv * tw2W4) := by
            rw [Matrix.transpose_mul]
      _ = P := by rw [hW_inv_left, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hDspd : ∀ w : Fin 4 → ℝ, w ≠ 0 → 0 < quad4 D w := by
    intro w hw
    rw [show quad4 D w = quad4 P (tw2W4Inv *ᵥ w) from quad4_congruence P tw2W4Inv w]
    apply hPspd
    intro hzero
    apply hw
    have : tw2W4 *ᵥ (tw2W4Inv *ᵥ w) = tw2W4 *ᵥ 0 := congrArg (tw2W4 *ᵥ ·) hzero
    rw [Matrix.mulVec_mulVec, hW_inv_right, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hDdiag : ∀ k : Fin 4, 0 < D k k := by
    intro k
    have hne : (Pi.single k (1 : ℝ) : Fin 4 → ℝ) ≠ 0 := by
      intro h; have := congrFun h k; simp at this
    have h := hDspd (Pi.single k 1) hne
    unfold quad4 at h
    simpa [Pi.single_apply] using h
  have hDtr : 0 < trace4 D := by
    unfold trace4
    linarith [hDdiag 0, hDdiag 1, hDdiag 2, hDdiag 3]
  have hJ4_skew : tw2J4ᵀ = -tw2J4 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [tw2J4]
  let R : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • D + K • (tw2J4 * D - D * tw2J4)
  have hR_cong : tw2W4Invᵀ * (-(A_Kᵀ * P + P * A_K)) * tw2W4Inv = R := by
    have h1 : tw2W4Invᵀ * A_Kᵀ = -tw2W4Invᵀ - K • (tw2J4 * tw2W4Invᵀ) := by
      dsimp only [A_K, tw2S4]
      rw [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_mul, hJ4_skew, Matrix.mul_add, Matrix.mul_neg,
        Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.transpose_mul, hW_inv_right, Matrix.transpose_one, Matrix.one_mul]
      simp only [Matrix.neg_mul, smul_neg]
      ext r c; simp; ring
    have h2 : A_K * tw2W4Inv = -tw2W4Inv + K • (tw2W4Inv * tw2J4) := by
      dsimp only [A_K, tw2S4]
      rw [Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.mul_assoc, hW_inv_right, Matrix.mul_one]
    calc tw2W4Invᵀ * (-(A_Kᵀ * P + P * A_K)) * tw2W4Inv
        = -(tw2W4Invᵀ * A_Kᵀ * P * tw2W4Inv + tw2W4Invᵀ * P * (A_K * tw2W4Inv)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = -((-tw2W4Invᵀ - K • (tw2J4 * tw2W4Invᵀ)) * P * tw2W4Inv +
            tw2W4Invᵀ * P * (-tw2W4Inv + K • (tw2W4Inv * tw2J4))) := by
            rw [h1, h2]
      _ = R := by
            dsimp only [R, D]
            ext r c
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            ring
  have hRsym : Rᵀ = R := by
    have hcomm_sym : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M →
        (tw2J4 * M - M * tw2J4)ᵀ = tw2J4 * M - M * tw2J4 := by
      intro M hM
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hM, hJ4_skew,
        Matrix.mul_neg, Matrix.neg_mul]
      ext r c; simp; ring
    dsimp only [R]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hDsym,
      hcomm_sym D hDsym]
  have hRpsd : ∀ w : Fin 4 → ℝ, 0 ≤ quad4 R w := by
    intro w
    rw [← hR_cong, quad4_congruence]
    exact hQpsd (tw2W4Inv *ᵥ w)
  have hRfrob_le : frobSq4 R ≤ (trace4 R) ^ 2 := frobSq4_le_trace4_sq_of_psd R hRsym hRpsd
  have hRtr : trace4 R = 2 * trace4 D := by
    dsimp only [R]
    unfold trace4
    simp [tw2J4, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    ring
  have hQ_le : frobSq4 ((2 : ℝ) • D + K • (tw2J4 * D - D * tw2J4)) ≤ 4 * (trace4 D) ^ 2 := by
    dsimp only [R] at hRfrob_le hRtr
    rw [hRtr] at hRfrob_le
    linarith
  exact relabeling_invariant_tw2_total_infeasibility K hK i j D hDsym
    (by linarith [hDdiag 0, hDdiag 1]) (by linarith [hDdiag 2, hDdiag 3]) hDtr hQ_le
    (by rw [hP_eq]; exact hPij)

/-! ## Section 3: Track 3A: Period-2 Transient-Growth Cyclic Stein Witness -/

/-- Quadratic form helper for `3 × 3` real matrices. -/
def quad3 (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ r : Fin 3, ∑ s : Fin 3, v r * M r s * v s

def steinA0 : Matrix (Fin 3) (Fin 3) ℝ := !![4, 6, 1; 0, 4, 0; 0, 0, 3]
def steinA1 : Matrix (Fin 3) (Fin 3) ℝ := !![10, 6, 7; -6, -2, -6; 0, 0, 3]
def steinN0 : Matrix (Fin 3) (Fin 3) ℝ := !![3348, 5454, 3348; 5454, 12123, 5454; 3348, 5454, 5108]
def steinN1 : Matrix (Fin 3) (Fin 3) ℝ := !![4563, 2457, 4563; 2457, 3699, 2457; 4563, 2457, 6323]
def steinR : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, 2, 1; 1, 1, 2]
def steinU : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 0, 1, 0; 0, 0, 1]

/-- exact cyclic Stein equalities, Gram factorization `R = U^T U`, negative row-0
Gershgorin margin `-1`, genuine transient growth `13/9 > 1` and `34/9 > 1`, and strict SPD
storage bounds `I/3 ≺ P_j ≺ 16 I` (`P_j = N_j / 1320`, i.e., `3 N_j - 1320 I ≻ 0` and
`21120 I - N_j ≻ 0` for both phases `j = 0, 1`) via exact LDL^T 3-square decompositions. -/
theorem cyclic_stein_witness :
    (36 : ℝ) • steinN0 - steinA0ᵀ * steinN1 * steinA0 = (47520 : ℝ) • steinR ∧
      (36 : ℝ) • steinN1 - steinA1ᵀ * steinN0 * steinA1 = (47520 : ℝ) • steinR ∧
      steinUᵀ * steinU = steinR ∧
      steinR 0 0 - |steinR 0 1| - |steinR 0 2| = -1 ∧
      ((6 : ℝ) ^ 2 + 4 ^ 2 + 0 ^ 2) / 36 = 13 / 9 ∧
      ((10 : ℝ) ^ 2 + (-6 : ℝ) ^ 2 + 0 ^ 2) / 36 = 34 / 9 ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < quad3 ((3 : ℝ) • steinN0 - (1320 : ℝ) • 1) v) ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < quad3 ((21120 : ℝ) • 1 - steinN0) v) ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < quad3 ((3 : ℝ) • steinN1 - (1320 : ℝ) • 1) v) ∧
      (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < quad3 ((21120 : ℝ) • 1 - steinN1) v) := by
  have hne_or : ∀ v : Fin 3 → ℝ, v ≠ 0 → v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    intro v hv
    by_contra hall
    push Not at hall
    apply hv
    ext i; fin_cases i <;> simp [hall]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [steinN0, steinN1, steinA0, steinR, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [steinN0, steinN1, steinA1, steinR, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [steinU, steinR, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [steinR]
  · norm_num
  · norm_num
  · intro v hv
    have hid : quad3 ((3 : ℝ) • steinN0 - (1320 : ℝ) • 1) v =
        8724 * (v 0 + 2727 * v 1 / 1454 + 837 * v 2 / 727) ^ 2 +
          (3171036 / 727) * (v 1 - 13635 * v 2 / 24023) ^ 2 +
          (24866820 / 24023) * (v 2) ^ 2 := by
      unfold quad3; simp [steinN0, Fin.sum_univ_three]; ring
    rw [hid]
    have hnn : 0 ≤ 8724 * (v 0 + 2727 * v 1 / 1454 + 837 * v 2 / 727) ^ 2 +
        (3171036 / 727) * (v 1 - 13635 * v 2 / 24023) ^ 2 +
        (24866820 / 24023) * (v 2) ^ 2 := by positivity
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have h2 : v 2 = 0 := by
        nlinarith only [hzero, sq_nonneg (v 0 + 2727 * v 1 / 1454 + 837 * v 2 / 727),
          sq_nonneg (v 1 - 13635 * v 2 / 24023), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by
        rw [h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0 + 2727 * v 1 / 1454 + 837 * 0 / 727), sq_nonneg (v 1)]
      have h0 : v 0 = 0 := by
        rw [h1, h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0)]
      rcases hne_or v hv with h | h | h
      · exact h h0
      · exact h h1
      · exact h h2
  · intro v hv
    have hid : quad3 ((21120 : ℝ) • 1 - steinN0) v =
        17772 * (v 0 - 909 * v 1 / 2962 - 279 * v 2 / 1481) ^ 2 +
          (10845714 / 1481) * (v 1 - 145440 * v 2 / 164329) ^ 2 +
          (144084320 / 14939) * (v 2) ^ 2 := by
      unfold quad3; simp [steinN0, Fin.sum_univ_three]; ring
    rw [hid]
    have hnn : 0 ≤ 17772 * (v 0 - 909 * v 1 / 2962 - 279 * v 2 / 1481) ^ 2 +
        (10845714 / 1481) * (v 1 - 145440 * v 2 / 164329) ^ 2 +
        (144084320 / 14939) * (v 2) ^ 2 := by positivity
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have h2 : v 2 = 0 := by
        nlinarith only [hzero, sq_nonneg (v 0 - 909 * v 1 / 2962 - 279 * v 2 / 1481),
          sq_nonneg (v 1 - 145440 * v 2 / 164329), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by
        rw [h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0 - 909 * v 1 / 2962 - 279 * 0 / 1481), sq_nonneg (v 1)]
      have h0 : v 0 = 0 := by
        rw [h1, h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0)]
      rcases hne_or v hv with h | h | h
      · exact h h0
      · exact h h1
      · exact h h2
  · intro v hv
    have hid : quad3 ((3 : ℝ) • steinN1 - (1320 : ℝ) • 1) v =
        12369 * (v 0 + 351 * v 1 / 589 + 4563 * v 2 / 4123) ^ 2 +
          (3171432 / 589) * (v 1 - 1755 * v 2 / 12013) ^ 2 +
          (200490840 / 84091) * (v 2) ^ 2 := by
      unfold quad3; simp [steinN1, Fin.sum_univ_three]; ring
    rw [hid]
    have hnn : 0 ≤ 12369 * (v 0 + 351 * v 1 / 589 + 4563 * v 2 / 4123) ^ 2 +
        (3171432 / 589) * (v 1 - 1755 * v 2 / 12013) ^ 2 +
        (200490840 / 84091) * (v 2) ^ 2 := by positivity
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have h2 : v 2 = 0 := by
        nlinarith only [hzero, sq_nonneg (v 0 + 351 * v 1 / 589 + 4563 * v 2 / 4123),
          sq_nonneg (v 1 - 1755 * v 2 / 12013), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by
        rw [h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0 + 351 * v 1 / 589 + 4563 * 0 / 4123), sq_nonneg (v 1)]
      have h0 : v 0 = 0 := by
        rw [h1, h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0)]
      rcases hne_or v hv with h | h | h
      · exact h h0
      · exact h h1
      · exact h h2
  · intro v hv
    have hid : quad3 ((21120 : ℝ) • 1 - steinN1) v =
        16557 * (v 0 - 819 * v 1 / 5519 - 1521 * v 2 / 5519) ^ 2 +
          (94134216 / 5519) * (v 1 - 65520 * v 2 / 356569) ^ 2 +
          (4622405920 / 356569) * (v 2) ^ 2 := by
      unfold quad3; simp [steinN1, Fin.sum_univ_three]; ring
    rw [hid]
    have hnn : 0 ≤ 16557 * (v 0 - 819 * v 1 / 5519 - 1521 * v 2 / 5519) ^ 2 +
        (94134216 / 5519) * (v 1 - 65520 * v 2 / 356569) ^ 2 +
        (4622405920 / 356569) * (v 2) ^ 2 := by positivity
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact hpos
    · exfalso
      have h2 : v 2 = 0 := by
        nlinarith only [hzero, sq_nonneg (v 0 - 819 * v 1 / 5519 - 1521 * v 2 / 5519),
          sq_nonneg (v 1 - 65520 * v 2 / 356569), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by
        rw [h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0 - 819 * v 1 / 5519 - 1521 * 0 / 5519), sq_nonneg (v 1)]
      have h0 : v 0 = 0 := by
        rw [h1, h2] at hzero
        nlinarith only [hzero, sq_nonneg (v 0)]
      rcases hne_or v hv with h | h | h
      · exact h h0
      · exact h h1
      · exact h h2

/-- dual infeasibility certificate: NO constant SPD matrix `P` can satisfy
`u_j^T (P - T_j^T P T_j) u_j > 0` for both `j = 0, 1`, because the integer dual surplus
`∑ (A_j u_j)(A_j u_j)^T - 36 ∑ u_j u_j^T = 140 V V^T` is nonzero PSD of rank 2! -/
theorem cyclic_stein_no_common_metric (P : Matrix (Fin 3) (Fin 3) ℝ) (hsym : Pᵀ = P)
    (hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * P i j * v j) :
    ¬ (0 < (∑ i : Fin 3, ∑ j : Fin 3,
          (![(-1 : ℝ), 2, 0] i) * ((36 : ℝ) • P - steinA0ᵀ * P * steinA0) i j *
            (![(-1 : ℝ), 2, 0] j)) ∧
       0 < (∑ i : Fin 3, ∑ j : Fin 3,
          (![(-3 : ℝ), 1, 0] i) * ((36 : ℝ) • P - steinA1ᵀ * P * steinA1) i j *
            (![(-3 : ℝ), 1, 0] j))) := by
  rintro ⟨h0, h1⟩
  have hp01 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hsym 0) 1
  have hp02 : P 2 0 = P 0 2 := by simpa using congrFun (congrFun hsym 0) 2
  have hp12 : P 2 1 = P 1 2 := by simpa using congrFun (congrFun hsym 1) 2
  have hv1_ne : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have hv2_ne : (![(-1 : ℝ), 1, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 1; norm_num at this
  have hv1 := hpos ![1, 0, 0] hv1_ne
  have hv2 := hpos ![-1, 1, 0] hv2_ne
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hv1 hv2
  simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, steinA0, steinA1, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1
  norm_num at hv1 hv2 h0 h1
  rw [hp01] at hv2 h0 h1
  linarith

/-- `(S12)` exact two-parameter periodic identity-residual Stein solution on `0 < a < 1`,
`0 < b < 1 + a^2`, proving `H_0 - F_0^T H_1 F_0 = I_2` and `H_1 - F_1^T H_0 F_1 = I_2`. -/
theorem two_param_periodic_stein (a b : ℝ)
    (ha : 1 - a ^ 2 ≠ 0) (hb : (1 + a ^ 2) ^ 2 - b ^ 2 ≠ 0) :
    let y := (1 + a ^ 2) ^ 2 / ((1 - a ^ 2) * ((1 + a ^ 2) ^ 2 - b ^ 2))
    let x := 1 + a ^ 2 * y
    let z := a * b * y / (1 + a ^ 2)
    let F0 : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; 0, a]
    let F1 : Matrix (Fin 2) (Fin 2) ℝ := !![a, 0; -b, a]
    let H0 : Matrix (Fin 2) (Fin 2) ℝ := !![x, z; z, y]
    let H1 : Matrix (Fin 2) (Fin 2) ℝ := !![y, -z; -z, x]
    H0 - F0ᵀ * H1 * F0 = 1 ∧ H1 - F1ᵀ * H0 * F1 = 1 := by
  have ha1 : 1 + a ^ 2 ≠ 0 := by positivity
  constructor <;> {
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [ha, hb, ha1] <;> ring
  }

/-! ## Section 4: Track 3B & Exact KYP Crossing and All-Finite-`W` Impossibility -/

/-- `(K9)-(K10)`: exact rational quadratic completions certifying the asymptotic bandwidth
crossing `ρ_* = 7/5` at `t = 4/3` and the scalar plateau onset `ρ_0 = 342/65` at `t = 576/407`. -/
theorem kyp_crossing_and_plateau_identities (c : ℝ) :
    ((7 : ℝ) / 5 + 1) * (4 * c - 1 - c ^ 2) - 4 * (7 / 5) / (4 / 3) -
        (c - 1 / 2) ^ 2 / ((4 : ℝ) / 3 - 1) = -((27 : ℝ) / 5) * (c - 7 / 6) ^ 2 ∧
      ((342 : ℝ) / 65 + 1) * (4 * c - 1 - c ^ 2) - 4 * (342 / 65) / (576 / 407) -
        (c - 1 / 2) ^ 2 / ((576 : ℝ) / 407 - 1) = -((7326 : ℝ) / 845) * (c - 19 / 12) ^ 2 := by
  constructor <;> ring

/-- Standalone `2 × 2` Schur upper-left block `S(α, h, c1, c2, g, ω) = 4 α C - I - h^{-1} C^2 +
2 ω [C, J]` for symmetric `C = [[c1, g], [g, c2]]`. -/
def standaloneSchurS (α h c1 c2 g ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * α * c1 - 1 - (c1 ^ 2 + g ^ 2) / h + 4 * ω * g,
     4 * α * g - ((c1 + c2) * g) / h - 2 * ω * (c1 - c2);
     4 * α * g - ((c1 + c2) * g) / h - 2 * ω * (c1 - c2),
     4 * α * c2 - 1 - (c2 ^ 2 + g ^ 2) / h - 4 * ω * g]

/-- **(Sharp Storage-Independent Anisotropy Pinning) & Certificate G3 (Rank-1
Boundary Witness at `Ω = 47/16`)**:
1. For any `α, h > 0`, `Ω ≥ 0`, and symmetric `C = [[c1, g], [g, c2]]` with trace-half `c = (c1 + c2)/2`,
   anisotropy radius `r = √(((c1 - c2)/2)^2 + g^2)`, and `A = 4 α^2 h - 1 > 0`, PSD of
   `S(α, h, c1, c2, g, Ω)` forces the exact finite-frequency pinning bound
   `r ≤ √(4 h^2 Ω^2 + h A) - 2 h Ω` (Theorem G2 `(G3)`), and for EVERY admissible `(α, h, Ω)` the
   diagonal witness `c1 = 2 α h + r_*`, `c2 = 2 α h - r_*`, `g = 0` at
   `r_* = √(4 h^2 Ω^2 + h A) - 2 h Ω` attains this bound with `S ≽ 0`.
2. At `α = h = 1`, `C = diag(9/4, 7/4)` (`c = 2, r = 1/4`), and `Ω = 47/16`,
   `S(1, 1, 9/4, 7/4, 0, 47/16) = (47/16) !![1, -1; -1, 1]` is exact rank-1 PSD with null vector
   `(1, 1)`, whereas EVERY strictly larger radius `r > 1/4` at `c = 2, Ω = 47/16` causes
   `S(1, 1, 2 + r, 2 - r, 0, 47/16)` to fail positive semidefiniteness (Certificate G3 `(G7)`).
3. For every `Ω ≥ 1` and `|ω| ≤ Ω`, the persistent scaled commutator family
   `C_Ω = diag(2 + 1/(2 Ω), 2 - 1/(2 Ω))` satisfies `S(1, 1, 2 + 1/(2 Ω), 2 - 1/(2 Ω), 0, ω) ≽ (3/4) I`
   (`(G8)`). -/
theorem theorem_g2_anisotropy_pinning_and_g3_witness :
    ((∀ α h c1 c2 g Ω : ℝ, 0 < h → 0 ≤ Ω → 0 < 4 * α ^ 2 * h - 1 →
        (∀ u0 u1 : ℝ, 0 ≤ (standaloneSchurS α h c1 c2 g Ω) 0 0 * u0 ^ 2 +
            2 * (standaloneSchurS α h c1 c2 g Ω) 0 1 * u0 * u1 +
            (standaloneSchurS α h c1 c2 g Ω) 1 1 * u1 ^ 2) →
        Real.sqrt (((c1 - c2) / 2) ^ 2 + g ^ 2) ≤
          Real.sqrt (4 * h ^ 2 * Ω ^ 2 + h * (4 * α ^ 2 * h - 1)) - 2 * h * Ω) ∧
     (∀ α h Ω : ℝ, 0 < h → 0 ≤ Ω → 0 < 4 * α ^ 2 * h - 1 →
        let r := Real.sqrt (4 * h ^ 2 * Ω ^ 2 + h * (4 * α ^ 2 * h - 1)) - 2 * h * Ω
        0 ≤ r ∧ ∀ u0 u1 : ℝ,
          0 ≤ (standaloneSchurS α h (2 * α * h + r) (2 * α * h - r) 0 Ω) 0 0 * u0 ^ 2 +
            2 * (standaloneSchurS α h (2 * α * h + r) (2 * α * h - r) 0 Ω) 0 1 * u0 * u1 +
            (standaloneSchurS α h (2 * α * h + r) (2 * α * h - r) 0 Ω) 1 1 * u1 ^ 2)) ∧
    (standaloneSchurS 1 1 (9 / 4) (7 / 4) 0 (47 / 16) =
        ((47 : ℝ) / 16) • !![1, -1; -1, 1] ∧
      ∀ r : ℝ, 1 / 4 < r →
        (standaloneSchurS 1 1 (2 + r) (2 - r) 0 (47 / 16)) 0 0 * 1 ^ 2 +
          2 * (standaloneSchurS 1 1 (2 + r) (2 - r) 0 (47 / 16)) 0 1 * 1 * 1 +
          (standaloneSchurS 1 1 (2 + r) (2 - r) 0 (47 / 16)) 1 1 * 1 ^ 2 < 0) ∧
    (∀ Ω ω u0 u1 : ℝ, 1 ≤ Ω → |ω| ≤ Ω →
      (3 / 4 : ℝ) * (u0 ^ 2 + u1 ^ 2) ≤
        (standaloneSchurS 1 1 (2 + 1 / (2 * Ω)) (2 - 1 / (2 * Ω)) 0 ω) 0 0 * u0 ^ 2 +
          2 * (standaloneSchurS 1 1 (2 + 1 / (2 * Ω)) (2 - 1 / (2 * Ω)) 0 ω) 0 1 * u0 * u1 +
          (standaloneSchurS 1 1 (2 + 1 / (2 * Ω)) (2 - 1 / (2 * Ω)) 0 ω) 1 1 * u1 ^ 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro α h c1 c2 g Ω hh hΩ hA hpsd
    set S := standaloneSchurS α h c1 c2 g Ω
    set c : ℝ := (c1 + c2) / 2
    set d : ℝ := (c1 - c2) / 2
    set r : ℝ := Real.sqrt (d ^ 2 + g ^ 2)
    set y : ℝ := c - 2 * α * h
    set A : ℝ := 4 * α ^ 2 * h - 1
    have hhne : h ≠ 0 := ne_of_gt hh
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = d ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
    have htr_nn : 0 ≤ S 0 0 + S 1 1 := by
      have h0 := hpsd 1 0
      have h1 := hpsd 0 1
      linarith
    have hdet_nn : 0 ≤ S 0 0 * S 1 1 - S 0 1 ^ 2 := by
      by_cases h00 : S 0 0 = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * S 0 1 * t + S 1 1 := by
          intro t; have := hpsd t 1; rw [h00] at this; linarith
        have h01 : S 0 1 = 0 := by
          by_contra hne
          have := hlin (-(S 1 1 + 1) / (2 * S 0 1))
          have hcancel : 2 * S 0 1 * (-(S 1 1 + 1) / (2 * S 0 1)) = -(S 1 1 + 1) := by
            field_simp [hne]
          linarith
        rw [h00, h01]; norm_num
      · have h00_pos : 0 < S 0 0 := lt_of_le_of_ne (by simpa using hpsd 1 0) (Ne.symm h00)
        have hval := hpsd (-S 0 1) (S 0 0)
        have hid : S 0 0 * (-S 0 1) ^ 2 + 2 * S 0 1 * (-S 0 1) * S 0 0 + S 1 1 * S 0 0 ^ 2 =
            S 0 0 * (S 0 0 * S 1 1 - S 0 1 ^ 2) := by ring
        rw [hid] at hval
        nlinarith only [h00_pos, hval]
    have htr_id : S 0 0 + S 1 1 = 2 * (A - (y ^ 2 + r ^ 2) / h) := by
      dsimp only [S, standaloneSchurS, A, y, c]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hr2]; dsimp only [d]; field_simp [hhne]; ring
    have hdet_id : S 0 0 * S 1 1 - S 0 1 ^ 2 =
        (A - (y ^ 2 + r ^ 2) / h) ^ 2 - 4 * r ^ 2 * (y ^ 2 / h ^ 2 + 4 * Ω ^ 2) := by
      dsimp only [S, standaloneSchurS, A, y, c]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hr2]; dsimp only [d]; field_simp [hhne]; ring
    have hM_nn : 0 ≤ A - (y ^ 2 + r ^ 2) / h := by linarith
    have hsq_le : (4 * Ω * r) ^ 2 ≤ (A - (y ^ 2 + r ^ 2) / h) ^ 2 := by
      have hy_nn : 0 ≤ 4 * r ^ 2 * (y ^ 2 / h ^ 2) := by positivity
      nlinarith only [hdet_nn, hdet_id, hy_nn]
    have h4Or : 4 * Ω * r ≤ A - (y ^ 2 + r ^ 2) / h := by
      nlinarith only [hsq_le, hM_nn, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Ω) hr_nn]
    have hquad : r ^ 2 + 4 * h * Ω * r ≤ h * A := by
      have hy2 : 0 ≤ y ^ 2 / h := by positivity
      have hsplit : (y ^ 2 + r ^ 2) / h = y ^ 2 / h + r ^ 2 / h := add_div _ _ _
      have h1 : 4 * Ω * r + r ^ 2 / h ≤ A := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hh)
      have hrew : h * (4 * Ω * r + r ^ 2 / h) = r ^ 2 + 4 * h * Ω * r := by
        field_simp [hhne]; ring
      linarith
    have hrad : (r + 2 * h * Ω) ^ 2 ≤ 4 * h ^ 2 * Ω ^ 2 + h * A := by linarith
    have hrad_nn : 0 ≤ 4 * h ^ 2 * Ω ^ 2 + h * A := by positivity
    have hle_sqrt : r + 2 * h * Ω ≤ Real.sqrt (4 * h ^ 2 * Ω ^ 2 + h * A) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ r + 2 * h * Ω)]
      exact Real.sqrt_le_sqrt hrad
    linarith
  · intro α h Ω hh hΩ hA
    set A : ℝ := 4 * α ^ 2 * h - 1
    set r : ℝ := Real.sqrt (4 * h ^ 2 * Ω ^ 2 + h * A) - 2 * h * Ω
    have hhne : h ≠ 0 := ne_of_gt hh
    have hr_nn : 0 ≤ r := by
      dsimp only [r]
      have hle : (2 * h * Ω) ^ 2 ≤ 4 * h ^ 2 * Ω ^ 2 + h * A := by nlinarith only [hh, hA]
      have hsq : 2 * h * Ω ≤ Real.sqrt (4 * h ^ 2 * Ω ^ 2 + h * A) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * h * Ω)]
        exact Real.sqrt_le_sqrt hle
      linarith
    have hrad_sq : (r + 2 * h * Ω) ^ 2 = 4 * h ^ 2 * Ω ^ 2 + h * A := by
      have hsum : r + 2 * h * Ω = Real.sqrt (4 * h ^ 2 * Ω ^ 2 + h * A) := by dsimp only [r]; ring
      rw [hsum, Real.sq_sqrt (by positivity)]
    have hr2_eq : r ^ 2 = h * A - 4 * h * Ω * r := by linarith only [hrad_sq]
    refine ⟨hr_nn, fun u0 u1 => ?_⟩
    simp only [standaloneSchurS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hq_id :
        (4 * α * (2 * α * h + r) - 1 - ((2 * α * h + r) ^ 2 + 0 ^ 2) / h + 4 * Ω * 0) * u0 ^ 2 +
        2 * (4 * α * 0 - (2 * α * h + r + (2 * α * h - r)) * 0 / h -
          2 * Ω * (2 * α * h + r - (2 * α * h - r))) * u0 * u1 +
        (4 * α * (2 * α * h - r) - 1 - ((2 * α * h - r) ^ 2 + 0 ^ 2) / h - 4 * Ω * 0) * u1 ^ 2 =
        4 * Ω * r * (u0 - u1) ^ 2 := by
      have h00 : 4 * α * (2 * α * h + r) - 1 - ((2 * α * h + r) ^ 2 + 0 ^ 2) / h + 4 * Ω * 0 =
          4 * Ω * r := by
        field_simp [hhne]; dsimp only [A] at hr2_eq; linarith
      have h11 : 4 * α * (2 * α * h - r) - 1 - ((2 * α * h - r) ^ 2 + 0 ^ 2) / h - 4 * Ω * 0 =
          4 * Ω * r := by
        field_simp [hhne]; dsimp only [A] at hr2_eq; linarith
      rw [h00, h11]; ring
    rw [hq_id]
    positivity
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [standaloneSchurS, Matrix.smul_apply, smul_eq_mul] <;> norm_num
  · intro r hr
    simp only [standaloneSchurS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid : (4 * 1 * (2 + r) - 1 - ((2 + r) ^ 2 + 0 ^ 2) / 1 + 4 * (47 / 16) * 0) * 1 ^ 2 +
        2 * (4 * 1 * 0 - ((2 + r + (2 - r)) * 0) / 1 - 2 * (47 / 16) * (2 + r - (2 - r))) * 1 * 1 +
        (4 * 1 * (2 - r) - 1 - ((2 - r) ^ 2 + 0 ^ 2) / 1 - 4 * (47 / 16) * 0) * 1 ^ 2 =
        -(2 * (r - 1 / 4) * (r + 12)) := by ring
    rw [hid]
    nlinarith only [hr]
  · intro Ω ω u0 u1 hΩ hω
    have hΩpos : 0 < Ω := by linarith
    have hΩne : Ω ≠ 0 := ne_of_gt hΩpos
    simp only [standaloneSchurS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hid :
        (4 * 1 * (2 + 1 / (2 * Ω)) - 1 - ((2 + 1 / (2 * Ω)) ^ 2 + 0 ^ 2) / 1 + 4 * ω * 0) * u0 ^ 2 +
          2 * (4 * 1 * 0 - ((2 + 1 / (2 * Ω) + (2 - 1 / (2 * Ω))) * 0) / 1 -
            2 * ω * (2 + 1 / (2 * Ω) - (2 - 1 / (2 * Ω)))) * u0 * u1 +
          (4 * 1 * (2 - 1 / (2 * Ω)) - 1 - ((2 - 1 / (2 * Ω)) ^ 2 + 0 ^ 2) / 1 - 4 * ω * 0) * u1 ^ 2 =
        (3 - 1 / (4 * Ω ^ 2)) * (u0 ^ 2 + u1 ^ 2) - 4 * (ω / Ω) * (u0 * u1) := by
      field_simp [hΩne]; ring
    rw [hid]
    have h14 : 1 / (4 * Ω ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hΩ]
    have hratio_le : |ω / Ω| ≤ 1 := by
      rw [abs_div, abs_of_pos hΩpos, div_le_one hΩpos]
      exact hω
    have hrat_bounds : -1 ≤ ω / Ω ∧ ω / Ω ≤ 1 := abs_le.mp hratio_le
    have hcross : -4 * (ω / Ω) * (u0 * u1) ≥ -2 * (u0 ^ 2 + u1 ^ 2) := by
      have h1 : 0 ≤ (1 - ω / Ω) * (u0 + u1) ^ 2 + (1 + ω / Ω) * (u0 - u1) ^ 2 := by
        nlinarith only [hrat_bounds.1, hrat_bounds.2, sq_nonneg (u0 + u1), sq_nonneg (u0 - u1)]
      nlinarith only [h1]
    nlinarith only [h14, hcross, sq_nonneg u0, sq_nonneg u1]

/-- Exact `2 × 2` canonical Schur KYP block `K(c1, c2, g, w)` at `t = 4/3` (`α = κ^2 = 1`,
`E_p = diag(2, 1/2)`, `E_d = diag(0, -1)`):
`K_{11} = 4 c_1 - 1 - c_1^2 - 4 g^2 + 4 w g - 3`,
`K_{22} = 4 c_2 - 1 - c_2^2 - g^2 - 4 w g - 3 (c_2 - 1/2)^2`,
`K_{12} = (4 - c_1 - c_2) g - 2 w (c_1 - c_2) + 3 g (1/2 - c_2)`. -/
def kypSchurAtFourThirds (c1 c2 g w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * c1 - 1 - c1 ^ 2 - 4 * g ^ 2 + 4 * w * g - 3,
     (4 - c1 - c2) * g - 2 * w * (c1 - c2) + 3 * g * (1 / 2 - c2);
     (4 - c1 - c2) * g - 2 * w * (c1 - c2) + 3 * g * (1 / 2 - c2),
     4 * c2 - 1 - c2 ^ 2 - g ^ 2 - 4 * w * g - 3 * (c2 - 1 / 2) ^ 2]

/-- Quadratic form `u^T K u` for a `2 × 2` symmetric matrix `K` and vector `(u0, u1)`. -/
def quad2 (K : Matrix (Fin 2) (Fin 2) ℝ) (u0 u1 : ℝ) : ℝ :=
  K 0 0 * u0 ^ 2 + 2 * K 0 1 * u0 * u1 + K 1 1 * u1 ^ 2

/-- **Small/Moderate Regime (`0 < W ≤ 1`)**: Using `λ = 4 / W^2`, `a = W / 2`, `b = 0`,
`λ [1, a] K(W) [1, a]^T + [0, 1] K((7/5) W) [0, 1]^T < 0` strictly for ALL `(c1, c2, g) ∈ ℝ^3`! -/
theorem kyp_impossibility_small_W {W : ℝ} (hWpos : 0 < W) (hWle : W ≤ 1)
    (c1 c2 g : ℝ) :
    (4 / W ^ 2) * quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (W / 2) +
        quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) 0 1 < 0 := by
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hW8 : 0 < W ^ 2 + 8 := by positivity
  have hW8ne : W ^ 2 + 8 ≠ 0 := ne_of_gt hW8
  let r1 := -(2 * W ^ 2 + W * g - 4) / 2
  let r2 := -(-11 * W + 8 * g) / (8 * W)
  let r3 := -2 * W * (7 * W ^ 2 - 10) / (5 * (W ^ 2 + 8))
  have hid :
      (4 / W ^ 2) * quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (W / 2) +
          quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) 0 1 =
        -(4 / W ^ 2) * (c1 - r1) ^ 2 - 8 * (c2 - r2) ^ 2 -
          ((W ^ 2 + 8) / W ^ 2) * (g - r3) ^ 2 +
          (2368 * W ^ 4 + 1045 * W ^ 2 - 3800) / (200 * (W ^ 2 + 8)) := by
    simp only [quad2, kypSchurAtFourThirds, r1, r2, r3, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hWne, hW8ne]
    ring
  rw [hid]
  have hsq1 : 0 ≤ (4 / W ^ 2) * (c1 - r1) ^ 2 := by positivity
  have hsq2 : 0 ≤ 8 * (c2 - r2) ^ 2 := by positivity
  have hsq3 : 0 ≤ ((W ^ 2 + 8) / W ^ 2) * (g - r3) ^ 2 := by positivity
  have hW2 : W ^ 2 ≤ 1 := by nlinarith
  have hW4 : W ^ 4 ≤ 1 := by nlinarith
  have hnum : 2368 * W ^ 4 + 1045 * W ^ 2 - 3800 < 0 := by linarith
  have hrem : (2368 * W ^ 4 + 1045 * W ^ 2 - 3800) / (200 * (W ^ 2 + 8)) < 0 :=
    div_neg_of_neg_of_pos hnum (by positivity)
  linarith

/-- **Moderate/Large Regime (`W ≥ 1/2`)**: Using `λ = 7/5 + 21 / (32 W^2)`,
`a = b = 5 / (24 W)`, `λ [1, a] K(W) [1, a]^T + [b, 1] K((7/5) W) [b, 1]^T < 0` strictly for ALL
`(c1, c2, g) ∈ ℝ^3`! -/
theorem kyp_impossibility_large_W {W : ℝ} (hW : (1 : ℝ) / 2 ≤ W)
    (c1 c2 g : ℝ) :
    (7 / 5 + 21 / (32 * W ^ 2)) *
          quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (5 / (24 * W)) +
        quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) (5 / (24 * W)) 1 < 0 := by
  have hWpos : 0 < W := by linarith
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hA : 0 < 4032 * W ^ 2 + 2015 := by positivity
  have hB : 0 < 18432 * W ^ 4 + 1120 * W ^ 2 + 525 := by positivity
  have hC : 0 < 202752 * W ^ 4 + 87840 * W ^ 2 + 875 := by positivity
  let A := 4032 * W ^ 2 + 2015
  let B := 18432 * W ^ 4 + 1120 * W ^ 2 + 525
  let C := 202752 * W ^ 4 + 87840 * W ^ 2 + 875
  let q1 := 4 * W * A * c1 + (-18816 * W ^ 3 + 5760 * W ^ 2 * g - 12970 * W + 1575 * g)
  let q2 := 8 * B * c2 + (-172032 * W ^ 4 + 73728 * W ^ 3 * g - 17920 * W ^ 2 + 20160 * W * g - 3675)
  let q3 := (24 * W - 5) * (24 * W + 5) * C * g - 50 * W * (405504 * W ^ 4 - 56448 * W ^ 2 + 875)
  let rem := -175 * (25952256 * W ^ 6 + 17326080 * W ^ 4 - 1637440 * W ^ 2 - 18375) /
      (98304 * W ^ 4 * C)
  have hid :
      (7 / 5 + 21 / (32 * W ^ 2)) *
            quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (5 / (24 * W)) +
          quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) (5 / (24 * W)) 1 =
        -(q1 ^ 2 / (46080 * W ^ 4 * A)) -
        q2 ^ 2 / (294912 * W ^ 4 * B) -
        7 * (32 * W ^ 2 + 15) * q3 ^ 2 / (30720 * W ^ 4 * A * B * C) + rem := by
    have hAne : A ≠ 0 := ne_of_gt hA
    have hBne : B ≠ 0 := ne_of_gt hB
    have hCne : C ≠ 0 := ne_of_gt hC
    simp only [quad2, kypSchurAtFourThirds, q1, q2, q3, rem, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hWne, hAne, hBne, hCne]
    dsimp only [A, B, C]
    ring
  rw [hid]
  have hq1 : 0 ≤ q1 ^ 2 / (46080 * W ^ 4 * A) := by dsimp only [A]; positivity
  have hq2 : 0 ≤ q2 ^ 2 / (294912 * W ^ 4 * B) := by dsimp only [B]; positivity
  have hq3 : 0 ≤ 7 * (32 * W ^ 2 + 15) * q3 ^ 2 / (30720 * W ^ 4 * A * B * C) := by
    dsimp only [A, B, C]; positivity
  have hW2 : (1 : ℝ) / 4 ≤ W ^ 2 := by nlinarith
  have hpoly : 0 < 25952256 * W ^ 6 + 17326080 * W ^ 4 - 1637440 * W ^ 2 - 18375 := by
    have : 25952256 * W ^ 6 + 17326080 * W ^ 4 - 1637440 * W ^ 2 - 18375 =
        25952256 * (W ^ 2 - 1 / 4) ^ 3 + 36790272 * (W ^ 2 - 1 / 4) ^ 2 +
        11891648 * (W ^ 2 - 1 / 4) + 1060649 := by ring
    rw [this]
    have ht : 0 ≤ W ^ 2 - 1 / 4 := by linarith
    positivity
  have hrem : rem < 0 := by
    dsimp only [rem, C]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- **Universal All-Finite-`W > 0` Infeasibility at `t = 4/3`**:
For EVERY finite real `W > 0` and EVERY real `(c1, c2, g)`, the two Schur KYP blocks `K(W)` and
`K((7/5) W)` at `t = 4/3` CANNOT both be positive semidefinite. See
`kyp_all_finite_W_strict_gap_above_four_thirds` below for the strict positive margin
`δ(W) > 0` establishing `v_W(7/5) ≥ 4/3 + δ(W) > 4/3` for every fixed `W > 0`. -/
theorem kyp_all_finite_W_impossibility_at_seven_fifths {W : ℝ} (hW : 0 < W) (c1 c2 g : ℝ) :
    ¬ ((∀ u0 u1 : ℝ, 0 ≤ quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1) ∧
       (∀ v0 v1 : ℝ, 0 ≤ quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1)) := by
  rintro ⟨h1, h2⟩
  by_cases hle : W ≤ 1
  · have hlt := kyp_impossibility_small_W hW hle c1 c2 g
    have hnn1 : 0 ≤ (4 / W ^ 2) * quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (W / 2) :=
      mul_nonneg (by positivity) (h1 1 (W / 2))
    have hnn2 : 0 ≤ quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) 0 1 := h2 0 1
    linarith
  · have hge : (1 : ℝ) / 2 ≤ W := by linarith
    have hlt := kyp_impossibility_large_W hge c1 c2 g
    have hnn1 : 0 ≤ (7 / 5 + 21 / (32 * W ^ 2)) *
        quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (5 / (24 * W)) :=
      mul_nonneg (by positivity) (h1 1 (5 / (24 * W)))
    have hnn2 : 0 ≤ quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) (5 / (24 * W)) 1 :=
      h2 (5 / (24 * W)) 1
    linarith

/-- Exact `2 × 2` canonical Schur KYP block `K_t(c1, c2, g, w)` for general `t > 1`, obtained by
eliminating `(v2, v3, v4, v5)` from `gyroKypBlock6 1 1 c1 c2 g w 2 (1/2) 0 (-1) t`. -/
def kypSchurAt (t c1 c2 g w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * c1 - 1 - c1 ^ 2 - (t / (t - 1)) * g ^ 2 + 4 * w * g - 4 / t,
     (4 - c1 - c2) * g - 2 * w * (c1 - c2) + g * (1 / 2 - c2) / (t - 1);
     (4 - c1 - c2) * g - 2 * w * (c1 - c2) + g * (1 / 2 - c2) / (t - 1),
     4 * c2 - 1 - c2 ^ 2 - g ^ 2 - 4 * w * g - (c2 - 1 / 2) ^ 2 / (t - 1)]

/-- Specialization of `kypSchurAt` to `t = 4/3` matches `kypSchurAtFourThirds`. -/
theorem kypSchurAt_four_thirds (c1 c2 g w : ℝ) :
    kypSchurAt (4 / 3) c1 c2 g w = kypSchurAtFourThirds c1 c2 g w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kypSchurAt, kypSchurAtFourThirds, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;> norm_num <;> ring

private theorem kypSchurAt_sub_four_thirds (t c1 c2 g w u0 u1 : ℝ) (ht : 1 < t) :
    quad2 (kypSchurAt t c1 c2 g w) u0 u1 - quad2 (kypSchurAtFourThirds c1 c2 g w) u0 u1 =
      ((3 * t - 4) / t) * u0 ^ 2 +
      ((3 * t - 4) / (t - 1)) * (g * u0 + (c2 - 1 / 2) * u1) ^ 2 := by
  have ht_ne : t ≠ 0 := by linarith
  have ht1_ne : t - 1 ≠ 0 := by linarith
  simp only [quad2, kypSchurAt, kypSchurAtFourThirds, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [ht_ne, ht1_ne]
  ring

private theorem quad_shift_coercive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k x y : ℝ) :
    ((min a (b / (2 * k ^ 2 + 1))) / 2) * x ^ 2 + (b / 2) * y ^ 2 ≤
      a * (x - k * y) ^ 2 + b * y ^ 2 := by
  set s := min a (b / (2 * k ^ 2 + 1))
  have hs_le_a : s ≤ a := min_le_left _ _
  have hs_le_b : s ≤ b / (2 * k ^ 2 + 1) := min_le_right _ _
  have hden : 0 < 2 * k ^ 2 + 1 := by positivity
  have hsk : s * (2 * k ^ 2 + 1) ≤ b := (le_div_iff₀ hden).mp hs_le_b
  have hs_nn : 0 ≤ s := le_min (le_of_lt ha) (div_nonneg (le_of_lt hb) (le_of_lt hden))
  have h1 : s * (x - k * y) ^ 2 ≤ a * (x - k * y) ^ 2 :=
    mul_le_mul_of_nonneg_right hs_le_a (sq_nonneg _)
  have h2 : s * (x - k * y) ^ 2 - (s / 2) * x ^ 2 + s * k ^ 2 * y ^ 2 =
      (s / 2) * (x - 2 * k * y) ^ 2 := by ring
  have h3 : 0 ≤ (s / 2) * (x - 2 * k * y) ^ 2 := by positivity
  have h4 : s * k ^ 2 ≤ b / 2 := by nlinarith only [hsk, hs_nn]
  have h5 : s * k ^ 2 * y ^ 2 ≤ (b / 2) * y ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg y)
  linarith

private theorem strict_gap_of_coercive_dual {W lam u0 u1 v0 v1 a2 a3 M k c2s gs : ℝ}
    (hlam : 0 < lam) (ha2 : 0 < a2) (ha3 : 0 < a3) (hM : 0 < M)
    (hdual : ∀ c1 c2 g : ℝ,
      lam * quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1 +
        quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1 ≤
      -a2 * ((c2 - c2s) - k * (g - gs)) ^ 2 - a3 * (g - gs) ^ 2 - M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 1 < t → t ≤ 4 / 3 + δ → ∀ c1 c2 g : ℝ,
      ¬ ((∀ x0 x1 : ℝ, 0 ≤ quad2 (kypSchurAt t c1 c2 g W) x0 x1) ∧
         (∀ y0 y1 : ℝ, 0 ≤ quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) y0 y1)) := by
  let p2 := (min a2 (a3 / (2 * k ^ 2 + 1))) / 2
  let p3 := a3 / 2
  have hp2 : 0 < p2 := by
    dsimp only [p2]
    have : 0 < a3 / (2 * k ^ 2 + 1) := div_pos ha3 (by positivity)
    exact div_pos (lt_min ha2 this) (by norm_num)
  have hp3 : 0 < p3 := by dsimp only [p3]; positivity
  let Kconst := lam * (u0 ^ 2 + 3 * (u0 * gs + u1 * (c2s - 1 / 2)) ^ 2) +
      (v0 ^ 2 + 3 * (v0 * gs + v1 * (c2s - 1 / 2)) ^ 2) + 1
  let Kc2 := 3 * (lam * u1 ^ 2 + v1 ^ 2) + 1
  let Kg := 3 * (lam * u0 ^ 2 + v0 ^ 2) + 1
  have hKconst : 0 < Kconst := by dsimp only [Kconst]; positivity
  have hKc2 : 0 < Kc2 := by dsimp only [Kc2]; positivity
  have hKg : 0 < Kg := by dsimp only [Kg]; positivity
  let δ := min (M / (18 * Kconst)) (min (p2 / (9 * Kc2)) (p3 / (9 * Kg)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (div_pos hM (by positivity))
      (lt_min (div_pos hp2 (by positivity)) (div_pos hp3 (by positivity)))
  refine ⟨δ, hδ, fun t ht1 ht_le c1 c2 g ⟨h1, h2⟩ => ?_⟩
  have hcoerc := quad_shift_coercive ha2 ha3 k (c2 - c2s) (g - gs)
  have hE43 : lam * quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1 +
      quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1 ≤
      -p2 * (c2 - c2s) ^ 2 - p3 * (g - gs) ^ 2 - M := by
    have hd := hdual c1 c2 g
    dsimp only [p2, p3]
    linarith
  have hnn : 0 ≤ lam * quad2 (kypSchurAt t c1 c2 g W) u0 u1 +
      quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) v0 v1 :=
    add_nonneg (mul_nonneg (le_of_lt hlam) (h1 u0 u1)) (h2 v0 v1)
  have hdiff1 := kypSchurAt_sub_four_thirds t c1 c2 g W u0 u1 ht1
  have hdiff2 := kypSchurAt_sub_four_thirds t c1 c2 g ((7 / 5) * W) v0 v1 ht1
  by_cases ht43 : t ≤ 4 / 3
  · have h3t : 3 * t - 4 ≤ 0 := by linarith
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have hd1 : quad2 (kypSchurAt t c1 c2 g W) u0 u1 ≤ quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1 := by
      have ha : ((3 * t - 4) / t) * u0 ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3t (le_of_lt ht_pos)) (sq_nonneg _)
      have hb : ((3 * t - 4) / (t - 1)) * (g * u0 + (c2 - 1 / 2) * u1) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3t (le_of_lt ht1_pos)) (sq_nonneg _)
      linarith
    have hd2 : quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) v0 v1 ≤
        quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1 := by
      have ha : ((3 * t - 4) / t) * v0 ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3t (le_of_lt ht_pos)) (sq_nonneg _)
      have hb : ((3 * t - 4) / (t - 1)) * (g * v0 + (c2 - 1 / 2) * v1) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg h3t (le_of_lt ht1_pos)) (sq_nonneg _)
      linarith
    have hmul : lam * quad2 (kypSchurAt t c1 c2 g W) u0 u1 ≤
        lam * quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1 :=
      mul_le_mul_of_nonneg_left hd1 (le_of_lt hlam)
    nlinarith only [hnn, hmul, hd2, hE43, hp2, hp3, hM, sq_nonneg (c2 - c2s), sq_nonneg (g - gs)]
  · have ht43 : 4 / 3 < t := lt_of_not_ge ht43
    set α := (3 * t - 4) / (t - 1)
    have h3t_pos : 0 < 3 * t - 4 := by linarith
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have hα_pos : 0 < α := div_pos h3t_pos ht1_pos
    have hrat_le : (3 * t - 4) / t ≤ α := by
      dsimp only [α]
      rw [div_le_div_iff₀ ht_pos ht1_pos]
      nlinarith only [h3t_pos]
    have hα_le_9δ : α ≤ 9 * δ := by
      dsimp only [α]
      rw [div_le_iff₀ ht1_pos]
      have h13 : (1 : ℝ) / 3 ≤ t - 1 := by linarith
      have h3t_le : 3 * t - 4 ≤ 3 * δ := by linarith
      nlinarith only [h13, h3t_le, hδ]
    have hsq3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := fun x y z => by
      nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
    have hsplit : ∀ a0 a1 : ℝ,
        (g * a0 + (c2 - 1 / 2) * a1) ^ 2 ≤
          3 * a0 ^ 2 * (g - gs) ^ 2 + 3 * a1 ^ 2 * (c2 - c2s) ^ 2 +
            3 * (a0 * gs + a1 * (c2s - 1 / 2)) ^ 2 := by
      intro a0 a1
      have hrew : g * a0 + (c2 - 1 / 2) * a1 =
          a0 * (g - gs) + a1 * (c2 - c2s) + (a0 * gs + a1 * (c2s - 1 / 2)) := by ring
      rw [hrew]
      have h := hsq3 (a0 * (g - gs)) (a1 * (c2 - c2s)) (a0 * gs + a1 * (c2s - 1 / 2))
      nlinarith only [h]
    have hpert1 : quad2 (kypSchurAt t c1 c2 g W) u0 u1 - quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1 ≤
        α * (u0 ^ 2 + 3 * (u0 * gs + u1 * (c2s - 1 / 2)) ^ 2 +
          3 * u0 ^ 2 * (g - gs) ^ 2 + 3 * u1 ^ 2 * (c2 - c2s) ^ 2) := by
      have ha : ((3 * t - 4) / t) * u0 ^ 2 ≤ α * u0 ^ 2 :=
        mul_le_mul_of_nonneg_right hrat_le (sq_nonneg u0)
      have hb := mul_le_mul_of_nonneg_left (hsplit u0 u1) (le_of_lt hα_pos)
      linarith
    have hpert2 : quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) v0 v1 -
        quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1 ≤
        α * (v0 ^ 2 + 3 * (v0 * gs + v1 * (c2s - 1 / 2)) ^ 2 +
          3 * v0 ^ 2 * (g - gs) ^ 2 + 3 * v1 ^ 2 * (c2 - c2s) ^ 2) := by
      have ha : ((3 * t - 4) / t) * v0 ^ 2 ≤ α * v0 ^ 2 :=
        mul_le_mul_of_nonneg_right hrat_le (sq_nonneg v0)
      have hb := mul_le_mul_of_nonneg_left (hsplit v0 v1) (le_of_lt hα_pos)
      linarith
    have hpert_tot :
        (lam * quad2 (kypSchurAt t c1 c2 g W) u0 u1 +
          quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) v0 v1) -
        (lam * quad2 (kypSchurAtFourThirds c1 c2 g W) u0 u1 +
          quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) v0 v1) ≤
        α * Kconst + α * Kc2 * (c2 - c2s) ^ 2 + α * Kg * (g - gs) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hpert1 (le_of_lt hlam)
      have hrem_nn : 0 ≤ α * (1 + (c2 - c2s) ^ 2 + (g - gs) ^ 2) := by positivity
      dsimp only [Kconst, Kc2, Kg]
      linarith
    have hδ_const : α * Kconst ≤ M / 2 := by
      have h1 : δ ≤ M / (18 * Kconst) := min_le_left _ _
      have h2 : 18 * δ * Kconst ≤ M := by
        have := (le_div_iff₀ (show 0 < 18 * Kconst by positivity)).mp h1; linarith
      have h3 : α * Kconst ≤ (9 * δ) * Kconst := mul_le_mul_of_nonneg_right hα_le_9δ (le_of_lt hKconst)
      linarith
    have hδ_c2 : α * Kc2 ≤ p2 := by
      have h1 : δ ≤ p2 / (9 * Kc2) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : 9 * δ * Kc2 ≤ p2 := by
        have := (le_div_iff₀ (show 0 < 9 * Kc2 by positivity)).mp h1; linarith
      have h3 : α * Kc2 ≤ (9 * δ) * Kc2 := mul_le_mul_of_nonneg_right hα_le_9δ (le_of_lt hKc2)
      linarith
    have hδ_g : α * Kg ≤ p3 := by
      have h1 : δ ≤ p3 / (9 * Kg) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 : 9 * δ * Kg ≤ p3 := by
        have := (le_div_iff₀ (show 0 < 9 * Kg by positivity)).mp h1; linarith
      have h3 : α * Kg ≤ (9 * δ) * Kg := mul_le_mul_of_nonneg_right hα_le_9δ (le_of_lt hKg)
      linarith
    have htc2 : α * Kc2 * (c2 - c2s) ^ 2 ≤ p2 * (c2 - c2s) ^ 2 :=
      mul_le_mul_of_nonneg_right hδ_c2 (sq_nonneg _)
    have htg : α * Kg * (g - gs) ^ 2 ≤ p3 * (g - gs) ^ 2 :=
      mul_le_mul_of_nonneg_right hδ_g (sq_nonneg _)
    linarith

/-- **Universal All-Finite-`W > 0` Strict Positive Gap Theorem (`v_W(7/5) ≥ 4/3 + δ(W) > 4/3`)**:
For EVERY fixed finite `W > 0`, there exists a strict positive margin `δ(W) > 0` such that for ALL
`t ∈ (1, 4/3 + δ(W)]` and EVERY real `(c1, c2, g)`, the two `t`-dependent Schur KYP blocks
`kypSchurAt t c1 c2 g W` and `kypSchurAt t c1 c2 g ((7/5) W)` CANNOT both be positive semidefinite.
This rules out feasible sequences `t_n ↓ 4/3` as well as exact attainment at `t = 4/3`, proving
`v_W(7/5) > 4/3` strictly for every finite `W > 0`. -/
theorem kyp_all_finite_W_strict_gap_above_four_thirds {W : ℝ} (hW : 0 < W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 1 < t → t ≤ 4 / 3 + δ → ∀ c1 c2 g : ℝ,
      ¬ ((∀ u0 u1 : ℝ, 0 ≤ quad2 (kypSchurAt t c1 c2 g W) u0 u1) ∧
         (∀ v0 v1 : ℝ, 0 ≤ quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) v0 v1)) := by
  have hWne : W ≠ 0 := ne_of_gt hW
  by_cases hle : W ≤ 1
  · have hW8 : 0 < W ^ 2 + 8 := by positivity
    have hW8ne : W ^ 2 + 8 ≠ 0 := ne_of_gt hW8
    let gs := -2 * W * (7 * W ^ 2 - 10) / (5 * (W ^ 2 + 8))
    let c2s := 11 / 8 - gs / W
    let M := -(2368 * W ^ 4 + 1045 * W ^ 2 - 3800) / (200 * (W ^ 2 + 8))
    have hM : 0 < M := by
      dsimp only [M]
      have hW2 : W ^ 2 ≤ 1 := by nlinarith
      have hW4 : W ^ 4 ≤ 1 := by nlinarith
      exact div_pos (by linarith) (by positivity)
    refine strict_gap_of_coercive_dual (W := W) (lam := 4 / W ^ 2)
      (u0 := 1) (u1 := W / 2) (v0 := 0) (v1 := 1)
      (a2 := 8) (a3 := (W ^ 2 + 8) / W ^ 2) (M := M) (k := -(1 / W)) (c2s := c2s) (gs := gs)
      (by positivity) (by norm_num) (by positivity) hM (fun c1 c2 g => ?_)
    let r1 := -(2 * W ^ 2 + W * g - 4) / 2
    have hid :
        (4 / W ^ 2) * quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (W / 2) +
          quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) 0 1 =
        -(4 / W ^ 2) * (c1 - r1) ^ 2 - 8 * ((c2 - c2s) - -(1 / W) * (g - gs)) ^ 2 -
          ((W ^ 2 + 8) / W ^ 2) * (g - gs) ^ 2 - M := by
      simp only [quad2, kypSchurAtFourThirds, r1, c2s, gs, M, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hWne, hW8ne]
      ring
    rw [hid]
    have hsq1 : 0 ≤ (4 / W ^ 2) * (c1 - r1) ^ 2 := by positivity
    linarith
  · have hge : (1 : ℝ) / 2 ≤ W := by linarith
    let A := 4032 * W ^ 2 + 2015
    let B := 18432 * W ^ 4 + 1120 * W ^ 2 + 525
    let C := 202752 * W ^ 4 + 87840 * W ^ 2 + 875
    have hA : 0 < A := by dsimp only [A]; positivity
    have hB : 0 < B := by dsimp only [B]; positivity
    have hC : 0 < C := by dsimp only [C]; positivity
    have hAne : A ≠ 0 := ne_of_gt hA
    have hBne : B ≠ 0 := ne_of_gt hB
    have hCne : C ≠ 0 := ne_of_gt hC
    have hW2 : (1 : ℝ) / 4 ≤ W ^ 2 := by nlinarith
    have h24 : 0 < 24 * W - 5 := by linarith
    have h24p : 0 < 24 * W + 5 := by linarith
    let L3 := (24 * W - 5) * (24 * W + 5) * C
    have hL3 : 0 < L3 := by dsimp only [L3]; positivity
    have hL3ne : L3 ≠ 0 := ne_of_gt hL3
    let gs := 50 * W * (405504 * W ^ 4 - 56448 * W ^ 2 + 875) / L3
    let K2g := 73728 * W ^ 3 + 20160 * W
    let K20 := 172032 * W ^ 4 + 17920 * W ^ 2 + 3675
    let k := -(K2g / (8 * B))
    let c2s := (K20 - K2g * gs) / (8 * B)
    let M := 175 * (25952256 * W ^ 6 + 17326080 * W ^ 4 - 1637440 * W ^ 2 - 18375) /
      (98304 * W ^ 4 * C)
    have hpoly : 0 < 25952256 * W ^ 6 + 17326080 * W ^ 4 - 1637440 * W ^ 2 - 18375 := by
      have : 25952256 * W ^ 6 + 17326080 * W ^ 4 - 1637440 * W ^ 2 - 18375 =
          25952256 * (W ^ 2 - 1 / 4) ^ 3 + 36790272 * (W ^ 2 - 1 / 4) ^ 2 +
          11891648 * (W ^ 2 - 1 / 4) + 1060649 := by ring
      rw [this]
      have ht : 0 ≤ W ^ 2 - 1 / 4 := by linarith
      positivity
    have hM : 0 < M := by dsimp only [M]; exact div_pos (by linarith) (by positivity)
    let a2 := (8 * B) ^ 2 / (294912 * W ^ 4 * B)
    let a3 := 7 * (32 * W ^ 2 + 15) * L3 ^ 2 / (30720 * W ^ 4 * A * B * C)
    have ha2 : 0 < a2 := by dsimp only [a2]; positivity
    have ha3 : 0 < a3 := by dsimp only [a3]; positivity
    refine strict_gap_of_coercive_dual (W := W) (lam := 7 / 5 + 21 / (32 * W ^ 2))
      (u0 := 1) (u1 := 5 / (24 * W)) (v0 := 5 / (24 * W)) (v1 := 1)
      (a2 := a2) (a3 := a3) (M := M) (k := k) (c2s := c2s) (gs := gs)
      (by positivity) ha2 ha3 hM (fun c1 c2 g => ?_)
    let q1 := 4 * W * A * c1 + (-18816 * W ^ 3 + 5760 * W ^ 2 * g - 12970 * W + 1575 * g)
    let q2 := 8 * B * c2 + (-172032 * W ^ 4 + 73728 * W ^ 3 * g - 17920 * W ^ 2 + 20160 * W * g - 3675)
    let q3 := L3 * g - 50 * W * (405504 * W ^ 4 - 56448 * W ^ 2 + 875)
    have hq2_eq : q2 = 8 * B * ((c2 - c2s) - k * (g - gs)) := by
      dsimp only [q2, c2s, k, K2g, K20]
      field_simp [hBne]; ring
    have hq3_eq : q3 = L3 * (g - gs) := by
      dsimp only [q3, gs]
      field_simp [hL3ne]
    have hid :
        (7 / 5 + 21 / (32 * W ^ 2)) *
            quad2 (kypSchurAtFourThirds c1 c2 g W) 1 (5 / (24 * W)) +
          quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) (5 / (24 * W)) 1 =
        -(q1 ^ 2 / (46080 * W ^ 4 * A)) -
        q2 ^ 2 / (294912 * W ^ 4 * B) -
        7 * (32 * W ^ 2 + 15) * q3 ^ 2 / (30720 * W ^ 4 * A * B * C) - M := by
      simp only [quad2, kypSchurAtFourThirds, q1, q2, q3, L3, M, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hWne, hAne, hBne, hCne]
      dsimp only [A, B, C]
      ring
    have hq1_nn : 0 ≤ q1 ^ 2 / (46080 * W ^ 4 * A) := by positivity
    have hterm2 : q2 ^ 2 / (294912 * W ^ 4 * B) = a2 * ((c2 - c2s) - k * (g - gs)) ^ 2 := by
      rw [hq2_eq]; dsimp only [a2]; ring
    have hterm3 : 7 * (32 * W ^ 2 + 15) * q3 ^ 2 / (30720 * W ^ 4 * A * B * C) =
        a3 * (g - gs) ^ 2 := by
      rw [hq3_eq]; dsimp only [a3]; ring
    rw [hid, hterm2, hterm3]
    linarith

/-- Exact `6 × 6` Schur complement identity linking `Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6`
at `(α = 1, κ^2 = 1, E_p = diag(2, 1/2), E_d = diag(0, -1))` to `kypSchurAt t c1 c2 g w` for ALL
`t > 1` and arbitrary symmetric storage `C = [[c1, g], [g, c2]]`. -/
theorem gyroKypBlock6_schur_identity (t c1 c2 g w : ℝ) (ht : 1 < t) (v : Fin 6 → ℝ) :
    dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t).mulVec v) =
      (v 2 - c1 * v 0 - g * v 1) ^ 2 +
      t * (v 4 + (2 / t) * v 0) ^ 2 +
      (v 3 - g * v 0 - c2 * v 1 - v 5) ^ 2 +
      (t - 1) * (v 5 + (1 / (t - 1)) * (-g * v 0 + (1 / 2 - c2) * v 1)) ^ 2 +
      quad2 (kypSchurAt t c1 c2 g w) (v 0) (v 1) := by
  have ht_ne : t ≠ 0 := by linarith
  have ht1_ne : t - 1 ≠ 0 := by linarith
  set M := Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t
  have hA00 : M 0 0 = 4 * c1 - 1 + 4 * w * g := by
    simp only [M, Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2, Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hA01 : M 0 1 = 4 * g - 2 * w * (c1 - c2) := by
    simp only [M, Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2, Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hA10 : M 1 0 = 4 * g - 2 * w * (c1 - c2) := by
    simp only [M, Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2, Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hA11 : M 1 1 = 4 * c2 - 1 - 4 * w * g := by
    simp only [M, Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2, Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hM_expand : dotProduct v (M.mulVec v) =
      M 0 0 * v 0 ^ 2 + (M 0 1 + M 1 0) * v 0 * v 1 + M 1 1 * v 1 ^ 2 -
      2 * c1 * v 0 * v 2 - 2 * g * v 0 * v 3 - 2 * g * v 1 * v 2 - 2 * c2 * v 1 * v 3 +
      v 2 ^ 2 + v 3 ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
      t * v 4 ^ 2 + t * v 5 ^ 2 := by
    have h02 : M 0 2 = -c1 := rfl
    have h03 : M 0 3 = -g := rfl
    have h04 : M 0 4 = 2 := rfl
    have h05 : M 0 5 = 0 := rfl
    have h12 : M 1 2 = -g := rfl
    have h13 : M 1 3 = -c2 := rfl
    have h14 : M 1 4 = 0 := rfl
    have h15 : M 1 5 = 1 / 2 := rfl
    have h20 : M 2 0 = -c1 := rfl
    have h21 : M 2 1 = -g := rfl
    have h22 : M 2 2 = 1 := rfl
    have h23 : M 2 3 = 0 := rfl
    have h24 : M 2 4 = 0 := rfl
    have h25 : M 2 5 = 0 := rfl
    have h30 : M 3 0 = -g := rfl
    have h31 : M 3 1 = -c2 := rfl
    have h32 : M 3 2 = 0 := rfl
    have h33 : M 3 3 = 1 := rfl
    have h34 : M 3 4 = 0 := rfl
    have h35 : M 3 5 = -1 := rfl
    have h40 : M 4 0 = 2 := rfl
    have h41 : M 4 1 = 0 := rfl
    have h42 : M 4 2 = 0 := rfl
    have h43 : M 4 3 = 0 := rfl
    have h44 : M 4 4 = t := rfl
    have h45 : M 4 5 = 0 := rfl
    have h50 : M 5 0 = 0 := rfl
    have h51 : M 5 1 = 1 / 2 := rfl
    have h52 : M 5 2 = 0 := rfl
    have h53 : M 5 3 = -1 := rfl
    have h54 : M 5 4 = 0 := rfl
    have h55 : M 5 5 = t := rfl
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      h02, h03, h04, h05, h12, h13, h14, h15, h20, h21, h22, h23, h24, h25,
      h30, h31, h32, h33, h34, h35, h40, h41, h42, h43, h44, h45,
      h50, h51, h52, h53, h54, h55]
    ring
  rw [hM_expand, hA00, hA01, hA10, hA11]
  simp only [quad2, kypSchurAt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [ht_ne, ht1_ne]
  ring

/-- Exact PSD equivalence between the full `6 × 6` `gyroKypBlock6` and its `2 × 2` Schur
complement `kypSchurAt t c1 c2 g w` for every `t > 1`. -/
theorem gyroKypBlock6_psd_iff (t c1 c2 g w : ℝ) (ht : 1 < t) :
    (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t).mulVec v)) ↔
      (∀ u0 u1 : ℝ, 0 ≤ quad2 (kypSchurAt t c1 c2 g w) u0 u1) := by
  constructor
  · intro h6 u0 u1
    let v5 : ℝ := -(1 / (t - 1)) * (-g * u0 + (1 / 2 - c2) * u1)
    let v : Fin 6 → ℝ :=
      ![u0, u1, c1 * u0 + g * u1, g * u0 + c2 * u1 + v5, -(2 / t) * u0, v5]
    have hv0 : v 0 = u0 := rfl
    have hv1 : v 1 = u1 := rfl
    have hv2 : v 2 = c1 * u0 + g * u1 := rfl
    have hv3 : v 3 = g * u0 + c2 * u1 + v5 := rfl
    have hv4 : v 4 = -(2 / t) * u0 := rfl
    have hv5 : v 5 = v5 := rfl
    have hv := h6 v
    rw [gyroKypBlock6_schur_identity t c1 c2 g w ht v, hv0, hv1, hv2, hv3, hv4, hv5] at hv
    have hzero :
        (c1 * u0 + g * u1 - c1 * u0 - g * u1) ^ 2 +
        t * (-(2 / t) * u0 + (2 / t) * u0) ^ 2 +
        (g * u0 + c2 * u1 + v5 - g * u0 - c2 * u1 - v5) ^ 2 +
        (t - 1) * (v5 + (1 / (t - 1)) * (-g * u0 + (1 / 2 - c2) * u1)) ^ 2 = 0 := by
      dsimp only [v5]; ring
    rw [hzero, zero_add] at hv
    exact hv
  · intro h2 v
    rw [gyroKypBlock6_schur_identity t c1 c2 g w ht v]
    have ht0 : 0 ≤ t := by linarith
    have ht1 : 0 ≤ t - 1 := by linarith
    have hq := h2 (v 0) (v 1)
    nlinarith only [ht0, ht1, hq,
      sq_nonneg (v 2 - c1 * v 0 - g * v 1),
      sq_nonneg (v 4 + (2 / t) * v 0),
      sq_nonneg (v 3 - g * v 0 - c2 * v 1 - v 5),
      sq_nonneg (v 5 + (1 / (t - 1)) * (-g * v 0 + (1 / 2 - c2) * v 1))]

/-- Exact SPD equivalence between the full `6 × 6` `gyroKypBlock6` and its `2 × 2` Schur
complement `kypSchurAt t c1 c2 g w` for every `t > 1`. -/
theorem gyroKypBlock6_spd_iff (t c1 c2 g w : ℝ) (ht : 1 < t) :
    (∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t).mulVec v)) ↔
      (∀ u0 u1 : ℝ, (u0 ≠ 0 ∨ u1 ≠ 0) → 0 < quad2 (kypSchurAt t c1 c2 g w) u0 u1) := by
  constructor
  · intro h6 u0 u1 hu
    let v5 : ℝ := -(1 / (t - 1)) * (-g * u0 + (1 / 2 - c2) * u1)
    let v : Fin 6 → ℝ :=
      ![u0, u1, c1 * u0 + g * u1, g * u0 + c2 * u1 + v5, -(2 / t) * u0, v5]
    have hv0 : v 0 = u0 := rfl
    have hv1 : v 1 = u1 := rfl
    have hv2 : v 2 = c1 * u0 + g * u1 := rfl
    have hv3 : v 3 = g * u0 + c2 * u1 + v5 := rfl
    have hv4 : v 4 = -(2 / t) * u0 := rfl
    have hv5 : v 5 = v5 := rfl
    have hv_ne : v ≠ 0 := by
      intro h0
      rcases hu with h | h
      · exact h (congrFun h0 0)
      · exact h (congrFun h0 1)
    have hv := h6 v hv_ne
    rw [gyroKypBlock6_schur_identity t c1 c2 g w ht v, hv0, hv1, hv2, hv3, hv4, hv5] at hv
    have hzero :
        (c1 * u0 + g * u1 - c1 * u0 - g * u1) ^ 2 +
        t * (-(2 / t) * u0 + (2 / t) * u0) ^ 2 +
        (g * u0 + c2 * u1 + v5 - g * u0 - c2 * u1 - v5) ^ 2 +
        (t - 1) * (v5 + (1 / (t - 1)) * (-g * u0 + (1 / 2 - c2) * u1)) ^ 2 = 0 := by
      dsimp only [v5]; ring
    rw [hzero, zero_add] at hv
    exact hv
  · intro h2 v hv
    rw [gyroKypBlock6_schur_identity t c1 c2 g w ht v]
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    by_cases hu : v 0 ≠ 0 ∨ v 1 ≠ 0
    · have hq := h2 (v 0) (v 1) hu
      nlinarith only [ht_pos, ht1_pos, hq,
        sq_nonneg (v 2 - c1 * v 0 - g * v 1),
        sq_nonneg (v 4 + (2 / t) * v 0),
        sq_nonneg (v 3 - g * v 0 - c2 * v 1 - v 5),
        sq_nonneg (v 5 + (1 / (t - 1)) * (-g * v 0 + (1 / 2 - c2) * v 1))]
    · push Not at hu
      rcases hu with ⟨hv0, hv1⟩
      have hq0 : quad2 (kypSchurAt t c1 c2 g w) (v 0) (v 1) = 0 := by
        rw [hv0, hv1]; unfold quad2; ring
      rw [hq0, add_zero, hv0, hv1]
      have hsimp :
          (v 2 - c1 * 0 - g * 0) ^ 2 +
          t * (v 4 + 2 / t * 0) ^ 2 +
          (v 3 - g * 0 - c2 * 0 - v 5) ^ 2 +
          (t - 1) * (v 5 + 1 / (t - 1) * (-g * 0 + (1 / 2 - c2) * 0)) ^ 2 =
          v 2 ^ 2 + t * v 4 ^ 2 + (v 3 - v 5) ^ 2 + (t - 1) * v 5 ^ 2 := by ring
      rw [hsimp]
      have hnn : 0 ≤ v 2 ^ 2 + t * v 4 ^ 2 + (v 3 - v 5) ^ 2 + (t - 1) * v 5 ^ 2 := by
        nlinarith only [ht_pos, ht1_pos, sq_nonneg (v 2), sq_nonneg (v 4),
          sq_nonneg (v 3 - v 5), sq_nonneg (v 5)]
      rcases lt_or_eq_of_le hnn with hpos | hzero
      · exact hpos
      · exfalso
        have hv2 : v 2 = 0 := by
          nlinarith only [hzero, ht_pos, ht1_pos, sq_nonneg (v 2), sq_nonneg (v 4),
            sq_nonneg (v 3 - v 5), sq_nonneg (v 5)]
        have hv4 : v 4 = 0 := by
          have : t * v 4 ^ 2 = 0 := by
            nlinarith only [hzero, ht_pos, ht1_pos, sq_nonneg (v 2), sq_nonneg (v 4),
              sq_nonneg (v 3 - v 5), sq_nonneg (v 5)]
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt ht_pos))
        have hv5 : v 5 = 0 := by
          have : (t - 1) * v 5 ^ 2 = 0 := by
            nlinarith only [hzero, ht_pos, ht1_pos, sq_nonneg (v 2), sq_nonneg (v 4),
              sq_nonneg (v 3 - v 5), sq_nonneg (v 5)]
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (ne_of_gt ht1_pos))
        have hv3 : v 3 = 0 := by
          rw [hv5] at hzero
          nlinarith only [hzero, ht_pos, ht1_pos, sq_nonneg (v 2), sq_nonneg (v 4),
            sq_nonneg (v 3)]
        apply hv
        ext i; fin_cases i <;> assumption

/-- **Boundary & Sub-Unit Full `6 × 6` KYP Infeasibility (`t ≤ 1`)**:
For EVERY `t ≤ 1` (including the singular boundary `t = 1`) and EVERY `(c1, c2, g, w)`, the full
`6 × 6` gyroscopic KYP block `gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t` is NOT positive
semidefinite. -/
theorem gyroKypBlock6_infeasible_le_one (t c1 c2 g w : ℝ) (ht : t ≤ 1) :
    ¬ (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t).mulVec v)) := by
  intro hpsd
  set M := Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g w 2 (1 / 2) 0 (-1) t
  have hA00 : M 0 0 = 4 * c1 - 1 + 4 * w * g := by
    simp only [M, Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2, Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have h02 : M 0 2 = -c1 := rfl
  have h03 : M 0 3 = -g := rfl
  have h04 : M 0 4 = 2 := rfl
  have h05 : M 0 5 = 0 := rfl
  have h20 : M 2 0 = -c1 := rfl
  have h22 : M 2 2 = 1 := rfl
  have h23 : M 2 3 = 0 := rfl
  have h24 : M 2 4 = 0 := rfl
  have h25 : M 2 5 = 0 := rfl
  have h30 : M 3 0 = -g := rfl
  have h32 : M 3 2 = 0 := rfl
  have h33 : M 3 3 = 1 := rfl
  have h34 : M 3 4 = 0 := rfl
  have h35 : M 3 5 = -1 := rfl
  have h40 : M 4 0 = 2 := rfl
  have h42 : M 4 2 = 0 := rfl
  have h43 : M 4 3 = 0 := rfl
  have h44 : M 4 4 = t := rfl
  have h45 : M 4 5 = 0 := rfl
  have h50 : M 5 0 = 0 := rfl
  have h52 : M 5 2 = 0 := rfl
  have h53 : M 5 3 = -1 := rfl
  have h54 : M 5 4 = 0 := rfl
  have h55 : M 5 5 = t := rfl
  rcases lt_or_eq_of_le ht with hlt | rfl
  · let v : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 1]
    have hv0 : v 0 = 0 := rfl
    have hv1 : v 1 = 0 := rfl
    have hv2 : v 2 = 0 := rfl
    have hv3 : v 3 = 1 := rfl
    have hv4 : v 4 = 0 := rfl
    have hv5 : v 5 = 1 := rfl
    have hq := hpsd v
    have hval : dotProduct v (M.mulVec v) = t - 1 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5,
        h33, h35, h53, h55]
      ring
    linarith
  · by_cases hg : g = 0
    · let v : Fin 6 → ℝ := ![1, 0, c1, 0, -2, 0]
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = c1 := rfl
      have hv3 : v 3 = 0 := rfl
      have hv4 : v 4 = -2 := rfl
      have hv5 : v 5 = 0 := rfl
      have hq := hpsd v
      have hval : dotProduct v (M.mulVec v) = -(c1 - 2) ^ 2 - 1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5,
          hA00, h02, h04, h20, h22, h24, h40, h42, h44, hg]
        ring
      nlinarith only [hq, hval, sq_nonneg (c1 - 2)]
    · let s : ℝ := (4 * c1 + 4 * w * g) / (2 * g)
      let v : Fin 6 → ℝ := ![1, 0, 0, s, 0, s]
      have hv0 : v 0 = 1 := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = 0 := rfl
      have hv3 : v 3 = s := rfl
      have hv4 : v 4 = 0 := rfl
      have hv5 : v 5 = s := rfl
      have hq := hpsd v
      have hval : dotProduct v (M.mulVec v) = -1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_six, hv0, hv1, hv2, hv3, hv4, hv5,
          hA00, h03, h05, h30, h33, h35, h50, h53, h55]
        dsimp only [s]
        field_simp [hg]
        ring
      linarith

/-- **Universal Full `6 × 6` KYP Strict Positive Gap Theorem (`v_W(7/5) ≥ 4/3 + δ(W) > 4/3`,
All `t ∈ ℝ`)**:
For EVERY fixed finite `W > 0`, there exists a strict positive margin `δ(W) > 0` such that for ALL
real `t ≤ 4/3 + δ(W)` (with NO lower cutoff on `t`: covering `t < 1`, the singular boundary `t = 1`,
and `1 < t ≤ 4/3 + δ(W)`) and EVERY symmetric `C = [[c1, g], [g, c2]]`, the full `6 × 6` gyroscopic
KYP blocks at `W` and `(7/5) W` CANNOT both be positive semidefinite. -/
theorem full_kyp6_all_finite_W_strict_gap_above_four_thirds {W : ℝ} (hW : 0 < W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≤ 4 / 3 + δ → ∀ c1 c2 g : ℝ,
      ¬ ((∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec v)) ∧
         (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g ((7 / 5) * W) 2 (1 / 2) 0 (-1) t).mulVec v))) := by
  rcases kyp_all_finite_W_strict_gap_above_four_thirds hW with ⟨δ, hδ, hschur⟩
  refine ⟨δ, hδ, fun t ht c1 c2 g hboth => ?_⟩
  by_cases ht1 : 1 < t
  · exact hschur t ht1 ht c1 c2 g
      ⟨(gyroKypBlock6_psd_iff t c1 c2 g W ht1).mp hboth.1,
       (gyroKypBlock6_psd_iff t c1 c2 g ((7 / 5) * W) ht1).mp hboth.2⟩
  · exact gyroKypBlock6_infeasible_le_one t c1 c2 g W (not_lt.mp ht1) hboth.1

/-- Helper for `exact_W_minus_2_lower_from_kyp`: elementary AM-GM upper bound on the `t = 4/3`
dual combination `E43` around `(7/6, 7/6, 25/(144 W))` for all `W ≥ 10`. -/
private theorem E43_upper_bound (W dc1 dc2 dg : ℝ) (hW10 : 10 ≤ W) :
    (7 / 5 + 21 / (32 * W ^ 2)) *
        quad2 (kypSchurAtFourThirds (7 / 6 + dc1) (7 / 6 + dc2) (25 / (144 * W) + dg) W) 1 (5 / (24 * W)) +
      quad2 (kypSchurAtFourThirds (7 / 6 + dc1) (7 / 6 + dc2) (25 / (144 * W) + dg) ((7 / 5) * W)) (5 / (24 * W)) 1 ≤
    -(175 / (768 * W ^ 2)) + 2 / W ^ 4 - dc2 ^ 2 - 2 * dg ^ 2 := by
  have hWpos : 0 < W := by linarith
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hW2 : (100 : ℝ) ≤ W ^ 2 := by nlinarith only [hW10]
  have hW4 : 100 * W ^ 2 ≤ W ^ 4 := by nlinarith only [hW2, sq_nonneg W]
  have hW3 : 10 * W ^ 2 ≤ W ^ 3 := by nlinarith only [hW10, sq_nonneg W]
  have hW5 : 10 * W ^ 4 ≤ W ^ 5 := by nlinarith only [hW10, sq_nonneg (W ^ 2)]
  have hE43_eq :
      (7 / 5 + 21 / (32 * W ^ 2)) *
          quad2 (kypSchurAtFourThirds (7 / 6 + dc1) (7 / 6 + dc2) (25 / (144 * W) + dg) W) 1 (5 / (24 * W)) +
        quad2 (kypSchurAtFourThirds (7 / 6 + dc1) (7 / 6 + dc2) (25 / (144 * W) + dg) ((7 / 5) * W)) (5 / (24 * W)) 1 =
      -((4032 * W ^ 2 + 2015) / (2880 * W ^ 2)) * dc1 ^ 2 -
      ((128 * W ^ 2 + 35) / (128 * W ^ 3)) * dc1 * dg +
      (35 * (704 * W ^ 2 - 75) / (55296 * W ^ 4)) * dc1 -
      ((18432 * W ^ 4 + 1120 * W ^ 2 + 525) / (4608 * W ^ 4)) * dc2 ^ 2 -
      ((128 * W ^ 2 + 35) / (32 * W ^ 3)) * dc2 * dg -
      (25 * (640 * W ^ 2 + 567) / (55296 * W ^ 4)) * dc2 -
      ((202752 * W ^ 4 + 87840 * W ^ 2 + 875) / (30720 * W ^ 4)) * dg ^ 2 -
      (5 * (105984 * W ^ 2 + 875) / (442368 * W ^ 5)) * dg -
      25 * (1161216 * W ^ 4 + 479520 * W ^ 2 + 4375) / (127401984 * W ^ 6) := by
    simp only [quad2, kypSchurAtFourThirds, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hWne]
    ring
  rw [hE43_eq]
  have hconst : -(25 * (1161216 * W ^ 4 + 479520 * W ^ 2 + 4375) / (127401984 * W ^ 6)) ≤
      -(175 / (768 * W ^ 2)) := by
    have hdiff : -(175 / (768 * W ^ 2)) -
        (-(25 * (1161216 * W ^ 4 + 479520 * W ^ 2 + 4375) / (127401984 * W ^ 6))) =
        25 * (479520 * W ^ 2 + 4375) / (127401984 * W ^ 6) := by field_simp [hWne]; ring
    have hnn : 0 ≤ 25 * (479520 * W ^ 2 + 4375) / (127401984 * W ^ 6) := by positivity
    linarith
  have hq1 : -((4032 * W ^ 2 + 2015) / (2880 * W ^ 2)) * dc1 ^ 2 ≤ -dc1 ^ 2 := by
    have hcoef : (1 : ℝ) ≤ (4032 * W ^ 2 + 2015) / (2880 * W ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith only [hcoef, sq_nonneg dc1]
  have hq2 : -((18432 * W ^ 4 + 1120 * W ^ 2 + 525) / (4608 * W ^ 4)) * dc2 ^ 2 ≤
      -4 * dc2 ^ 2 := by
    have hcoef : (4 : ℝ) ≤ (18432 * W ^ 4 + 1120 * W ^ 2 + 525) / (4608 * W ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg W]
    nlinarith only [hcoef, sq_nonneg dc2]
  have hq3 : -((202752 * W ^ 4 + 87840 * W ^ 2 + 875) / (30720 * W ^ 4)) * dg ^ 2 ≤
      -6 * dg ^ 2 := by
    have hcoef : (6 : ℝ) ≤ (202752 * W ^ 4 + 87840 * W ^ 2 + 875) / (30720 * W ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (W ^ 2), sq_nonneg W]
    nlinarith only [hcoef, sq_nonneg dg]
  have hcross1 : -((128 * W ^ 2 + 35) / (128 * W ^ 3)) * dc1 * dg ≤
      (1 / 4) * dc1 ^ 2 + (1 / 4) * dg ^ 2 := by
    have hb : (128 * W ^ 2 + 35) / (128 * W ^ 3) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnn : 0 ≤ (128 * W ^ 2 + 35) / (128 * W ^ 3) := by positivity
    nlinarith only [hb, hnn, sq_nonneg (dc1 + dg), sq_nonneg (dc1 - dg)]
  have hcross2 : -((128 * W ^ 2 + 35) / (32 * W ^ 3)) * dc2 * dg ≤
      (1 / 2) * dc2 ^ 2 + (1 / 2) * dg ^ 2 := by
    have hb : (128 * W ^ 2 + 35) / (32 * W ^ 3) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnn : 0 ≤ (128 * W ^ 2 + 35) / (32 * W ^ 3) := by positivity
    nlinarith only [hb, hnn, sq_nonneg (dc2 + dg), sq_nonneg (dc2 - dg)]
  have hinv_sq : (1 / W ^ 2) ^ 2 = 1 / W ^ 4 := by field_simp [hWne]
  have hamgm : ∀ c x : ℝ, 0 ≤ c → c ≤ 1 / W ^ 2 → c * x ≤ (1 / 2) * x ^ 2 + (1 / 2) * (1 / W ^ 4) := by
    intro c x hc0 hcb
    have hc2 : c ^ 2 ≤ 1 / W ^ 4 := by nlinarith only [hc0, hcb, hinv_sq]
    nlinarith only [hc2, sq_nonneg (x - c)]
  have hlin1 : (35 * (704 * W ^ 2 - 75) / (55296 * W ^ 4)) * dc1 ≤
      (1 / 2) * dc1 ^ 2 + (1 / 2) * (1 / W ^ 4) := by
    have hb : (35 * (704 * W ^ 2 - 75) / (55296 * W ^ 4)) ≤ 1 / W ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp : 35 * (704 * W ^ 2 - 75) * W ^ 2 = 24640 * W ^ 4 - 2625 * W ^ 2 := by ring
      rw [hexp]; linarith
    have hnn : 0 ≤ 35 * (704 * W ^ 2 - 75) / (55296 * W ^ 4) := by
      apply div_nonneg _ (by positivity); linarith
    exact hamgm _ dc1 hnn hb
  have hlin2 : -(25 * (640 * W ^ 2 + 567) / (55296 * W ^ 4)) * dc2 ≤
      (1 / 2) * dc2 ^ 2 + (1 / 2) * (1 / W ^ 4) := by
    have hb : (25 * (640 * W ^ 2 + 567) / (55296 * W ^ 4)) ≤ 1 / W ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp : 25 * (640 * W ^ 2 + 567) * W ^ 2 = 16000 * W ^ 4 + 14175 * W ^ 2 := by ring
      rw [hexp]; linarith
    have hnn : 0 ≤ 25 * (640 * W ^ 2 + 567) / (55296 * W ^ 4) := by positivity
    have h := hamgm _ (-dc2) hnn hb
    nlinarith only [h]
  have hlin3 : -(5 * (105984 * W ^ 2 + 875) / (442368 * W ^ 5)) * dg ≤
      (1 / 2) * dg ^ 2 + (1 / 2) * (1 / W ^ 4) := by
    have hb : (5 * (105984 * W ^ 2 + 875) / (442368 * W ^ 5)) ≤ 1 / W ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp : 5 * (105984 * W ^ 2 + 875) * W ^ 2 = 529920 * W ^ 4 + 4375 * W ^ 2 := by ring
      rw [hexp]; linarith
    have hnn : 0 ≤ 5 * (105984 * W ^ 2 + 875) / (442368 * W ^ 5) := by positivity
    have h := hamgm _ (-dg) hnn hb
    nlinarith only [h]
  have hW4nn : (0 : ℝ) ≤ 1 / W ^ 4 := by positivity
  have h2W4 : (2 : ℝ) / W ^ 4 = 2 * (1 / W ^ 4) := by ring
  linarith only [hconst, hq1, hq2, hq3, hcross1, hcross2, hlin1, hlin2, hlin3, hW4nn, h2W4,
    sq_nonneg dc1, sq_nonneg dc2, sq_nonneg dg]

/-- Helper: exact difference `E(t) - E(4/3)` for the two-point dual evaluation of `kypSchurAt`. -/
private theorem delta_E_eq (t c1 c2 g W lam a : ℝ) (ht : t ≠ 0) (ht1 : t - 1 ≠ 0) :
    lam * quad2 (kypSchurAt t c1 c2 g W) 1 a +
        quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) a 1 -
      (lam * quad2 (kypSchurAtFourThirds c1 c2 g W) 1 a +
        quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) a 1) =
      (lam + a ^ 2) * (3 - 4 / t) +
        (lam + a ^ 2) * g ^ 2 * (3 - 1 / (t - 1)) +
        ((1 + lam * a ^ 2) * (c2 - 1 / 2) ^ 2 + 2 * a * (1 + lam) * g * (c2 - 1 / 2)) *
          (3 - 1 / (t - 1)) := by
  simp only [quad2, kypSchurAt, kypSchurAtFourThirds, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [ht, ht1]
  ring

set_option maxHeartbeats 1000000 in
/-- **Sharp Asymptotic Lower Bound Directly from `kypSchurAt`**:
For EVERY `t2 ∈ [0, 875 / 27456)`, there exists `W0 > 0` such that for ALL `W ≥ W0` and ALL
`(c1, c2, g) ∈ ℝ^3`, the two `t`-dependent Schur KYP blocks `kypSchurAt (4/3 + t2/W^2) c1 c2 g W`
and `kypSchurAt (4/3 + t2/W^2) c1 c2 g ((7/5) W)` CANNOT both be positive semidefinite. -/
theorem exact_W_minus_2_lower_from_kyp {t2 : ℝ} (ht0 : 0 ≤ t2) (ht_lt : t2 < 875 / 27456) :
    ∃ W0 : ℝ, 0 < W0 ∧ ∀ W : ℝ, W0 ≤ W → ∀ c1 c2 g : ℝ,
      ¬ ((∀ u0 u1 : ℝ, 0 ≤ quad2 (kypSchurAt (4 / 3 + t2 / W ^ 2) c1 c2 g W) u0 u1) ∧
         (∀ v0 v1 : ℝ, 0 ≤ quad2 (kypSchurAt (4 / 3 + t2 / W ^ 2) c1 c2 g ((7 / 5) * W)) v0 v1)) := by
  set δ : ℝ := 175 / 768 - (143 / 20) * t2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  refine ⟨max 10 (Real.sqrt (200 / δ) + 1), by positivity, ?_⟩
  intro W hW c1 c2 g ⟨h1, h2⟩
  have hW10 : (10 : ℝ) ≤ W := le_trans (le_max_left _ _) hW
  have hWpos : 0 < W := by linarith
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hW2 : (100 : ℝ) ≤ W ^ 2 := by nlinarith only [hW10]
  have hW_sqrt : Real.sqrt (200 / δ) < W := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hW)
  have hW2_gt : 200 / δ < W ^ 2 := by
    have hsq : (Real.sqrt (200 / δ)) ^ 2 < W ^ 2 := by nlinarith only [hW_sqrt, Real.sqrt_nonneg (200 / δ)]
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hδW2 : 200 < W ^ 2 * δ := (div_lt_iff₀ hδ).mp hW2_gt
  set t : ℝ := 4 / 3 + t2 / W ^ 2
  have ht_ge : (4 : ℝ) / 3 ≤ t := by dsimp only [t]; linarith [div_nonneg ht0 (sq_nonneg W)]
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  set lam : ℝ := 7 / 5 + 21 / (32 * W ^ 2)
  set a : ℝ := 5 / (24 * W)
  have hE_nonneg : 0 ≤ lam * quad2 (kypSchurAt t c1 c2 g W) 1 a +
      quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) a 1 :=
    add_nonneg (mul_nonneg (by dsimp only [lam]; positivity) (h1 1 a)) (h2 a 1)
  set dc1 : ℝ := c1 - 7 / 6
  set dc2 : ℝ := c2 - 7 / 6
  set dg : ℝ := g - 25 / (144 * W)
  have hc1 : c1 = 7 / 6 + dc1 := by dsimp only [dc1]; ring
  have hc2 : c2 = 7 / 6 + dc2 := by dsimp only [dc2]; ring
  have hg : g = 25 / (144 * W) + dg := by dsimp only [dg]; ring
  set E43 : ℝ := lam * quad2 (kypSchurAtFourThirds c1 c2 g W) 1 a +
    quad2 (kypSchurAtFourThirds c1 c2 g ((7 / 5) * W)) a 1
  have hE43_le : E43 ≤ -(175 / (768 * W ^ 2)) + 2 / W ^ 4 - dc2 ^ 2 - 2 * dg ^ 2 := by
    dsimp only [E43, lam, a]; rw [hc1, hc2, hg]
    exact E43_upper_bound W dc1 dc2 dg hW10
  -- Now bound ΔE = E(t) - E(4/3)
  set α1 : ℝ := 3 - 4 / t
  set α2 : ℝ := 3 - 1 / (t - 1)
  have hα1_nn : 0 ≤ α1 := by
    dsimp only [α1]; rw [sub_nonneg, div_le_iff₀ ht_pos]; linarith
  have hα1_le : α1 ≤ (9 / 4) * t2 / W ^ 2 := by
    have h43 : (4 + 3 * (t2 / W ^ 2) : ℝ) ≠ 0 := by linarith [div_nonneg ht0 (sq_nonneg W)]
    have heq : α1 = 9 * (t2 / W ^ 2) / (4 + 3 * (t2 / W ^ 2)) := by
      have ht_eq : t = (4 + 3 * (t2 / W ^ 2)) / 3 := by dsimp only [t]; ring
      dsimp only [α1]; rw [ht_eq]; field_simp [h43]; ring
    rw [heq]
    rw [div_le_div_iff₀ (by linarith [div_nonneg ht0 (sq_nonneg W)]) (by positivity)]
    have hrew : (9 / 4) * t2 * (4 + 3 * (t2 / W ^ 2)) = 9 * t2 + (27 / 4) * t2 ^ 2 / W ^ 2 := by ring
    have hsq : 0 ≤ (27 / 4 : ℝ) * t2 ^ 2 / W ^ 2 := by positivity
    have hcancel : 9 * (t2 / W ^ 2) * W ^ 2 = 9 * t2 := by field_simp [hWne]
    linarith
  have hα2_nn : 0 ≤ α2 := by
    dsimp only [α2]; rw [sub_nonneg, div_le_iff₀ ht1_pos]; linarith
  have hα2_le : α2 ≤ 9 * t2 / W ^ 2 := by
    have h13 : (1 + 3 * (t2 / W ^ 2) : ℝ) ≠ 0 := by linarith [div_nonneg ht0 (sq_nonneg W)]
    have heq : α2 = 9 * (t2 / W ^ 2) / (1 + 3 * (t2 / W ^ 2)) := by
      have ht1_eq : t - 1 = (1 + 3 * (t2 / W ^ 2)) / 3 := by dsimp only [t]; ring
      dsimp only [α2]; rw [ht1_eq]; field_simp [h13]; ring
    rw [heq]
    rw [div_le_div_iff₀ (by linarith [div_nonneg ht0 (sq_nonneg W)]) (by positivity)]
    have hrew : 9 * t2 * (1 + 3 * (t2 / W ^ 2)) = 9 * t2 + 27 * t2 ^ 2 / W ^ 2 := by ring
    have hsq : 0 ≤ 27 * t2 ^ 2 / W ^ 2 := by positivity
    have hcancel : 9 * (t2 / W ^ 2) * W ^ 2 = 9 * t2 := by field_simp [hWne]
    linarith
  have hΔE_eq :
      lam * quad2 (kypSchurAt t c1 c2 g W) 1 a +
          quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) a 1 - E43 =
        (lam + a ^ 2) * α1 +
          (lam + a ^ 2) * g ^ 2 * α2 +
          ((1 + lam * a ^ 2) * (c2 - 1 / 2) ^ 2 + 2 * a * (1 + lam) * g * (c2 - 1 / 2)) * α2 :=
    delta_E_eq t c1 c2 g W lam a (ne_of_gt ht_pos) (ne_of_gt ht1_pos)
  have ht2_le1 : t2 ≤ 1 := by linarith
  have hlam_a : lam + a ^ 2 ≤ 7 / 5 + 1 / W ^ 2 := by
    dsimp only [lam, a]
    have hsum : 21 / (32 * W ^ 2) + (5 / (24 * W)) ^ 2 = 403 / (576 * W ^ 2) := by
      field_simp [hWne]; ring
    have hle : 403 / (576 * W ^ 2) ≤ 1 / W ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hterm1 : (lam + a ^ 2) * α1 ≤ (63 / 20) * t2 / W ^ 2 + 3 / W ^ 4 := by
    have hprod : (lam + a ^ 2) * α1 ≤ (7 / 5 + 1 / W ^ 2) * ((9 / 4) * t2 / W ^ 2) :=
      mul_le_mul hlam_a hα1_le hα1_nn (by positivity)
    have hexp : (7 / 5 + 1 / W ^ 2) * ((9 / 4) * t2 / W ^ 2) =
        (63 / 20) * t2 / W ^ 2 + (9 / 4) * t2 / W ^ 4 := by field_simp [hWne]; ring
    have hrest : (9 / 4) * t2 / W ^ 4 ≤ 3 / W ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hterm1b : (lam + a ^ 2) * g ^ 2 * α2 ≤ 18 / W ^ 4 + dg ^ 2 := by
    have hW2_100 : (1 : ℝ) / W ^ 2 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hlam_a_2 : lam + a ^ 2 ≤ 2 := by linarith
    have hα2_9 : α2 ≤ 9 / W ^ 2 := by
      have : 9 * t2 / W ^ 2 ≤ 9 / W ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg W)
      linarith
    have hcoef_W2 : (lam + a ^ 2) * α2 ≤ 18 / W ^ 2 := by
      have hp := mul_le_mul hlam_a_2 hα2_9 hα2_nn (by norm_num)
      have hrew : (2 : ℝ) * (9 / W ^ 2) = 18 / W ^ 2 := by ring
      linarith
    have hcoef_half : (lam + a ^ 2) * α2 ≤ 1 / 2 := by
      have h18 : 18 / W ^ 2 = 18 * (1 / W ^ 2) := by ring
      linarith
    have hg2_split : g ^ 2 ≤ 1 / W ^ 2 + 2 * dg ^ 2 := by
      have h1 : g ^ 2 ≤ 2 * (25 / (144 * W)) ^ 2 + 2 * dg ^ 2 := by
        rw [hg]; nlinarith only [sq_nonneg (25 / (144 * W) - dg)]
      have h2 : 2 * (25 / (144 * W)) ^ 2 ≤ 1 / W ^ 2 := by
        have hrew : 2 * (25 / (144 * W)) ^ 2 = 1250 / (20736 * W ^ 2) := by field_simp [hWne]; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    have hcoef_nn : 0 ≤ (lam + a ^ 2) * α2 := mul_nonneg (by dsimp only [lam]; positivity) hα2_nn
    have hmul : (lam + a ^ 2) * g ^ 2 * α2 ≤ ((lam + a ^ 2) * α2) * (1 / W ^ 2) +
        ((lam + a ^ 2) * α2) * (2 * dg ^ 2) := by
      have hrew : (lam + a ^ 2) * g ^ 2 * α2 = ((lam + a ^ 2) * α2) * g ^ 2 := by ring
      rw [hrew]
      nlinarith only [hcoef_nn, hg2_split]
    have hp1 : ((lam + a ^ 2) * α2) * (1 / W ^ 2) ≤ 18 / W ^ 4 := by
      have hrew : (18 / W ^ 2) * (1 / W ^ 2) = 18 / W ^ 4 := by field_simp [hWne]
      nlinarith only [hcoef_W2, show (0 : ℝ) ≤ 1 / W ^ 2 by positivity, hrew]
    have hp2 : ((lam + a ^ 2) * α2) * (2 * dg ^ 2) ≤ dg ^ 2 := by
      nlinarith only [hcoef_half, sq_nonneg dg]
    linarith
  have hterm2 :
      ((1 + lam * a ^ 2) * (c2 - 1 / 2) ^ 2 + 2 * a * (1 + lam) * g * (c2 - 1 / 2)) * α2 ≤
        4 * t2 / W ^ 2 + 150 / W ^ 4 + dc2 ^ 2 + dg ^ 2 := by
    have h21 : 21 / (32 * W ^ 2) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h1la : 1 + lam * a ^ 2 ≤ 1 + 1 / W ^ 2 := by
      dsimp only [lam, a]
      have h2 : (5 / (24 * W)) ^ 2 = 25 / (576 * W ^ 2) := by field_simp [hWne]; ring
      rw [h2]
      have hW2nn : (0 : ℝ) ≤ 1 / W ^ 2 := by positivity
      have hmul : (7 / 5 + 21 / (32 * W ^ 2)) * (25 / (576 * W ^ 2)) ≤ (12 / 5) * (25 / (576 * W ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hrew : (12 / 5 : ℝ) * (25 / (576 * W ^ 2)) = (5 / 48) * (1 / W ^ 2) := by ring
      linarith
    have h2al : 0 ≤ 2 * a * (1 + lam) ∧ 2 * a * (1 + lam) ≤ 2 / W := by
      dsimp only [lam, a]
      constructor
      · positivity
      · have hmul : 2 * (5 / (24 * W)) * (1 + (7 / 5 + 21 / (32 * W ^ 2))) ≤
            2 * (5 / (24 * W)) * (17 / 5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hrew : 2 * (5 / (24 * W)) * (17 / 5) = (17 / 12) * (1 / W) := by ring
        have hWnn : (0 : ℝ) ≤ 1 / W := by positivity
        have h2W : (2 : ℝ) / W = 2 * (1 / W) := by ring
        linarith
    have hα2_9 : α2 ≤ 9 / W ^ 2 := by
      have : 9 * t2 / W ^ 2 ≤ 9 / W ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg W)
      linarith
    have hc2_sub : c2 - 1 / 2 = 2 / 3 + dc2 := by rw [hc2]; ring
    have hW4nn : (0 : ℝ) ≤ 1 / W ^ 4 := by positivity
    have hW2_100 : (1 : ℝ) / W ^ 2 ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hamgm_gen : ∀ M K x : ℝ, 0 ≤ M → M ≤ K → M * x ≤ (1 / 2) * x ^ 2 + (1 / 2) * K ^ 2 := by
      intro M K x hM0 hMK
      have hM2 : M ^ 2 ≤ K ^ 2 := by nlinarith only [hM0, hMK]
      nlinarith only [hM2, sq_nonneg (x - M)]
    have hpartA : (1 + lam * a ^ 2) * (c2 - 1 / 2) ^ 2 * α2 ≤
        4 * t2 / W ^ 2 + 120 / W ^ 4 + (3 / 4) * dc2 ^ 2 := by
      rw [hc2_sub]
      have h1 : (1 + lam * a ^ 2) * (2 / 3 + dc2) ^ 2 * α2 ≤
          (1 + 1 / W ^ 2) * (2 / 3 + dc2) ^ 2 * α2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1la (sq_nonneg _)) hα2_nn
      have hconstA : (1 + 1 / W ^ 2) * (4 / 9) * α2 ≤ 4 * t2 / W ^ 2 + 4 / W ^ 4 := by
        have hp : (1 + 1 / W ^ 2) * (4 / 9) * α2 ≤ (1 + 1 / W ^ 2) * (4 / 9) * (9 * t2 / W ^ 2) :=
          mul_le_mul_of_nonneg_left hα2_le (by positivity)
        have hexp : (1 + 1 / W ^ 2) * (4 / 9) * (9 * t2 / W ^ 2) =
            4 * t2 / W ^ 2 + 4 * t2 / W ^ 4 := by field_simp [hWne]
        have hrem : 4 * t2 / W ^ 4 ≤ 4 / W ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hlinA : (1 + 1 / W ^ 2) * ((4 / 3) * dc2) * α2 ≤
          (1 / 2) * dc2 ^ 2 + 113 / W ^ 4 := by
        have hcoeff_nn : 0 ≤ (1 + 1 / W ^ 2) * (4 / 3) * α2 := by positivity
        have hcoeff_le : (1 + 1 / W ^ 2) * (4 / 3) * α2 ≤ 15 / W ^ 2 := by
          have hmul : (1 + 1 / W ^ 2) * (4 / 3) * α2 ≤ (3 / 2) * (9 / W ^ 2) :=
            mul_le_mul (by linarith) hα2_9 hα2_nn (by positivity)
          have hrew : (3 / 2 : ℝ) * (9 / W ^ 2) = (27 / 2) / W ^ 2 := by ring
          have hle : (27 / 2 : ℝ) / W ^ 2 ≤ 15 / W ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have hrew : (1 + 1 / W ^ 2) * ((4 / 3) * dc2) * α2 =
            ((1 + 1 / W ^ 2) * (4 / 3) * α2) * dc2 := by ring
        rw [hrew]
        have h := hamgm_gen _ (15 / W ^ 2) dc2 hcoeff_nn hcoeff_le
        have hsq : (15 / W ^ 2) ^ 2 = 225 / W ^ 4 := by field_simp [hWne]; ring
        have h113 : (1 / 2) * (225 / W ^ 4) ≤ 113 / W ^ 4 := by
          have : 113 / W ^ 4 - (1 / 2) * (225 / W ^ 4) = (1 / 2) * (1 / W ^ 4) := by ring
          linarith
        linarith
      have hquadA : (1 + 1 / W ^ 2) * dc2 ^ 2 * α2 ≤ (1 / 4) * dc2 ^ 2 := by
        have hcoef : (1 + 1 / W ^ 2) * α2 ≤ 1 / 4 := by
          have h2 : α2 ≤ 9 / 100 := by
            have : 9 / W ^ 2 = 9 * (1 / W ^ 2) := by ring
            linarith
          nlinarith only [hW2_100, hα2_nn, h2]
        nlinarith only [hcoef, sq_nonneg dc2]
      have hsplit : (1 + 1 / W ^ 2) * (2 / 3 + dc2) ^ 2 * α2 =
          (1 + 1 / W ^ 2) * (4 / 9) * α2 +
            (1 + 1 / W ^ 2) * ((4 / 3) * dc2) * α2 +
            (1 + 1 / W ^ 2) * dc2 ^ 2 * α2 := by ring
      have h4_113 : 4 / W ^ 4 + 113 / W ^ 4 ≤ 120 / W ^ 4 := by
        have : 120 / W ^ 4 - (4 / W ^ 4 + 113 / W ^ 4) = 3 * (1 / W ^ 4) := by ring
        linarith
      linarith
    have hpartB : 2 * a * (1 + lam) * g * (c2 - 1 / 2) * α2 ≤
        30 / W ^ 4 + (1 / 4) * dc2 ^ 2 + dg ^ 2 := by
      set β : ℝ := 2 * a * (1 + lam) * α2
      have hβ_nn : 0 ≤ β := mul_nonneg h2al.1 hα2_nn
      have hβ_le : β ≤ 18 / W ^ 3 := by
        have hp : β ≤ (2 / W) * (9 / W ^ 2) := mul_le_mul h2al.2 hα2_9 hα2_nn (by positivity)
        have hrew : (2 / W) * (9 / W ^ 2) = 18 / W ^ 3 := by field_simp [hWne]; ring
        linarith
      have hβ_W2 : β ≤ 2 / W ^ 2 := by
        have hle : 18 / W ^ 3 ≤ 2 / W ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hW3 : 10 * W ^ 2 ≤ W ^ 3 := by nlinarith only [hW10, sq_nonneg W]
          linarith
        linarith
      have hβ_small : β ≤ 1 / 50 := by
        have : 2 / W ^ 2 = 2 * (1 / W ^ 2) := by ring
        linarith
      have hrew : 2 * a * (1 + lam) * g * (c2 - 1 / 2) * α2 =
          β * (25 / (216 * W)) + (β * (2 / 3)) * dg +
            (β * (25 / (144 * W))) * dc2 + β * (dg * dc2) := by
        rw [hc2_sub, hg]; dsimp only [β]; ring
      rw [hrew]
      have hb1 : β * (25 / (216 * W)) ≤ 18 / W ^ 4 := by
        have hleW : 25 / (216 * W) ≤ 1 / W := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h1 : β * (25 / (216 * W)) ≤ (18 / W ^ 3) * (1 / W) :=
          mul_le_mul hβ_le hleW (by positivity) (by positivity)
        have hrew2 : (18 / W ^ 3) * (1 / W) = 18 / W ^ 4 := by field_simp [hWne]
        linarith
      have hb2 : (β * (2 / 3)) * dg ≤ (1 / 2) * dg ^ 2 + 2 / W ^ 4 := by
        have h := hamgm_gen (β * (2 / 3)) (2 / W ^ 2) dg (by positivity) (by linarith)
        have hsq : (1 / 2) * (2 / W ^ 2) ^ 2 = 2 / W ^ 4 := by field_simp [hWne]
        linarith
      have hb3 : (β * (25 / (144 * W))) * dc2 ≤ (1 / 8) * dc2 ^ 2 + 2 / W ^ 4 := by
        have hle12 : 25 / (144 * W) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
        have h2 : β * (25 / (144 * W)) ≤ 1 / W ^ 2 := by
          have hmul := mul_le_mul hβ_W2 hle12 (by positivity) (by positivity)
          have hrew2 : (2 / W ^ 2) * (1 / 2 : ℝ) = 1 / W ^ 2 := by ring
          linarith
        have h2' : 2 * (β * (25 / (144 * W))) ≤ 2 / W ^ 2 := by
          have : (2 : ℝ) * (1 / W ^ 2) = 2 / W ^ 2 := by ring
          linarith
        have h := hamgm_gen (2 * (β * (25 / (144 * W)))) (2 / W ^ 2) ((1 / 2) * dc2)
          (by positivity) h2'
        have hsq : (1 / 2) * (2 / W ^ 2) ^ 2 = 2 / W ^ 4 := by field_simp [hWne]
        have hrew3 : 2 * (β * (25 / (144 * W))) * ((1 / 2) * dc2) = (β * (25 / (144 * W))) * dc2 := by ring
        have hrew4 : (1 / 2) * ((1 / 2) * dc2) ^ 2 = (1 / 8) * dc2 ^ 2 := by ring
        linarith
      have hb4 : β * (dg * dc2) ≤ (1 / 8) * dg ^ 2 + (1 / 8) * dc2 ^ 2 := by
        nlinarith only [hβ_nn, hβ_small, sq_nonneg (dg - dc2), sq_nonneg (dg + dc2)]
      have h30 : 18 / W ^ 4 + 2 / W ^ 4 + 2 / W ^ 4 ≤ 30 / W ^ 4 := by
        have : 30 / W ^ 4 - (18 / W ^ 4 + 2 / W ^ 4 + 2 / W ^ 4) = 8 * (1 / W ^ 4) := by ring
        linarith
      linarith [sq_nonneg dg]
    have hsplit_all :
        ((1 + lam * a ^ 2) * (c2 - 1 / 2) ^ 2 + 2 * a * (1 + lam) * g * (c2 - 1 / 2)) * α2 =
          (1 + lam * a ^ 2) * (c2 - 1 / 2) ^ 2 * α2 +
            2 * a * (1 + lam) * g * (c2 - 1 / 2) * α2 := by ring
    have h150 : 120 / W ^ 4 + 30 / W ^ 4 = 150 / W ^ 4 := by ring
    linarith
  have hE_upper :
      lam * quad2 (kypSchurAt t c1 c2 g W) 1 a +
          quad2 (kypSchurAt t c1 c2 g ((7 / 5) * W)) a 1 ≤
        -(δ / W ^ 2) + 173 / W ^ 4 := by
    have hcomb : (63 / 20) * t2 / W ^ 2 + 4 * t2 / W ^ 2 - 175 / (768 * W ^ 2) = -(δ / W ^ 2) := by
      dsimp only [δ]; field_simp [hWne]; ring
    have h173 : 2 / W ^ 4 + 3 / W ^ 4 + 18 / W ^ 4 + 150 / W ^ 4 = 173 / W ^ 4 := by ring
    linarith only [hE43_le, hΔE_eq, hterm1, hterm1b, hterm2, hcomb, h173]
  have hfinal_neg : -(δ / W ^ 2) + 173 / W ^ 4 < 0 := by
    have : -(δ / W ^ 2) + 173 / W ^ 4 = (173 - W ^ 2 * δ) / W ^ 4 := by field_simp [hWne]; ring
    rw [this]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

set_option maxHeartbeats 600000 in
/-- **Matching Finite-`W` Primal Attainability Directly from `kypSchurAt`**:
For EVERY `t2 > 875 / 27456`, there exists `W0 > 0` such that for ALL `W ≥ W0`, the explicit
storage point `(c1, c2, g) = (7/6, 7/6, 25/(144 W) + 180625/(11860992 W^3))` makes BOTH
`kypSchurAt (4/3 + t2/W^2) c1 c2 g W` and `kypSchurAt (4/3 + t2/W^2) c1 c2 g ((7/5) W)` strictly
positive definite. Together with `exact_W_minus_2_lower_from_kyp`, this proves that
`875 / 27456` is the exact optimal `W^{-2}` leading coefficient of `v_W(7/5) - 4/3`. -/
theorem exact_W_minus_2_upper_attainability_from_kyp {t2 : ℝ} (ht_gt : 875 / 27456 < t2) :
    ∃ W0 : ℝ, 0 < W0 ∧ ∀ W : ℝ, W0 ≤ W →
      ∃ c1 c2 g : ℝ,
        (∀ u0 u1 : ℝ, (u0 ≠ 0 ∨ u1 ≠ 0) →
          0 < quad2 (kypSchurAt (4 / 3 + t2 / W ^ 2) c1 c2 g W) u0 u1) ∧
        (∀ v0 v1 : ℝ, (v0 ≠ 0 ∨ v1 ≠ 0) →
          0 < quad2 (kypSchurAt (4 / 3 + t2 / W ^ 2) c1 c2 g ((7 / 5) * W)) v0 v1) := by
  set ε : ℝ := t2 - 875 / 27456
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set B : ℝ := 100 * (1 + t2 ^ 2) / ε + 100 * t2 + 100
  have hB : 0 < B := by positivity
  refine ⟨Real.sqrt B + 1, by positivity, ?_⟩
  intro W hW
  have hW_sqrt : Real.sqrt B < W := by linarith
  have hWpos : 0 < W := lt_of_le_of_lt (Real.sqrt_nonneg B) hW_sqrt
  have hWne : W ≠ 0 := ne_of_gt hWpos
  have hW2_gt : B < W ^ 2 := by
    have hsq : (Real.sqrt B) ^ 2 < W ^ 2 := by nlinarith [Real.sqrt_nonneg B]
    rwa [Real.sq_sqrt (le_of_lt hB)] at hsq
  have hW2_100 : (100 : ℝ) < W ^ 2 := by dsimp only [B] at hW2_gt; linarith [show 0 ≤ 100 * (1 + t2 ^ 2) / ε by positivity, show 0 ≤ 100 * t2 by linarith]
  have ht2_pos : 0 < t2 := by linarith
  have hW2_t2 : 100 * t2 < W ^ 2 := by dsimp only [B] at hW2_gt; linarith [show 0 ≤ 100 * (1 + t2 ^ 2) / ε by positivity]
  have hW2_eps : 100 * (1 + t2 ^ 2) < W ^ 2 * ε := by
    have : 100 * (1 + t2 ^ 2) / ε < W ^ 2 := by dsimp only [B] at hW2_gt; linarith
    exact (div_lt_iff₀ hε).mp this
  set s : ℝ := t2 / W ^ 2
  have hs_pos : 0 < s := by positivity
  have hs_small : s < 1 / 100 := by
    dsimp only [s]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  set t : ℝ := 4 / 3 + s
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht1_pos : 0 < t - 1 := by dsimp only [t]; linarith
  set g : ℝ := 25 / (144 * W) + 180625 / (11860992 * W ^ 3)
  have hg_pos : 0 < g := by dsimp only [g]; positivity
  have hg_le : g ≤ 1 / (5 * W) := by
    dsimp only [g]
    have : 180625 / (11860992 * W ^ 3) ≤ 1 / (50 * W) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : 25 / (144 * W) + 1 / (50 * W) ≤ 1 / (5 * W) := by
      rw [show 25 / (144 * W) + 1 / (50 * W) = (25 * 50 + 144) / (7200 * W) by field_simp [hWne]; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hg2_le : g ^ 2 ≤ 1 / (25 * W ^ 2) := by
    have hsq : g ^ 2 ≤ (1 / (5 * W)) ^ 2 := by nlinarith
    have : (1 / (5 * W)) ^ 2 = 1 / (25 * W ^ 2) := by field_simp [hWne]; ring
    linarith
  -- Exact rational bounds on 3 - 4/t and 3 - 1/(t - 1)
  have hα1_low : (9 / 4) * s - 2 * s ^ 2 ≤ 3 - 4 / t := by
    have h43s : (4 + 3 * s : ℝ) ≠ 0 := by linarith
    have ht_eq : t = (4 + 3 * s) / 3 := by dsimp only [t]; ring
    have heq : 3 - 4 / t = 9 * s / (4 + 3 * s) := by rw [ht_eq]; field_simp [h43s]; ring
    rw [heq, le_div_iff₀ (by linarith)]
    nlinarith only [hs_pos, sq_nonneg s]
  have hα2_low : 9 * s - 27 * s ^ 2 ≤ 3 - 1 / (t - 1) := by
    have h13s : (1 + 3 * s : ℝ) ≠ 0 := by linarith
    have ht1_eq : t - 1 = (1 + 3 * s) / 3 := by dsimp only [t]; ring
    have heq : 3 - 1 / (t - 1) = 9 * s / (1 + 3 * s) := by rw [ht1_eq]; field_simp [h13s]; ring
    rw [heq, le_div_iff₀ (by linarith)]
    nlinarith only [hs_pos, sq_nonneg s]
  have hα2_up : 3 - 1 / (t - 1) ≤ 9 * s := by
    have h13s : (1 + 3 * s : ℝ) ≠ 0 := by linarith
    have ht1_eq : t - 1 = (1 + 3 * s) / 3 := by dsimp only [t]; ring
    have heq : 3 - 1 / (t - 1) = 9 * s / (1 + 3 * s) := by rw [ht1_eq]; field_simp [h13s]; ring
    rw [heq, div_le_iff₀ (by linarith)]
    nlinarith only [hs_pos, sq_nonneg s]
  -- Helper: 2x2 symmetric matrix with M 0 0 > 0 and M 0 0 * M 1 1 > M 0 1 ^ 2 is SPD
  have hspd2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, 0 < M 0 0 → M 0 1 ^ 2 < M 0 0 * M 1 1 →
      ∀ u0 u1 : ℝ, (u0 ≠ 0 ∨ u1 ≠ 0) → 0 < quad2 M u0 u1 := by
    intro M h00 hdet u0 u1 hu
    unfold quad2
    have hid : M 0 0 * (M 0 0 * u0 ^ 2 + 2 * M 0 1 * u0 * u1 + M 1 1 * u1 ^ 2) =
        (M 0 0 * u0 + M 0 1 * u1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * u1 ^ 2 := by ring
    by_cases hu1 : u1 = 0
    · subst hu1
      have hu0 : u0 ≠ 0 := hu.resolve_right (by simp)
      have : 0 < u0 ^ 2 := sq_pos_of_ne_zero hu0
      nlinarith
    · have hu1sq : 0 < u1 ^ 2 := sq_pos_of_ne_zero hu1
      have hpos : 0 < M 0 0 * (M 0 0 * u0 ^ 2 + 2 * M 0 1 * u0 * u1 + M 1 1 * u1 ^ 2) := by
        rw [hid]; nlinarith [sq_nonneg (M 0 0 * u0 + M 0 1 * u1)]
      nlinarith
  -- Common off-diagonal bound: -25 / (432 W) ≤ K_01 ≤ 0, so K_01^2 ≤ (25 / (432 W))^2
  have hK01_eq : ∀ w : ℝ, (kypSchurAt t (7 / 6) (7 / 6) g w) 0 1 =
      -(g / 3) + (2 / 3) * g * (3 - 1 / (t - 1)) := by
    intro w
    simp only [kypSchurAt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [ne_of_gt ht1_pos]; ring
  have hK01_sq : ∀ w : ℝ, ((kypSchurAt t (7 / 6) (7 / 6) g w) 0 1) ^ 2 ≤ (25 / (432 * W)) ^ 2 := by
    intro w
    rw [hK01_eq w]
    have hupper : -(g / 3) + (2 / 3) * g * (3 - 1 / (t - 1)) ≤ 0 := by
      have h1 : (2 / 3) * g * (3 - 1 / (t - 1)) ≤ (2 / 3) * g * (9 * s) :=
        mul_le_mul_of_nonneg_left hα2_up (by positivity)
      nlinarith only [hg_pos, hs_small, h1]
    have hlower : -(25 / (432 * W)) ≤ -(g / 3) + (2 / 3) * g * (3 - 1 / (t - 1)) := by
      have h1 : (2 / 3) * g * (9 * s - 27 * s ^ 2) ≤ (2 / 3) * g * (3 - 1 / (t - 1)) :=
        mul_le_mul_of_nonneg_left hα2_low (by positivity)
      have h2 : 6 * (25 / (144 * W)) * (875 / (27456 * W ^ 2)) * (1 - 3 / 100) ≤
          (2 / 3) * g * (9 * s - 27 * s ^ 2) := by
        have hg_lo : 25 / (144 * W) ≤ g := by dsimp only [g]; linarith [show (0 : ℝ) ≤ 180625 / (11860992 * W ^ 3) by positivity]
        have hs_lo : 875 / (27456 * W ^ 2) ≤ s := by
          dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [ht_gt, sq_nonneg W]
        have h9s : 9 * (875 / (27456 * W ^ 2)) * (1 - 3 / 100) ≤ 9 * s - 27 * s ^ 2 := by
          have : 9 * s - 27 * s ^ 2 = 9 * s * (1 - 3 * s) := by ring
          rw [this]
          exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hg_lo (by norm_num : (0 : ℝ) ≤ 2 / 3))
          h9s (by positivity) (by positivity)
        linarith
      have hcmp : 180625 / (35582976 * W ^ 3) ≤
          6 * (25 / (144 * W)) * (875 / (27456 * W ^ 2)) * (1 - 3 / 100) := by
        have hrew : 6 * (25 / (144 * W)) * (875 / (27456 * W ^ 2)) * (1 - 3 / 100) =
            (6 * 25 * 875 * 97) / (144 * 27456 * 100 * W ^ 3) := by field_simp [hWne]; ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [show (0 : ℝ) < W ^ 3 by positivity]
      have hg_split : -(g / 3) = -(25 / (432 * W)) - 180625 / (35582976 * W ^ 3) := by
        dsimp only [g]; field_simp [hWne]; ring
      linarith
    nlinarith only [hupper, hlower]
  refine ⟨7 / 6, 7 / 6, g, ?_, ?_⟩
  · -- Phase 1: K(t, W) ≻ 0
    have hK1_00 : 125 / (10368 * W ^ 2) < (kypSchurAt t (7 / 6) (7 / 6) g W) 0 0 := by
      have htg : (t / (t - 1)) * g ^ 2 ≤ 4 * g ^ 2 := by
        have hle4 : t / (t - 1) ≤ 4 := by
          rw [div_le_iff₀ ht1_pos]; dsimp only [t]; linarith
        nlinarith only [hle4, sq_nonneg g]
      have hge : (3 - 4 / t) + 180625 / (2965248 * W ^ 2) - 4 * g ^ 2 ≤
          (kypSchurAt t (7 / 6) (7 / 6) g W) 0 0 := by
        simp only [kypSchurAt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one]
        have h4Wg : 4 * W * g = 25 / 36 + 180625 / (2965248 * W ^ 2) := by
          dsimp only [g]; field_simp [hWne]; ring
        linarith
      have h4g2 : 4 * g ^ 2 ≤ 625 / (5184 * W ^ 2) + 1 / W ^ 4 := by
        dsimp only [g]
        have hrew : 4 * (25 / (144 * W) + 180625 / (11860992 * W ^ 3)) ^ 2 =
            625 / (5184 * W ^ 2) + (4 * 2 * 25 * 180625) / (144 * 11860992 * W ^ 4) +
              (4 * 180625 ^ 2) / (11860992 ^ 2 * W ^ 6) := by field_simp [hWne]; ring
        rw [hrew]
        have ha : (4 * 2 * 25 * 180625 : ℝ) / (144 * 11860992 * W ^ 4) ≤ 1 / (2 * W ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hW4pos : (0 : ℝ) < W ^ 4 := by positivity
          nlinarith only [hW4pos]
        have hb : (4 * 180625 ^ 2 : ℝ) / (11860992 ^ 2 * W ^ 6) ≤ 1 / (2 * W ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hW4pos : (0 : ℝ) < W ^ 4 := by positivity
          have hW6 : 100 * W ^ 4 < W ^ 6 := by nlinarith only [hW2_100, hW4pos]
          linarith
        have hhalf : 1 / (2 * W ^ 4) + 1 / (2 * W ^ 4) = 1 / W ^ 4 := by ring
        linarith
      have hcancel : (9 / 4) * (875 / (27456 * W ^ 2)) + 180625 / (2965248 * W ^ 2) -
          625 / (5184 * W ^ 2) = 125 / (10368 * W ^ 2) := by field_simp [hWne]; ring
      have hs_split : (9 / 4) * s = (9 / 4) * (875 / (27456 * W ^ 2)) + (9 / 4) * ε / W ^ 2 := by
        dsimp only [s, ε]; field_simp [hWne]; ring
      have hrem : 2 * s ^ 2 + 1 / W ^ 4 < (9 / 4) * ε / W ^ 2 := by
        have hrew : 2 * s ^ 2 + 1 / W ^ 4 = (2 * t2 ^ 2 + 1) / W ^ 4 := by
          dsimp only [s]; field_simp [hWne]
        rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hW2pos : (0 : ℝ) < W ^ 2 := by positivity
        nlinarith only [hW2_eps, hW2pos, sq_nonneg t2]
      linarith
    have hK1_11 : (5 : ℝ) / 18 ≤ (kypSchurAt t (7 / 6) (7 / 6) g W) 1 1 := by
      have heq : (kypSchurAt t (7 / 6) (7 / 6) g W) 1 1 =
          5 / 18 + (4 / 9) * (3 - 1 / (t - 1)) - 180625 / (2965248 * W ^ 2) - g ^ 2 := by
        simp only [kypSchurAt, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h4Wg : 4 * W * g = 25 / 36 + 180625 / (2965248 * W ^ 2) := by
          dsimp only [g]; field_simp [hWne]; ring
        rw [h4Wg]; ring
      rw [heq]
      have h1 : 4 * s - 12 * s ^ 2 ≤ (4 / 9) * (3 - 1 / (t - 1)) := by linarith
      have h2 : (97 / 25) * (875 / (27456 * W ^ 2)) ≤ 4 * s - 12 * s ^ 2 := by
        have hs_lo : 875 / (27456 * W ^ 2) ≤ s := by
          dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [ht_gt, sq_nonneg W]
        nlinarith only [hs_lo, hs_pos, hs_small]
      have hnum : 180625 / (2965248 * W ^ 2) + 1 / (25 * W ^ 2) ≤
          (97 / 25) * (875 / (27456 * W ^ 2)) := by
        have hrew : (97 / 25) * (875 / (27456 * W ^ 2)) -
            (180625 / (2965248 * W ^ 2) + 1 / (25 * W ^ 2)) =
            (97 * 875 / (25 * 27456) - 180625 / 2965248 - 1 / 25) / W ^ 2 := by
          field_simp [hWne]; ring
        have hpos_c : (0 : ℝ) ≤ 97 * 875 / (25 * 27456) - 180625 / 2965248 - 1 / 25 := by norm_num
        have hnn : 0 ≤ (97 * 875 / (25 * 27456) - 180625 / 2965248 - 1 / 25) / W ^ 2 :=
          div_nonneg hpos_c (by positivity)
        linarith
      linarith
    exact hspd2 _ (lt_trans (by positivity) hK1_00) (by
      have hprod : (25 / (432 * W)) ^ 2 <
          (kypSchurAt t (7 / 6) (7 / 6) g W) 0 0 * (kypSchurAt t (7 / 6) (7 / 6) g W) 1 1 := by
        have hsq_eq : (25 / (432 * W)) ^ 2 = (125 / (10368 * W ^ 2)) * (5 / 18) := by
          field_simp [hWne]; ring
        rw [hsq_eq]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hK1_00 (by norm_num))
          (mul_le_mul_of_nonneg_left hK1_11 (le_of_lt (lt_trans (by positivity) hK1_00)))
      exact lt_of_le_of_lt (hK01_sq W) hprod)
  · -- Phase 2: K(t, (7/5) W) ≻ 0
    have hKr_00 : (5 : ℝ) / 18 ≤ (kypSchurAt t (7 / 6) (7 / 6) g ((7 / 5) * W)) 0 0 := by
      have htg : (t / (t - 1)) * g ^ 2 ≤ 4 * g ^ 2 := by
        have hle4 : t / (t - 1) ≤ 4 := by
          rw [div_le_iff₀ ht1_pos]; dsimp only [t]; linarith
        nlinarith only [hle4, sq_nonneg g]
      have hge : 5 / 18 + (3 - 4 / t) + 7 * 180625 / (5 * 2965248 * W ^ 2) - 4 * g ^ 2 ≤
          (kypSchurAt t (7 / 6) (7 / 6) g ((7 / 5) * W)) 0 0 := by
        simp only [kypSchurAt, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one]
        have h4Wg : 4 * ((7 / 5) * W) * g = 35 / 36 + 7 * 180625 / (5 * 2965248 * W ^ 2) := by
          dsimp only [g]; field_simp [hWne]; ring
        linarith
      have h4g2 : 4 * g ^ 2 ≤ 625 / (5184 * W ^ 2) + 1 / W ^ 4 := by
        dsimp only [g]
        have hrew : 4 * (25 / (144 * W) + 180625 / (11860992 * W ^ 3)) ^ 2 =
            625 / (5184 * W ^ 2) + (4 * 2 * 25 * 180625) / (144 * 11860992 * W ^ 4) +
              (4 * 180625 ^ 2) / (11860992 ^ 2 * W ^ 6) := by field_simp [hWne]; ring
        rw [hrew]
        have hW4pos : (0 : ℝ) < W ^ 4 := by positivity
        have hW6 : 100 * W ^ 4 < W ^ 6 := by nlinarith only [hW2_100, hW4pos]
        have ha : (4 * 2 * 25 * 180625 : ℝ) / (144 * 11860992 * W ^ 4) ≤ 1 / (2 * W ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hb : (4 * 180625 ^ 2 : ℝ) / (11860992 ^ 2 * W ^ 6) ≤ 1 / (2 * W ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hhalf : 1 / (2 * W ^ 4) + 1 / (2 * W ^ 4) = 1 / W ^ 4 := by ring
        linarith
      have hs_lo : 875 / (27456 * W ^ 2) ≤ s := by
        dsimp only [s]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [ht_gt, sq_nonneg W]
      have hlin : 2 * (875 / (27456 * W ^ 2)) ≤ (9 / 4) * s - 2 * s ^ 2 := by
        nlinarith only [hs_lo, hs_pos, hs_small]
      have hnum : 625 / (5184 * W ^ 2) + 1 / W ^ 4 ≤
          2 * (875 / (27456 * W ^ 2)) + 7 * 180625 / (5 * 2965248 * W ^ 2) := by
        have hrew : 2 * (875 / (27456 * W ^ 2)) + 7 * 180625 / (5 * 2965248 * W ^ 2) -
            625 / (5184 * W ^ 2) =
            (2 * 875 / 27456 + 7 * 180625 / (5 * 2965248) - 625 / 5184) / W ^ 2 := by
          field_simp [hWne]
        have hc : (1 : ℝ) / 100 ≤ 2 * 875 / 27456 + 7 * 180625 / (5 * 2965248) - 625 / 5184 := by norm_num
        have h1 : 1 / W ^ 4 ≤ (1 / 100) / W ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hW2pos : (0 : ℝ) < W ^ 2 := by positivity
          nlinarith only [hW2_100, hW2pos]
        have h2 : (1 / 100) / W ^ 2 ≤
            (2 * 875 / 27456 + 7 * 180625 / (5 * 2965248) - 625 / 5184) / W ^ 2 :=
          div_le_div_of_nonneg_right hc (sq_nonneg W)
        linarith
      linarith
    have hKr_11 : 125 / (10368 * W ^ 2) < (kypSchurAt t (7 / 6) (7 / 6) g ((7 / 5) * W)) 1 1 := by
      have heq : (kypSchurAt t (7 / 6) (7 / 6) g ((7 / 5) * W)) 1 1 =
          (4 / 9) * (3 - 1 / (t - 1)) - 7 * 180625 / (5 * 2965248 * W ^ 2) - g ^ 2 := by
        simp only [kypSchurAt, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have h4Wg : 4 * ((7 / 5) * W) * g = 35 / 36 + 7 * 180625 / (5 * 2965248 * W ^ 2) := by
          dsimp only [g]; field_simp [hWne]; ring
        rw [h4Wg]; ring
      rw [heq]
      have hg2_tight : g ^ 2 ≤ 625 / (20736 * W ^ 2) + 1 / W ^ 4 := by
        dsimp only [g]
        have hrew : (25 / (144 * W) + 180625 / (11860992 * W ^ 3)) ^ 2 =
            625 / (20736 * W ^ 2) + (2 * 25 * 180625) / (144 * 11860992 * W ^ 4) +
              (180625 ^ 2) / (11860992 ^ 2 * W ^ 6) := by field_simp [hWne]; ring
        rw [hrew]
        have hW4pos : (0 : ℝ) < W ^ 4 := by positivity
        have hW6 : 100 * W ^ 4 < W ^ 6 := by nlinarith only [hW2_100, hW4pos]
        have ha : (2 * 25 * 180625 : ℝ) / (144 * 11860992 * W ^ 4) ≤ 1 / (2 * W ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hb : (180625 ^ 2 : ℝ) / (11860992 ^ 2 * W ^ 6) ≤ 1 / (2 * W ^ 4) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hhalf : 1 / (2 * W ^ 4) + 1 / (2 * W ^ 4) = 1 / W ^ 4 := by ring
        linarith
      have hcancel : 4 * (875 / (27456 * W ^ 2)) - 7 * 180625 / (5 * 2965248 * W ^ 2) -
          625 / (20736 * W ^ 2) = 125 / (10368 * W ^ 2) := by field_simp [hWne]; ring
      have hs_split : 4 * s = 4 * (875 / (27456 * W ^ 2)) + 4 * ε / W ^ 2 := by
        dsimp only [s, ε]; field_simp [hWne]; ring
      have hrem : 12 * s ^ 2 + 1 / W ^ 4 < 4 * ε / W ^ 2 := by
        have hrew : 12 * s ^ 2 + 1 / W ^ 4 = (12 * t2 ^ 2 + 1) / W ^ 4 := by
          dsimp only [s]; field_simp [hWne]
        rw [hrew, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hW2pos : (0 : ℝ) < W ^ 2 := by positivity
        nlinarith only [hW2_eps, hW2pos, sq_nonneg t2]
      linarith
    exact hspd2 _ (lt_of_lt_of_le (by norm_num) hKr_00) (by
      have hprod : (25 / (432 * W)) ^ 2 <
          (kypSchurAt t (7 / 6) (7 / 6) g ((7 / 5) * W)) 0 0 *
            (kypSchurAt t (7 / 6) (7 / 6) g ((7 / 5) * W)) 1 1 := by
        have hsq_eq : (25 / (432 * W)) ^ 2 = (5 / 18) * (125 / (10368 * W ^ 2)) := by
          field_simp [hWne]; ring
        rw [hsq_eq]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hKr_11 (by norm_num))
          (mul_le_mul_of_nonneg_right hKr_00 (le_of_lt (lt_trans (by positivity) hKr_11)))
      exact lt_of_le_of_lt (hK01_sq ((7 / 5) * W)) hprod)

/-- **Full `6 × 6gyroKypBlock6` Exact `875 / 27456` Threshold**:
Combines `gyroKypBlock6_psd_iff` / `gyroKypBlock6_spd_iff` with the two-sided
`kypSchurAt` theorems to establish both infeasibility for `t2 ∈ [0, 875/27456)` and strict
feasibility for `t2 > 875/27456` directly on the full `6 × 6` `gyroKypBlock6`. -/
theorem gyroKypBlock6_W_minus_2_exact_threshold :
    (∀ t2 : ℝ, 0 ≤ t2 → t2 < 875 / 27456 →
      ∃ W0 : ℝ, 0 < W0 ∧ ∀ W : ℝ, W0 ≤ W → ∀ c1 c2 g : ℝ,
        ¬ ((∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
                1 1 c1 c2 g W 2 (1 / 2) 0 (-1) (4 / 3 + t2 / W ^ 2)).mulVec v)) ∧
           (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
                1 1 c1 c2 g ((7 / 5) * W) 2 (1 / 2) 0 (-1) (4 / 3 + t2 / W ^ 2)).mulVec v)))) ∧
    (∀ t2 : ℝ, 875 / 27456 < t2 →
      ∃ W0 : ℝ, 0 < W0 ∧ ∀ W : ℝ, W0 ≤ W →
        ∃ c1 c2 g : ℝ,
          (∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
                1 1 c1 c2 g W 2 (1 / 2) 0 (-1) (4 / 3 + t2 / W ^ 2)).mulVec v)) ∧
          (∀ v : Fin 6 → ℝ, v ≠ 0 → 0 < dotProduct v
              ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
                1 1 c1 c2 g ((7 / 5) * W) 2 (1 / 2) 0 (-1) (4 / 3 + t2 / W ^ 2)).mulVec v))) := by
  constructor
  · intro t2 ht0 ht_lt
    rcases exact_W_minus_2_lower_from_kyp ht0 ht_lt with ⟨W0, hW0, hno⟩
    refine ⟨W0, hW0, fun W hW c1 c2 g ⟨h1, h2⟩ => ?_⟩
    have ht1 : 1 < 4 / 3 + t2 / W ^ 2 := by
      have : 0 ≤ t2 / W ^ 2 := div_nonneg ht0 (sq_nonneg W)
      linarith
    exact hno W hW c1 c2 g
      ⟨(gyroKypBlock6_psd_iff _ c1 c2 g W ht1).mp h1,
       (gyroKypBlock6_psd_iff _ c1 c2 g ((7 / 5) * W) ht1).mp h2⟩
  · intro t2 ht_gt
    rcases exact_W_minus_2_upper_attainability_from_kyp ht_gt with ⟨W0, hW0, hyes⟩
    refine ⟨W0, hW0, fun W hW => ?_⟩
    rcases hyes W hW with ⟨c1, c2, g, h1, h2⟩
    have ht1 : 1 < 4 / 3 + t2 / W ^ 2 := by
      have : 0 ≤ t2 / W ^ 2 := div_nonneg (by linarith) (sq_nonneg W)
      linarith
    exact ⟨c1, c2, g,
      (gyroKypBlock6_spd_iff _ c1 c2 g W ht1).mpr h1,
      (gyroKypBlock6_spd_iff _ c1 c2 g ((7 / 5) * W) ht1).mpr h2⟩

/-- **Conditional `W^{-2}` Scalar Lower Bound & Equality Criterion**:
Given the asymptotic Schur inequality `(143/20) t_2 - (24192/125) x_2^2 - 175/768 ≥ 0`,
necessarily `t_2 ≥ 875 / 27456`, with equality `t_2 = 875 / 27456` if and only if BOTH the slack
vanishes (`(143/20) t_2 - (24192/125) x_2^2 - 175/768 = 0`) AND `x_2 = 0`. -/
theorem exact_W_minus_2_leading_coefficient (t2 x2 : ℝ)
    (h : 0 ≤ (143 : ℝ) / 20 * t2 - 24192 / 125 * x2 ^ 2 - 175 / 768) :
    (875 : ℝ) / 27456 ≤ t2 ∧
      (t2 = 875 / 27456 ↔
        ((143 : ℝ) / 20 * t2 - 24192 / 125 * x2 ^ 2 - 175 / 768 = 0 ∧ x2 = 0)) := by
  have hx : 0 ≤ x2 ^ 2 := sq_nonneg x2
  refine ⟨by linarith, ?_⟩
  constructor
  · intro ht
    rw [ht] at h ⊢
    have hx0 : x2 ^ 2 = 0 := by linarith
    have hx_eq : x2 = 0 := sq_eq_zero_iff.mp hx0
    exact ⟨by rw [hx_eq]; norm_num, hx_eq⟩
  · rintro ⟨hslack, hx0⟩
    rw [hx0] at hslack
    linarith

/-! ## Section 5: Physical 4x4 Descriptor Determinant & Sonic Pencil -/

/-- Exact `T1.24 × 4` physical descriptor matrix `M(r)`. -/
def shockDescriptorM (r k D u a l j e t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![k * D * r - u * (j / a + e), -u * t, u * (1 - a) / a, 0;
     j / a, k * r, -(1 - a) / a, 0;
     0, 0, r, -1;
     j, 0, -1, a * l ^ 2 * r]

/-- Exact `T1.2` physical characteristic quartic `d(r)`. -/
def shockDescriptorD (r k D u a l j e t : ℝ) : ℝ :=
  a * k ^ 2 * D * l ^ 2 * r ^ 4 - k * u * l ^ 2 * (j + a * e) * r ^ 3 +
    (u * t * j * l ^ 2 - k ^ 2 * D) * r ^ 2 + k * u * (j + e) * r - u * t * j

/-- `T1.2`: exact symbolic `4 × 4` determinant identity `det(M(r)) = d(r)`. -/
theorem physical_descriptor_det_identity (r k D u a l j e t : ℝ) (ha : a ≠ 0) :
    (shockDescriptorM r k D u a l j e t).det = shockDescriptorD r k D u a l j e t := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, shockDescriptorM, shockDescriptorD, Matrix.det_fin_three,
    Fin.succAbove]
  field_simp [ha]
  ring

/-- Complexified `T1.24 × 4` physical descriptor matrix `M(r)` for complex `r ∈ ℂ`. -/
def shockDescriptorMC (r : ℂ) (k D u a l j e t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(k : ℂ) * D * r - u * (j / a + e), -(u : ℂ) * t, (u : ℂ) * (1 - a) / a, 0;
     (j : ℂ) / a, (k : ℂ) * r, -(1 - (a : ℂ)) / a, 0;
     0, 0, r, -1;
     (j : ℂ), 0, -1, (a : ℂ) * l ^ 2 * r]

/-- Complexified mistranscribed prompt polynomial `p_supplied(r)` over `ℂ`. -/
def boxSuppliedPolyC (r : ℂ) (k D u a l j e t : ℝ) : ℂ :=
  let C : ℂ := (u : ℂ) * (t : ℂ) * (j : ℂ)
  (k : ℂ) ^ 2 * (a : ℂ) * (D : ℂ) * (l : ℂ) ^ 2 * r ^ 4 +
    (k : ℂ) * (l : ℂ) ^ 2 * ((j : ℂ) + (a : ℂ) * (e : ℂ)) * r ^ 3 -
    ((k : ℂ) ^ 2 * (D : ℂ) + (a : ℂ) * C * (l : ℂ) ^ 2) * r ^ 2 -
    (k : ℂ) * ((j : ℂ) + (e : ℂ)) * r + C

/-- `T1.1` refutation of the mistranscribed prompt polynomial over `ℂ`: at
`(s, A, a, λ, κ_-) = (6/5, 4, 1/2, 1, 1)` (`u = 1, D = 1/3, j = 1/4, e = -1/3, t = -4/3, a = 1/2, l = 1, k = 1`),
`12 p_supplied(r) = (r^2 + 1)(2 r^2 + r - 4)` over `ℂ`, so `p_supplied(i) = 0`, whereas the
specialized complexified physical `4 × 4` descriptor determinant obeys `det(M(i)) = 7/6 ≠ 0`. -/
theorem prompt_formula_false_hopf_refutation (r : ℂ) :
    let u : ℝ := 1
    let D : ℝ := 1 / 3
    let j : ℝ := 1 / 4
    let e : ℝ := -(1 / 3)
    let t : ℝ := -(4 / 3)
    let a : ℝ := 1 / 2
    let l : ℝ := 1
    let k : ℝ := 1
    12 * boxSuppliedPolyC r k D u a l j e t = (r ^ 2 + 1) * (2 * r ^ 2 + r - 4) ∧
      boxSuppliedPolyC Complex.I k D u a l j e t = 0 ∧
      (shockDescriptorMC Complex.I k D u a l j e t).det = (7 / 6 : ℂ) ∧
      (shockDescriptorMC Complex.I k D u a l j e t).det ≠ 0 := by
  have hdet : (shockDescriptorMC Complex.I 1 (1 / 3) 1 (1 / 2) 1 (1 / 4) (-(1 / 3)) (-(4 / 3))).det = (7 / 6 : ℂ) := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, shockDescriptorMC, Matrix.det_fin_three, Fin.succAbove]
    apply Complex.ext <;> simp <;> norm_num
  refine ⟨?_, ?_, hdet, ?_⟩
  · unfold boxSuppliedPolyC; push_cast; ring
  · unfold boxSuppliedPolyC; push_cast
    apply Complex.ext <;> simp <;> norm_num
  · rw [hdet]; norm_num

/-- Exact imaginary-axis real/imaginary split of the complexified physical `4 × 4` descriptor
determinant `det(M(i ω))`: proves directly that `Re det(M(i ω))` and `Im det(M(i ω))` equal the
closed-form expressions analyzed in `physical_no_finite_hopf`. -/
theorem complex_descriptor_det_imag_axis (k D u a l j e t ω : ℝ) (ha : a ≠ 0) :
    ((shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det).re =
        k ^ 2 * D * ω ^ 2 * (1 + a * l ^ 2 * ω ^ 2) - u * t * j * (1 + l ^ 2 * ω ^ 2) ∧
      ((shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det).im =
        k * u * ω * ((j + e) + l ^ 2 * (j + a * e) * ω ^ 2) := by
  have hdet :
      (shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det =
        ((k ^ 2 * D * ω ^ 2 * (1 + a * l ^ 2 * ω ^ 2) - u * t * j * (1 + l ^ 2 * ω ^ 2) : ℝ) : ℂ) +
          ((k * u * ω * ((j + e) + l ^ 2 * (j + a * e) * ω ^ 2) : ℝ) : ℂ) * Complex.I := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, shockDescriptorMC, Matrix.det_fin_three, Fin.succAbove]
    field_simp [haC]
    ring_nf
    simp only [hI4, hI3, hI2]
    ring
  rw [hdet]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- `T1.2` all-`λ` no-finite-Hopf theorem: for all `k, u, a, l > 0` and all `ω ∈ ℝ`,
`Re det(M(i ω))` and `Im det(M(i ω))` never vanish simultaneously across all physical regimes
(upstream `D ≥ 0, u t j < 0`; transonic downstream / sonic fold `D ≤ 0, u t j > 0`; subcritical
downstream `j < 0, e < 0, u t j > 0`), hence `det(M(i ω)) ≠ 0` in `ℂ`. -/
theorem physical_no_finite_hopf (k D u a l j e t ω : ℝ)
    (hk : 0 < k) (hu : 0 < u) (ha : 0 < a) (hl : 0 < l)
    (hregime : (0 ≤ D ∧ u * t * j < 0) ∨ (D ≤ 0 ∧ 0 < u * t * j) ∨
      (j < 0 ∧ e < 0 ∧ 0 < u * t * j)) :
    k ^ 2 * D * ω ^ 2 * (1 + a * l ^ 2 * ω ^ 2) - u * t * j * (1 + l ^ 2 * ω ^ 2) ≠ 0 ∨
      k * u * ω * ((j + e) + l ^ 2 * (j + a * e) * ω ^ 2) ≠ 0 := by
  have h1 : 0 < 1 + a * l ^ 2 * ω ^ 2 := by positivity
  have h2 : 0 < 1 + l ^ 2 * ω ^ 2 := by positivity
  rcases hregime with ⟨hD, hC⟩ | ⟨hD, hC⟩ | ⟨hj, he, hC⟩
  · left
    have hterm1 : 0 ≤ k ^ 2 * D * ω ^ 2 * (1 + a * l ^ 2 * ω ^ 2) := by positivity
    have hterm2 : u * t * j * (1 + l ^ 2 * ω ^ 2) < 0 := mul_neg_of_neg_of_pos hC h2
    linarith
  · left
    have hterm1 : k ^ 2 * D * ω ^ 2 * (1 + a * l ^ 2 * ω ^ 2) ≤ 0 := by
      have : 0 ≤ k ^ 2 * ω ^ 2 * (1 + a * l ^ 2 * ω ^ 2) := by positivity
      nlinarith
    have hterm2 : 0 < u * t * j * (1 + l ^ 2 * ω ^ 2) := mul_pos hC h2
    linarith
  · by_cases hω : ω = 0
    · left
      subst hω
      intro h0
      linarith
    · right
      have hje : j + e < 0 := by linarith
      have hjae : j + a * e < 0 := by nlinarith
      have hbr : (j + e) + l ^ 2 * (j + a * e) * ω ^ 2 < 0 := by nlinarith [sq_nonneg (l * ω)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt hk) (ne_of_gt hu)) hω) (ne_of_lt hbr)

/-- Complex-determinant corollary of `complex_descriptor_det_imag_axis` and
`physical_no_finite_hopf`: `det(M(i ω)) ≠ 0` in `ℂ` for every real `ω`. -/
theorem complex_descriptor_no_finite_hopf (k D u a l j e t ω : ℝ)
    (hk : 0 < k) (hu : 0 < u) (ha : 0 < a) (hl : 0 < l)
    (hregime : (0 ≤ D ∧ u * t * j < 0) ∨ (D ≤ 0 ∧ 0 < u * t * j) ∨
      (j < 0 ∧ e < 0 ∧ 0 < u * t * j)) :
    (shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det ≠ 0 := by
  intro hzero
  have ⟨hre, him⟩ := complex_descriptor_det_imag_axis k D u a l j e t ω (ne_of_gt ha)
  have hre0 : ((shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det).re = 0 := by
    rw [hzero]; simp
  have him0 : ((shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det).im = 0 := by
    rw [hzero]; simp
  rcases physical_no_finite_hopf k D u a l j e t ω hk hu ha hl hregime with h1 | h2
  · exact h1 (hre.symm.trans hre0)
  · exact h2 (him.symm.trans him0)

/-- **`T1.2` Unconditional Upstream Physical Shock No-Finite-Hopf Theorem**:
Instantiates `complex_descriptor_no_finite_hopf` directly on the exact physical upstream shock
equilibrium (`u_- = 1`, `D_- = 1 - 4 / (5 s)`, `j_- = 3 (s - 1) / (2 s)`,
`e_- = -A (5 s - 3) / (25 s^2)`, `t_- = -2 A / (5 s)`) for EVERY `s > 1` and `k, A, a, l > 0`,
proving `det(M_-(i ω)) ≠ 0` for all `ω ∈ ℝ`. -/
theorem upstream_physical_no_finite_hopf (s A a l k ω : ℝ)
    (hs : 1 < s) (hA : 0 < A) (ha : 0 < a) (hl : 0 < l) (hk : 0 < k) :
    let u : ℝ := 1
    let D : ℝ := 1 - 4 / (5 * s)
    let j : ℝ := 3 * (s - 1) / (2 * s)
    let e : ℝ := -(A * (5 * s - 3) / (25 * s ^ 2))
    let t : ℝ := -(2 * A / (5 * s))
    (shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det ≠ 0 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  refine complex_descriptor_no_finite_hopf k (1 - 4 / (5 * s)) 1 a l
    (3 * (s - 1) / (2 * s)) (-(A * (5 * s - 3) / (25 * s ^ 2))) (-(2 * A / (5 * s))) ω
    hk (by norm_num) ha hl (Or.inl ⟨?_, ?_⟩)
  · have h4 : 4 / (5 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  · have ht_neg : -(2 * A / (5 * s)) < 0 := by
      have : 0 < 2 * A / (5 * s) := by positivity
      linarith
    have hj_pos : 0 < 3 * (s - 1) / (2 * s) := by positivity
    nlinarith only [ht_neg, hj_pos]

/-- **`T1.2` Unconditional Downstream Physical Shock No-Finite-Hopf Theorem (All `s > 1`)**:
Instantiates `complex_descriptor_no_finite_hopf` directly on the exact physical downstream shock
equilibrium (`u_+ = (s + 3) / (4 s)`, `D_+ = (s + 3)(19 - 15 s) / (80 s^2)`,
`j_+ = -3 (s - 1) / (2 s)`, `e_+ = -A (9 - 5 s)(5 s - 1) / (50 s (s + 3))`,
`t_+ = -2 A (5 s - 1) / (5 (s + 3))`) for EVERY `s > 1` (covering subcritical `1 < s < 19/15`,
the sonic fold `s = 19/15`, and transonic `s > 19/15`) and EVERY `k, A, a, l > 0`, proving
`det(M_+(i ω)) ≠ 0` for all `ω ∈ ℝ`. -/
theorem downstream_physical_no_finite_hopf (s A a l k ω : ℝ)
    (hs : 1 < s) (hA : 0 < A) (ha : 0 < a) (hl : 0 < l) (hk : 0 < k) :
    let u : ℝ := (s + 3) / (4 * s)
    let D : ℝ := (s + 3) * (19 - 15 * s) / (80 * s ^ 2)
    let j : ℝ := -(3 * (s - 1) / (2 * s))
    let e : ℝ := -(A * (9 - 5 * s) * (5 * s - 1) / (50 * s * (s + 3)))
    let t : ℝ := -(2 * A * (5 * s - 1) / (5 * (s + 3)))
    (shockDescriptorMC (Complex.I * (ω : ℂ)) k D u a l j e t).det ≠ 0 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have h5s1 : 0 < 5 * s - 1 := by linarith
  have hs3 : 0 < s + 3 := by linarith
  have hu_pos : 0 < (s + 3) / (4 * s) := by positivity
  have hj_neg : -(3 * (s - 1) / (2 * s)) < 0 := by
    have : 0 < 3 * (s - 1) / (2 * s) := by positivity
    linarith
  have ht_neg : -(2 * A * (5 * s - 1) / (5 * (s + 3))) < 0 := by
    have : 0 < 2 * A * (5 * s - 1) / (5 * (s + 3)) := by positivity
    linarith
  have hutj_pos : 0 < ((s + 3) / (4 * s)) * (-(2 * A * (5 * s - 1) / (5 * (s + 3)))) *
      (-(3 * (s - 1) / (2 * s))) := by
    have hprod : 0 < (-(2 * A * (5 * s - 1) / (5 * (s + 3)))) * (-(3 * (s - 1) / (2 * s))) :=
      mul_pos_of_neg_of_neg ht_neg hj_neg
    nlinarith only [hu_pos, hprod]
  refine complex_descriptor_no_finite_hopf k ((s + 3) * (19 - 15 * s) / (80 * s ^ 2))
    ((s + 3) / (4 * s)) a l (-(3 * (s - 1) / (2 * s)))
    (-(A * (9 - 5 * s) * (5 * s - 1) / (50 * s * (s + 3))))
    (-(2 * A * (5 * s - 1) / (5 * (s + 3)))) ω hk hu_pos ha hl ?_
  by_cases hsonic : 19 / 15 ≤ s
  · refine Or.inr (Or.inl ⟨?_, hutj_pos⟩)
    have h19 : 19 - 15 * s ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs3) h19) (by positivity)
  · refine Or.inr (Or.inr ⟨hj_neg, ?_, hutj_pos⟩)
    have h9 : 0 < 9 - 5 * s := by linarith
    have he_pos : 0 < A * (9 - 5 * s) * (5 * s - 1) / (50 * s * (s + 3)) := by positivity
    linarith

/-- Helper for `subcritical_brackets_and_sonic_cubic`: IVT proof that the `s = 19/15` sonic
cubic has 3 distinct real roots `r1 < -1/l < r2 < 0 < r3` for all `k, l, A > 0` and `0 < a < 1`. -/
private theorem sonic_cubic_three_real_roots (k a l A : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hA : 0 < A) (ha : 0 < a) (ha1 : a < 1) :
    ∃ r1 r2 r3 : ℝ, r1 < -(1 / l) ∧ -(1 / l) < r2 ∧ r2 < 0 ∧ 0 < r3 ∧
      shockDescriptorD r1 k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = 0 ∧
      shockDescriptorD r2 k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = 0 ∧
      shockDescriptorD r3 k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = 0 := by
  let S : ℝ → ℝ := fun x =>
    16 * k * l ^ 2 * (6 + a * A) * x ^ 3 + 48 * A * l ^ 2 * x ^ 2 -
      16 * k * (6 + A) * x - 48 * A
  have hsonic_eq : ∀ x : ℝ,
      361 * shockDescriptorD x k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = S x := by
    intro x; unfold shockDescriptorD; dsimp only [S]; ring
  have hS_cont : Continuous S := by dsimp only [S]; fun_prop
  have hivt_pos_neg : ∀ x0 x1 : ℝ, x0 ≤ x1 → 0 < S x0 → S x1 < 0 →
      ∃ z : ℝ, x0 < z ∧ z < x1 ∧ S z = 0 := by
    intro x0 x1 hle h0 h1
    obtain ⟨z, ⟨hz0, hz1⟩, hfz⟩ := intermediate_value_Icc' hle hS_cont.continuousOn ⟨le_of_lt h1, le_of_lt h0⟩
    refine ⟨z, lt_of_le_of_ne hz0 (fun h => by subst h; linarith),
      lt_of_le_of_ne hz1 (fun h => by subst h; linarith), hfz⟩
  have hivt_neg_pos : ∀ x0 x1 : ℝ, x0 ≤ x1 → S x0 < 0 → 0 < S x1 →
      ∃ z : ℝ, x0 < z ∧ z < x1 ∧ S z = 0 := by
    intro x0 x1 hle h0 h1
    obtain ⟨z, ⟨hz0, hz1⟩, hfz⟩ := intermediate_value_Icc hle hS_cont.continuousOn ⟨le_of_lt h0, le_of_lt h1⟩
    refine ⟨z, lt_of_le_of_ne hz0 (fun h => by subst h; linarith),
      lt_of_le_of_ne hz1 (fun h => by subst h; linarith), hfz⟩
  have hS_neg1l : 0 < S (-(1 / l)) := by
    have heq : S (-(1 / l)) = 16 * k * A * (1 - a) / l := by
      dsimp only [S]; field_simp [ne_of_gt hl]; ring
    rw [heq]
    have h1ma : 0 < 1 - a := by linarith
    positivity
  have hS_zero : S 0 < 0 := by dsimp only [S]; linarith
  set R : ℝ := 1 / l + 6 * A / (k * (6 + a * A)) + 2 * (6 + A) / (l ^ 2 * (6 + a * A)) + 2
  have hR_gt : 1 / l < R := by
    dsimp only [R]
    linarith [show (0 : ℝ) < 6 * A / (k * (6 + a * A)) by positivity,
      show (0 : ℝ) < 2 * (6 + A) / (l ^ 2 * (6 + a * A)) by positivity]
  have hR_2 : (2 : ℝ) < R := by
    dsimp only [R]
    linarith [show (0 : ℝ) < 1 / l by positivity,
      show (0 : ℝ) < 6 * A / (k * (6 + a * A)) by positivity,
      show (0 : ℝ) < 2 * (6 + A) / (l ^ 2 * (6 + a * A)) by positivity]
  have hR_pos : 0 < R := by linarith
  have hS_negR : S (-R) < 0 := by
    have h1 : 48 * A * l ^ 2 * R ^ 2 < 8 * k * l ^ 2 * (6 + a * A) * R ^ 3 := by
      have hR_b : 6 * A / (k * (6 + a * A)) < R := by
        dsimp only [R]
        linarith [show (0 : ℝ) < 1 / l by positivity,
          show (0 : ℝ) < 2 * (6 + A) / (l ^ 2 * (6 + a * A)) by positivity]
      have hmul : 6 * A < R * (k * (6 + a * A)) := (div_lt_iff₀ (by positivity)).mp hR_b
      nlinarith only [hmul, show (0 : ℝ) < 8 * l ^ 2 * R ^ 2 by positivity]
    have h2 : 16 * k * (6 + A) * R < 8 * k * l ^ 2 * (6 + a * A) * R ^ 3 := by
      have hR_b : 2 * (6 + A) / (l ^ 2 * (6 + a * A)) < R := by
        dsimp only [R]
        linarith [show (0 : ℝ) < 1 / l by positivity,
          show (0 : ℝ) < 6 * A / (k * (6 + a * A)) by positivity]
      have hR2 : 2 * (6 + A) / (l ^ 2 * (6 + a * A)) < R ^ 2 := by nlinarith only [hR_b, hR_2]
      have hmul : 2 * (6 + A) < R ^ 2 * (l ^ 2 * (6 + a * A)) := (div_lt_iff₀ (by positivity)).mp hR2
      nlinarith only [hmul, show (0 : ℝ) < 8 * k * R by positivity]
    have hrew : S (-R) = -(16 * k * l ^ 2 * (6 + a * A) * R ^ 3) + 48 * A * l ^ 2 * R ^ 2 +
        16 * k * (6 + A) * R - 48 * A := by dsimp only [S]; ring
    rw [hrew]; linarith
  set M : ℝ := 2 * (6 + A) / (l ^ 2 * (6 + a * A)) + 6 * A / (k * l ^ 2 * (6 + a * A)) + 2
  have hM_2 : (2 : ℝ) < M := by
    dsimp only [M]
    linarith [show (0 : ℝ) < 2 * (6 + A) / (l ^ 2 * (6 + a * A)) by positivity,
      show (0 : ℝ) < 6 * A / (k * l ^ 2 * (6 + a * A)) by positivity]
  have hM_pos : 0 < M := by linarith
  have hS_posM : 0 < S M := by
    have h1 : 16 * k * (6 + A) * M < 8 * k * l ^ 2 * (6 + a * A) * M ^ 3 := by
      have hmb : 2 * (6 + A) / (l ^ 2 * (6 + a * A)) < M := by
        dsimp only [M]; linarith [show (0 : ℝ) < 6 * A / (k * l ^ 2 * (6 + a * A)) by positivity]
      have hm2 : 2 * (6 + A) / (l ^ 2 * (6 + a * A)) < M ^ 2 := by nlinarith only [hmb, hM_2]
      have hmul : 2 * (6 + A) < M ^ 2 * (l ^ 2 * (6 + a * A)) := (div_lt_iff₀ (by positivity)).mp hm2
      nlinarith only [hmul, show (0 : ℝ) < 8 * k * M by positivity]
    have h2 : 48 * A < 8 * k * l ^ 2 * (6 + a * A) * M ^ 3 := by
      have hmb : 6 * A / (k * l ^ 2 * (6 + a * A)) < M := by
        dsimp only [M]; linarith [show (0 : ℝ) < 2 * (6 + A) / (l ^ 2 * (6 + a * A)) by positivity]
      have hM_lt2 : M < M ^ 2 := by nlinarith only [hM_2]
      have hM_lt3 : M < M ^ 3 := by nlinarith only [hM_2, hM_lt2]
      have hm3 : 6 * A / (k * l ^ 2 * (6 + a * A)) < M ^ 3 := lt_trans hmb hM_lt3
      have hmul : 6 * A < M ^ 3 * (k * l ^ 2 * (6 + a * A)) := (div_lt_iff₀ (by positivity)).mp hm3
      linarith
    have hquad_nn : 0 ≤ 48 * A * l ^ 2 * M ^ 2 := by positivity
    dsimp only [S]; linarith
  obtain ⟨r1, _, h1b, h1z⟩ := hivt_neg_pos (-R) (-(1 / l)) (by linarith) hS_negR hS_neg1l
  obtain ⟨r2, h2a, h2b, h2z⟩ := hivt_pos_neg (-(1 / l)) 0 (by linarith [show (0 : ℝ) < 1 / l by positivity]) hS_neg1l hS_zero
  obtain ⟨r3, h3a, _, h3z⟩ := hivt_neg_pos 0 M (le_of_lt hM_pos) hS_zero hS_posM
  refine ⟨r1, r2, r3, h1b, h2a, h2b, h3a, ?_, ?_, ?_⟩
  · have := hsonic_eq r1; linarith
  · have := hsonic_eq r2; linarith
  · have := hsonic_eq r3; linarith

/-- `T1.3` subcritical `(1, 3)` physical descriptor witness & IVT 4-root proof, plus
`T1.4` exact `s = 19/15` sonic cubic identity & IVT 3-root proof of finite inertia `(1, 2)`:
1. Connects `P(x) = 7 x^4 + 94 x^3 + 26 x^2 - 104 x - 40` directly to `384 * shockDescriptorD`
   (hence `384 * det(shockDescriptorM)`) at the physical subcritical witness
   `(k, D, u, a, l, j, e, t) = (1, 7/192, 7/8, 1/2, 1, -1/4, -5/84, -10/21)`.
2. Proves the 4 rational sign brackets AND by IVT produces 4 distinct real roots
   `r1 ∈ (-14, -13)`, `r2 ∈ (-11/10, -1)`, `r3 ∈ (-1/2, -2/5)` (3 strictly negative = stable)
   and `r4 ∈ (1, 11/10)` (1 strictly positive = unstable), certifying exact `(1, 3)` inertia.
3. Proves the exact `s = 19/15` sonic cubic identity AND for ALL `k, l, A > 0` and `0 < a < 1`
   produces by IVT 3 distinct real roots `r1 < -1/l < r2 < 0 < r3` (2 strictly negative = stable,
   1 strictly positive = unstable), certifying exact `(1, 2)` finite inertia. -/
theorem subcritical_brackets_and_sonic_cubic (r k a l A : ℝ) :
    let P := fun x : ℝ => 7 * x ^ 4 + 94 * x ^ 3 + 26 * x ^ 2 - 104 * x - 40
    (∀ x : ℝ, 384 * shockDescriptorD x 1 (7 / 192) (7 / 8) (1 / 2) 1
        (-(1 / 4)) (-(5 / 84)) (-(10 / 21)) = P x) ∧
      (P (-14) > 0 ∧ P (-13) < 0) ∧
      (P (-(11 / 10)) < 0 ∧ P (-1) > 0) ∧
      (P (-(1 / 2)) > 0 ∧ P (-(2 / 5)) < 0) ∧
      (P 1 < 0 ∧ P (11 / 10) > 0) ∧
      (∃ r1 r2 r3 r4 : ℝ,
        -14 < r1 ∧ r1 < -13 ∧ -(11 / 10) < r2 ∧ r2 < -1 ∧
        -(1 / 2) < r3 ∧ r3 < -(2 / 5) ∧ 1 < r4 ∧ r4 < 11 / 10 ∧
        shockDescriptorD r1 1 (7 / 192) (7 / 8) (1 / 2) 1 (-(1 / 4)) (-(5 / 84)) (-(10 / 21)) = 0 ∧
        shockDescriptorD r2 1 (7 / 192) (7 / 8) (1 / 2) 1 (-(1 / 4)) (-(5 / 84)) (-(10 / 21)) = 0 ∧
        shockDescriptorD r3 1 (7 / 192) (7 / 8) (1 / 2) 1 (-(1 / 4)) (-(5 / 84)) (-(10 / 21)) = 0 ∧
        shockDescriptorD r4 1 (7 / 192) (7 / 8) (1 / 2) 1 (-(1 / 4)) (-(5 / 84)) (-(10 / 21)) = 0) ∧
      361 * shockDescriptorD r k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) =
        16 * k * l ^ 2 * (6 + a * A) * r ^ 3 + 48 * A * l ^ 2 * r ^ 2 -
          16 * k * (6 + A) * r - 48 * A ∧
      (0 < k → 0 < l → 0 < A → 0 < a → a < 1 →
        ∃ r1 r2 r3 : ℝ, r1 < -(1 / l) ∧ -(1 / l) < r2 ∧ r2 < 0 ∧ 0 < r3 ∧
          shockDescriptorD r1 k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = 0 ∧
          shockDescriptorD r2 k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = 0 ∧
          shockDescriptorD r3 k 0 (16 / 19) a l (-(6 / 19)) (-(A / 19)) (-(A / 2)) = 0) := by
  intro P
  have hP_eq : ∀ x : ℝ, 384 * shockDescriptorD x 1 (7 / 192) (7 / 8) (1 / 2) 1
      (-(1 / 4)) (-(5 / 84)) (-(10 / 21)) = P x := by
    intro x; unfold shockDescriptorD; dsimp only [P]; ring
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hivt_pos_neg : ∀ x0 x1 : ℝ, x0 ≤ x1 → 0 < P x0 → P x1 < 0 →
      ∃ z : ℝ, x0 < z ∧ z < x1 ∧ P z = 0 := by
    intro x0 x1 hle h0 h1
    obtain ⟨z, ⟨hz0, hz1⟩, hfz⟩ := intermediate_value_Icc' hle hP_cont.continuousOn ⟨le_of_lt h1, le_of_lt h0⟩
    refine ⟨z, lt_of_le_of_ne hz0 (fun h => by subst h; linarith),
      lt_of_le_of_ne hz1 (fun h => by subst h; linarith), hfz⟩
  have hivt_neg_pos : ∀ x0 x1 : ℝ, x0 ≤ x1 → P x0 < 0 → 0 < P x1 →
      ∃ z : ℝ, x0 < z ∧ z < x1 ∧ P z = 0 := by
    intro x0 x1 hle h0 h1
    obtain ⟨z, ⟨hz0, hz1⟩, hfz⟩ := intermediate_value_Icc hle hP_cont.continuousOn ⟨le_of_lt h0, le_of_lt h1⟩
    refine ⟨z, lt_of_le_of_ne hz0 (fun h => by subst h; linarith),
      lt_of_le_of_ne hz1 (fun h => by subst h; linarith), hfz⟩
  refine ⟨hP_eq, ⟨by norm_num [P], by norm_num [P]⟩, ⟨by norm_num [P], by norm_num [P]⟩,
    ⟨by norm_num [P], by norm_num [P]⟩, ⟨by norm_num [P], by norm_num [P]⟩, ?_,
    by unfold shockDescriptorD; ring, sonic_cubic_three_real_roots k a l A⟩
  obtain ⟨r1, h1a, h1b, h1z⟩ := hivt_pos_neg (-14) (-13) (by norm_num) (by norm_num [P]) (by norm_num [P])
  obtain ⟨r2, h2a, h2b, h2z⟩ := hivt_neg_pos (-(11 / 10)) (-1) (by norm_num) (by norm_num [P]) (by norm_num [P])
  obtain ⟨r3, h3a, h3b, h3z⟩ := hivt_pos_neg (-(1 / 2)) (-(2 / 5)) (by norm_num) (by norm_num [P]) (by norm_num [P])
  obtain ⟨r4, h4a, h4b, h4z⟩ := hivt_neg_pos 1 (11 / 10) (by norm_num) (by norm_num [P]) (by norm_num [P])
  refine ⟨r1, r2, r3, r4, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, ?_, ?_, ?_, ?_⟩
  · have := hP_eq r1; linarith
  · have := hP_eq r2; linarith
  · have := hP_eq r3; linarith
  · have := hP_eq r4; linarith

/-! ## Section 6: Arithmetic Certificates & Uniform `Q_4 / Q_2^{disc}` Inf-Sup Bound -/

/-- Arithmetic constant certificate for `T2.3`/`T2.5` ratios (`6`, `69`, `25/108`) together
with the quantified unshifted two-stage `(T2-G2)` implication: for any `0 ≤ C_0 ≤ 150`,
`0 ≤ C_2 ≤ 16/3`, whenever `0 < ((1 + C_2) * C_0)^2 + C_2^2` we have
`10^{-6} < 1 / (((1 + C_2) * C_0)^2 + C_2^2)`, and hence for any `β_h > 0` satisfying
`1 / β_h^2 ≤ ((1 + C_2) * C_0)^2 + C_2^2`, `10^{-6} < β_h^2`. -/
theorem stokes_thin_layer_and_twostage_contract :
    (4 : ℝ) / (2 * (1 / 3)) = 6 ∧
      (69 : ℝ) / 5 / (2 * (1 / 10)) = 69 ∧
      (((1 : ℝ) / 3) * (1 / 6) ^ 2) ^ 2 / (3 * (1 / 3) * (1 / 30) ^ 2) / (1 / 3) = 25 / 108 ∧
      ((1 + (16 : ℝ) / 3) * 150) ^ 2 + ((16 : ℝ) / 3) ^ 2 = 8122756 / 9 ∧
      (8122756 : ℝ) / 9 < 951 ^ 2 ∧
      (1 : ℝ) / 1000000 < 1 / 904401 ∧
      (∀ C0 C2 : ℝ, 0 ≤ C0 → C0 ≤ 150 → 0 ≤ C2 → C2 ≤ 16 / 3 →
        0 < ((1 + C2) * C0) ^ 2 + C2 ^ 2 →
        (1 : ℝ) / 1000000 < 1 / (((1 + C2) * C0) ^ 2 + C2 ^ 2)) ∧
      (∀ C0 C2 βh : ℝ, 0 ≤ C0 → C0 ≤ 150 → 0 ≤ C2 → C2 ≤ 16 / 3 → 0 < βh →
        1 / βh ^ 2 ≤ ((1 + C2) * C0) ^ 2 + C2 ^ 2 →
        (1 : ℝ) / 1000000 < βh ^ 2) := by
  have hden_le : ∀ C0 C2 : ℝ, 0 ≤ C0 → C0 ≤ 150 → 0 ≤ C2 → C2 ≤ 16 / 3 →
      ((1 + C2) * C0) ^ 2 + C2 ^ 2 < 1000000 := by
    intro C0 C2 hC0_nn hC0_le hC2_nn hC2_le
    have h1 : (1 + C2) * C0 ≤ (1 + 16 / 3) * 150 :=
      mul_le_mul (by linarith) hC0_le hC0_nn (by norm_num)
    have h1_nn : 0 ≤ (1 + C2) * C0 := mul_nonneg (by linarith) hC0_nn
    have hsq1 : ((1 + C2) * C0) ^ 2 ≤ ((1 + 16 / 3) * 150) ^ 2 := by nlinarith only [h1, h1_nn]
    have hsq2 : C2 ^ 2 ≤ (16 / 3) ^ 2 := by nlinarith only [hC2_nn, hC2_le]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro C0 C2 hC0_nn hC0_le hC2_nn hC2_le hden_pos
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith [hden_le C0 C2 hC0_nn hC0_le hC2_nn hC2_le]
  · intro C0 C2 βh hC0_nn hC0_le hC2_nn hC2_le hβ hrec
    have hβ2 : 0 < βh ^ 2 := sq_pos_of_pos hβ
    have hlt : 1 / βh ^ 2 < 1000000 := lt_of_le_of_lt hrec (hden_le C0 C2 hC0_nn hC0_le hC2_nn hC2_le)
    have h1 : 1 < 1000000 * βh ^ 2 := (div_lt_iff₀ hβ2).mp hlt
    linarith

/-- Explicit 1D shifted-Legendre `Q_2` pressure basis on `[0, 1]`:
`L_0(s) = 1`, `L_1(s) = 2s - 1`, `L_2(s) = 6s^2 - 6s + 1`. -/
def thinLayerL : Fin 3 → ℝ → ℝ
  | 0, _ => 1
  | 1, s => 2 * s - 1
  | 2, s => 6 * s ^ 2 - 6 * s + 1

/-- Explicit 1D conforming no-slip `Q_4` bubble basis on `[0, 1]`: `b_a(s) = s(1-s) L_a(s)`. -/
def thinLayerB (a : Fin 3) (s : ℝ) : ℝ := s * (1 - s) * thinLayerL a s

/-- Exact derivative of the 1D conforming `Q_4` bubble basis `b_a'(s)`. -/
def thinLayerB' : Fin 3 → ℝ → ℝ
  | 0, s => 1 - 2 * s
  | 1, s => -1 + 6 * s - 6 * s ^ 2
  | 2, s => 1 - 14 * s + 36 * s ^ 2 - 24 * s ^ 3

/-- Continuous piecewise-linear interface hat `g_ε(z)` on `[0, 1]`, equal to `z/ε` on `[0, ε]`
and `(1 - z)/(1 - ε)` on `[ε, 1]` (`g_ε(0) = g_ε(1) = 0`, `g_ε(ε) = 1`). -/
def thinLayerHat (ε z : ℝ) : ℝ := if z ≤ ε then z / ε else (1 - z) / (1 - ε)

private theorem hasDerivAt_poly9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) :
    ∃ F : ℝ → ℝ, (∀ s : ℝ, HasDerivAt F
        (c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 +
          c6 * s ^ 6 + c7 * s ^ 7 + c8 * s ^ 8) s) ∧
      F 1 - F 0 = c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 + c8 / 9 := by
  refine ⟨fun s => c0 * s + (c1 / 2) * s ^ 2 + (c2 / 3) * s ^ 3 + (c3 / 4) * s ^ 4 +
      (c4 / 5) * s ^ 5 + (c5 / 6) * s ^ 6 + (c6 / 7) * s ^ 7 + (c7 / 8) * s ^ 8 +
      (c8 / 9) * s ^ 9, ?_, by ring⟩
  intro s
  have h1 := (hasDerivAt_id s).const_mul c0
  have h2 := (hasDerivAt_pow 2 s).const_mul (c1 / 2)
  have h3 := (hasDerivAt_pow 3 s).const_mul (c2 / 3)
  have h4 := (hasDerivAt_pow 4 s).const_mul (c3 / 4)
  have h5 := (hasDerivAt_pow 5 s).const_mul (c4 / 5)
  have h6 := (hasDerivAt_pow 6 s).const_mul (c5 / 6)
  have h7 := (hasDerivAt_pow 7 s).const_mul (c6 / 7)
  have h8 := (hasDerivAt_pow 8 s).const_mul (c7 / 8)
  have h9 := (hasDerivAt_pow 9 s).const_mul (c8 / 9)
  exact ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).congr_deriv (by ring)

/-- Exact polynomial antiderivative integral helper on `[0, 1]`. -/
def HasUnitIntegral (f : ℝ → ℝ) (val : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ s : ℝ, HasDerivAt F (f s) s) ∧ F 1 - F 0 = val

/-- exact `3 × 3` 1D shifted-Legendre / bubble matrices on `[0, 1]`. -/
def thinLayerQ1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1 / 3, 0; 0, 0, 1 / 5]
def thinLayerM1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 30, 0, -(1 / 105); 0, 1 / 210, 0; -(1 / 105), 0, 1 / 210]
def thinLayerK1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 0, -(1 / 15); 0, 1 / 5, 0; -(1 / 15), 0, 23 / 105]
def thinLayerG1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 6, 0, -(1 / 30); 0, 1 / 30, 0; -(1 / 30), 0, 1 / 42]
def thinLayerD1nc : Matrix (Fin 2) (Fin 3) ℝ :=
  !![-(1 / 3), 0, 1 / 15; 0, -(1 / 5), 0]
def thinLayerQ1nc : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 0; 0, 1 / 5]

/-- **Conforming 1D `Q_4 / Q_2^{disc}` Basis & Matrix Assembly Theorem**:
Machine-checks directly from the explicit conforming no-slip `Q_4` bubbles `thinLayerB`, shifted-Legendre
`Q_2` basis `thinLayerL`, and continuous interface hat `thinLayerHat` that:
1. Every bubble `thinLayerB a` vanishes at `0` and `1` and has exact derivative `thinLayerB' a`, and
   `thinLayerHat ε` vanishes at `0` and `1` with continuous interface trace `thinLayerHat ε ε = 1`.
2. The exact antiderivative integrals on `[0, 1]` reproduce EVERY entry of `thinLayerQ1`, `thinLayerG1`,
   `thinLayerM1`, `thinLayerK1`, `thinLayerD1nc`, plus exact zero mean `∫_0^1 b_d' L_0 = 0` (1D divergence theorem).
3. On `[0, ε]` and `[ε, 1]`, the interface hat `g_ε` has exact antiderivative integrals
   `∫_0^ε g_ε' = 1`, `∫_ε^1 g_ε' = -1`, `∫_0^1 g_ε^2 = 1/3`, and `∫_0^1 (g_ε')^2 = 1 / (ε (1 - ε))`,
   establishing that `bInt`, `h1IntSq`, `b1z`, and `h1ThinSq` are the exact discrete divergence
   pairings and `H^1` gradient energies of the conforming no-slip `Q_4^3 ∩ H_0^1(Ω)^3` lifts. -/
theorem conforming_fem_1d_basis_integrals :
    (∀ a : Fin 3, thinLayerB a 0 = 0 ∧ thinLayerB a 1 = 0 ∧ ∀ s : ℝ, HasDerivAt (thinLayerB a) (thinLayerB' a s) s) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        thinLayerHat ε 0 = 0 ∧ thinLayerHat ε 1 = 0 ∧ thinLayerHat ε ε = 1 ∧
        Continuous (thinLayerHat ε) ∧
        (∃ F1 F2 : ℝ → ℝ,
          (∀ z, HasDerivAt F1 (1 / ε) z) ∧ F1 ε - F1 0 = 1 ∧
          (∀ z, HasDerivAt F2 (-(1 / (1 - ε))) z) ∧ F2 1 - F2 ε = -1) ∧
        (∃ G1 G2 : ℝ → ℝ,
          (∀ z, HasDerivAt G1 ((z / ε) ^ 2) z) ∧
          (∀ z, HasDerivAt G2 (((1 - z) / (1 - ε)) ^ 2) z) ∧
          (G1 ε - G1 0) + (G2 1 - G2 ε) = 1 / 3) ∧
        (∃ H1 H2 : ℝ → ℝ,
          (∀ z, HasDerivAt H1 ((1 / ε) ^ 2) z) ∧
          (∀ z, HasDerivAt H2 ((-(1 / (1 - ε))) ^ 2) z) ∧
          (H1 ε - H1 0) + (H2 1 - H2 ε) = 1 / (ε * (1 - ε)))) ∧
      (∀ i j : Fin 3, HasUnitIntegral (fun s => thinLayerL i s * thinLayerL j s) (thinLayerQ1 i j)) ∧
      (∀ i a : Fin 3, HasUnitIntegral (fun s => thinLayerL i s * thinLayerB a s) (thinLayerG1 i a)) ∧
      (∀ a b : Fin 3, HasUnitIntegral (fun s => thinLayerB a s * thinLayerB b s) (thinLayerM1 a b)) ∧
      (∀ a b : Fin 3, HasUnitIntegral (fun s => thinLayerB' a s * thinLayerB' b s) (thinLayerK1 a b)) ∧
      (∀ l : Fin 2, ∀ d : Fin 3,
        HasUnitIntegral (fun s => thinLayerL l.succ s * thinLayerB' d s) (thinLayerD1nc l d)) ∧
      (∀ d : Fin 3, HasUnitIntegral (fun s => thinLayerL 0 s * thinLayerB' d s) 0) := by
  have hint : ∀ (f : ℝ → ℝ) (val c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ),
      (∀ s, f s = c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 +
        c6 * s ^ 6 + c7 * s ^ 7 + c8 * s ^ 8) →
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 + c8 / 9 = val →
      HasUnitIntegral f val := by
    intro f val c0 c1 c2 c3 c4 c5 c6 c7 c8 hpoly hval
    rcases hasDerivAt_poly9 c0 c1 c2 c3 c4 c5 c6 c7 c8 with ⟨F, hF, hFv⟩
    exact ⟨F, fun s => (hF s).congr_deriv (hpoly s).symm, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a
    · refine ⟨by norm_num [thinLayerB, thinLayerL], by norm_num [thinLayerB, thinLayerL], fun s => ?_⟩
      have h1 := hasDerivAt_id s
      have h2 := (hasDerivAt_pow 2 s).const_mul (1 : ℝ)
      exact (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp [thinLayerB, thinLayerL]; ring) |>.congr_deriv (by simp [thinLayerB'])
    · refine ⟨by norm_num [thinLayerB, thinLayerL], by norm_num [thinLayerB, thinLayerL], fun s => ?_⟩
      have h1 := (hasDerivAt_id s).const_mul (-1 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).const_mul (3 : ℝ)
      have h3 := (hasDerivAt_pow 3 s).const_mul (-2 : ℝ)
      exact ((h1.add h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp [thinLayerB, thinLayerL]; ring) |>.congr_deriv (by simp [thinLayerB']; ring)
    · refine ⟨by norm_num [thinLayerB, thinLayerL], by norm_num [thinLayerB, thinLayerL], fun s => ?_⟩
      have h1 := hasDerivAt_id s
      have h2 := (hasDerivAt_pow 2 s).const_mul (-7 : ℝ)
      have h3 := (hasDerivAt_pow 3 s).const_mul (12 : ℝ)
      have h4 := (hasDerivAt_pow 4 s).const_mul (-6 : ℝ)
      exact (((h1.add h2).add h3).add h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp [thinLayerB, thinLayerL]; ring) |>.congr_deriv (by simp [thinLayerB']; ring)
  · intro ε hε0 hε1
    have hεne : ε ≠ 0 := ne_of_gt hε0
    have h1mε_ne : 1 - ε ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold thinLayerHat; rw [if_pos (le_of_lt hε0)]; simp
    · unfold thinLayerHat; rw [if_neg (not_le_of_gt hε1)]; simp
    · unfold thinLayerHat; rw [if_pos le_rfl]; exact div_self hεne
    · unfold thinLayerHat
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro z hz; rw [hz, div_self hεne, div_self h1mε_ne]
    · refine ⟨fun z => z / ε, fun z => -(z / (1 - ε)),
        fun z => ((hasDerivAt_id z).div_const ε).congr_deriv (by ring), by field_simp [hεne]; ring,
        fun z => (((hasDerivAt_id z).div_const (1 - ε)).neg).congr_deriv (by ring),
        by field_simp [h1mε_ne]; ring⟩
    · refine ⟨fun z => z ^ 3 / (3 * ε ^ 2), fun z => -((1 - z) ^ 3 / (3 * (1 - ε) ^ 2)),
        fun z => ((hasDerivAt_pow 3 z).div_const (3 * ε ^ 2)).congr_deriv (by field_simp [hεne]; ring),
        fun z => by
          have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) z :=
            ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
          exact (((hsub.pow 3).div_const (3 * (1 - ε) ^ 2)).neg).congr_deriv
            (by field_simp [h1mε_ne]; ring),
        by field_simp [hεne, h1mε_ne]; ring⟩
    · refine ⟨fun z => z / ε ^ 2, fun z => z / (1 - ε) ^ 2,
        fun z => ((hasDerivAt_id z).div_const (ε ^ 2)).congr_deriv (by field_simp [hεne]),
        fun z => ((hasDerivAt_id z).div_const ((1 - ε) ^ 2)).congr_deriv (by field_simp [h1mε_ne]),
        by field_simp [hεne, h1mε_ne]; ring⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [thinLayerL, thinLayerQ1, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hint _ _ 1 0 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 2 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-6) 6 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 2 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-4) 4 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 8 (-18) 12 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-6) 6 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 8 (-18) 12 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-12) 48 (-72) 36 0 0 0 0 (fun s => by ring) (by norm_num)
  · intro i a
    fin_cases i <;> fin_cases a <;> simp only [thinLayerL, thinLayerB, thinLayerG1, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hint _ _ 0 1 (-1) 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 (-1) 3 (-2) 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 1 (-7) 12 (-6) 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 (-1) 3 (-2) 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 1 (-5) 8 (-4) 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 (-1) 9 (-26) 30 (-12) 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 1 (-7) 12 (-6) 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 (-1) 9 (-26) 30 (-12) 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 1 (-13) 60 (-120) 108 (-36) 0 0 (fun s => by ring) (by norm_num)
  · intro a b
    fin_cases a <;> fin_cases b <;> simp only [thinLayerB, thinLayerL, thinLayerM1, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hint _ _ 0 0 1 (-2) 1 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 (-1) 4 (-5) 2 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 1 (-8) 19 (-18) 6 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 (-1) 4 (-5) 2 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 1 (-6) 13 (-12) 4 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 (-1) 10 (-35) 56 (-42) 12 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 1 (-8) 19 (-18) 6 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 (-1) 10 (-35) 56 (-42) 12 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 1 (-14) 73 (-180) 228 (-144) 36 (fun s => by ring) (by norm_num)
  · intro a b
    fin_cases a <;> fin_cases b <;> simp only [thinLayerB', thinLayerK1, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
    · exact hint _ _ 1 (-4) 4 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 8 (-18) 12 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-16) 64 (-96) 48 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 8 (-18) 12 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-12) 48 (-72) 36 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 20 (-126) 324 (-360) 144 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-16) 64 (-96) 48 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 20 (-126) 324 (-360) 144 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-28) 268 (-1056) 1968 (-1728) 576 0 0 (fun s => by ring) (by norm_num)
  · intro l d
    fin_cases l <;> fin_cases d <;> simp only [Fin.succ, thinLayerL, thinLayerB', thinLayerD1nc,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact hint _ _ (-1) 4 (-4) 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-8) 18 (-12) 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 16 (-64) 96 (-48) 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-8) 18 (-12) 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 12 (-48) 72 (-36) 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-20) 126 (-324) 360 (-144) 0 0 0 (fun s => by ring) (by norm_num)
  · intro d
    fin_cases d <;> simp only [thinLayerL, thinLayerB']
    · exact hint _ _ 1 (-2) 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ (-1) 6 (-6) 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 1 (-14) 36 (-24) 0 0 0 0 0 (fun s => by ring) (by norm_num)

/-- Exact inverse of `thinLayerM1`. -/
def thinLayerM1Inv : Matrix (Fin 3) (Fin 3) ℝ := !![70, 0, 140; 0, 210, 0; 140, 0, 490]

/-- Exact inverse of `thinLayerK1`. -/
def thinLayerK1Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![115 / 36, 0, 35 / 36; 0, 5, 0; 35 / 36, 0, 175 / 36]

/-- Exact inverse of `thinLayerK1 + (103 / 2) • thinLayerM1` (used at `ε = 1/2`). -/
def thinLayerKzHalfInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![700 / 967, 0, 840 / 967;
     0, 420 / 187, 0;
     840 / 967, 0, 40180 / 12571]

/-- **Matrix Certificate (1D Spectral & Schur Ingredients for `Q_4 / Q_2^{disc}` on the
2-Cell 6-Face-No-Slip Thin-Layer Cube)**:
Mechanizes the five exact finite-dimensional matrix/Sylvester identities for the reference 1D
bubble matrices `M_1, K_1, G_1, D_{1,nc}, Q_1, Q_{1,nc}`:
1. Exact matrix inverses `M_1 * M_1^{-1} = I`, `K_1 * K_1^{-1} = I`,
   `(K_1 + (103/2) M_1) * KzHalfInv = I`.
2. Leading Sylvester minors of `103 M_1 - K_1`: `(31/10, 1891/2100, 549/343000) > 0`.
3. Exact 1D bubble mass Schur `G_1 M_1^{-1} G_1^T - (3/5) Q_1 ⪰ 0` (SOS witness).
4. Exact 1D `z`-bubble identity `D_{1,nc} K_1^{-1} D_{1,nc}^T = Q_{1,nc}` and `ε = 1/2` Schur
   `D_{1,nc} (K_1 + (103/2) M_1)^{-1} D_{1,nc}^T = diag(31696/565695, 84/935)`.
5. Exact numerical ceiling `8522/27 < 18^2`.
See `thin_layer_uniform_comparison_all_eps` below for the quantified thickness-dependent
operator comparison and combined lifting bound over ALL `ε ∈ (0, 1/2]`. -/
theorem q4_q2_thin_layer_uniform_gamma_zero :
    thinLayerM1 * thinLayerM1Inv = 1 ∧
      thinLayerK1 * thinLayerK1Inv = 1 ∧
      (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) * thinLayerKzHalfInv = 1 ∧
      -- Exact leading Sylvester minors of 103 M_1 - K_1
      ((103 : ℝ) * thinLayerM1 0 0 - thinLayerK1 0 0 = 31 / 10 ∧
       ((103 : ℝ) • thinLayerM1 - thinLayerK1).det = 549 / 343000) ∧
      -- Exact 1D mass Schur G_1 M_1^{-1} G_1^T = [[14/15, 0, -1/15], [0, 7/30, 0], [-1/15, 0, 2/15]]
      -- with G_1 M_1^{-1} G_1^T - (3/5) Q_1 = [[1/3, 0, -1/15], [0, 1/30, 0], [-1/15, 0, 1/75]] >= 0
      (thinLayerG1 * thinLayerM1Inv * thinLayerG1ᵀ =
          !![14 / 15, 0, -(1 / 15); 0, 7 / 30, 0; -(1 / 15), 0, 2 / 15] ∧
        ∀ x0 x1 x2 : ℝ,
          0 ≤ (14 / 15 - 3 / 5) * x0 ^ 2 - 2 * (1 / 15) * x0 * x2 +
              (7 / 30 - 3 / 5 * (1 / 3)) * x1 ^ 2 + (2 / 15 - 3 / 5 * (1 / 5)) * x2 ^ 2) ∧
      -- Exact 1D z-bubble identity Schur D_{1,nc} K_1^{-1} D_{1,nc}^T = Q_{1,nc}
      thinLayerD1nc * thinLayerK1Inv * thinLayerD1ncᵀ = thinLayerQ1nc ∧
      -- Exact eps=1/2 z-bubble Schur
      thinLayerD1nc * thinLayerKzHalfInv * thinLayerD1ncᵀ = !![31696 / 565695, 0; 0, 84 / 935] ∧
      -- Combined uniform C_tot^2 ≤ 8522/27 < 324 = 18^2
      (4 * ((25 : ℝ) / 9 * (1 + 103 / 6)) + 4 * ((16 : ℝ) / 3) ^ 2 = 8522 / 27 ∧
       2 * ((25 : ℝ) / 9 / (31696 / 188565)) < 8522 / 27 ∧
       (8522 : ℝ) / 27 < 18 ^ 2) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerM1, thinLayerM1Inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerK1, thinLayerK1Inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerK1, thinLayerM1, thinLayerKzHalfInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [thinLayerM1, thinLayerK1]; norm_num
  · simp [thinLayerM1, thinLayerK1, Matrix.det_fin_three]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerG1, thinLayerM1Inv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · intro x0 x1 x2
    have hid : (14 / 15 - 3 / 5) * x0 ^ 2 - 2 * (1 / 15) * x0 * x2 +
        (7 / 30 - 3 / 5 * (1 / 3)) * x1 ^ 2 + (2 / 15 - 3 / 5 * (1 / 5)) * x2 ^ 2 =
        (1 / 3) * (x0 - x2 / 5) ^ 2 + (1 / 30) * x1 ^ 2 := by ring
    rw [hid]; positivity
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerD1nc, thinLayerK1Inv, thinLayerQ1nc, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerD1nc, thinLayerKzHalfInv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · norm_num
  · norm_num
  · norm_num

/-- **Quantified Thickness-Dependent Comparison over ALL `ε ∈ (0, 1/2]`**:
For EVERY layer thickness `ε ∈ (0, 1/2]` and EVERY 1D bubble coefficient vector `v : Fin 3 → ℝ`:
1. `0 ≤ quad3 M_1 v` (exact PSD of the 1D bubble mass matrix via SOS),
2. `quad3 K_1 v ≤ 103 * quad3 M_1 v` (exact 1D spectral inequality `103 M_1 - K_1 ⪰ 0` via LDL^T SOS),
3. Monotone `ε`-comparison: `quad3 (K_1 + (2 * 103 * ε^2) • M_1) v ≤ quad3 (K_1 + (103/2) • M_1) v`,
4. Uniform thickness-independent combined lifting ceiling `C_tot(ε)^2 ≤ 8522/27 < 18^2`. -/
theorem thin_layer_uniform_comparison_all_eps (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∀ v : Fin 3 → ℝ, 0 ≤ quad3 thinLayerM1 v) ∧
      (∀ v : Fin 3 → ℝ, quad3 thinLayerK1 v ≤ 103 * quad3 thinLayerM1 v) ∧
      (∀ v : Fin 3 → ℝ,
        quad3 (thinLayerK1 + (2 * 103 * ε ^ 2) • thinLayerM1) v ≤
          quad3 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) v) ∧
      (4 * ((25 : ℝ) / 9 * (1 + (2 * ε) ^ 2 * (103 / 6))) + 4 * ((16 : ℝ) / 3) ^ 2 ≤ 8522 / 27 ∧
        (8522 : ℝ) / 27 < 18 ^ 2) := by
  have hM1_psd : ∀ v : Fin 3 → ℝ, 0 ≤ quad3 thinLayerM1 v := by
    intro v
    have hid : quad3 thinLayerM1 v =
        (1 / 30) * (v 0 - (2 / 7) * v 2) ^ 2 + (1 / 210) * v 1 ^ 2 + (1 / 490) * v 2 ^ 2 := by
      unfold quad3
      simp [thinLayerM1, Fin.sum_univ_three]
      ring
    rw [hid]; positivity
  refine ⟨hM1_psd, ?_, ?_, ?_⟩
  · intro v
    have hid : 103 * quad3 thinLayerM1 v - quad3 thinLayerK1 v =
        (31 / 10) * (v 0 - (64 / 217) * v 2) ^ 2 + (61 / 210) * v 1 ^ 2 +
          (27 / 15190) * v 2 ^ 2 := by
      unfold quad3
      simp [thinLayerM1, thinLayerK1, Fin.sum_univ_three]
      ring
    have hnn : 0 ≤ (31 / 10 : ℝ) * (v 0 - (64 / 217) * v 2) ^ 2 + (61 / 210) * v 1 ^ 2 +
        (27 / 15190) * v 2 ^ 2 := by positivity
    linarith
  · intro v
    have hdiff :
        quad3 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) v -
          quad3 (thinLayerK1 + (2 * 103 * ε ^ 2) • thinLayerM1) v =
        103 * (1 / 2 - 2 * ε ^ 2) * quad3 thinLayerM1 v := by
      unfold quad3
      simp [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcoeff : 0 ≤ 103 * (1 / 2 - 2 * ε ^ 2) := by nlinarith
    have hprod : 0 ≤ 103 * (1 / 2 - 2 * ε ^ 2) * quad3 thinLayerM1 v :=
      mul_nonneg hcoeff (hM1_psd v)
    linarith
  · constructor
    · have hsq : (2 * ε) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · norm_num

/-- Exact inverse of `thinLayerG1` (`G_1 * G_1^{-1} = I_3`). -/
def thinLayerG1Inv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![25 / 3, 0, 35 / 3; 0, 30, 0; 35 / 3, 0, 175 / 3]

/-- Exact 1D `z`-bubble lifting matrix `Z := KzHalf^{-1} D_{1,nc}^T S_z^{-1} Q_{1,nc}` mapping
non-constant 1D shifted-Legendre modes (`L_1, L_2`) to `z`-bubble coefficients (`b L_0, b L_1, b L_2`). -/
def thinLayerZLift : Matrix (Fin 3) (Fin 2) ℝ :=
  !![-(1235 : ℝ) / 1132, 0; 0, -1; -(515 : ℝ) / 1132, 0]

/-- Discrete `Q_2^{disc}` pressure on the 2-cell thin-layer cube `K_1 = (0,1)^2 × (0, ε)` and
`K_2 = (0,1)^2 × (ε, 1)`, represented in the shifted-Legendre basis `L_i(x) L_j(y) L_k(z_cell)`. -/
structure TwoCellQ2 where
  q1 : Fin 3 → Fin 3 → Fin 3 → ℝ
  q2 : Fin 3 → Fin 3 → Fin 3 → ℝ

/-- Global zero-mean constraint `∫_Ω q = 0` on the 2-cell cube (`ε q_1(0,0,0) + (1 - ε) q_2(0,0,0) = 0`). -/
def TwoCellQ2.isMeanZero (ε : ℝ) (q : TwoCellQ2) : Prop :=
  ε * q.q1 0 0 0 + (1 - ε) * q.q2 0 0 0 = 0

/-- Exact `L^2(Ω)` inner product on `Q_2^{disc}(K_1 ∪ K_2)`. -/
def twoCellL2Inner (ε : ℝ) (p q : TwoCellQ2) : ℝ :=
  ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * p.q1 i j k * q.q1 i j k) +
    (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * p.q2 i j k * q.q2 i j k)

/-- Exact `L^2(Ω)` squared norm `‖q‖_{L^2(Ω)}^2`. -/
def twoCellL2NormSq (ε : ℝ) (q : TwoCellQ2) : ℝ := twoCellL2Inner ε q q

/-- 2D Kronecker quadratic form `∑ A_{a1 a2} B_{b1 b2} w_{a1 b1} w_{a2 b2}`. -/
def kron2Quad (A B : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
    A a1 a2 * B b1 b2 * w a1 b1 * w a2 b2

/-- 3D Kronecker quadratic form `∑ A_{a1 a2} B_{b1 b2} C_{d1 d2} c_{a1 b1 d1} c_{a2 b2 d2}`. -/
def kron3Quad (A B C : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ d1 : Fin 3, ∑ d2 : Fin 3,
    A a1 a2 * B b1 b2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2

/-- Exact discrete divergence pairing `∫_Ω (div v_int) p` of the interface hat-bubble velocity
`v_int = (0, 0, ε w(x, y) g(z)) ∈ Q_4^3 ∩ H_0^1(Ω)^3` with `p ∈ Q_2^{disc}`. -/
def bInt (ε : ℝ) (w : Fin 3 → Fin 3 → ℝ) (p : TwoCellQ2) : ℝ :=
  ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
    thinLayerG1 i a * thinLayerG1 j b * w a b * (p.q1 i j 0 - p.q2 i j 0))

/-- Exact `H^1` seminorm squared `∫_Ω |∇ v_int|^2` of the interface velocity `v_int`. -/
def h1IntSq (ε : ℝ) (w : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (ε ^ 2 / 3) * (kron2Quad thinLayerK1 thinLayerM1 w + kron2Quad thinLayerM1 thinLayerK1 w) +
    (ε / (1 - ε)) * kron2Quad thinLayerM1 thinLayerM1 w

/-- Exact discrete divergence pairing `∫_{K_1} (div v_{1z}) p` of the thin-cell interior vertical
bubble `v_{1z} = (0, 0, ε c(x, y, z/ε))` supported in `K_1` with `p ∈ Q_2^{disc}`. -/
def b1z (ε : ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) (p : TwoCellQ2) : ℝ :=
  ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2, ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
    thinLayerG1 i a * thinLayerG1 j b * thinLayerD1nc l d * c a b d * p.q1 i j l.succ)

/-- Exact `H^1` seminorm squared `∫_{K_1} |∇ v_{1z}|^2` of the thin-cell bubble `v_{1z}`. -/
def h1ThinSq (ε : ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ε * (ε ^ 2 * kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c +
       ε ^ 2 * kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c +
       kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c)

/-- Thick-cell `K_2` residual pressure `q_2tilde = q|_{K_2} + (ε/(1-ε)) q_par`, which has exact
zero cell mean on `K_2` whenever `q.isMeanZero ε`. -/
def thickCellResidual (ε : ℝ) (q : TwoCellQ2) (i j k : Fin 3) : ℝ :=
  q.q2 i j k + if k = 0 then (ε / (1 - ε)) * q.q1 i j 0 else 0

/-- Exact `L^2(K_2)` pairing `∫_{K_2} q_2tilde * p|_{K_2}` representing the divergence pairing of
the thick-cell `K_2` interior lift `v_2`. -/
def thickCellResidualInner (ε : ℝ) (q p : TwoCellQ2) : ℝ :=
  (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * thickCellResidual ε q i j k * p.q2 i j k)

/-- Exact `L^2(K_2)` squared norm `‖q_2tilde‖_{L^2(K_2)}^2`. -/
def thickCellResidualNormSq (ε : ℝ) (q : TwoCellQ2) : ℝ :=
  (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thickCellResidual ε q i j k) ^ 2)

/-- Helper: 1D PSD dominance `A ⪯ c • B` lifts across `thinLayerM1` on the right via its exact LDL^T
3-square representation. -/
private theorem kron2_left_le_of_M1 (A B : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (hAB : ∀ v : Fin 3 → ℝ, quad3 A v ≤ c * quad3 B v) (w : Fin 3 → Fin 3 → ℝ) :
    kron2Quad A thinLayerM1 w ≤ c * kron2Quad B thinLayerM1 w := by
  have hM1_factor : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      kron2Quad M thinLayerM1 w =
        (1 / 30) * quad3 M (fun a => w a 0 - (2 / 7) * w a 2) +
        (1 / 210) * quad3 M (fun a => w a 1) +
        (1 / 490) * quad3 M (fun a => w a 2) := by
    intro M
    unfold kron2Quad quad3
    simp [thinLayerM1, Fin.sum_univ_three]
    ring
  rw [hM1_factor A, hM1_factor B]
  have h0 := hAB (fun a => w a 0 - (2 / 7) * w a 2)
  have h1 := hAB (fun a => w a 1)
  have h2 := hAB (fun a => w a 2)
  linarith

/-- Helper: 1D `M_1` contraction under `G_1^{-1} Q_1`: `quad3 M_1 (G_1^{-1} Q_1 x) ≤ (5/3) quad3 Q_1 x`. -/
private theorem M1_lift_le_five_thirds (x : Fin 3 → ℝ) :
    quad3 thinLayerM1 (fun a => ∑ i : Fin 3, thinLayerG1Inv a i * thinLayerQ1 i i * x i) ≤
      (5 / 3) * (∑ i : Fin 3, thinLayerQ1 i i * (x i) ^ 2) := by
  have hid :
      (5 / 3) * (∑ i : Fin 3, thinLayerQ1 i i * (x i) ^ 2) -
        quad3 thinLayerM1 (fun a => ∑ i : Fin 3, thinLayerG1Inv a i * thinLayerQ1 i i * x i) =
      (5 / 9) * (x 0 - x 2 / 5) ^ 2 + (5 / 63) * (x 1) ^ 2 := by
    unfold quad3
    simp [thinLayerM1, thinLayerG1Inv, thinLayerQ1, Fin.sum_univ_three]
    ring
  have hnn : 0 ≤ (5 / 9 : ℝ) * (x 0 - x 2 / 5) ^ 2 + (5 / 63) * (x 1) ^ 2 := by positivity
  linarith

/-- Helper: 1D `z`-bubble energy contraction under `thinLayerZLift`:
`quad3 (K_1 + (103/2) M_1) (ZLift y) ≤ (188565 / 31696) * ∑ l, Q_{1,nc} l l * (y l)^2`. -/
private theorem zlift_energy_le (y : Fin 2 → ℝ) :
    quad3 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) (fun d => ∑ l : Fin 2, thinLayerZLift d l * y l) ≤
      (188565 / 31696) * (∑ l : Fin 2, thinLayerQ1nc l l * (y l) ^ 2) := by
  have hid :
      quad3 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) (fun d => ∑ l : Fin 2, thinLayerZLift d l * y l) =
        (62855 / 31696) * (y 0) ^ 2 + (187 / 420) * (y 1) ^ 2 := by
    unfold quad3
    simp [thinLayerK1, thinLayerM1, thinLayerZLift, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  rw [hid]
  simp [thinLayerQ1nc, Fin.sum_univ_two]
  nlinarith only [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- Helper: 2D `M_1 ⊗ M_1` contraction under `(G_1^{-1} Q_1) ⊗ (G_1^{-1} Q_1)`. -/
private theorem kron2_M1_lift_le (f : Fin 3 → Fin 3 → ℝ) :
    kron2Quad thinLayerM1 thinLayerM1 (fun a b =>
        ∑ i : Fin 3, ∑ j : Fin 3, thinLayerG1Inv a i * thinLayerG1Inv b j * thinLayerQ1 i i * thinLayerQ1 j j * f i j) ≤
      (25 / 9) * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (f i j) ^ 2) := by
  let w : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ i : Fin 3, ∑ j : Fin 3, thinLayerG1Inv a i * thinLayerG1Inv b j * thinLayerQ1 i i * thinLayerQ1 j j * f i j
  have hQ1_nn : ∀ i : Fin 3, 0 ≤ thinLayerQ1 i i := by
    intro i; fin_cases i <;> simp [thinLayerQ1]
  have hM1_factor :
      kron2Quad thinLayerM1 thinLayerM1 w =
        (1 / 30) * quad3 thinLayerM1 (fun a => w a 0 - (2 / 7) * w a 2) +
        (1 / 210) * quad3 thinLayerM1 (fun a => w a 1) +
        (1 / 490) * quad3 thinLayerM1 (fun a => w a 2) := by
    unfold kron2Quad quad3; simp [thinLayerM1, Fin.sum_univ_three]; ring
  have hlin0 : (fun a => w a 0 - (2 / 7) * w a 2) =
      (fun a => ∑ i : Fin 3, thinLayerG1Inv a i * thinLayerQ1 i i *
        ((∑ j : Fin 3, thinLayerG1Inv 0 j * thinLayerQ1 j j * f i j) -
          (2 / 7) * (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j))) := by
    ext a; dsimp only [w]; simp only [Fin.sum_univ_three]; ring
  have hlin1 : (fun a => w a 1) =
      (fun a => ∑ i : Fin 3, thinLayerG1Inv a i * thinLayerQ1 i i *
        (∑ j : Fin 3, thinLayerG1Inv 1 j * thinLayerQ1 j j * f i j)) := by
    ext a; dsimp only [w]; simp only [Fin.sum_univ_three]; ring
  have hlin2 : (fun a => w a 2) =
      (fun a => ∑ i : Fin 3, thinLayerG1Inv a i * thinLayerQ1 i i *
        (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j)) := by
    ext a; dsimp only [w]; simp only [Fin.sum_univ_three]; ring
  have hstep1 :
      kron2Quad thinLayerM1 thinLayerM1 w ≤
        (5 / 3) * (∑ i : Fin 3, thinLayerQ1 i i *
          quad3 thinLayerM1 (fun b => ∑ j : Fin 3, thinLayerG1Inv b j * thinLayerQ1 j j * f i j)) := by
    have hrhs : (∑ i : Fin 3, thinLayerQ1 i i *
          quad3 thinLayerM1 (fun b => ∑ j : Fin 3, thinLayerG1Inv b j * thinLayerQ1 j j * f i j)) =
        (1 / 30) * (∑ i : Fin 3, thinLayerQ1 i i *
            ((∑ j : Fin 3, thinLayerG1Inv 0 j * thinLayerQ1 j j * f i j) -
              (2 / 7) * (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j)) ^ 2) +
        (1 / 210) * (∑ i : Fin 3, thinLayerQ1 i i *
            (∑ j : Fin 3, thinLayerG1Inv 1 j * thinLayerQ1 j j * f i j) ^ 2) +
        (1 / 490) * (∑ i : Fin 3, thinLayerQ1 i i *
            (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j) ^ 2) := by
      have hterm : ∀ i : Fin 3,
          quad3 thinLayerM1 (fun b => ∑ j : Fin 3, thinLayerG1Inv b j * thinLayerQ1 j j * f i j) =
            (1 / 30) * ((∑ j : Fin 3, thinLayerG1Inv 0 j * thinLayerQ1 j j * f i j) -
              (2 / 7) * (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j)) ^ 2 +
            (1 / 210) * (∑ j : Fin 3, thinLayerG1Inv 1 j * thinLayerQ1 j j * f i j) ^ 2 +
            (1 / 490) * (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j) ^ 2 := by
        intro i; unfold quad3; simp [thinLayerM1, Fin.sum_univ_three]; ring
      simp_rw [hterm]
      simp only [Fin.sum_univ_three]; ring
    rw [hM1_factor, hlin0, hlin1, hlin2, hrhs]
    have ha0 := M1_lift_le_five_thirds (fun i =>
      (∑ j : Fin 3, thinLayerG1Inv 0 j * thinLayerQ1 j j * f i j) -
        (2 / 7) * (∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j))
    have ha1 := M1_lift_le_five_thirds (fun i =>
      ∑ j : Fin 3, thinLayerG1Inv 1 j * thinLayerQ1 j j * f i j)
    have ha2 := M1_lift_le_five_thirds (fun i =>
      ∑ j : Fin 3, thinLayerG1Inv 2 j * thinLayerQ1 j j * f i j)
    linarith
  have hstep2 :
      (∑ i : Fin 3, thinLayerQ1 i i *
        quad3 thinLayerM1 (fun b => ∑ j : Fin 3, thinLayerG1Inv b j * thinLayerQ1 j j * f i j)) ≤
      (5 / 3) * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (f i j) ^ 2) := by
    have hrhs : (5 / 3) * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (f i j) ^ 2) =
        ∑ i : Fin 3, thinLayerQ1 i i * ((5 / 3) * (∑ j : Fin 3, thinLayerQ1 j j * (f i j) ^ 2)) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hrhs]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (M1_lift_le_five_thirds (fun j => f i j)) (hQ1_nn i)
  linarith

/-- Helper: abstract 3D `M_1 ⊗ M_1 ⊗ KzHalf` contraction on any `c_z(a, b, d) = ∑ l, Z_{d l} * g_{l}(a, b)`. -/
private theorem kron3_zlift_le (g : Fin 2 → Fin 3 → Fin 3 → ℝ) :
    kron3Quad thinLayerM1 thinLayerM1 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1)
        (fun a b d => ∑ l : Fin 2, thinLayerZLift d l * g l a b) ≤
      (188565 / 31696) * (∑ l : Fin 2, thinLayerQ1nc l l * kron2Quad thinLayerM1 thinLayerM1 (g l)) := by
  let L_M1 : Fin 3 → (Fin 3 → ℝ) → ℝ := fun m v =>
    match m with
    | 0 => v 0 - (2 / 7) * v 2
    | 1 => v 1
    | 2 => v 2
  let d_M1 : Fin 3 → ℝ := fun m =>
    match m with
    | 0 => 1 / 30
    | 1 => 1 / 210
    | 2 => 1 / 490
  have hd_nn : ∀ m : Fin 3, 0 ≤ d_M1 m := by intro m; fin_cases m <;> norm_num [d_M1]
  have hM1_2d : ∀ f : Fin 3 → Fin 3 → ℝ,
      kron2Quad thinLayerM1 thinLayerM1 f =
        ∑ mx : Fin 3, ∑ my : Fin 3, d_M1 mx * d_M1 my * (L_M1 mx (fun a => L_M1 my (fun b => f a b))) ^ 2 := by
    intro f; unfold kron2Quad; dsimp only [L_M1, d_M1]; simp [thinLayerM1, Fin.sum_univ_three]; ring
  have hM1_3d : ∀ C : Matrix (Fin 3) (Fin 3) ℝ, ∀ u : Fin 3 → Fin 3 → Fin 3 → ℝ,
      kron3Quad thinLayerM1 thinLayerM1 C u =
        ∑ mx : Fin 3, ∑ my : Fin 3, d_M1 mx * d_M1 my *
          quad3 C (fun d => L_M1 mx (fun a => L_M1 my (fun b => u a b d))) := by
    intro C u
    have hbilin : ∀ u1 u2 : Fin 3 → Fin 3 → ℝ,
        (∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
          thinLayerM1 a1 a2 * thinLayerM1 b1 b2 * u1 a1 b1 * u2 a2 b2) =
        ∑ mx : Fin 3, ∑ my : Fin 3, d_M1 mx * d_M1 my *
          L_M1 mx (fun a => L_M1 my (fun b => u1 a b)) *
          L_M1 mx (fun a => L_M1 my (fun b => u2 a b)) := by
      intro u1 u2; dsimp only [L_M1, d_M1]; simp [thinLayerM1, Fin.sum_univ_three]; ring
    calc kron3Quad thinLayerM1 thinLayerM1 C u
        = ∑ d1 : Fin 3, ∑ d2 : Fin 3, C d1 d2 *
            (∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
              thinLayerM1 a1 a2 * thinLayerM1 b1 b2 * u a1 b1 d1 * u a2 b2 d2) := by
          unfold kron3Quad
          have hpull : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
              (∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ d1 : Fin 3, ∑ d2 : Fin 3,
                f a1 a2 b1 b2 d1 d2) =
              ∑ d1 : Fin 3, ∑ d2 : Fin 3, ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
                f a1 a2 b1 b2 d1 d2 := by
            intro f
            have hstep : ∀ g : Fin 3 → Fin 3 → Fin 3 → ℝ,
                (∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, g x y z) =
                ∑ y : Fin 3, ∑ z : Fin 3, ∑ x : Fin 3, g x y z := by
              intro g
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2, f a1 a2 b1 b2 d1 d2)
                = ∑ a1, ∑ a2, ∑ b1, ∑ d1, ∑ d2, ∑ b2, f a1 a2 b1 b2 d1 d2 := by
                    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
                      Finset.sum_congr rfl fun b1 _ => hstep _
              _ = ∑ a1, ∑ a2, ∑ d1, ∑ d2, ∑ b1, ∑ b2, f a1 a2 b1 b2 d1 d2 := by
                    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
                      hstep (fun b1 d1 d2 => ∑ b2, f a1 a2 b1 b2 d1 d2)
              _ = ∑ a1, ∑ d1, ∑ d2, ∑ a2, ∑ b1, ∑ b2, f a1 a2 b1 b2 d1 d2 := by
                    refine Finset.sum_congr rfl fun a1 _ =>
                      hstep (fun a2 d1 d2 => ∑ b1, ∑ b2, f a1 a2 b1 b2 d1 d2)
              _ = ∑ d1, ∑ d2, ∑ a1, ∑ a2, ∑ b1, ∑ b2, f a1 a2 b1 b2 d1 d2 :=
                    hstep (fun a1 d1 d2 => ∑ a2, ∑ b1, ∑ b2, f a1 a2 b1 b2 d1 d2)
          rw [hpull]
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
      _ = ∑ d1 : Fin 3, ∑ d2 : Fin 3, C d1 d2 *
            (∑ mx : Fin 3, ∑ my : Fin 3, d_M1 mx * d_M1 my *
              L_M1 mx (fun a => L_M1 my (fun b => u a b d1)) *
              L_M1 mx (fun a => L_M1 my (fun b => u a b d2))) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => by
            rw [hbilin (fun a b => u a b d1) (fun a b => u a b d2)]
      _ = ∑ mx : Fin 3, ∑ my : Fin 3, d_M1 mx * d_M1 my *
            quad3 C (fun d => L_M1 mx (fun a => L_M1 my (fun b => u a b d))) := by
          unfold quad3; simp only [Fin.sum_univ_three]; ring
  rw [hM1_3d]
  have hcomm : ∀ mx my : Fin 3,
      (fun d => L_M1 mx (fun a => L_M1 my (fun b => ∑ l : Fin 2, thinLayerZLift d l * g l a b))) =
      (fun d => ∑ l : Fin 2, thinLayerZLift d l * L_M1 mx (fun a => L_M1 my (fun b => g l a b))) := by
    intro mx my; ext d; dsimp only [L_M1]; fin_cases mx <;> fin_cases my <;>
      simp only [Fin.sum_univ_two] <;> ring
  have hrhs_fac :
      (188565 / 31696) * (∑ l : Fin 2, thinLayerQ1nc l l * kron2Quad thinLayerM1 thinLayerM1 (g l)) =
        ∑ mx : Fin 3, ∑ my : Fin 3, d_M1 mx * d_M1 my *
          ((188565 / 31696) * (∑ l : Fin 2, thinLayerQ1nc l l *
            (L_M1 mx (fun a => L_M1 my (fun b => g l a b))) ^ 2)) := by
    simp_rw [hM1_2d]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
  rw [hrhs_fac]
  refine Finset.sum_le_sum fun mx _ => Finset.sum_le_sum fun my _ => ?_
  rw [hcomm mx my]
  exact mul_le_mul_of_nonneg_left (zlift_energy_le _) (mul_nonneg (hd_nn mx) (hd_nn my))

/-- Helper: 3D `K_1` vs `103 M_1` dominance in `x` and `y`, plus nonnegativity of `M_1 ⊗ M_1 ⊗ M_1`,
on any abstract 3D tensor `u : Fin 3 → Fin 3 → Fin 3 → ℝ`. -/
private theorem kron3_xy_bounds (u : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 u ≤ 103 * kron3Quad thinLayerM1 thinLayerM1 thinLayerM1 u ∧
      kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 u ≤ 103 * kron3Quad thinLayerM1 thinLayerM1 thinLayerM1 u ∧
      0 ≤ kron3Quad thinLayerM1 thinLayerM1 thinLayerM1 u := by
  have h1d := thin_layer_uniform_comparison_all_eps (1 / 2) (by norm_num) (le_refl _)
  have hfacL : ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      kron3Quad A thinLayerM1 thinLayerM1 u =
        (1 / 30) * kron2Quad A thinLayerM1 (fun a b => u a b 0 - (2 / 7) * u a b 2) +
        (1 / 210) * kron2Quad A thinLayerM1 (fun a b => u a b 1) +
        (1 / 490) * kron2Quad A thinLayerM1 (fun a b => u a b 2) := by
    intro A; unfold kron3Quad kron2Quad; simp [thinLayerM1, Fin.sum_univ_three]; ring
  have hfacM : ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
      kron3Quad thinLayerM1 B thinLayerM1 u =
        (1 / 30) * kron2Quad B thinLayerM1 (fun b a => u a b 0 - (2 / 7) * u a b 2) +
        (1 / 210) * kron2Quad B thinLayerM1 (fun b a => u a b 1) +
        (1 / 490) * kron2Quad B thinLayerM1 (fun b a => u a b 2) := by
    intro B; unfold kron3Quad kron2Quad; simp [thinLayerM1, Fin.sum_univ_three]; ring
  have hk2_nn : ∀ f : Fin 3 → Fin 3 → ℝ, 0 ≤ kron2Quad thinLayerM1 thinLayerM1 f := by
    intro f
    have h0 := kron2_left_le_of_M1 0 thinLayerM1 1 (fun v => by
      have hv := h1d.1 v
      unfold quad3 at hv ⊢
      simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
      linarith) f
    have hz : kron2Quad 0 thinLayerM1 f = 0 := by unfold kron2Quad; simp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hfacL thinLayerK1, hfacL thinLayerM1]
    have h0 := kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun a b => u a b 0 - (2 / 7) * u a b 2)
    have h1 := kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun a b => u a b 1)
    have h2 := kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun a b => u a b 2)
    linarith
  · rw [hfacM thinLayerK1, hfacM thinLayerM1]
    have h0 := kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun b a => u a b 0 - (2 / 7) * u a b 2)
    have h1 := kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun b a => u a b 1)
    have h2 := kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun b a => u a b 2)
    linarith
  · rw [hfacL thinLayerM1]
    linarith [hk2_nn (fun a b => u a b 0 - (2 / 7) * u a b 2),
      hk2_nn (fun a b => u a b 1), hk2_nn (fun a b => u a b 2)]

/-- Globally constant pressure `p ≡ 1` on `K_1 ∪ K_2` (`q_1(0,0,0) = q_2(0,0,0) = 1`, all higher
Legendre modes zero). Every no-slip velocity `u ∈ H_0^1(Ω)^3` obeys `b(u, twoCellConstOne) = 0`. -/
def twoCellConstOne : TwoCellQ2 :=
  ⟨fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0,
   fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0⟩

/-- Admissible conforming no-slip discrete `Q_4^3 ∩ H_0^1(Ω)^3` velocity space interface on the
2-cell thin-layer cube `K_1 ∪ K_2`, connecting the antiderivative-verified interface hat-bubble
lift (`embedInt`), thin-cell `K_1` interior vertical-bubble lift (`embedThin`), the no-slip
divergence theorem (`b_const_zero : ∀ u, b u twoCellConstOne = 0`), and the thick-cell `K_2`
Fortin lifting premise (`thickLift`, `T2-L2`) into a single velocity space `V` equipped with
bilinear divergence pairing `b` and symmetric PSD `H^1` gradient inner product `h1Inner`. -/
structure TwoCellQ4StokesModel (ε : ℝ) where
  V : Type
  add : V → V → V
  sub : V → V → V
  b : V → TwoCellQ2 → ℝ
  b_add : ∀ u v p, b (add u v) p = b u p + b v p
  b_const_zero : ∀ u, b u twoCellConstOne = 0
  h1Inner : V → V → ℝ
  h1Inner_symm : ∀ u v, h1Inner u v = h1Inner v u
  h1Inner_add_left : ∀ u v w, h1Inner (add u v) w = h1Inner u w + h1Inner v w
  h1Inner_sub_left : ∀ u v w, h1Inner (sub u v) w = h1Inner u w - h1Inner v w
  h1Inner_self_nonneg : ∀ u, 0 ≤ h1Inner u u
  embedInt : (Fin 3 → Fin 3 → ℝ) → V
  b_embedInt : ∀ w p, b (embedInt w) p = bInt ε w p
  h1Sq_embedInt : ∀ w, h1Inner (embedInt w) (embedInt w) = h1IntSq ε w
  embedThin : (Fin 3 → Fin 3 → Fin 3 → ℝ) → V
  b_embedThin : ∀ c p, b (embedThin c) p = b1z ε c p
  h1Sq_embedThin : ∀ c, h1Inner (embedThin c) (embedThin c) = h1ThinSq ε c
  thickLift :
    ∀ r : Fin 3 → Fin 3 → Fin 3 → ℝ, r 0 0 0 = 0 →
      ∃ v2 : V,
        (∀ p : TwoCellQ2, b v2 p =
          (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * r i j k * p.q2 i j k)) ∧
        h1Inner v2 v2 ≤
          ((16 : ℝ) / 3) ^ 2 *
            ((1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (r i j k) ^ 2)) ∧
        (∀ c : Fin 3 → Fin 3 → Fin 3 → ℝ, h1Inner (embedThin c) v2 = 0)

/-- Cell-local 4-mode conforming 1D `z`-basis on `K_1` (`s = z/ε ∈ [0, 1]`):
mode `0` is the interface hat trace `s`, and modes `1..3` are the interior bubbles `b_0, b_1, b_2`. -/
def thinLayerPhiL (r : Fin 4) (s : ℝ) : ℝ :=
  Fin.cases s (fun d => thinLayerB d s) r

/-- Exact derivative of `thinLayerPhiL` on `[0, 1]`. -/
def thinLayerPhiL' (r : Fin 4) (s : ℝ) : ℝ :=
  Fin.cases 1 (fun d => thinLayerB' d s) r

/-- Cell-local 4-mode conforming 1D `z`-basis on `K_2` (`s = (z - ε)/(1 - ε) ∈ [0, 1]`):
mode `0` is the interface hat trace `1 - s`, and modes `1..3` are the interior bubbles `b_0, b_1, b_2`. -/
def thinLayerPhiR (r : Fin 4) (s : ℝ) : ℝ :=
  Fin.cases (1 - s) (fun d => thinLayerB d s) r

/-- Exact derivative of `thinLayerPhiR` on `[0, 1]`. -/
def thinLayerPhiR' (r : Fin 4) (s : ℝ) : ℝ :=
  Fin.cases (-1) (fun d => thinLayerB' d s) r

/-- Exact `4 × 4` `z`-cell mass matrix on `K_1`: `(thinLayerM4L)_{rc} = ∫_0^1 φ_L(r, s) φ_L(c, s) ds`. -/
def thinLayerM4L : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 3, 1 / 12, 1 / 60, -(1 / 60);
     1 / 12, 1 / 30, 0, -(1 / 105);
     1 / 60, 0, 1 / 210, 0;
     -(1 / 60), -(1 / 105), 0, 1 / 210]

/-- Exact `4 × 4` `z`-cell mass matrix on `K_2`: `(thinLayerM4R)_{rc} = ∫_0^1 φ_R(r, s) φ_R(c, s) ds`. -/
def thinLayerM4R : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 3, 1 / 12, -(1 / 60), -(1 / 60);
     1 / 12, 1 / 30, 0, -(1 / 105);
     -(1 / 60), 0, 1 / 210, 0;
     -(1 / 60), -(1 / 105), 0, 1 / 210]

/-- Exact `4 × 4` `z`-cell stiffness matrix on both `K_1` and `K_2` (block diagonal since
`∫_0^1 b_d'(s) ds = 0`): `(thinLayerK4)_{rc} = ∫_0^1 φ_L'(r, s) φ_L'(c, s) ds = ∫_0^1 φ_R'(r, s) φ_R'(c, s) ds`. -/
def thinLayerK4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1 / 3, 0, -(1 / 15);
     0, 0, 1 / 5, 0;
     0, -(1 / 15), 0, 23 / 105]

/-- Exact `3 × 4` `z`-cell pressure-velocity mass pairing on `K_1`: `∫_0^1 L_k(s) φ_L(r, s) ds`. -/
def thinLayerG4L : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1 / 2, 1 / 6, 0, -(1 / 30);
     1 / 6, 0, 1 / 30, 0;
     0, -(1 / 30), 0, 1 / 42]

/-- Exact `3 × 4` `z`-cell pressure-velocity mass pairing on `K_2`: `∫_0^1 L_k(s) φ_R(r, s) ds`. -/
def thinLayerG4R : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1 / 2, 1 / 6, 0, -(1 / 30);
     -(1 / 6), 0, 1 / 30, 0;
     0, -(1 / 30), 0, 1 / 42]

/-- Exact `3 × 4` `z`-cell pressure-derivative pairing on `K_1`: `∫_0^1 L_k(s) φ_L'(r, s) ds`. -/
def thinLayerD4L : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, -(1 / 3), 0, 1 / 15;
     0, 0, -(1 / 5), 0]

/-- Exact `3 × 4` `z`-cell pressure-derivative pairing on `K_2`: `∫_0^1 L_k(s) φ_R'(r, s) ds`. -/
def thinLayerD4R : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-1, 0, 0, 0;
     0, -(1 / 3), 0, 1 / 15;
     0, 0, -(1 / 5), 0]

/-- Exact `3 × 3` 1D pressure-derivative pairing on `[0, 1]`: `∫_0^1 L_i(s) b_a'(s) ds`. -/
def thinLayerD1Full : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     -(1 / 3), 0, 1 / 15;
     0, -(1 / 5), 0]

/-- **Conforming Cell-Local 4-Mode `z`-Basis & Matrix Assembly Theorem**:
Machine-checks interface continuity (`φ_L(r, 1) = φ_R(r, 0)`), no-slip boundary traces
(`φ_L(r, 0) = 0`, `φ_R(r, 1) = 0`), exact derivatives, and exact antiderivative `HasUnitIntegral`
identities for EVERY entry of `thinLayerM4L`, `thinLayerM4R`, `thinLayerK4`, `thinLayerG4L`, `thinLayerG4R`,
`thinLayerD4L`, `thinLayerD4R`, and `thinLayerD1Full`. -/
theorem conforming_fem_z_cell_integrals :
    (∀ r : Fin 4, thinLayerPhiL r 0 = 0 ∧ thinLayerPhiR r 1 = 0 ∧ thinLayerPhiL r 1 = thinLayerPhiR r 0 ∧
      (∀ s : ℝ, HasDerivAt (thinLayerPhiL r) (thinLayerPhiL' r s) s) ∧
      (∀ s : ℝ, HasDerivAt (thinLayerPhiR r) (thinLayerPhiR' r s) s)) ∧
    (∀ r c : Fin 4, HasUnitIntegral (fun s => thinLayerPhiL r s * thinLayerPhiL c s) (thinLayerM4L r c)) ∧
    (∀ r c : Fin 4, HasUnitIntegral (fun s => thinLayerPhiR r s * thinLayerPhiR c s) (thinLayerM4R r c)) ∧
    (∀ r c : Fin 4, HasUnitIntegral (fun s => thinLayerPhiL' r s * thinLayerPhiL' c s) (thinLayerK4 r c)) ∧
    (∀ r c : Fin 4, HasUnitIntegral (fun s => thinLayerPhiR' r s * thinLayerPhiR' c s) (thinLayerK4 r c)) ∧
    (∀ k : Fin 3, ∀ r : Fin 4, HasUnitIntegral (fun s => thinLayerL k s * thinLayerPhiL r s) (thinLayerG4L k r)) ∧
    (∀ k : Fin 3, ∀ r : Fin 4, HasUnitIntegral (fun s => thinLayerL k s * thinLayerPhiR r s) (thinLayerG4R k r)) ∧
    (∀ k : Fin 3, ∀ r : Fin 4, HasUnitIntegral (fun s => thinLayerL k s * thinLayerPhiL' r s) (thinLayerD4L k r)) ∧
    (∀ k : Fin 3, ∀ r : Fin 4, HasUnitIntegral (fun s => thinLayerL k s * thinLayerPhiR' r s) (thinLayerD4R k r)) ∧
    (∀ i a : Fin 3, HasUnitIntegral (fun s => thinLayerL i s * thinLayerB' a s) (thinLayerD1Full i a)) := by
  have h1d := conforming_fem_1d_basis_integrals
  have hint : ∀ (f : ℝ → ℝ) (val c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ),
      (∀ s, f s = c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4 + c5 * s ^ 5 +
        c6 * s ^ 6 + c7 * s ^ 7 + c8 * s ^ 8) →
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 + c8 / 9 = val →
      HasUnitIntegral f val := by
    intro f val c0 c1 c2 c3 c4 c5 c6 c7 c8 hpoly hval
    rcases hasDerivAt_poly9 c0 c1 c2 c3 c4 c5 c6 c7 c8 with ⟨F, hF, hFv⟩
    exact ⟨F, fun s => (hF s).congr_deriv (hpoly s).symm, by linarith⟩
  have hcomm : ∀ (f g : ℝ → ℝ) (v : ℝ), HasUnitIntegral (fun s => f s * g s) v →
      HasUnitIntegral (fun s => g s * f s) v := fun f g v ⟨F, hF, hFv⟩ =>
    ⟨F, fun s => (hF s).congr_deriv (mul_comm (f s) (g s)), hFv⟩
  have hneg : ∀ (f : ℝ → ℝ) (v : ℝ), HasUnitIntegral f v → HasUnitIntegral (fun s => -f s) (-v) :=
    fun f v ⟨F, hF, hFv⟩ => ⟨fun s => -F s, fun s => (hF s).neg, by linarith⟩
  have hM4L_0 : ∀ a : Fin 3, HasUnitIntegral (fun s => s * thinLayerB a s) (thinLayerM4L 0 a.succ) := by
    intro a; fin_cases a <;> simp only [thinLayerB, thinLayerL, thinLayerM4L, Fin.succ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact hint _ _ 0 0 1 (-1) 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 (-1) 3 (-2) 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 0 1 (-7) 12 (-6) 0 0 0 (fun s => by ring) (by norm_num)
  have hM4R_0 : ∀ a : Fin 3, HasUnitIntegral (fun s => (1 - s) * thinLayerB a s) (thinLayerM4R 0 a.succ) := by
    intro a; fin_cases a <;> simp only [thinLayerB, thinLayerL, thinLayerM4R, Fin.succ, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact hint _ _ 0 1 (-2) 1 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 (-1) 4 (-5) 2 0 0 0 0 (fun s => by ring) (by norm_num)
    · exact hint _ _ 0 1 (-8) 19 (-18) 6 0 0 0 (fun s => by ring) (by norm_num)
  have hD1Full : ∀ i a : Fin 3, HasUnitIntegral (fun s => thinLayerL i s * thinLayerB' a s) (thinLayerD1Full i a) := by
    intro i a
    refine Fin.cases ?_ (fun l => ?_) i
    · have h0 := h1d.2.2.2.2.2.2.2 a
      have heq : thinLayerD1Full 0 a = 0 := by fin_cases a <;> simp [thinLayerD1Full]
      rw [heq]; exact h0
    · have hl := h1d.2.2.2.2.2.2.1 l a
      have heq : thinLayerD1Full l.succ a = thinLayerD1nc l a := by
        fin_cases l <;> fin_cases a <;> simp [thinLayerD1Full, thinLayerD1nc]
      rw [heq]; exact hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hD1Full⟩
  · intro r
    refine Fin.cases ?_ (fun d => ?_) r
    · refine ⟨by simp [thinLayerPhiL], by norm_num [thinLayerPhiR], by norm_num [thinLayerPhiL, thinLayerPhiR],
        fun s => (hasDerivAt_id s).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [thinLayerPhiL]) |>.congr_deriv (by simp [thinLayerPhiL']),
        fun s => ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [thinLayerPhiR]) |>.congr_deriv (by simp [thinLayerPhiR'])⟩
    · have hb := h1d.1 d
      exact ⟨by simpa [thinLayerPhiL] using hb.1, by simpa [thinLayerPhiR] using hb.2.1,
        by simp only [thinLayerPhiL, thinLayerPhiR, Fin.cases_succ, hb.1, hb.2.1],
        fun s => (hb.2.2 s).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [thinLayerPhiL]) |>.congr_deriv (by simp [thinLayerPhiL']),
        fun s => (hb.2.2 s).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => by simp [thinLayerPhiR]) |>.congr_deriv (by simp [thinLayerPhiR'])⟩
  · intro r c
    refine Fin.cases (Fin.cases ?_ (fun b => ?_) c) (fun a => Fin.cases ?_ (fun b => ?_) c) r
    · simp only [thinLayerPhiL, thinLayerM4L, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact hint _ _ 0 0 1 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · simpa only [thinLayerPhiL, Fin.cases_zero, Fin.cases_succ] using hM4L_0 b
    · have hsym : thinLayerM4L a.succ 0 = thinLayerM4L 0 a.succ := by fin_cases a <;> simp [thinLayerM4L]
      rw [hsym]; simpa only [thinLayerPhiL, Fin.cases_zero, Fin.cases_succ] using hcomm _ _ _ (hM4L_0 a)
    · have heq : thinLayerM4L a.succ b.succ = thinLayerM1 a b := by
        fin_cases a <;> fin_cases b <;> simp [thinLayerM4L, thinLayerM1]
      rw [heq]; simpa only [thinLayerPhiL, Fin.cases_succ] using h1d.2.2.2.2.1 a b
  · intro r c
    refine Fin.cases (Fin.cases ?_ (fun b => ?_) c) (fun a => Fin.cases ?_ (fun b => ?_) c) r
    · simp only [thinLayerPhiR, thinLayerM4R, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact hint _ _ 1 (-2) 1 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · simpa only [thinLayerPhiR, Fin.cases_zero, Fin.cases_succ] using hM4R_0 b
    · have hsym : thinLayerM4R a.succ 0 = thinLayerM4R 0 a.succ := by fin_cases a <;> simp [thinLayerM4R]
      rw [hsym]; simpa only [thinLayerPhiR, Fin.cases_zero, Fin.cases_succ] using hcomm _ _ _ (hM4R_0 a)
    · have heq : thinLayerM4R a.succ b.succ = thinLayerM1 a b := by
        fin_cases a <;> fin_cases b <;> simp [thinLayerM4R, thinLayerM1]
      rw [heq]; simpa only [thinLayerPhiR, Fin.cases_succ] using h1d.2.2.2.2.1 a b
  · intro r c
    refine Fin.cases (Fin.cases ?_ (fun b => ?_) c) (fun a => Fin.cases ?_ (fun b => ?_) c) r
    · simp only [thinLayerPhiL', thinLayerK4, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact hint _ _ 1 0 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · have heq : thinLayerK4 0 b.succ = 0 := by fin_cases b <;> simp [thinLayerK4]
      rw [heq]; simpa only [thinLayerPhiL', Fin.cases_zero, Fin.cases_succ, thinLayerL] using h1d.2.2.2.2.2.2.2 b
    · have heq : thinLayerK4 a.succ 0 = 0 := by fin_cases a <;> simp [thinLayerK4]
      rw [heq]; simpa only [thinLayerPhiL', Fin.cases_zero, Fin.cases_succ, thinLayerL] using hcomm _ _ _ (h1d.2.2.2.2.2.2.2 a)
    · have heq : thinLayerK4 a.succ b.succ = thinLayerK1 a b := by
        fin_cases a <;> fin_cases b <;> simp [thinLayerK4, thinLayerK1]
      rw [heq]; simpa only [thinLayerPhiL', Fin.cases_succ] using h1d.2.2.2.2.2.1 a b
  · intro r c
    refine Fin.cases (Fin.cases ?_ (fun b => ?_) c) (fun a => Fin.cases ?_ (fun b => ?_) c) r
    · simp only [thinLayerPhiR', thinLayerK4, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact hint _ _ 1 0 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · have heq : thinLayerK4 0 b.succ = 0 := by fin_cases b <;> simp [thinLayerK4]
      rw [heq]
      have h0 := hneg _ _ (h1d.2.2.2.2.2.2.2 b)
      simpa [thinLayerPhiR', thinLayerL] using h0
    · have heq : thinLayerK4 a.succ 0 = 0 := by fin_cases a <;> simp [thinLayerK4]
      rw [heq]
      have h0 := hneg _ _ (hcomm _ _ _ (h1d.2.2.2.2.2.2.2 a))
      simpa [thinLayerPhiR', thinLayerL] using h0
    · have heq : thinLayerK4 a.succ b.succ = thinLayerK1 a b := by
        fin_cases a <;> fin_cases b <;> simp [thinLayerK4, thinLayerK1]
      rw [heq]; simpa only [thinLayerPhiR', Fin.cases_succ] using h1d.2.2.2.2.2.1 a b
  · intro k r
    refine Fin.cases ?_ (fun d => ?_) r
    · fin_cases k <;> simp only [thinLayerL, thinLayerPhiL, thinLayerG4L, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact hint _ _ 0 1 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ 0 (-1) 2 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ 0 1 (-6) 6 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · have heq : thinLayerG4L k d.succ = thinLayerG1 k d := by
        fin_cases k <;> fin_cases d <;> simp [thinLayerG4L, thinLayerG1]
      rw [heq]; simpa only [thinLayerPhiL, Fin.cases_succ] using h1d.2.2.2.1 k d
  · intro k r
    refine Fin.cases ?_ (fun d => ?_) r
    · fin_cases k <;> simp only [thinLayerL, thinLayerPhiR, thinLayerG4R, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact hint _ _ 1 (-1) 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ (-1) 3 (-2) 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ 1 (-7) 12 (-6) 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · have heq : thinLayerG4R k d.succ = thinLayerG1 k d := by
        fin_cases k <;> fin_cases d <;> simp [thinLayerG4R, thinLayerG1]
      rw [heq]; simpa only [thinLayerPhiR, Fin.cases_succ] using h1d.2.2.2.1 k d
  · intro k r
    refine Fin.cases ?_ (fun d => ?_) r
    · fin_cases k <;> simp only [thinLayerL, thinLayerPhiL', thinLayerD4L, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact hint _ _ 1 0 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ (-1) 2 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ 1 (-6) 6 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · have heq : thinLayerD4L k d.succ = thinLayerD1Full k d := by
        fin_cases k <;> fin_cases d <;> simp [thinLayerD4L, thinLayerD1Full]
      rw [heq]; simpa only [thinLayerPhiL', Fin.cases_succ] using hD1Full k d
  · intro k r
    refine Fin.cases ?_ (fun d => ?_) r
    · fin_cases k <;> simp only [thinLayerL, thinLayerPhiR', thinLayerD4R, Fin.cases_zero, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      · exact hint _ _ (-1) 0 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ 1 (-2) 0 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
      · exact hint _ _ (-1) 6 (-6) 0 0 0 0 0 0 (fun s => by ring) (by norm_num)
    · have heq : thinLayerD4R k d.succ = thinLayerD1Full k d := by
        fin_cases k <;> fin_cases d <;> simp [thinLayerD4R, thinLayerD1Full]
      rw [heq]; simpa only [thinLayerPhiR', Fin.cases_succ] using hD1Full k d

/-- Concrete 189-DOF conforming no-slip discrete velocity space `Q_4^3(K_1 ∪ K_2) ∩ H_0^1(Ω)^3`
on the 2-cell thin-layer cube `K_1 = (0,1)^2 × (0, ε)`, `K_2 = (0,1)^2 × (ε, 1)`.
Each component `m ∈ {0, 1, 2}` has `9` shared interface hat-bubble DOFs (`intCoef m a b`),
`27` interior bubble DOFs in `K_1` (`k1Coef m a b d`), and `27` interior bubble DOFs in `K_2`
(`k2Coef m a b d`), automatically continuous across `z = ε` and zero on all 6 outer faces of `Ω`. -/
structure ConformingTwoCellQ4 where
  intCoef : Fin 3 → Fin 3 → Fin 3 → ℝ
  k1Coef : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  k2Coef : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ

/-- Cell-local 4-mode `z`-coefficient vector of component `m` on `K_1` (`(intCoef, k1Coef)`). -/
def ConformingTwoCellQ4.cell1 (u : ConformingTwoCellQ4) (m a b : Fin 3) : Fin 4 → ℝ :=
  Fin.cons (u.intCoef m a b) (u.k1Coef m a b)

/-- Cell-local 4-mode `z`-coefficient vector of component `m` on `K_2` (`(intCoef, k2Coef)`). -/
def ConformingTwoCellQ4.cell2 (u : ConformingTwoCellQ4) (m a b : Fin 3) : Fin 4 → ℝ :=
  Fin.cons (u.intCoef m a b) (u.k2Coef m a b)

/-- Predicate that a conforming velocity `u ∈ Q_4^3(K_1 ∪ K_2) ∩ H_0^1(Ω)^3` is supported strictly
inside the thick cell `K_2` (zero interface trace and zero `K_1` interior bubbles). -/
def ConformingTwoCellQ4.isSupportedInK2 (u : ConformingTwoCellQ4) : Prop :=
  (∀ m a b, u.intCoef m a b = 0) ∧ (∀ m a b d, u.k1Coef m a b d = 0)

/-- Pointwise vector addition in `ConformingTwoCellQ4`. -/
def conformingAdd (u v : ConformingTwoCellQ4) : ConformingTwoCellQ4 :=
  ⟨fun m a b => u.intCoef m a b + v.intCoef m a b,
   fun m a b d => u.k1Coef m a b d + v.k1Coef m a b d,
   fun m a b d => u.k2Coef m a b d + v.k2Coef m a b d⟩

/-- Pointwise vector subtraction in `ConformingTwoCellQ4`. -/
def conformingSub (u v : ConformingTwoCellQ4) : ConformingTwoCellQ4 :=
  ⟨fun m a b => u.intCoef m a b - v.intCoef m a b,
   fun m a b d => u.k1Coef m a b d - v.k1Coef m a b d,
   fun m a b d => u.k2Coef m a b d - v.k2Coef m a b d⟩

/-- 3D tensor bilinear form on `(Fin 3, Fin 3, Fin 4)` cell-local velocity modes. -/
def thinLayerBil34 (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 3 → Fin 3 → Fin 4 → ℝ) : ℝ :=
  ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3, ∑ r1 : Fin 4, ∑ r2 : Fin 4,
    A a1 a2 * B b1 b2 * C r1 r2 * u a1 b1 r1 * v a2 b2 r2

/-- 3D tensor divergence pairing between one cell-local velocity component (`Fin 3 × Fin 3 × Fin 4`)
and cell-local `Q_2` pressure modes (`Fin 3 × Fin 3 × Fin 3`). -/
def thinLayerDivComp (Ax Ay : Matrix (Fin 3) (Fin 3) ℝ) (Az : Matrix (Fin 3) (Fin 4) ℝ)
    (u : Fin 3 → Fin 3 → Fin 4 → ℝ) (p : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
    Ax i a * Ay j b * Az k r * u a b r * p i j k

/-- Exact `L^2(Ω)` divergence pairing `∫_Ω (div u) p` for `u ∈ ConformingTwoCellQ4` and
`p ∈ TwoCellQ2`, assembled directly from the antiderivative-verified 1D cell matrices. -/
def conformingDivB (ε : ℝ) (u : ConformingTwoCellQ4) (p : TwoCellQ2) : ℝ :=
  ε * thinLayerDivComp thinLayerD1Full thinLayerG1 thinLayerG4L (u.cell1 0) p.q1 +
    (1 - ε) * thinLayerDivComp thinLayerD1Full thinLayerG1 thinLayerG4R (u.cell2 0) p.q2 +
    ε * thinLayerDivComp thinLayerG1 thinLayerD1Full thinLayerG4L (u.cell1 1) p.q1 +
    (1 - ε) * thinLayerDivComp thinLayerG1 thinLayerD1Full thinLayerG4R (u.cell2 1) p.q2 +
    thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4L (u.cell1 2) p.q1 +
    thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4R (u.cell2 2) p.q2

/-- Exact `H^1(Ω)` gradient inner product `∫_Ω ∇u : ∇v` on `ConformingTwoCellQ4`, assembled
directly from the antiderivative-verified 1D cell matrices `K_1, M_1, M4_L, M4_R, K_4`. -/
def conformingH1Inner (ε : ℝ) (u v : ConformingTwoCellQ4) : ℝ :=
  ∑ m : Fin 3,
    (ε * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4L (u.cell1 m) (v.cell1 m) +
          thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4L (u.cell1 m) (v.cell1 m)) +
     (1 / ε) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4 (u.cell1 m) (v.cell1 m) +
     (1 - ε) * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4R (u.cell2 m) (v.cell2 m) +
                thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4R (u.cell2 m) (v.cell2 m)) +
     (1 / (1 - ε)) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4 (u.cell2 m) (v.cell2 m))

/-- Concrete embedding of the interface hat-bubble velocity `v_int = (0, 0, ε w(x,y) g_ε(z))` into
`ConformingTwoCellQ4`. -/
def conformingEmbedInt (ε : ℝ) (w : Fin 3 → Fin 3 → ℝ) : ConformingTwoCellQ4 :=
  ⟨fun m a b => if m = 2 then ε * w a b else 0,
   fun _ _ _ _ => 0,
   fun _ _ _ _ => 0⟩

/-- Concrete embedding of the thin-cell interior vertical bubble `v_{1z} = (0, 0, ε c(x,y,z/ε) 1_{K_1})`
into `ConformingTwoCellQ4`. -/
def conformingEmbedThin (ε : ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) : ConformingTwoCellQ4 :=
  ⟨fun _ _ _ => 0,
   fun m a b d => if m = 2 then ε * c a b d else 0,
   fun _ _ _ _ => 0⟩

/-- Exact 1D mass-lift matrix `A_M = G_1^{-1} Q_1` mapping shifted-Legendre modes to bubble DOFs. -/
def thinLayerAM : Matrix (Fin 3) (Fin 3) ℝ :=
  !![25 / 3, 0, 7 / 3;
     0, 10, 0;
     35 / 3, 0, 35 / 3]

/-- Exact 1D derivative-lift matrix `Z_K = K_1^{-1} D_{1,nc}^T` (`b_0' = -L_1`, `b_1' = -L_2`). -/
def thinLayerZK : Matrix (Fin 3) (Fin 2) ℝ :=
  !![-1, 0;
     0, -1;
     0, 0]

/-- Symmetric max-index 3-axis splitting weights for the thick-cell `K_2` Fortin lift:
for every `(i, j, k) ≠ (0, 0, 0)`, divides weight `1` equally among axes achieving `max(i, j, k)`. -/
def thinLayerThickW (m i j k : Fin 3) : ℝ :=
  let mx := max (max i.val j.val) k.val
  if mx = 0 then 0
  else
    let cnt : ℝ :=
      (if i.val = mx then 1 else 0) + (if j.val = mx then 1 else 0) + (if k.val = mx then 1 else 0)
    match m with
    | 0 => if i.val = mx then 1 / cnt else 0
    | 1 => if j.val = mx then 1 / cnt else 0
    | 2 => if k.val = mx then 1 / cnt else 0

/-- Concrete 3-component thick-cell `K_2` Fortin velocity lift `v_2 ∈ Q_4^3(K_2) ∩ H_0^1(K_2)^3`
realizing `T2-L2` unconditionally inside `ConformingTwoCellQ4` with `C_2^2 ≤ 1900/81 < (16/3)^2`. -/
def conformingThickLift (ε : ℝ) (r : Fin 3 → Fin 3 → Fin 3 → ℝ) : ConformingTwoCellQ4 :=
  ⟨fun _ _ _ => 0,
   fun _ _ _ _ => 0,
   fun m a b d =>
     match m with
     | 0 => ∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
         thinLayerZK a i' * thinLayerAM b j * thinLayerAM d k * (thinLayerThickW 0 i'.succ j k * r i'.succ j k)
     | 1 => ∑ i : Fin 3, ∑ j' : Fin 2, ∑ k : Fin 3,
         thinLayerAM a i * thinLayerZK b j' * thinLayerAM d k * (thinLayerThickW 1 i j'.succ k * r i j'.succ k)
     | 2 => (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k' : Fin 2,
         thinLayerAM a i * thinLayerAM b j * thinLayerZK d k' * (thinLayerThickW 2 i j k'.succ * r i j k'.succ))⟩

private theorem bil34_symm (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) (hC : ∀ i j, C i j = C j i)
    (u v : Fin 3 → Fin 3 → Fin 4 → ℝ) :
    thinLayerBil34 A B C u v = thinLayerBil34 A B C v u := by
  unfold thinLayerBil34
  calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2, A a1 a2 * B b1 b2 * C r1 r2 * u a1 b1 r1 * v a2 b2 r2)
      = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2, A a1 a2 * B b1 b2 * C r2 r1 * u a1 b1 r2 * v a2 b2 r1 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2, A a1 a2 * B b2 b1 * C r2 r1 * u a1 b2 r2 * v a2 b1 r1 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2, A a2 a1 * B b2 b1 * C r2 r1 * u a2 b2 r2 * v a1 b1 r1 :=
          Finset.sum_comm
    _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2, A a1 a2 * B b1 b2 * C r1 r2 * v a1 b1 r1 * u a2 b2 r2 := by
          refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
            Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
            Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by
              rw [hA a2 a1, hB b2 b1, hC r2 r1]; ring

private theorem bil34_nonneg (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A = thinLayerK1 ∨ A = thinLayerM1) (hB : B = thinLayerK1 ∨ B = thinLayerM1)
    (hC : C = thinLayerM4L ∨ C = thinLayerM4R ∨ C = thinLayerK4) (u : Fin 3 → Fin 3 → Fin 4 → ℝ) :
    0 ≤ thinLayerBil34 A B C u u := by
  have hfac3 : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (M = thinLayerK1 ∨ M = thinLayerM1) →
      ∃ (d : Fin 3 → ℝ) (L : Fin 3 → (Fin 3 → ℝ) → ℝ),
        (∀ m, 0 ≤ d m) ∧
        (∀ v1 v2 : Fin 3 → ℝ, (∑ i : Fin 3, ∑ j : Fin 3, M i j * v1 i * v2 j) =
          ∑ m : Fin 3, d m * L m v1 * L m v2) := by
    rintro M (rfl | rfl)
    · refine ⟨![1 / 3, 1 / 5, 36 / 175],
        fun m v => match m with | 0 => v 0 - (1 / 5) * v 2 | 1 => v 1 | 2 => v 2,
        fun m => by fin_cases m <;> norm_num, fun v1 v2 => ?_⟩
      simp [thinLayerK1, Fin.sum_univ_three]; ring
    · refine ⟨![1 / 30, 1 / 210, 1 / 490],
        fun m v => match m with | 0 => v 0 - (2 / 7) * v 2 | 1 => v 1 | 2 => v 2,
        fun m => by fin_cases m <;> norm_num, fun v1 v2 => ?_⟩
      simp [thinLayerM1, Fin.sum_univ_three]; ring
  have hfac4 : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, (M = thinLayerM4L ∨ M = thinLayerM4R ∨ M = thinLayerK4) →
      ∃ (d : Fin 4 → ℝ) (L : Fin 4 → (Fin 4 → ℝ) → ℝ),
        (∀ m, 0 ≤ d m) ∧
        (∀ v1 v2 : Fin 4 → ℝ, (∑ i : Fin 4, ∑ j : Fin 4, M i j * v1 i * v2 j) =
          ∑ m : Fin 4, d m * L m v1 * L m v2) := by
    rintro M (rfl | rfl | rfl)
    · refine ⟨![1 / 3, 1 / 80, 4 / 1575, 1 / 784],
        fun m v => match m with
          | 0 => v 0 + (1 / 4) * v 1 + (1 / 20) * v 2 - (1 / 20) * v 3
          | 1 => v 1 - (1 / 3) * v 2 - (3 / 7) * v 3
          | 2 => v 2 - (3 / 8) * v 3
          | 3 => v 3,
        fun m => by fin_cases m <;> norm_num, fun v1 v2 => ?_⟩
      simp [thinLayerM4L, Fin.sum_univ_four]; ring
    · refine ⟨![1 / 3, 1 / 80, 4 / 1575, 1 / 784],
        fun m v => match m with
          | 0 => v 0 + (1 / 4) * v 1 - (1 / 20) * v 2 - (1 / 20) * v 3
          | 1 => v 1 + (1 / 3) * v 2 - (3 / 7) * v 3
          | 2 => v 2 + (3 / 8) * v 3
          | 3 => v 3,
        fun m => by fin_cases m <;> norm_num, fun v1 v2 => ?_⟩
      simp [thinLayerM4R, Fin.sum_univ_four]; ring
    · refine ⟨![1, 1 / 3, 1 / 5, 36 / 175],
        fun m v => match m with
          | 0 => v 0
          | 1 => v 1 - (1 / 5) * v 3
          | 2 => v 2
          | 3 => v 3,
        fun m => by fin_cases m <;> norm_num, fun v1 v2 => ?_⟩
      simp [thinLayerK4, Fin.sum_univ_four]; ring
  rcases hfac3 A hA with ⟨dA, LA, hdA, hLA⟩
  rcases hfac3 B hB with ⟨dB, LB, hdB, hLB⟩
  rcases hfac4 C hC with ⟨dC, LC, hdC, hLC⟩
  have h2d_nn : ∀ f : Fin 3 → Fin 3 → ℝ,
      0 ≤ ∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        A a1 a2 * B b1 b2 * f a1 b1 * f a2 b2 := by
    intro f
    have h1 : (∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
          A a1 a2 * B b1 b2 * f a1 b1 * f a2 b2) =
        ∑ mb : Fin 3, dB mb * (∑ a1 : Fin 3, ∑ a2 : Fin 3,
          A a1 a2 * LB mb (f a1) * LB mb (f a2)) := by
      calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, A a1 a2 * B b1 b2 * f a1 b1 * f a2 b2)
          = ∑ a1, ∑ a2, A a1 a2 * (∑ b1, ∑ b2, B b1 b2 * f a1 b1 * f a2 b2) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
              simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ a1, ∑ a2, ∑ mb, A a1 a2 * (dB mb * LB mb (f a1) * LB mb (f a2)) := by
              refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by
                rw [hLB (f a1) (f a2), Finset.mul_sum]
        _ = ∑ a1, ∑ mb, ∑ a2, A a1 a2 * (dB mb * LB mb (f a1) * LB mb (f a2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ mb, ∑ a1, ∑ a2, A a1 a2 * (dB mb * LB mb (f a1) * LB mb (f a2)) :=
              Finset.sum_comm
        _ = ∑ mb, dB mb * (∑ a1, ∑ a2, A a1 a2 * LB mb (f a1) * LB mb (f a2)) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    refine Finset.sum_nonneg fun mb _ => mul_nonneg (hdB mb) ?_
    rw [hLA (fun a => LB mb (f a)) (fun a => LB mb (f a))]
    exact Finset.sum_nonneg fun ma _ => by
      have : dA ma * LA ma (fun a => LB mb (f a)) * LA ma (fun a => LB mb (f a)) =
          dA ma * (LA ma (fun a => LB mb (f a))) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hdA ma) (sq_nonneg _)
  have h3d : thinLayerBil34 A B C u u =
      ∑ mc : Fin 4, dC mc * (∑ a1 : Fin 3, ∑ a2 : Fin 3, ∑ b1 : Fin 3, ∑ b2 : Fin 3,
        A a1 a2 * B b1 b2 * LC mc (u a1 b1) * LC mc (u a2 b2)) := by
    unfold thinLayerBil34
    calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2,
            A a1 a2 * B b1 b2 * C r1 r2 * u a1 b1 r1 * u a2 b2 r2)
        = ∑ a1, ∑ a2, ∑ b1, ∑ b2, A a1 a2 * B b1 b2 *
            (∑ r1, ∑ r2, C r1 r2 * u a1 b1 r1 * u a2 b2 r2) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ mc,
            A a1 a2 * B b1 b2 * (dC mc * LC mc (u a1 b1) * LC mc (u a2 b2)) := by
            refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
              Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by
                rw [hLC (u a1 b1) (u a2 b2), Finset.mul_sum]
      _ = ∑ mc, ∑ a1, ∑ a2, ∑ b1, ∑ b2,
            A a1 a2 * B b1 b2 * (dC mc * LC mc (u a1 b1) * LC mc (u a2 b2)) := by
            have hpull : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 4 → ℝ,
                (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ mc, f a1 a2 b1 b2 mc) =
                ∑ mc, ∑ a1, ∑ a2, ∑ b1, ∑ b2, f a1 a2 b1 b2 mc := by
              intro f
              calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ mc, f a1 a2 b1 b2 mc)
                  = ∑ a1, ∑ a2, ∑ b1, ∑ mc, ∑ b2, f a1 a2 b1 b2 mc :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a1, ∑ a2, ∑ mc, ∑ b1, ∑ b2, f a1 a2 b1 b2 mc :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ a1, ∑ mc, ∑ a2, ∑ b1, ∑ b2, f a1 a2 b1 b2 mc :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ mc, ∑ a1, ∑ a2, ∑ b1, ∑ b2, f a1 a2 b1 b2 mc := Finset.sum_comm
            exact hpull _
      _ = ∑ mc, dC mc * (∑ a1, ∑ a2, ∑ b1, ∑ b2,
            A a1 a2 * B b1 b2 * LC mc (u a1 b1) * LC mc (u a2 b2)) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h3d]
  exact Finset.sum_nonneg fun mc _ => mul_nonneg (hdC mc) (h2d_nn (fun a b => LC mc (u a b)))

private theorem bil34_zero_left (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 3 → Fin 3 → Fin 4 → ℝ) (hu : ∀ a b r, u a b r = 0) :
    thinLayerBil34 A B C u v = 0 := by
  unfold thinLayerBil34; simp [hu]

private theorem bil34_zero_right (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 3 → Fin 3 → Fin 4 → ℝ) (hv : ∀ a b r, v a b r = 0) :
    thinLayerBil34 A B C u v = 0 := by
  unfold thinLayerBil34; simp [hv]

private theorem bil34_mode0 (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (w : Fin 3 → Fin 3 → ℝ) :
    thinLayerBil34 A B C (fun a b => Fin.cons (w a b) (fun _ => 0))
      (fun a b => Fin.cons (w a b) (fun _ => 0)) = C 0 0 * kron2Quad A B w := by
  unfold thinLayerBil34 kron2Quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero]
  ring

private theorem bil34_interior (A B : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
    (C3 : Matrix (Fin 3) (Fin 3) ℝ) (hC : ∀ d1 d2 : Fin 3, C d1.succ d2.succ = C3 d1 d2)
    (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    thinLayerBil34 A B C (fun a b => Fin.cons 0 (c a b)) (fun a b => Fin.cons 0 (c a b)) =
      kron3Quad A B C3 c := by
  unfold thinLayerBil34 kron3Quad
  refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
    Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun d1 _ => ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, hC]

private def thinLayerDiagZ (isK : Bool) (i' : Fin 2) : ℝ :=
  if isK then (if i' = 0 then 1 / 3 else 1 / 5) else (if i' = 0 then 1 / 30 else 1 / 210)

private def thinLayerDiagG (isK : Bool) (i' : Fin 2) (j : Fin 3) : ℝ :=
  if i' = 0 then
    if isK then (if j = 0 then 40 else if j = 1 then 20 else 0)
    else (if j = 0 then 10 / 9 else if j = 1 then 10 / 21 else 0)
  else
    if isK then (if j = 0 then 68 else if j = 1 then 20 else 56)
    else (if j = 0 then 11 / 9 else if j = 1 then 10 / 21 else 19 / 45)

private def thinLayerMatOf (isK : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  if isK then thinLayerK1 else thinLayerM1

private theorem kron3_zk_am_am_le (kA kB kC : Bool)
    (f : Fin 2 → Fin 3 → Fin 3 → ℝ) (hf0 : ∀ j k : Fin 3, (j = 2 ∨ k = 2) → f 0 j k = 0) :
    kron3Quad (thinLayerMatOf kA) (thinLayerMatOf kB) (thinLayerMatOf kC)
        (fun a b d => ∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerZK a i' * thinLayerAM b j * thinLayerAM d k * f i' j k) ≤
      ∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
        thinLayerDiagZ kA i' * thinLayerDiagG kB i' j * thinLayerDiagG kC i' k * (f i' j k) ^ 2 := by
  have hZ_gram : ∀ (isK : Bool) (i1 i2 : Fin 2),
      (∑ a1 : Fin 3, ∑ a2 : Fin 3, thinLayerMatOf isK a1 a2 * thinLayerZK a1 i1 * thinLayerZK a2 i2) =
        if i1 = i2 then thinLayerDiagZ isK i1 else 0 := by
    intro isK i1 i2
    cases isK <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [thinLayerMatOf, thinLayerK1, thinLayerM1, thinLayerZK, thinLayerDiagZ, Fin.sum_univ_three]
  have hG_quad : ∀ (isK : Bool) (v : Fin 3 → ℝ),
      quad3 (thinLayerMatOf isK) (fun b => ∑ j : Fin 3, thinLayerAM b j * v j) =
        if isK then
          40 * (v 0) ^ 2 + 56 * v 0 * v 2 + 20 * (v 1) ^ 2 + 28 * (v 2) ^ 2
        else
          (10 / 9) * (v 0) ^ 2 + (2 / 9) * v 0 * v 2 + (10 / 21) * (v 1) ^ 2 + (14 / 45) * (v 2) ^ 2 := by
    intro isK v
    cases isK <;> (unfold quad3; simp [thinLayerMatOf, thinLayerK1, thinLayerM1, thinLayerAM, Fin.sum_univ_three]; ring)
  have hG_bilin : ∀ (isK : Bool) (v1 v2 : Fin 3 → ℝ),
      (∑ b1 : Fin 3, ∑ b2 : Fin 3, thinLayerMatOf isK b1 b2 *
          (∑ j1 : Fin 3, thinLayerAM b1 j1 * v1 j1) * (∑ j2 : Fin 3, thinLayerAM b2 j2 * v2 j2)) =
        if isK then
          40 * (v1 0 + (7 / 10) * v1 2) * (v2 0 + (7 / 10) * v2 2) +
            20 * v1 1 * v2 1 + (42 / 5) * v1 2 * v2 2
        else
          (10 / 9) * (v1 0 + (1 / 10) * v1 2) * (v2 0 + (1 / 10) * v2 2) +
            (10 / 21) * v1 1 * v2 1 + (3 / 10) * v1 2 * v2 2 := by
    intro isK v1 v2
    cases isK <;> (simp [thinLayerMatOf, thinLayerK1, thinLayerM1, thinLayerAM, Fin.sum_univ_three]; ring)
  have hG_diag : ∀ (isK : Bool) (i' : Fin 2) (v : Fin 3 → ℝ),
      (i' = 0 → v 2 = 0) →
      quad3 (thinLayerMatOf isK) (fun b => ∑ j : Fin 3, thinLayerAM b j * v j) ≤
        ∑ j : Fin 3, thinLayerDiagG isK i' j * (v j) ^ 2 := by
    intro isK i' v hv2
    rw [hG_quad]
    fin_cases i'
    · have hv : v 2 = 0 := hv2 rfl
      cases isK <;> simp [thinLayerDiagG, Fin.sum_univ_three, hv]
    · cases isK <;> (simp [thinLayerDiagG, Fin.sum_univ_three]; nlinarith only [sq_nonneg (v 0 - v 2)])
  have h2d_le : ∀ (i' : Fin 2) (g : Fin 3 → Fin 3 → ℝ),
      (i' = 0 → ∀ j k, (j = 2 ∨ k = 2) → g j k = 0) →
      kron2Quad (thinLayerMatOf kB) (thinLayerMatOf kC)
          (fun b d => ∑ j : Fin 3, ∑ k : Fin 3, thinLayerAM b j * thinLayerAM d k * g j k) ≤
        ∑ j : Fin 3, ∑ k : Fin 3, thinLayerDiagG kB i' j * thinLayerDiagG kC i' k * (g j k) ^ 2 := by
    intro i' g hg0
    let w : Fin 3 → Fin 3 → ℝ := fun b d => ∑ j : Fin 3, ∑ k : Fin 3, thinLayerAM b j * thinLayerAM d k * g j k
    have hsplit : kron2Quad (thinLayerMatOf kB) (thinLayerMatOf kC) w =
        if kB then
          40 * quad3 (thinLayerMatOf kC) (fun d => ∑ k : Fin 3, thinLayerAM d k * (g 0 k + (7 / 10) * g 2 k)) +
          20 * quad3 (thinLayerMatOf kC) (fun d => ∑ k : Fin 3, thinLayerAM d k * g 1 k) +
          (42 / 5) * quad3 (thinLayerMatOf kC) (fun d => ∑ k : Fin 3, thinLayerAM d k * g 2 k)
        else
          (10 / 9) * quad3 (thinLayerMatOf kC) (fun d => ∑ k : Fin 3, thinLayerAM d k * (g 0 k + (1 / 10) * g 2 k)) +
          (10 / 21) * quad3 (thinLayerMatOf kC) (fun d => ∑ k : Fin 3, thinLayerAM d k * g 1 k) +
          (3 / 10) * quad3 (thinLayerMatOf kC) (fun d => ∑ k : Fin 3, thinLayerAM d k * g 2 k) := by
      have hmid : kron2Quad (thinLayerMatOf kB) (thinLayerMatOf kC) w =
          ∑ d1 : Fin 3, ∑ d2 : Fin 3, thinLayerMatOf kC d1 d2 *
            (∑ b1 : Fin 3, ∑ b2 : Fin 3, thinLayerMatOf kB b1 b2 *
              (∑ j1 : Fin 3, thinLayerAM b1 j1 * (∑ k1 : Fin 3, thinLayerAM d1 k1 * g j1 k1)) *
              (∑ j2 : Fin 3, thinLayerAM b2 j2 * (∑ k2 : Fin 3, thinLayerAM d2 k2 * g j2 k2))) := by
        unfold kron2Quad; dsimp only [w]
        calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, thinLayerMatOf kB a1 a2 * thinLayerMatOf kC b1 b2 *
                (∑ j, ∑ k, thinLayerAM a1 j * thinLayerAM b1 k * g j k) *
                (∑ j, ∑ k, thinLayerAM a2 j * thinLayerAM b2 k * g j k))
            = ∑ b1, ∑ b2, ∑ a1, ∑ a2, thinLayerMatOf kB a1 a2 * thinLayerMatOf kC b1 b2 *
                (∑ j, ∑ k, thinLayerAM a1 j * thinLayerAM b1 k * g j k) *
                (∑ j, ∑ k, thinLayerAM a2 j * thinLayerAM b2 k * g j k) := by
                have hsw : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
                    (∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2) = ∑ b1, ∑ b2, ∑ a1, ∑ a2, F a1 a2 b1 b2 := by
                  intro F
                  calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2)
                      = ∑ a1, ∑ b1, ∑ a2, ∑ b2, F a1 a2 b1 b2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ b1, ∑ a1, ∑ a2, ∑ b2, F a1 a2 b1 b2 := Finset.sum_comm
                    _ = ∑ b1, ∑ a1, ∑ b2, ∑ a2, F a1 a2 b1 b2 :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ b1, ∑ b2, ∑ a1, ∑ a2, F a1 a2 b1 b2 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                exact hsw _
          _ = _ := by
                refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b1 _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b2 _ => ?_
                have hfac : ∀ b d, (∑ j : Fin 3, ∑ k : Fin 3, thinLayerAM b j * thinLayerAM d k * g j k) =
                    ∑ j : Fin 3, thinLayerAM b j * (∑ k : Fin 3, thinLayerAM d k * g j k) := by
                  intro b d; simp only [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                rw [hfac b1 d1, hfac b2 d2]; ring
      rw [hmid]
      simp_rw [hG_bilin kB]
      cases kB <;> (unfold quad3; simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three]; ring)
    have hstep1 : kron2Quad (thinLayerMatOf kB) (thinLayerMatOf kC) w ≤
        ∑ k : Fin 3, thinLayerDiagG kC i' k *
          quad3 (thinLayerMatOf kB) (fun b => ∑ j : Fin 3, thinLayerAM b j * g j k) := by
      rw [hsplit]
      have hd0 : i' = 0 → g 0 2 + (7 / 10) * g 2 2 = 0 := fun h => by
        rw [hg0 h 0 2 (Or.inr rfl), hg0 h 2 2 (Or.inl rfl)]; ring
      have hd0' : i' = 0 → g 0 2 + (1 / 10) * g 2 2 = 0 := fun h => by
        rw [hg0 h 0 2 (Or.inr rfl), hg0 h 2 2 (Or.inl rfl)]; ring
      have hd1 : i' = 0 → g 1 2 = 0 := fun h => hg0 h 1 2 (Or.inr rfl)
      have hd2 : i' = 0 → g 2 2 = 0 := fun h => hg0 h 2 2 (Or.inl rfl)
      have hrhs : (∑ k : Fin 3, thinLayerDiagG kC i' k *
            quad3 (thinLayerMatOf kB) (fun b => ∑ j : Fin 3, thinLayerAM b j * g j k)) =
          if kB then
            40 * (∑ k : Fin 3, thinLayerDiagG kC i' k * (g 0 k + (7 / 10) * g 2 k) ^ 2) +
            20 * (∑ k : Fin 3, thinLayerDiagG kC i' k * (g 1 k) ^ 2) +
            (42 / 5) * (∑ k : Fin 3, thinLayerDiagG kC i' k * (g 2 k) ^ 2)
          else
            (10 / 9) * (∑ k : Fin 3, thinLayerDiagG kC i' k * (g 0 k + (1 / 10) * g 2 k) ^ 2) +
            (10 / 21) * (∑ k : Fin 3, thinLayerDiagG kC i' k * (g 1 k) ^ 2) +
            (3 / 10) * (∑ k : Fin 3, thinLayerDiagG kC i' k * (g 2 k) ^ 2) := by
        simp_rw [hG_quad kB]
        cases kB <;> (simp only [Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three]; ring)
      rw [hrhs]
      cases kB <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have h0 := hG_diag kC i' (fun k => g 0 k + (1 / 10) * g 2 k) hd0'
        have h1 := hG_diag kC i' (fun k => g 1 k) hd1
        have h2 := hG_diag kC i' (fun k => g 2 k) hd2
        linarith
      · have h0 := hG_diag kC i' (fun k => g 0 k + (7 / 10) * g 2 k) hd0
        have h1 := hG_diag kC i' (fun k => g 1 k) hd1
        have h2 := hG_diag kC i' (fun k => g 2 k) hd2
        linarith
    have hdiagC_nn : ∀ k : Fin 3, 0 ≤ thinLayerDiagG kC i' k := by
      intro k; cases kC <;> fin_cases i' <;> fin_cases k <;> norm_num [thinLayerDiagG]
    have hstep2 :
        (∑ k : Fin 3, thinLayerDiagG kC i' k *
          quad3 (thinLayerMatOf kB) (fun b => ∑ j : Fin 3, thinLayerAM b j * g j k)) ≤
        ∑ j : Fin 3, ∑ k : Fin 3, thinLayerDiagG kB i' j * thinLayerDiagG kC i' k * (g j k) ^ 2 := by
      calc (∑ k : Fin 3, thinLayerDiagG kC i' k *
              quad3 (thinLayerMatOf kB) (fun b => ∑ j : Fin 3, thinLayerAM b j * g j k))
          ≤ ∑ k : Fin 3, thinLayerDiagG kC i' k * (∑ j : Fin 3, thinLayerDiagG kB i' j * (g j k) ^ 2) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hG_diag kB i' (fun j => g j k) (fun h => hg0 h 2 k (Or.inl rfl)))
                  (hdiagC_nn k)
        _ = ∑ j : Fin 3, ∑ k : Fin 3, thinLayerDiagG kB i' j * thinLayerDiagG kC i' k * (g j k) ^ 2 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
    exact le_trans hstep1 hstep2
  have hsplit3 :
      kron3Quad (thinLayerMatOf kA) (thinLayerMatOf kB) (thinLayerMatOf kC)
        (fun a b d => ∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerZK a i' * thinLayerAM b j * thinLayerAM d k * f i' j k) =
      ∑ i' : Fin 2, thinLayerDiagZ kA i' *
        kron2Quad (thinLayerMatOf kB) (thinLayerMatOf kC)
          (fun b d => ∑ j : Fin 3, ∑ k : Fin 3, thinLayerAM b j * thinLayerAM d k * f i' j k) := by
    let g : Fin 2 → Fin 3 → Fin 3 → ℝ := fun i' b d =>
      ∑ j : Fin 3, ∑ k : Fin 3, thinLayerAM b j * thinLayerAM d k * f i' j k
    have hc : ∀ a b d, (∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
        thinLayerZK a i' * thinLayerAM b j * thinLayerAM d k * f i' j k) =
        ∑ i' : Fin 2, thinLayerZK a i' * g i' b d := by
      intro a b d; dsimp only [g]; simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hc]
    unfold kron3Quad kron2Quad
    calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2,
            thinLayerMatOf kA a1 a2 * thinLayerMatOf kB b1 b2 * thinLayerMatOf kC d1 d2 *
              (∑ i1 : Fin 2, thinLayerZK a1 i1 * g i1 b1 d1) *
              (∑ i2 : Fin 2, thinLayerZK a2 i2 * g i2 b2 d2))
        = ∑ b1, ∑ b2, ∑ d1, ∑ d2, thinLayerMatOf kB b1 b2 * thinLayerMatOf kC d1 d2 *
            (∑ i1 : Fin 2, ∑ i2 : Fin 2,
              (∑ a1 : Fin 3, ∑ a2 : Fin 3, thinLayerMatOf kA a1 a2 * thinLayerZK a1 i1 * thinLayerZK a2 i2) *
              g i1 b1 d1 * g i2 b2 d2) := by
            have hpull : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
                (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2, F a1 a2 b1 b2 d1 d2) =
                ∑ b1, ∑ b2, ∑ d1, ∑ d2, ∑ a1, ∑ a2, F a1 a2 b1 b2 d1 d2 := by
              intro F
              have hstep : ∀ G : Fin 3 → Fin 3 → Fin 3 → ℝ,
                  (∑ x, ∑ y, ∑ z, G x y z) = ∑ y, ∑ z, ∑ x, G x y z := fun G => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2, F a1 a2 b1 b2 d1 d2)
                  = ∑ a1, ∑ b1, ∑ b2, ∑ a2, ∑ d1, ∑ d2, F a1 a2 b1 b2 d1 d2 :=
                      Finset.sum_congr rfl fun a1 _ => hstep (fun a2 b1 b2 => ∑ d1, ∑ d2, F a1 a2 b1 b2 d1 d2)
                _ = ∑ a1, ∑ b1, ∑ b2, ∑ d1, ∑ d2, ∑ a2, F a1 a2 b1 b2 d1 d2 :=
                      Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b1 _ =>
                        Finset.sum_congr rfl fun b2 _ => hstep (fun a2 d1 d2 => F a1 a2 b1 b2 d1 d2)
                _ = ∑ b1, ∑ b2, ∑ a1, ∑ d1, ∑ d2, ∑ a2, F a1 a2 b1 b2 d1 d2 :=
                      hstep (fun a1 b1 b2 => ∑ d1, ∑ d2, ∑ a2, F a1 a2 b1 b2 d1 d2)
                _ = ∑ b1, ∑ b2, ∑ d1, ∑ d2, ∑ a1, ∑ a2, F a1 a2 b1 b2 d1 d2 :=
                      Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
                        hstep (fun a1 d1 d2 => ∑ a2, F a1 a2 b1 b2 d1 d2)
            rw [hpull]
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
              Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
            simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
      _ = ∑ b1, ∑ b2, ∑ d1, ∑ d2, thinLayerMatOf kB b1 b2 * thinLayerMatOf kC d1 d2 *
            (∑ i' : Fin 2, thinLayerDiagZ kA i' * g i' b1 d1 * g i' b2 d2) := by
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ =>
              Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
            congr 1
            simp_rw [hZ_gram kA]
            simp [Fin.sum_univ_two]
      _ = ∑ i' : Fin 2, thinLayerDiagZ kA i' *
            (∑ b1, ∑ b2, ∑ d1, ∑ d2, thinLayerMatOf kB b1 b2 * thinLayerMatOf kC d1 d2 * g i' b1 d1 * g i' b2 d2) := by
            simp only [Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit3]
  have hdiagZ_nn : ∀ i' : Fin 2, 0 ≤ thinLayerDiagZ kA i' := by
    intro i'; cases kA <;> fin_cases i' <;> norm_num [thinLayerDiagZ]
  refine Finset.sum_le_sum fun i' _ => ?_
  have hstep := mul_le_mul_of_nonneg_left (h2d_le i' (f i') (fun hi => by rw [hi]; exact hf0)) (hdiagZ_nn i')
  refine le_trans hstep (le_of_eq ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem kron3_swap_xy (A B C : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    kron3Quad A B C c = kron3Quad B A C (fun b a d => c a b d) := by
  unfold kron3Quad
  calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2, A a1 a2 * B b1 b2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2)
      = ∑ a1, ∑ b1, ∑ a2, ∑ b2, ∑ d1, ∑ d2, A a1 a2 * B b1 b2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b1, ∑ a1, ∑ a2, ∑ b2, ∑ d1, ∑ d2, A a1 a2 * B b1 b2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2 :=
          Finset.sum_comm
    _ = ∑ b1, ∑ a1, ∑ b2, ∑ a2, ∑ d1, ∑ d2, A a1 a2 * B b1 b2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b1, ∑ b2, ∑ a1, ∑ a2, ∑ d1, ∑ d2, A a1 a2 * B b1 b2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b1, ∑ b2, ∑ a1, ∑ a2, ∑ d1, ∑ d2, B b1 b2 * A a1 a2 * C d1 d2 * c a1 b1 d1 * c a2 b2 d2 := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem kron3_rot_zxy (A B C : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    kron3Quad A B C c = kron3Quad C A B (fun d a b => c a b d) := by
  unfold kron3Quad
  have hstep : ∀ G : Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ x, ∑ y, ∑ z, G x y z) = ∑ y, ∑ z, ∑ x, G x y z := fun G => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hpull : ∀ F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2, F a1 a2 b1 b2 d1 d2) =
      ∑ d1, ∑ d2, ∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2 d1 d2 := fun F => by
    calc (∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ d1, ∑ d2, F a1 a2 b1 b2 d1 d2)
        = ∑ a1, ∑ a2, ∑ b1, ∑ d1, ∑ d2, ∑ b2, F a1 a2 b1 b2 d1 d2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => hstep _
      _ = ∑ a1, ∑ a2, ∑ d1, ∑ d2, ∑ b1, ∑ b2, F a1 a2 b1 b2 d1 d2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              hstep (fun b1 d1 d2 => ∑ b2, F _ _ b1 b2 d1 d2)
      _ = ∑ a1, ∑ d1, ∑ d2, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2 d1 d2 :=
            Finset.sum_congr rfl fun _ _ =>
              hstep (fun a2 d1 d2 => ∑ b1, ∑ b2, F _ a2 b1 b2 d1 d2)
      _ = ∑ d1, ∑ d2, ∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2 d1 d2 :=
            hstep (fun a1 d1 d2 => ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2 d1 d2)
  rw [hpull]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem kron3_nonneg (A B C : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A = thinLayerK1 ∨ A = thinLayerM1) (hB : B = thinLayerK1 ∨ B = thinLayerM1)
    (hC : C = thinLayerK1 ∨ C = thinLayerM1) (c : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    0 ≤ kron3Quad A B C c := by
  have hC4 : ∃ C4 : Matrix (Fin 4) (Fin 4) ℝ,
      (C4 = thinLayerM4L ∨ C4 = thinLayerM4R ∨ C4 = thinLayerK4) ∧
      ∀ d1 d2 : Fin 3, C4 d1.succ d2.succ = C d1 d2 := by
    rcases hC with rfl | rfl
    · exact ⟨thinLayerK4, Or.inr (Or.inr rfl), fun d1 d2 => by
        fin_cases d1 <;> fin_cases d2 <;> simp [thinLayerK4, thinLayerK1]⟩
    · exact ⟨thinLayerM4L, Or.inl rfl, fun d1 d2 => by
        fin_cases d1 <;> fin_cases d2 <;> simp [thinLayerM4L, thinLayerM1]⟩
  rcases hC4 with ⟨C4, hC4_mem, hC4_eq⟩
  rw [← bil34_interior A B C4 C hC4_eq c]
  exact bil34_nonneg A B C4 hA hB hC4_mem _

set_option maxHeartbeats 800000 in
/-- **Unconditional Thick-Cell `K_2` Fortin Lifting Theorem (`T2-L2`) on `ConformingTwoCellQ4`**:
For every `ε ∈ (0, 1/2]` and every zero-mean `Q_2` pressure `r` on `K_2 = (0, 1)^2 × (ε, 1)`, the
concrete 3-component velocity `v2 := conformingThickLift ε r ∈ Q_4^3(K_2) ∩ H_0^1(K_2)^3` obeys:
1. `v2.isSupportedInK2` (hence automatically `H^1`-orthogonal to every thin-cell bubble),
2. exact physical `L^2(K_2)` divergence pairing `conformingDivB ε v2 p = ⟨r, p|_{K_2}⟩_{L^2(K_2)}`
   (where the Jacobian factor `1 - ε` converts the reference-cell Legendre sum to the physical
   `L^2(K_2)` inner product) for all `p`,
3. exact uniform Fortin energy bound `‖∇ v2‖_{L^2(Ω)}^2 ≤ (16/3)^2 ‖r‖_{L^2(K_2)}^2` (sharp
   mode-by-mode bound `1900/81 < 256/9 = (16/3)^2`). -/
theorem conforming_thick_cell_fortin (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (r : Fin 3 → Fin 3 → Fin 3 → ℝ) (hr : r 0 0 0 = 0) :
    (conformingThickLift ε r).isSupportedInK2 ∧
      (∀ p : TwoCellQ2, conformingDivB ε (conformingThickLift ε r) p =
        (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * r i j k * p.q2 i j k)) ∧
      conformingH1Inner ε (conformingThickLift ε r) (conformingThickLift ε r) ≤
        ((16 : ℝ) / 3) ^ 2 *
          ((1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (r i j k) ^ 2)) := by
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hG1_AM : ∀ i j : Fin 3, (∑ a : Fin 3, thinLayerG1 i a * thinLayerAM a j) =
      if i = j then thinLayerQ1 i i else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [thinLayerG1, thinLayerAM, thinLayerQ1, Fin.sum_univ_three] <;> norm_num
  have hD1_ZK : ∀ (i : Fin 3) (i' : Fin 2), (∑ a : Fin 3, thinLayerD1Full i a * thinLayerZK a i') =
      if i = i'.succ then thinLayerQ1 i i else 0 := by
    intro i i'; fin_cases i <;> fin_cases i' <;>
      simp [thinLayerD1Full, thinLayerZK, thinLayerQ1, Fin.sum_univ_three]
  have hG4R_succ : ∀ k d : Fin 3, thinLayerG4R k d.succ = thinLayerG1 k d := by
    intro k d; fin_cases k <;> fin_cases d <;> simp [thinLayerG4R, thinLayerG1]
  have hD4R_succ : ∀ k d : Fin 3, thinLayerD4R k d.succ = thinLayerD1Full k d := by
    intro k d; fin_cases k <;> fin_cases d <;> simp [thinLayerD4R, thinLayerD1Full]
  have hM4R_succ : ∀ d1 d2 : Fin 3, thinLayerM4R d1.succ d2.succ = thinLayerM1 d1 d2 := by
    intro d1 d2; fin_cases d1 <;> fin_cases d2 <;> simp [thinLayerM4R, thinLayerM1]
  have hK4_succ : ∀ d1 d2 : Fin 3, thinLayerK4 d1.succ d2.succ = thinLayerK1 d1 d2 := by
    intro d1 d2; fin_cases d1 <;> fin_cases d2 <;> simp [thinLayerK4, thinLayerK1]
  refine ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_, ?_⟩
  · intro p
    have hpick3 : ∀ (j : Fin 3) (F : Fin 3 → ℝ),
        (∑ j' : Fin 3, (if j = j' then thinLayerQ1 j j else 0) * F j') = thinLayerQ1 j j * F j := by
      intro j F; simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hpick2 : ∀ (i : Fin 3) (F : Fin 2 → ℝ),
        (∑ i' : Fin 2, (if i = i'.succ then thinLayerQ1 i i else 0) * F i') =
          thinLayerQ1 i i * Fin.cases 0 F i := by
      intro i F
      refine Fin.cases (by simp [Fin.sum_univ_two]) (fun i' => ?_) i
      rw [Fin.cases_succ]
      fin_cases i' <;> simp [Fin.sum_univ_two]
    have hw0_zero : ∀ j k : Fin 3, thinLayerThickW 0 0 j k = 0 := by
      intro j k; fin_cases j <;> fin_cases k <;> simp [thinLayerThickW]
    have hw1_zero : ∀ i k : Fin 3, thinLayerThickW 1 i 0 k = 0 := by
      intro i k; fin_cases i <;> fin_cases k <;> simp [thinLayerThickW]
    have hw2_zero : ∀ i j : Fin 3, thinLayerThickW 2 i j 0 = 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [thinLayerThickW]
    have hdiv_zero : ∀ Ax Ay Az q,
        thinLayerDivComp Ax Ay Az (fun _ _ => Fin.cons 0 (fun _ => 0)) q = 0 := by
      intro Ax Ay Az q; unfold thinLayerDivComp
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r0 _ => ?_
      refine Fin.cases ?_ (fun _ => ?_) r0 <;> simp
    have hcomp0 :
        thinLayerDivComp thinLayerD1Full thinLayerG1 thinLayerG4R ((conformingThickLift ε r).cell2 0) p.q2 =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 0 i j k * r i j k) * p.q2 i j k := by
      unfold thinLayerDivComp ConformingTwoCellQ4.cell2 conformingThickLift
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
            thinLayerD1Full i a * thinLayerG1 j b * thinLayerG4R k r0 *
              (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 2, ∑ j' : Fin 3, ∑ k' : Fin 3,
                thinLayerZK a i' * thinLayerAM b j' * thinLayerAM d k' *
                  (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k')) : Fin 4 → ℝ) r0) =
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 0 i j k * r i j k) := by
        have hdrop : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
            thinLayerD1Full i a * thinLayerG1 j b * thinLayerG4R k r0 *
              (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 2, ∑ j' : Fin 3, ∑ k' : Fin 3,
                thinLayerZK a i' * thinLayerAM b j' * thinLayerAM d k' *
                  (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k')) : Fin 4 → ℝ) r0) =
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
              thinLayerD1Full i a * thinLayerG1 j b * thinLayerG1 k d *
                (∑ i' : Fin 2, ∑ j' : Fin 3, ∑ k' : Fin 3,
                  thinLayerZK a i' * thinLayerAM b j' * thinLayerAM d k' *
                    (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k')) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, hG4R_succ]
        rw [hdrop]
        calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
                thinLayerD1Full i a * thinLayerG1 j b * thinLayerG1 k d *
                  (∑ i' : Fin 2, ∑ j' : Fin 3, ∑ k' : Fin 3,
                    thinLayerZK a i' * thinLayerAM b j' * thinLayerAM d k' *
                      (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k')))
            = ∑ i' : Fin 2, (∑ a : Fin 3, thinLayerD1Full i a * thinLayerZK a i') *
                (∑ j' : Fin 3, (∑ b : Fin 3, thinLayerG1 j b * thinLayerAM b j') *
                  (∑ k' : Fin 3, (∑ d : Fin 3, thinLayerG1 k d * thinLayerAM d k') *
                    (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k'))) := by
                  simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
          _ = thinLayerQ1 i i * (thinLayerQ1 j j * (thinLayerQ1 k k *
                Fin.cases 0 (fun i' => thinLayerThickW 0 i'.succ j k * r i'.succ j k) i)) := by
                  simp_rw [hD1_ZK, hG1_AM, hpick3, hpick2]
                  refine Fin.cases (by simp only [Fin.cases_zero, mul_zero])
                    (fun _ => by simp only [Fin.cases_succ]) i
          _ = thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 0 i j k * r i j k) := by
                  refine Fin.cases ?_ (fun _ => by simp only [Fin.cases_succ]; ring) i
                  simp only [Fin.cases_zero, hw0_zero j k, zero_mul, mul_zero]
      calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
              thinLayerD1Full i a * thinLayerG1 j b * thinLayerG4R k r0 *
                (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 2, ∑ j' : Fin 3, ∑ k' : Fin 3,
                  thinLayerZK a i' * thinLayerAM b j' * thinLayerAM d k' *
                    (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k')) : Fin 4 → ℝ) r0 * p.q2 i j k)
          = (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
              thinLayerD1Full i a * thinLayerG1 j b * thinLayerG4R k r0 *
                (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 2, ∑ j' : Fin 3, ∑ k' : Fin 3,
                  thinLayerZK a i' * thinLayerAM b j' * thinLayerAM d k' *
                    (thinLayerThickW 0 i'.succ j' k' * r i'.succ j' k')) : Fin 4 → ℝ) r0) * p.q2 i j k := by
              simp only [Finset.sum_mul]
        _ = _ := by rw [hsum]
    have hcomp1 :
        thinLayerDivComp thinLayerG1 thinLayerD1Full thinLayerG4R ((conformingThickLift ε r).cell2 1) p.q2 =
          ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 1 i j k * r i j k) * p.q2 i j k := by
      unfold thinLayerDivComp ConformingTwoCellQ4.cell2 conformingThickLift
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
            thinLayerG1 i a * thinLayerD1Full j b * thinLayerG4R k r0 *
              (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 3, ∑ j' : Fin 2, ∑ k' : Fin 3,
                thinLayerAM a i' * thinLayerZK b j' * thinLayerAM d k' *
                  (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k')) : Fin 4 → ℝ) r0) =
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 1 i j k * r i j k) := by
        have hdrop : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
            thinLayerG1 i a * thinLayerD1Full j b * thinLayerG4R k r0 *
              (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 3, ∑ j' : Fin 2, ∑ k' : Fin 3,
                thinLayerAM a i' * thinLayerZK b j' * thinLayerAM d k' *
                  (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k')) : Fin 4 → ℝ) r0) =
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
              thinLayerG1 i a * thinLayerD1Full j b * thinLayerG1 k d *
                (∑ i' : Fin 3, ∑ j' : Fin 2, ∑ k' : Fin 3,
                  thinLayerAM a i' * thinLayerZK b j' * thinLayerAM d k' *
                    (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k')) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, hG4R_succ]
        rw [hdrop]
        calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
                thinLayerG1 i a * thinLayerD1Full j b * thinLayerG1 k d *
                  (∑ i' : Fin 3, ∑ j' : Fin 2, ∑ k' : Fin 3,
                    thinLayerAM a i' * thinLayerZK b j' * thinLayerAM d k' *
                      (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k')))
            = ∑ i' : Fin 3, (∑ a : Fin 3, thinLayerG1 i a * thinLayerAM a i') *
                (∑ j' : Fin 2, (∑ b : Fin 3, thinLayerD1Full j b * thinLayerZK b j') *
                  (∑ k' : Fin 3, (∑ d : Fin 3, thinLayerG1 k d * thinLayerAM d k') *
                    (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k'))) := by
                  simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
          _ = thinLayerQ1 i i * (thinLayerQ1 j j * (thinLayerQ1 k k *
                Fin.cases 0 (fun j' => thinLayerThickW 1 i j'.succ k * r i j'.succ k) j)) := by
                  simp_rw [hD1_ZK, hG1_AM, hpick3, hpick2]
                  refine Fin.cases (by simp only [Fin.cases_zero, mul_zero])
                    (fun _ => by simp only [Fin.cases_succ]) j
          _ = thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 1 i j k * r i j k) := by
                  refine Fin.cases ?_ (fun _ => by simp only [Fin.cases_succ]; ring) j
                  simp only [Fin.cases_zero, hw1_zero i k, zero_mul, mul_zero]
      calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
              thinLayerG1 i a * thinLayerD1Full j b * thinLayerG4R k r0 *
                (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 3, ∑ j' : Fin 2, ∑ k' : Fin 3,
                  thinLayerAM a i' * thinLayerZK b j' * thinLayerAM d k' *
                    (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k')) : Fin 4 → ℝ) r0 * p.q2 i j k)
          = (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
              thinLayerG1 i a * thinLayerD1Full j b * thinLayerG4R k r0 *
                (Fin.cons (0 : ℝ) (fun d => ∑ i' : Fin 3, ∑ j' : Fin 2, ∑ k' : Fin 3,
                  thinLayerAM a i' * thinLayerZK b j' * thinLayerAM d k' *
                    (thinLayerThickW 1 i' j'.succ k' * r i' j'.succ k')) : Fin 4 → ℝ) r0) * p.q2 i j k := by
              simp only [Finset.sum_mul]
        _ = _ := by rw [hsum]
    have hcomp2 :
        thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4R ((conformingThickLift ε r).cell2 2) p.q2 =
          (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 2 i j k * r i j k) * p.q2 i j k) := by
      unfold thinLayerDivComp ConformingTwoCellQ4.cell2 conformingThickLift
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
            thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k r0 *
              (Fin.cons (0 : ℝ) (fun d => (1 - ε) * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 2,
                thinLayerAM a i' * thinLayerAM b j' * thinLayerZK d k' *
                  (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ))) : Fin 4 → ℝ) r0) =
          (1 - ε) * (thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 2 i j k * r i j k)) := by
        have hdrop : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
            thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k r0 *
              (Fin.cons (0 : ℝ) (fun d => (1 - ε) * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 2,
                thinLayerAM a i' * thinLayerAM b j' * thinLayerZK d k' *
                  (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ))) : Fin 4 → ℝ) r0) =
            ∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD1Full k d *
                ((1 - ε) * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 2,
                  thinLayerAM a i' * thinLayerAM b j' * thinLayerZK d k' *
                    (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, hD4R_succ]
        rw [hdrop]
        calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
                thinLayerG1 i a * thinLayerG1 j b * thinLayerD1Full k d *
                  ((1 - ε) * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 2,
                    thinLayerAM a i' * thinLayerAM b j' * thinLayerZK d k' *
                      (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ))))
            = (1 - ε) * (∑ i' : Fin 3, (∑ a : Fin 3, thinLayerG1 i a * thinLayerAM a i') *
                (∑ j' : Fin 3, (∑ b : Fin 3, thinLayerG1 j b * thinLayerAM b j') *
                  (∑ k' : Fin 2, (∑ d : Fin 3, thinLayerD1Full k d * thinLayerZK d k') *
                    (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ)))) := by
                  simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
          _ = (1 - ε) * (thinLayerQ1 i i * (thinLayerQ1 j j * (thinLayerQ1 k k *
                Fin.cases 0 (fun k' => thinLayerThickW 2 i j k'.succ * r i j k'.succ) k))) := by
                  simp_rw [hD1_ZK, hG1_AM, hpick2, hpick3]
          _ = (1 - ε) * (thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 2 i j k * r i j k)) := by
                  refine Fin.cases ?_ (fun _ => by simp only [Fin.cases_succ]; ring) k
                  simp only [Fin.cases_zero, hw2_zero i j, zero_mul, mul_zero]
      calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k r0 *
                (Fin.cons (0 : ℝ) (fun d => (1 - ε) * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 2,
                  thinLayerAM a i' * thinLayerAM b j' * thinLayerZK d k' *
                    (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ))) : Fin 4 → ℝ) r0 * p.q2 i j k)
          = (∑ a : Fin 3, ∑ b : Fin 3, ∑ r0 : Fin 4,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k r0 *
                (Fin.cons (0 : ℝ) (fun d => (1 - ε) * (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 2,
                  thinLayerAM a i' * thinLayerAM b j' * thinLayerZK d k' *
                    (thinLayerThickW 2 i' j' k'.succ * r i' j' k'.succ))) : Fin 4 → ℝ) r0) * p.q2 i j k := by
              simp only [Finset.sum_mul]
        _ = _ := by rw [hsum]; ring
    have hw_sum : ∀ i j k : Fin 3,
        (thinLayerThickW 0 i j k + thinLayerThickW 1 i j k + thinLayerThickW 2 i j k) * r i j k = r i j k := by
      intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k
      · simp [thinLayerThickW, hr]
      all_goals (norm_num [thinLayerThickW])
    unfold conformingDivB
    change ε * thinLayerDivComp thinLayerD1Full thinLayerG1 thinLayerG4L (fun _ _ => Fin.cons 0 (fun _ => 0)) p.q1 +
        (1 - ε) * thinLayerDivComp thinLayerD1Full thinLayerG1 thinLayerG4R ((conformingThickLift ε r).cell2 0) p.q2 +
        ε * thinLayerDivComp thinLayerG1 thinLayerD1Full thinLayerG4L (fun _ _ => Fin.cons 0 (fun _ => 0)) p.q1 +
        (1 - ε) * thinLayerDivComp thinLayerG1 thinLayerD1Full thinLayerG4R ((conformingThickLift ε r).cell2 1) p.q2 +
        thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4L (fun _ _ => Fin.cons 0 (fun _ => 0)) p.q1 +
        thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4R ((conformingThickLift ε r).cell2 2) p.q2 = _
    rw [hdiv_zero, hdiv_zero, hdiv_zero, hcomp0, hcomp1, hcomp2]
    simp only [mul_zero, zero_add, add_zero]
    rw [← mul_add, ← mul_add]
    congr 1
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hw := hw_sum i j k
    calc thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 0 i j k * r i j k) * p.q2 i j k +
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 1 i j k * r i j k) * p.q2 i j k +
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (thinLayerThickW 2 i j k * r i j k) * p.q2 i j k
        = thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k *
            ((thinLayerThickW 0 i j k + thinLayerThickW 1 i j k + thinLayerThickW 2 i j k) * r i j k) * p.q2 i j k := by ring
      _ = thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * r i j k * p.q2 i j k := by rw [hw]
  · -- Energy bound: E_0 + E_1 + E_2 <= (256/9) * (1 - eps) * ||r||^2
    let c0 : Fin 3 → Fin 3 → Fin 3 → ℝ := (conformingThickLift ε r).k2Coef 0
    let c1 : Fin 3 → Fin 3 → Fin 3 → ℝ := (conformingThickLift ε r).k2Coef 1
    let c2raw : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b d =>
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k' : Fin 2,
        thinLayerAM a i * thinLayerAM b j * thinLayerZK d k' * (thinLayerThickW 2 i j k'.succ * r i j k'.succ)
    have hE_eq :
        conformingH1Inner ε (conformingThickLift ε r) (conformingThickLift ε r) =
          ((1 - ε) * (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c0 + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c0) +
            (1 / (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c0) +
          ((1 - ε) * (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c1 + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c1) +
            (1 / (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c1) +
          ((1 - ε) ^ 3 * (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c2raw + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c2raw) +
            (1 - ε) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c2raw) := by
      have hcell1_zero : ∀ m a b r0, (conformingThickLift ε r).cell1 m a b r0 = 0 := by
        intro m a b r0; refine Fin.cases rfl (fun _ => rfl) r0
      have hk2_scale : ∀ A B C,
          kron3Quad A B C (fun a b d => (1 - ε) * c2raw a b d) = (1 - ε) ^ 2 * kron3Quad A B C c2raw := by
        intro A B C; unfold kron3Quad; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      unfold conformingH1Inner
      rw [Fin.sum_univ_three]
      have hterm : ∀ m : Fin 3,
          (ε * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4L ((conformingThickLift ε r).cell1 m) ((conformingThickLift ε r).cell1 m) +
                thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4L ((conformingThickLift ε r).cell1 m) ((conformingThickLift ε r).cell1 m)) +
           (1 / ε) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4 ((conformingThickLift ε r).cell1 m) ((conformingThickLift ε r).cell1 m) +
           (1 - ε) * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4R ((conformingThickLift ε r).cell2 m) ((conformingThickLift ε r).cell2 m) +
                      thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4R ((conformingThickLift ε r).cell2 m) ((conformingThickLift ε r).cell2 m)) +
           (1 / (1 - ε)) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4 ((conformingThickLift ε r).cell2 m) ((conformingThickLift ε r).cell2 m)) =
          (1 - ε) * (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 ((conformingThickLift ε r).k2Coef m) +
                     kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 ((conformingThickLift ε r).k2Coef m)) +
          (1 / (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 ((conformingThickLift ε r).k2Coef m) := by
        intro m
        rw [bil34_zero_left _ _ _ _ _ (hcell1_zero m),
          bil34_zero_left _ _ _ _ _ (hcell1_zero m),
          bil34_zero_left _ _ _ _ _ (hcell1_zero m)]
        change _ + (1 - ε) * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4R
            (fun a b => Fin.cons 0 ((conformingThickLift ε r).k2Coef m a b))
            (fun a b => Fin.cons 0 ((conformingThickLift ε r).k2Coef m a b)) +
            thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4R
            (fun a b => Fin.cons 0 ((conformingThickLift ε r).k2Coef m a b))
            (fun a b => Fin.cons 0 ((conformingThickLift ε r).k2Coef m a b))) +
          (1 / (1 - ε)) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4
            (fun a b => Fin.cons 0 ((conformingThickLift ε r).k2Coef m a b))
            (fun a b => Fin.cons 0 ((conformingThickLift ε r).k2Coef m a b)) = _
        rw [bil34_interior _ _ _ thinLayerM1 hM4R_succ,
          bil34_interior _ _ _ thinLayerM1 hM4R_succ,
          bil34_interior _ _ _ thinLayerK1 hK4_succ]
        ring
      rw [hterm 0, hterm 1, hterm 2]
      have hc2 : (conformingThickLift ε r).k2Coef 2 = fun a b d => (1 - ε) * c2raw a b d := rfl
      rw [hc2, hk2_scale, hk2_scale, hk2_scale]
      have h1mε_ne : 1 - ε ≠ 0 := ne_of_gt h1mε_pos
      have hdiv : ∀ x y z : ℝ,
          (1 - ε) * ((1 - ε) ^ 2 * x + (1 - ε) ^ 2 * y) + (1 / (1 - ε)) * ((1 - ε) ^ 2 * z) =
            (1 - ε) ^ 3 * (x + y) + (1 - ε) * z := by
        intro x y z; field_simp [h1mε_ne]
      rw [hdiv]
    have hinv_le : 1 / (1 - ε) ≤ 4 * (1 - ε) := by
      rw [div_le_iff₀ h1mε_pos]; nlinarith only [hε1]
    have hsq_le : (1 - ε) ^ 3 ≤ 1 - ε := by
      have hsq1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
      nlinarith only [h1mε_pos, hsq1]
    have hnn0 := kron3_nonneg _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) c0
    have hnn1 := kron3_nonneg _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) c1
    have hnn2a := kron3_nonneg _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) c2raw
    have hnn2b := kron3_nonneg _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) c2raw
    have hE_env :
        conformingH1Inner ε (conformingThickLift ε r) (conformingThickLift ε r) ≤
          (1 - ε) *
            ((kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c0 + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c0 +
              4 * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c0) +
             (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c1 + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c1 +
              4 * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c1) +
             (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c2raw + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c2raw +
              kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c2raw)) := by
      rw [hE_eq]
      have h0 : (1 / (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c0 ≤
          (4 * (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c0 :=
        mul_le_mul_of_nonneg_right hinv_le hnn0
      have h1 : (1 / (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c1 ≤
          (4 * (1 - ε)) * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c1 :=
        mul_le_mul_of_nonneg_right hinv_le hnn1
      have h2 : (1 - ε) ^ 3 * (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c2raw + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c2raw) ≤
          (1 - ε) * (kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c2raw + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c2raw) :=
        mul_le_mul_of_nonneg_right hsq_le (add_nonneg hnn2a hnn2b)
      linarith
    -- Apply diagonalized 1D bound to each of the 9 Kronecker terms
    have hf0_0 : ∀ j k : Fin 3, (j = 2 ∨ k = 2) → thinLayerThickW 0 (0 : Fin 2).succ j k * r (0 : Fin 2).succ j k = 0 := by
      intro j k hjk
      rcases hjk with rfl | rfl
      · fin_cases k <;> simp [thinLayerThickW]
      · fin_cases j <;> simp [thinLayerThickW]
    have hf0_1 : ∀ i k : Fin 3, (i = 2 ∨ k = 2) → thinLayerThickW 1 i (0 : Fin 2).succ k * r i (0 : Fin 2).succ k = 0 := by
      intro i k hik
      rcases hik with rfl | rfl
      · fin_cases k <;> simp [thinLayerThickW]
      · fin_cases i <;> simp [thinLayerThickW]
    have hf0_2 : ∀ i j : Fin 3, (i = 2 ∨ j = 2) → thinLayerThickW 2 i j (0 : Fin 2).succ * r i j (0 : Fin 2).succ = 0 := by
      intro i j hij
      rcases hij with rfl | rfl
      · fin_cases j <;> simp [thinLayerThickW]
      · fin_cases i <;> simp [thinLayerThickW]
    have hc1_sw : (fun b a d => c1 a b d) = (fun a b d =>
        ∑ j' : Fin 2, ∑ i : Fin 3, ∑ k : Fin 3,
          thinLayerZK a j' * thinLayerAM b i * thinLayerAM d k * (thinLayerThickW 1 i j'.succ k * r i j'.succ k)) := by
      ext b a d; dsimp only [c1, conformingThickLift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hc2_rot : (fun d a b => c2raw a b d) = (fun a b d =>
        ∑ k' : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
          thinLayerZK a k' * thinLayerAM b i * thinLayerAM d j * (thinLayerThickW 2 i j k'.succ * r i j k'.succ)) := by
      ext d a b; dsimp only [c2raw]
      calc (∑ i, ∑ j, ∑ k', thinLayerAM a i * thinLayerAM b j * thinLayerZK d k' * (thinLayerThickW 2 i j k'.succ * r i j k'.succ))
          = ∑ i, ∑ k', ∑ j, thinLayerAM a i * thinLayerAM b j * thinLayerZK d k' * (thinLayerThickW 2 i j k'.succ * r i j k'.succ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k', ∑ i, ∑ j, thinLayerAM a i * thinLayerAM b j * thinLayerZK d k' * (thinLayerThickW 2 i j k'.succ * r i j k'.succ) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
    have h0KMM := kron3_zk_am_am_le true false false
      (fun i' j k => thinLayerThickW 0 i'.succ j k * r i'.succ j k) hf0_0
    have h0MKM := kron3_zk_am_am_le false true false
      (fun i' j k => thinLayerThickW 0 i'.succ j k * r i'.succ j k) hf0_0
    have h0MMK := kron3_zk_am_am_le false false true
      (fun i' j k => thinLayerThickW 0 i'.succ j k * r i'.succ j k) hf0_0
    have h1KMM := le_of_eq_of_le
      ((kron3_swap_xy thinLayerK1 thinLayerM1 thinLayerM1 c1).trans (congrArg _ hc1_sw))
      (kron3_zk_am_am_le false true false
        (fun j' i k => thinLayerThickW 1 i j'.succ k * r i j'.succ k) hf0_1)
    have h1MKM := le_of_eq_of_le
      ((kron3_swap_xy thinLayerM1 thinLayerK1 thinLayerM1 c1).trans (congrArg _ hc1_sw))
      (kron3_zk_am_am_le true false false
        (fun j' i k => thinLayerThickW 1 i j'.succ k * r i j'.succ k) hf0_1)
    have h1MMK := le_of_eq_of_le
      ((kron3_swap_xy thinLayerM1 thinLayerM1 thinLayerK1 c1).trans (congrArg _ hc1_sw))
      (kron3_zk_am_am_le false false true
        (fun j' i k => thinLayerThickW 1 i j'.succ k * r i j'.succ k) hf0_1)
    have h2KMM := le_of_eq_of_le
      ((kron3_rot_zxy thinLayerK1 thinLayerM1 thinLayerM1 c2raw).trans (congrArg _ hc2_rot))
      (kron3_zk_am_am_le false true false
        (fun k' i j => thinLayerThickW 2 i j k'.succ * r i j k'.succ) hf0_2)
    have h2MKM := le_of_eq_of_le
      ((kron3_rot_zxy thinLayerM1 thinLayerK1 thinLayerM1 c2raw).trans (congrArg _ hc2_rot))
      (kron3_zk_am_am_le false false true
        (fun k' i j => thinLayerThickW 2 i j k'.succ * r i j k'.succ) hf0_2)
    have h2MMK := le_of_eq_of_le
      ((kron3_rot_zxy thinLayerM1 thinLayerM1 thinLayerK1 c2raw).trans (congrArg _ hc2_rot))
      (kron3_zk_am_am_le true false false
        (fun k' i j => thinLayerThickW 2 i j k'.succ * r i j k'.succ) hf0_2)
    -- Combine mode-by-mode over all 27 (i, j, k) modes: every coefficient <= (256/9) Q1_i Q1_j Q1_k
    let c0coef : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k =>
      Fin.cases 0 (fun i' =>
        (thinLayerDiagZ true i' * thinLayerDiagG false i' j * thinLayerDiagG false i' k +
         thinLayerDiagZ false i' * thinLayerDiagG true i' j * thinLayerDiagG false i' k +
         4 * (thinLayerDiagZ false i' * thinLayerDiagG false i' j * thinLayerDiagG true i' k)) *
        (thinLayerThickW 0 i'.succ j k) ^ 2) i
    let c1coef : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k =>
      Fin.cases 0 (fun j' =>
        (thinLayerDiagZ false j' * thinLayerDiagG true j' i * thinLayerDiagG false j' k +
         thinLayerDiagZ true j' * thinLayerDiagG false j' i * thinLayerDiagG false j' k +
         4 * (thinLayerDiagZ false j' * thinLayerDiagG false j' i * thinLayerDiagG true j' k)) *
        (thinLayerThickW 1 i j'.succ k) ^ 2) j
    let c2coef : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k =>
      Fin.cases 0 (fun k' =>
        (thinLayerDiagZ false k' * thinLayerDiagG true k' i * thinLayerDiagG false k' j +
         thinLayerDiagZ false k' * thinLayerDiagG false k' i * thinLayerDiagG true k' j +
         thinLayerDiagZ true k' * thinLayerDiagG false k' i * thinLayerDiagG false k' j) *
        (thinLayerThickW 2 i j k'.succ) ^ 2) k
    have hsum0 :
        kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c0 + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c0 +
          4 * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c0 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c0coef i j k * (r i j k) ^ 2 := by
      have hrhs : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c0coef i j k * (r i j k) ^ 2) =
          (∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerDiagZ true i' * thinLayerDiagG false i' j * thinLayerDiagG false i' k *
              (thinLayerThickW 0 i'.succ j k * r i'.succ j k) ^ 2) +
          (∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerDiagZ false i' * thinLayerDiagG true i' j * thinLayerDiagG false i' k *
              (thinLayerThickW 0 i'.succ j k * r i'.succ j k) ^ 2) +
          4 * (∑ i' : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerDiagZ false i' * thinLayerDiagG false i' j * thinLayerDiagG true i' k *
              (thinLayerThickW 0 i'.succ j k * r i'.succ j k) ^ 2) := by
        dsimp only [c0coef]
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs]
      exact add_le_add (add_le_add h0KMM h0MKM) (mul_le_mul_of_nonneg_left h0MMK (by norm_num))
    have hsum1 :
        kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c1 + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c1 +
          4 * kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c1 ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c1coef i j k * (r i j k) ^ 2 := by
      have hrhs : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c1coef i j k * (r i j k) ^ 2) =
          (∑ j' : Fin 2, ∑ i : Fin 3, ∑ k : Fin 3,
            thinLayerDiagZ false j' * thinLayerDiagG true j' i * thinLayerDiagG false j' k *
              (thinLayerThickW 1 i j'.succ k * r i j'.succ k) ^ 2) +
          (∑ j' : Fin 2, ∑ i : Fin 3, ∑ k : Fin 3,
            thinLayerDiagZ true j' * thinLayerDiagG false j' i * thinLayerDiagG false j' k *
              (thinLayerThickW 1 i j'.succ k * r i j'.succ k) ^ 2) +
          4 * (∑ j' : Fin 2, ∑ i : Fin 3, ∑ k : Fin 3,
            thinLayerDiagZ false j' * thinLayerDiagG false j' i * thinLayerDiagG true j' k *
              (thinLayerThickW 1 i j'.succ k * r i j'.succ k) ^ 2) := by
        dsimp only [c1coef]
        rw [Finset.sum_comm, Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs]
      linarith
    have hsum2 :
        kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c2raw + kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c2raw +
          kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c2raw ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c2coef i j k * (r i j k) ^ 2 := by
      have hrhs : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c2coef i j k * (r i j k) ^ 2) =
          (∑ k' : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
            thinLayerDiagZ false k' * thinLayerDiagG true k' i * thinLayerDiagG false k' j *
              (thinLayerThickW 2 i j k'.succ * r i j k'.succ) ^ 2) +
          (∑ k' : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
            thinLayerDiagZ false k' * thinLayerDiagG false k' i * thinLayerDiagG true k' j *
              (thinLayerThickW 2 i j k'.succ * r i j k'.succ) ^ 2) +
          (∑ k' : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
            thinLayerDiagZ true k' * thinLayerDiagG false k' i * thinLayerDiagG false k' j *
              (thinLayerThickW 2 i j k'.succ * r i j k'.succ) ^ 2) := by
        dsimp only [c2coef]
        have hrot : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            Fin.cases (0 : ℝ) (fun k' =>
              (thinLayerDiagZ false k' * thinLayerDiagG true k' i * thinLayerDiagG false k' j +
               thinLayerDiagZ false k' * thinLayerDiagG false k' i * thinLayerDiagG true k' j +
               thinLayerDiagZ true k' * thinLayerDiagG false k' i * thinLayerDiagG false k' j) *
              (thinLayerThickW 2 i j k'.succ) ^ 2) k * (r i j k) ^ 2) =
            ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
              Fin.cases (0 : ℝ) (fun k' =>
                (thinLayerDiagZ false k' * thinLayerDiagG true k' i * thinLayerDiagG false k' j +
                 thinLayerDiagZ false k' * thinLayerDiagG false k' i * thinLayerDiagG true k' j +
                 thinLayerDiagZ true k' * thinLayerDiagG false k' i * thinLayerDiagG false k' j) *
                (thinLayerThickW 2 i j k'.succ) ^ 2) k * (r i j k) ^ 2 := by
          calc (∑ i, ∑ j, ∑ k, _)
              = ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k, ∑ i, ∑ j, _ := Finset.sum_comm
        rw [hrot, Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, zero_add,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs]
      linarith
    have hmode_le : ∀ i j k : Fin 3,
        c0coef i j k + c1coef i j k + c2coef i j k ≤
          ((16 : ℝ) / 3) ^ 2 * (thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k) := by
      intro i j k
      dsimp only [c0coef, c1coef, c2coef]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        refine Fin.cases ?_ (fun k' => ?_) k
      all_goals (
        simp only [Fin.cases_zero, Fin.cases_succ]
        (try fin_cases i') <;> (try fin_cases j') <;> (try fin_cases k') <;>
          (simp [thinLayerDiagZ, thinLayerDiagG, thinLayerThickW, thinLayerQ1]; try norm_num))
    have htot_inner :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c0coef i j k * (r i j k) ^ 2) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c1coef i j k * (r i j k) ^ 2) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, c2coef i j k * (r i j k) ^ 2) ≤
        ((16 : ℝ) / 3) ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (r i j k) ^ 2) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      have hm := mul_le_mul_of_nonneg_right (hmode_le i j k) (sq_nonneg (r i j k))
      linarith
    have hcomb := mul_le_mul_of_nonneg_left (le_trans (add_le_add (add_le_add hsum0 hsum1) hsum2) htot_inner)
      (le_of_lt h1mε_pos)
    linarith

set_option maxHeartbeats 800000 in
/-- Concrete instantiation of `TwoCellQ4StokesModel ε` on the 189-DOF conforming no-slip discrete
velocity space `ConformingTwoCellQ4` (`Q_4^3(K_1 ∪ K_2) ∩ H_0^1(Ω)^3`), with zero external
hypotheses for every `ε ∈ (0, 1/2]`. -/
def conformingTwoCellQ4StokesModel (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    TwoCellQ4StokesModel ε := by
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have h1mε_ne : 1 - ε ≠ 0 := ne_of_gt h1mε_pos
  have hM1_symm : ∀ a1 a2, thinLayerM1 a1 a2 = thinLayerM1 a2 a1 := by
    intro a1 a2; fin_cases a1 <;> fin_cases a2 <;> simp [thinLayerM1]
  have hK1_symm : ∀ a1 a2, thinLayerK1 a1 a2 = thinLayerK1 a2 a1 := by
    intro a1 a2; fin_cases a1 <;> fin_cases a2 <;> simp [thinLayerK1]
  have hM4L_symm : ∀ r1 r2, thinLayerM4L r1 r2 = thinLayerM4L r2 r1 := by
    intro r1 r2; fin_cases r1 <;> fin_cases r2 <;> simp [thinLayerM4L]
  have hM4R_symm : ∀ r1 r2, thinLayerM4R r1 r2 = thinLayerM4R r2 r1 := by
    intro r1 r2; fin_cases r1 <;> fin_cases r2 <;> simp [thinLayerM4R]
  have hK4_symm : ∀ r1 r2, thinLayerK4 r1 r2 = thinLayerK4 r2 r1 := by
    intro r1 r2; fin_cases r1 <;> fin_cases r2 <;> simp [thinLayerK4]
  have hcell1_add : ∀ u v m a b r,
      (conformingAdd u v).cell1 m a b r = u.cell1 m a b r + v.cell1 m a b r := by
    intro u v m a b r; refine Fin.cases rfl (fun _ => rfl) r
  have hcell2_add : ∀ u v m a b r,
      (conformingAdd u v).cell2 m a b r = u.cell2 m a b r + v.cell2 m a b r := by
    intro u v m a b r; refine Fin.cases rfl (fun _ => rfl) r
  have hcell1_sub : ∀ u v m a b r,
      (conformingSub u v).cell1 m a b r = u.cell1 m a b r - v.cell1 m a b r := by
    intro u v m a b r; refine Fin.cases rfl (fun _ => rfl) r
  have hcell2_sub : ∀ u v m a b r,
      (conformingSub u v).cell2 m a b r = u.cell2 m a b r - v.cell2 m a b r := by
    intro u v m a b r; refine Fin.cases rfl (fun _ => rfl) r
  have hdiv_add : ∀ Ax Ay Az u1 u2 q,
      thinLayerDivComp Ax Ay Az (fun a b r => u1 a b r + u2 a b r) q =
        thinLayerDivComp Ax Ay Az u1 q + thinLayerDivComp Ax Ay Az u2 q := by
    intro Ax Ay Az u1 u2 q; unfold thinLayerDivComp; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hbil_add : ∀ A B C u1 u2 w,
      thinLayerBil34 A B C (fun a b r => u1 a b r + u2 a b r) w =
        thinLayerBil34 A B C u1 w + thinLayerBil34 A B C u2 w := by
    intro A B C u1 u2 w; unfold thinLayerBil34; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hbil_sub : ∀ A B C u1 u2 w,
      thinLayerBil34 A B C (fun a b r => u1 a b r - u2 a b r) w =
        thinLayerBil34 A B C u1 w - thinLayerBil34 A B C u2 w := by
    intro A B C u1 u2 w; unfold thinLayerBil34; simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hM4L_succ : ∀ d1 d2 : Fin 3, thinLayerM4L d1.succ d2.succ = thinLayerM1 d1 d2 := by
    intro d1 d2; fin_cases d1 <;> fin_cases d2 <;> simp [thinLayerM4L, thinLayerM1]
  have hK4_succ : ∀ d1 d2 : Fin 3, thinLayerK4 d1.succ d2.succ = thinLayerK1 d1 d2 := by
    intro d1 d2; fin_cases d1 <;> fin_cases d2 <;> simp [thinLayerK4, thinLayerK1]
  exact {
    V := ConformingTwoCellQ4
    add := conformingAdd
    sub := conformingSub
    b := conformingDivB ε
    b_add := fun u v p => by
      unfold conformingDivB
      have h1 : ∀ m, (conformingAdd u v).cell1 m = fun a b r => u.cell1 m a b r + v.cell1 m a b r :=
        fun m => funext fun a => funext fun b => funext fun r => hcell1_add u v m a b r
      have h2 : ∀ m, (conformingAdd u v).cell2 m = fun a b r => u.cell2 m a b r + v.cell2 m a b r :=
        fun m => funext fun a => funext fun b => funext fun r => hcell2_add u v m a b r
      rw [h1 0, h2 0, h1 1, h2 1, h1 2, h2 2,
        hdiv_add, hdiv_add, hdiv_add, hdiv_add, hdiv_add, hdiv_add]
      have hlin : ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℝ,
          ε * (a1 + b1) + (1 - ε) * (a2 + b2) + ε * (a3 + b3) + (1 - ε) * (a4 + b4) +
            (a5 + b5) + (a6 + b6) =
          (ε * a1 + (1 - ε) * a2 + ε * a3 + (1 - ε) * a4 + a5 + a6) +
          (ε * b1 + (1 - ε) * b2 + ε * b3 + (1 - ε) * b4 + b5 + b6) := by intros; ring
      exact hlin _ _ _ _ _ _ _ _ _ _ _ _
    b_const_zero := fun u => by
      unfold conformingDivB twoCellConstOne
      have hD0 : ∀ a : Fin 3, thinLayerD1Full 0 a = 0 := by intro a; fin_cases a <;> simp [thinLayerD1Full]
      have hx : ∀ Az v, thinLayerDivComp thinLayerD1Full thinLayerG1 Az v
          (fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) = 0 := by
        intro Az v; unfold thinLayerDivComp
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
        by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
        · rcases h0 with ⟨rfl, rfl, rfl⟩; simp [hD0 a]
        · simp [h0]
      have hy : ∀ Az v, thinLayerDivComp thinLayerG1 thinLayerD1Full Az v
          (fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) = 0 := by
        intro Az v; unfold thinLayerDivComp
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
        by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
        · rcases h0 with ⟨rfl, rfl, rfl⟩; simp [hD0 b]
        · simp [h0]
      have hz : thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4L (u.cell1 2)
            (fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) +
          thinLayerDivComp thinLayerG1 thinLayerG1 thinLayerD4R (u.cell2 2)
            (fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0) = 0 := by
        unfold thinLayerDivComp
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
        by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
        · rcases h0 with ⟨rfl, rfl, rfl⟩
          refine Fin.cases ?_ (fun d => ?_) r
          · simp [thinLayerD4L, thinLayerD4R, ConformingTwoCellQ4.cell1, ConformingTwoCellQ4.cell2]
          · have hL : thinLayerD4L 0 d.succ = 0 := by fin_cases d <;> simp [thinLayerD4L]
            have hR : thinLayerD4R 0 d.succ = 0 := by fin_cases d <;> simp [thinLayerD4R]
            simp [hL, hR]
        · simp [h0]
      rw [hx, hx, hy, hy]; linarith
    h1Inner := conformingH1Inner ε
    h1Inner_symm := fun u v => by
      unfold conformingH1Inner
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [bil34_symm _ _ _ hK1_symm hM1_symm hM4L_symm (u.cell1 m) (v.cell1 m),
        bil34_symm _ _ _ hM1_symm hK1_symm hM4L_symm (u.cell1 m) (v.cell1 m),
        bil34_symm _ _ _ hM1_symm hM1_symm hK4_symm (u.cell1 m) (v.cell1 m),
        bil34_symm _ _ _ hK1_symm hM1_symm hM4R_symm (u.cell2 m) (v.cell2 m),
        bil34_symm _ _ _ hM1_symm hK1_symm hM4R_symm (u.cell2 m) (v.cell2 m),
        bil34_symm _ _ _ hM1_symm hM1_symm hK4_symm (u.cell2 m) (v.cell2 m)]
    h1Inner_add_left := fun u v w => by
      unfold conformingH1Inner
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : (conformingAdd u v).cell1 m = fun a b r => u.cell1 m a b r + v.cell1 m a b r :=
        funext fun a => funext fun b => funext fun r => hcell1_add u v m a b r
      have h2 : (conformingAdd u v).cell2 m = fun a b r => u.cell2 m a b r + v.cell2 m a b r :=
        funext fun a => funext fun b => funext fun r => hcell2_add u v m a b r
      rw [h1, h2, hbil_add, hbil_add, hbil_add, hbil_add, hbil_add, hbil_add]
      have hlin : ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℝ,
          ε * ((a1 + b1) + (a2 + b2)) + (1 / ε) * (a3 + b3) +
            (1 - ε) * ((a4 + b4) + (a5 + b5)) + (1 / (1 - ε)) * (a6 + b6) =
          (ε * (a1 + a2) + (1 / ε) * a3 + (1 - ε) * (a4 + a5) + (1 / (1 - ε)) * a6) +
          (ε * (b1 + b2) + (1 / ε) * b3 + (1 - ε) * (b4 + b5) + (1 / (1 - ε)) * b6) := by
        intros; ring
      exact hlin _ _ _ _ _ _ _ _ _ _ _ _
    h1Inner_sub_left := fun u v w => by
      unfold conformingH1Inner
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : (conformingSub u v).cell1 m = fun a b r => u.cell1 m a b r - v.cell1 m a b r :=
        funext fun a => funext fun b => funext fun r => hcell1_sub u v m a b r
      have h2 : (conformingSub u v).cell2 m = fun a b r => u.cell2 m a b r - v.cell2 m a b r :=
        funext fun a => funext fun b => funext fun r => hcell2_sub u v m a b r
      rw [h1, h2, hbil_sub, hbil_sub, hbil_sub, hbil_sub, hbil_sub, hbil_sub]
      have hlin : ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℝ,
          ε * ((a1 - b1) + (a2 - b2)) + (1 / ε) * (a3 - b3) +
            (1 - ε) * ((a4 - b4) + (a5 - b5)) + (1 / (1 - ε)) * (a6 - b6) =
          (ε * (a1 + a2) + (1 / ε) * a3 + (1 - ε) * (a4 + a5) + (1 / (1 - ε)) * a6) -
          (ε * (b1 + b2) + (1 / ε) * b3 + (1 - ε) * (b4 + b5) + (1 / (1 - ε)) * b6) := by
        intros; ring
      exact hlin _ _ _ _ _ _ _ _ _ _ _ _
    h1Inner_self_nonneg := fun u => by
      unfold conformingH1Inner
      refine Finset.sum_nonneg fun m _ => ?_
      have h1 := bil34_nonneg _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (u.cell1 m)
      have h2 := bil34_nonneg _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (u.cell1 m)
      have h3 := bil34_nonneg _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr rfl)) (u.cell1 m)
      have h4 := bil34_nonneg _ _ _ (Or.inl rfl) (Or.inr rfl) (Or.inr (Or.inl rfl)) (u.cell2 m)
      have h5 := bil34_nonneg _ _ _ (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (u.cell2 m)
      have h6 := bil34_nonneg _ _ _ (Or.inr rfl) (Or.inr rfl) (Or.inr (Or.inr rfl)) (u.cell2 m)
      have hcomb : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
          0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ x6 →
          0 ≤ ε * (x1 + x2) + (1 / ε) * x3 + (1 - ε) * (x4 + x5) + (1 / (1 - ε)) * x6 := by
        intros; positivity
      exact hcomb _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
    embedInt := conformingEmbedInt ε
    b_embedInt := fun w p => by
      have hzero : ∀ Ax Ay Az v q, (∀ a b r, v a b r = 0) → thinLayerDivComp Ax Ay Az v q = 0 := by
        intro Ax Ay Az v q hv; unfold thinLayerDivComp; simp [hv]
      have hz0 : ∀ a b r, (conformingEmbedInt ε w).cell1 0 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell1, conformingEmbedInt]) (fun _ => rfl) r
      have hz0' : ∀ a b r, (conformingEmbedInt ε w).cell2 0 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell2, conformingEmbedInt]) (fun _ => rfl) r
      have hz1 : ∀ a b r, (conformingEmbedInt ε w).cell1 1 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell1, conformingEmbedInt]) (fun _ => rfl) r
      have hz1' : ∀ a b r, (conformingEmbedInt ε w).cell2 1 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell2, conformingEmbedInt]) (fun _ => rfl) r
      unfold conformingDivB
      rw [hzero _ _ _ _ _ hz0, hzero _ _ _ _ _ hz0', hzero _ _ _ _ _ hz1, hzero _ _ _ _ _ hz1']
      simp only [mul_zero, zero_add]
      unfold thinLayerDivComp bInt ConformingTwoCellQ4.cell1 ConformingTwoCellQ4.cell2 conformingEmbedInt
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hL : (∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            thinLayerG1 i a * thinLayerG1 j b * thinLayerD4L k r *
              (Fin.cons (if (2 : Fin 3) = 2 then ε * w a b else 0) (fun _ => (0 : ℝ)) : Fin 4 → ℝ) r *
              p.q1 i j k) =
          ∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b * (ε * w a b) * p.q1 i j 0 := by
        rw [Fin.sum_univ_three]
        have hk0 : ∀ (k : Fin 3), (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD4L k r *
                (Fin.cons (if (2 : Fin 3) = 2 then ε * w a b else 0) (fun _ => (0 : ℝ)) : Fin 4 → ℝ) r *
                p.q1 i j k) =
            ∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b * thinLayerD4L k 0 * (ε * w a b) * p.q1 i j k := by
          intro k
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, ↓reduceIte]
        rw [hk0 0, hk0 1, hk0 2]
        have hd0 : thinLayerD4L 0 0 = 1 := by simp [thinLayerD4L]
        have hd1 : thinLayerD4L 1 0 = 0 := by simp [thinLayerD4L]
        have hd2 : thinLayerD4L 2 0 = 0 := by simp [thinLayerD4L]
        simp [hd0, hd1, hd2]
      have hR : (∑ k : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k r *
              (Fin.cons (if (2 : Fin 3) = 2 then ε * w a b else 0) (fun _ => (0 : ℝ)) : Fin 4 → ℝ) r *
              p.q2 i j k) =
          ∑ a : Fin 3, ∑ b : Fin 3, -(thinLayerG1 i a * thinLayerG1 j b * (ε * w a b) * p.q2 i j 0) := by
        rw [Fin.sum_univ_three]
        have hk0 : ∀ (k : Fin 3), (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k r *
                (Fin.cons (if (2 : Fin 3) = 2 then ε * w a b else 0) (fun _ => (0 : ℝ)) : Fin 4 → ℝ) r *
                p.q2 i j k) =
            ∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b * thinLayerD4R k 0 * (ε * w a b) * p.q2 i j k := by
          intro k
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, ↓reduceIte]
        rw [hk0 0, hk0 1, hk0 2]
        have hd0 : thinLayerD4R 0 0 = -1 := by simp [thinLayerD4R]
        have hd1 : thinLayerD4R 1 0 = 0 := by simp [thinLayerD4R]
        have hd2 : thinLayerD4R 2 0 = 0 := by simp [thinLayerD4R]
        simp only [hd0, hd1, hd2, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      dsimp only
      rw [hL, hR, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    h1Sq_embedInt := fun w => by
      have hz0 : ∀ a b r, (conformingEmbedInt ε w).cell1 0 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell1, conformingEmbedInt]) (fun _ => rfl) r
      have hz0' : ∀ a b r, (conformingEmbedInt ε w).cell2 0 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell2, conformingEmbedInt]) (fun _ => rfl) r
      have hz1 : ∀ a b r, (conformingEmbedInt ε w).cell1 1 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell1, conformingEmbedInt]) (fun _ => rfl) r
      have hz1' : ∀ a b r, (conformingEmbedInt ε w).cell2 1 a b r = 0 := fun a b r => by
        refine Fin.cases (by simp [ConformingTwoCellQ4.cell2, conformingEmbedInt]) (fun _ => rfl) r
      have hk2_scale : ∀ A B, kron2Quad A B (fun a b => ε * w a b) = ε ^ 2 * kron2Quad A B w := by
        intro A B; unfold kron2Quad; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      unfold conformingH1Inner h1IntSq
      rw [Fin.sum_univ_three]
      rw [bil34_zero_left _ _ _ _ _ hz0, bil34_zero_left _ _ _ _ _ hz0,
        bil34_zero_left _ _ _ _ _ hz0, bil34_zero_left _ _ _ _ _ hz0',
        bil34_zero_left _ _ _ _ _ hz0', bil34_zero_left _ _ _ _ _ hz0',
        bil34_zero_left _ _ _ _ _ hz1, bil34_zero_left _ _ _ _ _ hz1,
        bil34_zero_left _ _ _ _ _ hz1, bil34_zero_left _ _ _ _ _ hz1',
        bil34_zero_left _ _ _ _ _ hz1', bil34_zero_left _ _ _ _ _ hz1']
      have hc21 : (conformingEmbedInt ε w).cell1 2 = fun a b => Fin.cons (ε * w a b) (fun _ => 0) := by
        ext a b r; refine Fin.cases (by simp [ConformingTwoCellQ4.cell1, conformingEmbedInt]) (fun _ => rfl) r
      have hc22 : (conformingEmbedInt ε w).cell2 2 = fun a b => Fin.cons (ε * w a b) (fun _ => 0) := by
        ext a b r; refine Fin.cases (by simp [ConformingTwoCellQ4.cell2, conformingEmbedInt]) (fun _ => rfl) r
      rw [hc21, hc22]
      simp only [bil34_mode0, hk2_scale]
      have hM4L0 : thinLayerM4L 0 0 = 1 / 3 := by simp [thinLayerM4L]
      have hM4R0 : thinLayerM4R 0 0 = 1 / 3 := by simp [thinLayerM4R]
      have hK40 : thinLayerK4 0 0 = 1 := by simp [thinLayerK4]
      rw [hM4L0, hM4R0, hK40]
      have hcomb : ∀ x1 x2 x3 : ℝ,
          0 + 0 + (ε * ((1 / 3) * (ε ^ 2 * x1) + (1 / 3) * (ε ^ 2 * x2)) + (1 / ε) * (1 * (ε ^ 2 * x3)) +
            (1 - ε) * ((1 / 3) * (ε ^ 2 * x1) + (1 / 3) * (ε ^ 2 * x2)) + (1 / (1 - ε)) * (1 * (ε ^ 2 * x3))) =
          (ε ^ 2 / 3) * (x1 + x2) + (ε / (1 - ε)) * x3 := by
        intro x1 x2 x3; field_simp [hεne, h1mε_ne]; ring
      simpa only [add_zero, mul_zero] using hcomb _ _ _
    embedThin := conformingEmbedThin ε
    b_embedThin := fun c p => by
      have hzero : ∀ Ax Ay Az v q, (∀ a b r, v a b r = 0) → thinLayerDivComp Ax Ay Az v q = 0 := by
        intro Ax Ay Az v q hv; unfold thinLayerDivComp; simp [hv]
      have hz0 : ∀ a b r, (conformingEmbedThin ε c).cell1 0 a b r = 0 := fun a b r => by
        refine Fin.cases rfl (fun _ => by simp [ConformingTwoCellQ4.cell1, conformingEmbedThin]) r
      have hz1 : ∀ a b r, (conformingEmbedThin ε c).cell1 1 a b r = 0 := fun a b r => by
        refine Fin.cases rfl (fun _ => by simp [ConformingTwoCellQ4.cell1, conformingEmbedThin]) r
      have hz2 : ∀ m a b r, (conformingEmbedThin ε c).cell2 m a b r = 0 := fun m a b r => by
        refine Fin.cases rfl (fun _ => rfl) r
      unfold conformingDivB
      rw [hzero _ _ _ _ _ hz0, hzero _ _ _ _ _ (hz2 0), hzero _ _ _ _ _ hz1,
        hzero _ _ _ _ _ (hz2 1), hzero _ _ _ _ _ (hz2 2)]
      simp only [mul_zero, zero_add, add_zero]
      unfold thinLayerDivComp b1z ConformingTwoCellQ4.cell1 conformingEmbedThin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.sum_univ_succ]
      have hk0 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            thinLayerG1 i a * thinLayerG1 j b * thinLayerD4L 0 r *
              (Fin.cons (0 : ℝ) (fun d => if (2 : Fin 3) = 2 then ε * c a b d else 0) : Fin 4 → ℝ) r * p.q1 i j 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
        refine Fin.cases (by simp) (fun d => ?_) r
        have h0 : thinLayerD4L 0 d.succ = 0 := by fin_cases d <;> simp [thinLayerD4L]
        simp [h0]
      rw [hk0, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, zero_add, ↓reduceIte]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hD : thinLayerD4L l.succ d.succ = thinLayerD1nc l d := by
        fin_cases l <;> fin_cases d <;> simp [thinLayerD4L, thinLayerD1nc]
      rw [hD]; ring
    h1Sq_embedThin := fun c => by
      have hz0 : ∀ a b r, (conformingEmbedThin ε c).cell1 0 a b r = 0 := fun a b r => by
        refine Fin.cases rfl (fun _ => by simp [ConformingTwoCellQ4.cell1, conformingEmbedThin]) r
      have hz1 : ∀ a b r, (conformingEmbedThin ε c).cell1 1 a b r = 0 := fun a b r => by
        refine Fin.cases rfl (fun _ => by simp [ConformingTwoCellQ4.cell1, conformingEmbedThin]) r
      have hz2 : ∀ m a b r, (conformingEmbedThin ε c).cell2 m a b r = 0 := fun m a b r => by
        refine Fin.cases rfl (fun _ => rfl) r
      have hk3_scale : ∀ A B C, kron3Quad A B C (fun a b d => ε * c a b d) = ε ^ 2 * kron3Quad A B C c := by
        intro A B C; unfold kron3Quad; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      unfold conformingH1Inner h1ThinSq
      rw [Fin.sum_univ_three]
      rw [bil34_zero_left _ _ _ _ _ hz0, bil34_zero_left _ _ _ _ _ hz0,
        bil34_zero_left _ _ _ _ _ hz0, bil34_zero_left _ _ _ _ _ (hz2 0),
        bil34_zero_left _ _ _ _ _ (hz2 0), bil34_zero_left _ _ _ _ _ (hz2 0),
        bil34_zero_left _ _ _ _ _ hz1, bil34_zero_left _ _ _ _ _ hz1,
        bil34_zero_left _ _ _ _ _ hz1, bil34_zero_left _ _ _ _ _ (hz2 1),
        bil34_zero_left _ _ _ _ _ (hz2 1), bil34_zero_left _ _ _ _ _ (hz2 1),
        bil34_zero_left _ _ _ _ _ (hz2 2), bil34_zero_left _ _ _ _ _ (hz2 2),
        bil34_zero_left _ _ _ _ _ (hz2 2)]
      have hc21 : (conformingEmbedThin ε c).cell1 2 = fun a b => Fin.cons 0 (fun d => ε * c a b d) := by
        ext a b r; refine Fin.cases rfl (fun d => by simp [ConformingTwoCellQ4.cell1, conformingEmbedThin]) r
      rw [hc21, bil34_interior _ _ _ thinLayerM1 hM4L_succ,
        bil34_interior _ _ _ thinLayerM1 hM4L_succ,
        bil34_interior _ _ _ thinLayerK1 hK4_succ,
        hk3_scale, hk3_scale, hk3_scale]
      have hcomb : ∀ x1 x2 x3 : ℝ,
          0 + 0 + (ε * (ε ^ 2 * x1 + ε ^ 2 * x2) + (1 / ε) * (ε ^ 2 * x3) + 0 + 0) =
          ε * (ε ^ 2 * x1 + ε ^ 2 * x2 + x3) := by
        intro x1 x2 x3; field_simp [hεne]; ring
      simpa only [add_zero, mul_zero] using hcomb _ _ _
    thickLift := fun r hr => by
      rcases conforming_thick_cell_fortin ε hε0 hε1 r hr with ⟨hsupp, hdiv, hE⟩
      refine ⟨conformingThickLift ε r, hdiv, hE, fun c => ?_⟩
      unfold conformingH1Inner
      refine Finset.sum_eq_zero fun m _ => ?_
      have h1 : ∀ a b r0, (conformingThickLift ε r).cell1 m a b r0 = 0 := fun a b r0 =>
        Fin.cases (hsupp.1 m a b) (fun d => hsupp.2 m a b d) r0
      have h2 : ∀ a b r0, (conformingEmbedThin ε c).cell2 m a b r0 = 0 := fun a b r0 =>
        Fin.cases rfl (fun _ => rfl) r0
      rw [bil34_zero_right _ _ _ _ _ h1, bil34_zero_right _ _ _ _ _ h1,
        bil34_zero_right _ _ _ _ _ h1, bil34_zero_left _ _ _ _ _ h2,
        bil34_zero_left _ _ _ _ _ h2, bil34_zero_left _ _ _ _ _ h2]
      ring
  }

/-- Non-vacuity witness: for every `ε ∈ (0, 1/2]`, `TwoCellQ4StokesModel ε` is inhabited by the
concrete 189-DOF conforming space `ConformingTwoCellQ4`. -/
theorem stokes_model_nonempty (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Nonempty (TwoCellQ4StokesModel ε) :=
  ⟨conformingTwoCellQ4StokesModel ε hε0 hε1⟩

set_option maxHeartbeats 600000 in
/-- **End-to-End 2-Cell `Q_4 / Q_2^{disc}` Discrete Divergence Lifting & Uniform `β_h ≥ 1/18`
Inf-Sup Theorem (All `ε ∈ (0, 1/2]`)**:
For EVERY layer thickness `ε ∈ (0, 1/2]`, EVERY admissible 2-cell Stokes velocity model
`M : TwoCellQ4StokesModel ε` (connecting interface hat-bubbles, thin-cell `K_1` interior
`z`-bubbles, and `T2-L2`'s thick-cell `K_2` Fortin lifting with `C_2 ≤ 16/3`), and EVERY
mean-zero discrete pressure `q ∈ Q_2^{disc}(K_1 ∪ K_2)`:
Constructs the single admissible velocity `u = v_int + (v_1z + v_2) : M.V` such that:
1. For EVERY test pressure `p ∈ Q_2^{disc}(K_1 ∪ K_2)`, `M.b u p = twoCellL2Inner ε q p`
   (exact discrete divergence projection `P_{Q_2^{disc}}(div u) = q` with zero cross-projection
   spillover, hence `M.b u q = ‖q‖_{L^2(Ω)}^2`).
2. Its actual combined `H^1` energy satisfies the uniform, `ε`-independent bound
   `M.h1Inner u u ≤ (8522 / 27) * twoCellL2NormSq ε q` (proved directly via the Hilbert-space
   parallelogram bound `‖∇(v_int + v_1z + v_2)‖^2 ≤ 2 ‖∇ v_int‖^2 + 2 ‖∇ v_1z‖^2 + 2 ‖∇ v_2‖^2`
   and `H^1`-orthogonality of `v_1z` and `v_2`).
3. Concludes the exact uniform discrete inf-sup bound `β_h ≥ 1/18`:
   `(1 / 18) * √(M.h1Inner u u) * √(twoCellL2NormSq ε q) ≤ M.b u q`. -/
theorem two_cell_q4_q2_uniform_infsup_one_eighteenth
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (M : TwoCellQ4StokesModel ε)
    (q : TwoCellQ2) (hmean : q.isMeanZero ε) :
    ∃ u : M.V,
      (∀ p : TwoCellQ2, M.b u p = twoCellL2Inner ε q p) ∧
      M.h1Inner u u ≤ (8522 / 27) * twoCellL2NormSq ε q ∧
      (1 / 18) * Real.sqrt (M.h1Inner u u) * Real.sqrt (twoCellL2NormSq ε q) ≤ M.b u q := by
  let w_int : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ i : Fin 3, ∑ j : Fin 3, thinLayerG1Inv a i * thinLayerG1Inv b j * thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0
  let c_1z : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b d =>
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
      thinLayerG1Inv a i * thinLayerG1Inv b j * thinLayerQ1 i i * thinLayerQ1 j j * thinLayerZLift d l * q.q1 i j l.succ
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_ne : 1 - ε ≠ 0 := ne_of_gt h1mε_pos
  have hG1_inv : ∀ i i' : Fin 3, (∑ a : Fin 3, thinLayerG1 i a * thinLayerG1Inv a i') = if i = i' then 1 else 0 := by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      simp [thinLayerG1, thinLayerG1Inv, Fin.sum_univ_three] <;> norm_num
  have hDZ : ∀ l l' : Fin 2, (∑ d : Fin 3, thinLayerD1nc l d * thinLayerZLift d l') =
      if l = l' then thinLayerQ1nc l l else 0 := by
    intro l l'
    fin_cases l <;> fin_cases l' <;>
      simp [thinLayerD1nc, thinLayerZLift, thinLayerQ1nc, Fin.sum_univ_three]
    norm_num
  have hQ1_nn : ∀ i : Fin 3, 0 ≤ thinLayerQ1 i i := by
    intro i; fin_cases i <;> simp [thinLayerQ1]
  have hQ1nc_nn : ∀ l : Fin 2, 0 ≤ thinLayerQ1nc l l := by
    intro l; fin_cases l <;> simp [thinLayerQ1nc]
  -- Piece norms
  set N_par : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j 0) ^ 2
  set N_1z : ℝ := ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
    thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2)
  set N_k2 : ℝ := (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (q.q2 i j k) ^ 2)
  have hN_par_nn : 0 ≤ N_par := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hQ1_nn i) (hQ1_nn j)) (sq_nonneg _)
  have hN_1z_nn : 0 ≤ N_1z := mul_nonneg (le_of_lt hε0) <| Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hQ1_nn i) (hQ1_nn j)) (hQ1nc_nn l)) (sq_nonneg _)
  have hN_k2_nn : 0 ≤ N_k2 := mul_nonneg (le_of_lt h1mε_pos) <| Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hQ1_nn i) (hQ1_nn j)) (hQ1_nn k)) (sq_nonneg _)
  have hNorm_split : twoCellL2NormSq ε q = ε * N_par + N_1z + N_k2 := by
    unfold twoCellL2NormSq twoCellL2Inner
    dsimp only [N_par, N_1z, N_k2]
    have hK1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * q.q1 i j k * q.q1 i j k) =
        (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j 0) ^ 2) +
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.sum_univ_three, Fin.sum_univ_two, thinLayerQ1, thinLayerQ1nc]
      ring
    have hK2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * q.q2 i j k * q.q2 i j k) =
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (q.q2 i j k) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [hK1, hK2]; ring
  -- 1. Zero cell mean of thick-cell residual
  have hthick_mean : thickCellResidual ε q 0 0 0 = 0 := by
    unfold thickCellResidual
    simp only [ite_true]
    have hm : ε * q.q1 0 0 0 + (1 - ε) * q.q2 0 0 0 = 0 := hmean
    field_simp [h1mε_ne]
    linarith
  -- 2. Exact discrete divergence pairing b_h(v, p) = <q, p>_{L^2(Ω)}
  have hdiv : ∀ p : TwoCellQ2,
      bInt ε w_int p + b1z ε c_1z p + thickCellResidualInner ε q p = twoCellL2Inner ε q p := by
    intro p
    have hbInt_eq : bInt ε w_int p =
        ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 * (p.q1 i j 0 - p.q2 i j 0)) := by
      unfold bInt
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b * w_int a b) =
          thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 := by
        dsimp only [w_int]
        calc (∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b *
                (∑ i' : Fin 3, ∑ j' : Fin 3, thinLayerG1Inv a i' * thinLayerG1Inv b j' *
                  thinLayerQ1 i' i' * thinLayerQ1 j' j' * q.q1 i' j' 0))
            = ∑ i' : Fin 3, ∑ j' : Fin 3,
                (∑ a : Fin 3, thinLayerG1 i a * thinLayerG1Inv a i') *
                (∑ b : Fin 3, thinLayerG1 j b * thinLayerG1Inv b j') *
                (thinLayerQ1 i' i' * thinLayerQ1 j' j' * q.q1 i' j' 0) := by
                  simp only [Fin.sum_univ_three]; ring
          _ = thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 := by
                  simp only [hG1_inv]
                  fin_cases i <;> fin_cases j <;> simp
      calc (∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b * w_int a b * (p.q1 i j 0 - p.q2 i j 0))
          = (∑ a : Fin 3, ∑ b : Fin 3, thinLayerG1 i a * thinLayerG1 j b * w_int a b) * (p.q1 i j 0 - p.q2 i j 0) := by
              simp only [Fin.sum_univ_three]; ring
        _ = thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 * (p.q1 i j 0 - p.q2 i j 0) := by rw [hsum]
    have hb1z_eq : b1z ε c_1z p =
        ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * q.q1 i j l.succ * p.q1 i j l.succ) := by
      unfold b1z
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => ?_
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
            thinLayerG1 i a * thinLayerG1 j b * thinLayerD1nc l d * c_1z a b d) =
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * q.q1 i j l.succ := by
        dsimp only [c_1z]
        calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, thinLayerG1 i a * thinLayerG1 j b * thinLayerD1nc l d *
                (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ l' : Fin 2,
                  thinLayerG1Inv a i' * thinLayerG1Inv b j' * thinLayerQ1 i' i' * thinLayerQ1 j' j' *
                    thinLayerZLift d l' * q.q1 i' j' l'.succ))
            = ∑ i' : Fin 3, ∑ j' : Fin 3, ∑ l' : Fin 2,
                (∑ a : Fin 3, thinLayerG1 i a * thinLayerG1Inv a i') *
                (∑ b : Fin 3, thinLayerG1 j b * thinLayerG1Inv b j') *
                (∑ d : Fin 3, thinLayerD1nc l d * thinLayerZLift d l') *
                (thinLayerQ1 i' i' * thinLayerQ1 j' j' * q.q1 i' j' l'.succ) := by
                  simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
          _ = thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * q.q1 i j l.succ := by
                  simp only [hG1_inv, hDZ]
                  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp <;> ring
      calc (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD1nc l d * c_1z a b d * p.q1 i j l.succ)
          = (∑ a : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3,
              thinLayerG1 i a * thinLayerG1 j b * thinLayerD1nc l d * c_1z a b d) * p.q1 i j l.succ := by
              simp only [Fin.sum_univ_three]; ring
        _ = thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * q.q1 i j l.succ * p.q1 i j l.succ := by
              rw [hsum]
    rw [hbInt_eq, hb1z_eq]
    unfold thickCellResidualInner thickCellResidual twoCellL2Inner
    have hK2_split :
        (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k *
            (q.q2 i j k + if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) * p.q2 i j k) =
        (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * q.q2 i j k * p.q2 i j k) +
        ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 * p.q2 i j 0) := by
      have hQ10 : thinLayerQ1 0 0 = 1 := by simp [thinLayerQ1]
      have hterm : ∀ i j : Fin 3,
          (1 - ε) * (∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k *
              (q.q2 i j k + if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) * p.q2 i j k) =
          (1 - ε) * (∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * q.q2 i j k * p.q2 i j k) +
          ε * (thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 * p.q2 i j 0) := by
        intro i j
        simp [Fin.sum_univ_three, hQ10]
        field_simp [h1mε_ne]; ring
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simpa only [Finset.mul_sum] using hterm i j
    have hK1_split :
        ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 * (p.q1 i j 0 - p.q2 i j 0)) +
        ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * q.q1 i j l.succ * p.q1 i j l.succ) +
        ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j 0 * p.q2 i j 0) =
        ε * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * q.q1 i j k * p.q1 i j k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.sum_univ_three, Fin.sum_univ_two, thinLayerQ1, thinLayerQ1nc]; ring
    rw [hK2_split]; linarith
  -- 3. Interface energy bound: h1IntSq ε w_int ≤ (2725 / 54) * (2 * ε * N_par)
  have h1d := thin_layer_uniform_comparison_all_eps ε hε0 hε1
  have hM1M1_w : kron2Quad thinLayerM1 thinLayerM1 w_int ≤ (25 / 9) * N_par :=
    kron2_M1_lift_le (fun i j => q.q1 i j 0)
  have h1Int_le : h1IntSq ε w_int ≤ (2725 / 54) * (2 * ε * N_par) := by
    unfold h1IntSq
    have hKM : kron2Quad thinLayerK1 thinLayerM1 w_int ≤ 103 * kron2Quad thinLayerM1 thinLayerM1 w_int :=
      kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 w_int
    have hMK : kron2Quad thinLayerM1 thinLayerK1 w_int ≤ 103 * kron2Quad thinLayerM1 thinLayerM1 w_int := by
      have hswap : ∀ A B, kron2Quad A B w_int = kron2Quad B A (fun b a => w_int a b) := by
        intro A B; unfold kron2Quad; simp only [Fin.sum_univ_three]; ring
      rw [hswap thinLayerM1 thinLayerK1, hswap thinLayerM1 thinLayerM1]
      exact kron2_left_le_of_M1 thinLayerK1 thinLayerM1 103 h1d.2.1 (fun b a => w_int a b)
    have hM1M1_nn : 0 ≤ kron2Quad thinLayerM1 thinLayerM1 w_int := by
      have h0 := kron2_left_le_of_M1 0 thinLayerM1 1 (fun v => by
        have hv := h1d.1 v
        unfold quad3 at hv ⊢
        simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
        linarith) w_int
      have hz : kron2Quad 0 thinLayerM1 w_int = 0 := by unfold kron2Quad; simp
      linarith
    have hbound1 : (ε ^ 2 / 3) * (kron2Quad thinLayerK1 thinLayerM1 w_int + kron2Quad thinLayerM1 thinLayerK1 w_int) +
        (ε / (1 - ε)) * kron2Quad thinLayerM1 thinLayerM1 w_int ≤
        (ε / (1 - ε) + (206 / 3) * ε ^ 2) * kron2Quad thinLayerM1 thinLayerM1 w_int := by
      nlinarith only [hKM, hMK, sq_nonneg ε]
    have hcoeff : ε / (1 - ε) + (206 / 3) * ε ^ 2 ≤ (109 / 6) * (2 * ε) := by
      have h1 : ε / (1 - ε) ≤ 2 * ε := by
        rw [div_le_iff₀ h1mε_pos]; nlinarith only [hε0, hε1]
      have h2 : (206 / 3) * ε ^ 2 ≤ (103 / 6) * (2 * ε) := by nlinarith only [hε0, hε1]
      linarith
    have hstep : (ε / (1 - ε) + (206 / 3) * ε ^ 2) * kron2Quad thinLayerM1 thinLayerM1 w_int ≤
        ((109 / 6) * (2 * ε)) * ((25 / 9) * N_par) :=
      mul_le_mul hcoeff hM1M1_w hM1M1_nn (by positivity)
    linarith
  -- 4. Thin-cell z-bubble energy bound: h1ThinSq ε c_1z ≤ (25/9) * (188565/31696) * N_1z
  have h1Thin_le : h1ThinSq ε c_1z ≤ (25 / 9) * (188565 / 31696) * N_1z := by
    unfold h1ThinSq
    have ⟨hKMM, hMKM, hMMM_nn⟩ := kron3_xy_bounds c_1z
    have hstepA :
        ε ^ 2 * kron3Quad thinLayerK1 thinLayerM1 thinLayerM1 c_1z +
          ε ^ 2 * kron3Quad thinLayerM1 thinLayerK1 thinLayerM1 c_1z +
          kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c_1z ≤
        kron3Quad thinLayerM1 thinLayerM1 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) c_1z := by
      have hadd : kron3Quad thinLayerM1 thinLayerM1 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) c_1z =
          kron3Quad thinLayerM1 thinLayerM1 thinLayerK1 c_1z + (103 / 2) * kron3Quad thinLayerM1 thinLayerM1 thinLayerM1 c_1z := by
        unfold kron3Quad
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hadd]
      have h206 : 206 * ε ^ 2 ≤ 103 / 2 := by nlinarith only [hε0, hε1]
      nlinarith only [hKMM, hMKM, hMMM_nn, h206, sq_nonneg ε]
    have hc_rew : c_1z = (fun a b d => ∑ l : Fin 2, thinLayerZLift d l *
        (∑ i : Fin 3, ∑ j : Fin 3, thinLayerG1Inv a i * thinLayerG1Inv b j *
          thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j l.succ)) := by
      ext a b d; dsimp only [c_1z]; simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
    have hstepB :
        kron3Quad thinLayerM1 thinLayerM1 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) c_1z ≤
          (188565 / 31696) * (∑ l : Fin 2, thinLayerQ1nc l l *
            kron2Quad thinLayerM1 thinLayerM1 (fun a b =>
              ∑ i : Fin 3, ∑ j : Fin 3, thinLayerG1Inv a i * thinLayerG1Inv b j *
                thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j l.succ)) := by
      rw [hc_rew]; exact kron3_zlift_le _
    have hsumC :
        (∑ l : Fin 2, thinLayerQ1nc l l *
          kron2Quad thinLayerM1 thinLayerM1 (fun a b =>
            ∑ i : Fin 3, ∑ j : Fin 3, thinLayerG1Inv a i * thinLayerG1Inv b j *
              thinLayerQ1 i i * thinLayerQ1 j j * q.q1 i j l.succ)) ≤
        (25 / 9) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2) := by
      have hrhs : (25 / 9) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2) =
          ∑ l : Fin 2, thinLayerQ1nc l l *
            ((25 / 9) * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j l.succ) ^ 2)) := by
        simp only [Finset.mul_sum]
        calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 2,
                (25 / 9) * (thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2))
            = ∑ i : Fin 3, ∑ l : Fin 2, ∑ j : Fin 3,
                (25 / 9) * (thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ l : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
                (25 / 9) * (thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1nc l l * (q.q1 i j l.succ) ^ 2) :=
                Finset.sum_comm
          _ = ∑ l : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
                thinLayerQ1nc l l * ((25 / 9) * (thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j l.succ) ^ 2)) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
      rw [hrhs]
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (kron2_M1_lift_le (fun i j => q.q1 i j l.succ)) (hQ1nc_nn l)
    have hcomb : ε * kron3Quad thinLayerM1 thinLayerM1 (thinLayerK1 + ((103 : ℝ) / 2) • thinLayerM1) c_1z ≤
        (25 / 9) * (188565 / 31696) * N_1z := by
      dsimp only [N_1z]
      have h1 := mul_le_mul_of_nonneg_left (le_trans hstepB (mul_le_mul_of_nonneg_left hsumC (by norm_num)))
        (le_of_lt hε0)
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hstepA (le_of_lt hε0)) hcomb
  -- 5. Thick-cell residual norm bound: ‖q_2tilde‖_{K_2}^2 ≤ 2 N_k2 + 2 ε N_par
  have hthick_norm : thickCellResidualNormSq ε q ≤ 2 * N_k2 + 2 * (ε * N_par) := by
    unfold thickCellResidualNormSq thickCellResidual
    dsimp only [N_k2, N_par]
    have hsplit : (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k *
            (q.q2 i j k + if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) ^ 2) ≤
        2 * ((1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (q.q2 i j k) ^ 2)) +
        2 * ((1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * ((ε / (1 - ε)) * q.q1 i j 0) ^ 2)) := by
      have h1 : ∀ i j k : Fin 3,
          (q.q2 i j k + if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) ^ 2 ≤
            2 * (q.q2 i j k) ^ 2 + 2 * (if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) ^ 2 := by
        intro i j k; nlinarith only [sq_nonneg (q.q2 i j k - if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0)]
      have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k *
              (q.q2 i j k + if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) ^ 2) ≤
          2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (q.q2 i j k) ^ 2) +
          2 * (∑ i : Fin 3, ∑ j : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * ((ε / (1 - ε)) * q.q1 i j 0) ^ 2) := by
        have hrhs : 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * (q.q2 i j k) ^ 2) +
            2 * (∑ i : Fin 3, ∑ j : Fin 3,
              thinLayerQ1 i i * thinLayerQ1 j j * ((ε / (1 - ε)) * q.q1 i j 0) ^ 2) =
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
              thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k *
                (2 * (q.q2 i j k) ^ 2 + 2 * (if k = 0 then ε / (1 - ε) * q.q1 i j 0 else 0) ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [Fin.sum_univ_three, thinLayerQ1]; ring
        rw [hrhs]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (h1 i j k) (mul_nonneg (mul_nonneg (hQ1_nn i) (hQ1_nn j)) (hQ1_nn k))
      have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt h1mε_pos)
      linarith
    have hterm2 : (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3,
          thinLayerQ1 i i * thinLayerQ1 j j * ((ε / (1 - ε)) * q.q1 i j 0) ^ 2) ≤
        ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j 0) ^ 2) := by
      have hrew : (1 - ε) * (∑ i : Fin 3, ∑ j : Fin 3,
            thinLayerQ1 i i * thinLayerQ1 j j * ((ε / (1 - ε)) * q.q1 i j 0) ^ 2) =
          (ε / (1 - ε)) * (ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j 0) ^ 2)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        field_simp [h1mε_ne]
      rw [hrew]
      have hrat : ε / (1 - ε) ≤ 1 := by rw [div_le_one h1mε_pos]; linarith
      have hnn : 0 ≤ ε * (∑ i : Fin 3, ∑ j : Fin 3, thinLayerQ1 i i * thinLayerQ1 j j * (q.q1 i j 0) ^ 2) :=
        mul_nonneg (le_of_lt hε0) hN_par_nn
      nlinarith only [hrat, hnn]
    linarith
  -- 6. Obtain admissible thick-cell velocity v_2 from M.thickLift and form u = v_int + (v_1z + v_2)
  rcases M.thickLift (thickCellResidual ε q) hthick_mean with ⟨v2, hv2_b, hv2_E, hv2_orth⟩
  let v_int : M.V := M.embedInt w_int
  let v_1z : M.V := M.embedThin c_1z
  let u : M.V := M.add v_int (M.add v_1z v2)
  have hu_b : ∀ p : TwoCellQ2, M.b u p = twoCellL2Inner ε q p := by
    intro p
    dsimp only [u, v_int, v_1z]
    rw [M.b_add, M.b_add, M.b_embedInt, M.b_embedThin, hv2_b p, ← add_assoc]
    exact hdiv p
  have hu_E_split : M.h1Inner u u ≤ 2 * h1IntSq ε w_int + 2 * h1ThinSq ε c_1z + 2 * M.h1Inner v2 v2 := by
    have hpar : ∀ x y : M.V, M.h1Inner (M.add x y) (M.add x y) ≤ 2 * M.h1Inner x x + 2 * M.h1Inner y y := by
      intro x y
      have hnn := M.h1Inner_self_nonneg (M.sub x y)
      have hadd_r : ∀ a b c, M.h1Inner a (M.add b c) = M.h1Inner a b + M.h1Inner a c := fun a b c => by
        rw [M.h1Inner_symm, M.h1Inner_add_left, M.h1Inner_symm b a, M.h1Inner_symm c a]
      have hsub_r : ∀ a b c, M.h1Inner a (M.sub b c) = M.h1Inner a b - M.h1Inner a c := fun a b c => by
        rw [M.h1Inner_symm, M.h1Inner_sub_left, M.h1Inner_symm b a, M.h1Inner_symm c a]
      have h1 : M.h1Inner (M.add x y) (M.add x y) =
          M.h1Inner x x + 2 * M.h1Inner x y + M.h1Inner y y := by
        rw [M.h1Inner_add_left, hadd_r, hadd_r, M.h1Inner_symm y x]; ring
      have h2 : M.h1Inner (M.sub x y) (M.sub x y) =
          M.h1Inner x x - 2 * M.h1Inner x y + M.h1Inner y y := by
        rw [M.h1Inner_sub_left, hsub_r, hsub_r, M.h1Inner_symm y x]; ring
      linarith
    have horth : M.h1Inner (M.add v_1z v2) (M.add v_1z v2) = M.h1Inner v_1z v_1z + M.h1Inner v2 v2 := by
      have hadd_r : ∀ a b c, M.h1Inner a (M.add b c) = M.h1Inner a b + M.h1Inner a c := fun a b c => by
        rw [M.h1Inner_symm, M.h1Inner_add_left, M.h1Inner_symm b a, M.h1Inner_symm c a]
      rw [M.h1Inner_add_left, hadd_r, hadd_r, M.h1Inner_symm v2 v_1z]
      have ho : M.h1Inner v_1z v2 = 0 := hv2_orth c_1z
      linarith
    have h1 := hpar v_int (M.add v_1z v2)
    rw [horth, M.h1Sq_embedInt, M.h1Sq_embedThin] at h1
    linarith
  -- 7. Combine all three pieces: C_tot^2 ≤ 8522/27 < 18^2
  have hEtot : M.h1Inner u u ≤ (8522 / 27) * twoCellL2NormSq ε q := by
    rw [hNorm_split]
    have hE2' : 2 * M.h1Inner v2 v2 ≤ 4 * ((16 : ℝ) / 3) ^ 2 * N_k2 + 4 * ((16 : ℝ) / 3) ^ 2 * (ε * N_par) := by
      have hE2_le : M.h1Inner v2 v2 ≤ ((16 : ℝ) / 3) ^ 2 * thickCellResidualNormSq ε q := hv2_E
      nlinarith [hthick_norm, hE2_le]
    have h_int_coeff : 4 * (2725 / 54 : ℝ) + 4 * ((16 : ℝ) / 3) ^ 2 = 8522 / 27 := by norm_num
    have h_1z_coeff : 2 * ((25 : ℝ) / 9 * (188565 / 31696)) ≤ 8522 / 27 := by norm_num
    have h_k2_coeff : 4 * ((16 : ℝ) / 3) ^ 2 ≤ 8522 / 27 := by norm_num
    have hεNpar_nn : 0 ≤ ε * N_par := mul_nonneg (le_of_lt hε0) hN_par_nn
    nlinarith [hu_E_split]
  -- 8. Conclude uniform inf-sup bound (1/18) * √(M.h1Inner u u) * √‖q‖^2 ≤ M.b u q
  have hinfsup :
      (1 / 18) * Real.sqrt (M.h1Inner u u) * Real.sqrt (twoCellL2NormSq ε q) ≤ M.b u q := by
    rw [hu_b q]
    change (1 / 18) * Real.sqrt (M.h1Inner u u) * Real.sqrt (twoCellL2NormSq ε q) ≤ twoCellL2NormSq ε q
    have hq_nn : 0 ≤ twoCellL2NormSq ε q := by rw [hNorm_split]; nlinarith [mul_nonneg (le_of_lt hε0) hN_par_nn]
    have hle18 : M.h1Inner u u ≤ 18 ^ 2 * twoCellL2NormSq ε q := by
      nlinarith [show (8522 : ℝ) / 27 < 18 ^ 2 by norm_num]
    have hsqrt_le : Real.sqrt (M.h1Inner u u) ≤ 18 * Real.sqrt (twoCellL2NormSq ε q) := by
      calc Real.sqrt (M.h1Inner u u)
          ≤ Real.sqrt (18 ^ 2 * twoCellL2NormSq ε q) := Real.sqrt_le_sqrt hle18
        _ = Real.sqrt (18 ^ 2) * Real.sqrt (twoCellL2NormSq ε q) := Real.sqrt_mul (by norm_num) _
        _ = 18 * Real.sqrt (twoCellL2NormSq ε q) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 18)]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (twoCellL2NormSq ε q))
    have hsq : Real.sqrt (twoCellL2NormSq ε q) * Real.sqrt (twoCellL2NormSq ε q) = twoCellL2NormSq ε q :=
      Real.mul_self_sqrt hq_nn
    nlinarith
  exact ⟨u, hu_b, hEtot, hinfsup⟩

/-- Exact 3D Lebesgue iterated integral over the physical unit cube `Ω = (0, 1)^3`. -/
def physicalCubeIntegral (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x y z

/-- Physical 3D tensor-product reconstruction of `p ∈ TwoCellQ2` on `K_1 = (0,1)^2 × (0, ε)`
in local vertical coordinate `s = z / ε ∈ [0, 1]`. -/
def TwoCellQ2.evalCell1 (p : TwoCellQ2) (x y s : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, p.q1 i j k * thinLayerL i x * thinLayerL j y * thinLayerL k s

/-- Physical 3D tensor-product reconstruction of `p ∈ TwoCellQ2` on `K_2 = (0,1)^2 × (ε, 1)`
in local vertical coordinate `s = (z - ε) / (1 - ε) ∈ [0, 1]`. -/
def TwoCellQ2.evalCell2 (p : TwoCellQ2) (x y s : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, p.q2 i j k * thinLayerL i x * thinLayerL j y * thinLayerL k s

/-- Global piecewise-`Q_2` physical pressure field `p(x, y, z)` on `Ω = (0, 1)^3`. -/
def TwoCellQ2.evalField (p : TwoCellQ2) (ε x y z : ℝ) : ℝ :=
  if z ≤ ε then p.evalCell1 x y (z / ε) else p.evalCell2 x y ((z - ε) / (1 - ε))

/-- Physical 3D tensor-product reconstruction of velocity component `m` on `K_1`. -/
def ConformingTwoCellQ4.evalCell1 (u : ConformingTwoCellQ4) (m : Fin 3) (x y s : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL r s

/-- Physical 3D tensor-product reconstruction of velocity component `m` on `K_2`. -/
def ConformingTwoCellQ4.evalCell2 (u : ConformingTwoCellQ4) (m : Fin 3) (x y s : ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR r s

/-- Global conforming no-slip piecewise-`Q_4` physical velocity component `u_m(x, y, z)` on `Ω`. -/
def ConformingTwoCellQ4.evalField (u : ConformingTwoCellQ4) (ε : ℝ) (m : Fin 3) (x y z : ℝ) : ℝ :=
  if z ≤ ε then u.evalCell1 m x y (z / ε) else u.evalCell2 m x y ((z - ε) / (1 - ε))

/-- Exact cellwise partial derivative `∂_x u_m` on `K_1` (`z ≤ ε`) and `K_2` (`z > ε`). -/
def ConformingTwoCellQ4.evalDx (u : ConformingTwoCellQ4) (ε : ℝ) (m : Fin 3) (x y z : ℝ) : ℝ :=
  if z ≤ ε then
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)
  else
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))

/-- Exact cellwise partial derivative `∂_y u_m` on `K_1` (`z ≤ ε`) and `K_2` (`z > ε`). -/
def ConformingTwoCellQ4.evalDy (u : ConformingTwoCellQ4) (ε : ℝ) (m : Fin 3) (x y z : ℝ) : ℝ :=
  if z ≤ ε then
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)
  else
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))

/-- Exact cellwise partial derivative `∂_z u_m` on `K_1` (`z ≤ ε`, factor `1/ε`) and `K_2` (`z > ε`,
factor `1/(1 - ε)`). -/
def ConformingTwoCellQ4.evalDz (u : ConformingTwoCellQ4) (ε : ℝ) (m : Fin 3) (x y z : ℝ) : ℝ :=
  if z ≤ ε then
    (1 / ε) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL' r (z / ε))
  else
    (1 / (1 - ε)) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR' r ((z - ε) / (1 - ε)))

/-- Exact pointwise cellwise divergence `(div u)(x, y, z) = ∂_x u_0 + ∂_y u_1 + ∂_z u_2`. -/
def ConformingTwoCellQ4.evalDiv (u : ConformingTwoCellQ4) (ε x y z : ℝ) : ℝ :=
  u.evalDx ε 0 x y z + u.evalDy ε 1 x y z + u.evalDz ε 2 x y z

/-- Exact pointwise cellwise squared Frobenius gradient norm `|∇ u(x, y, z)|_F^2`. -/
def ConformingTwoCellQ4.evalGradSq (u : ConformingTwoCellQ4) (ε x y z : ℝ) : ℝ :=
  ∑ m : Fin 3, ((u.evalDx ε m x y z) ^ 2 + (u.evalDy ε m x y z) ^ 2 + (u.evalDz ε m x y z) ^ 2)

private theorem thinLayerL_cont (i : Fin 3) : Continuous (thinLayerL i) := by
  fin_cases i <;> unfold thinLayerL <;> fun_prop

private theorem thinLayerB_cont (a : Fin 3) : Continuous (thinLayerB a) := by
  unfold thinLayerB; exact (by fun_prop : Continuous fun s : ℝ => s * (1 - s)).mul (thinLayerL_cont a)

private theorem thinLayerB'_cont (a : Fin 3) : Continuous (thinLayerB' a) := by
  fin_cases a <;> unfold thinLayerB' <;> fun_prop

private theorem thinLayerPhiL_cont (r : Fin 4) : Continuous (thinLayerPhiL r) := by
  refine Fin.cases ?_ (fun d => ?_) r
  · have h : thinLayerPhiL 0 = fun s : ℝ => s := funext fun s => by simp [thinLayerPhiL]
    rw [h]; exact continuous_id
  · have h : thinLayerPhiL d.succ = thinLayerB d := funext fun s => by simp [thinLayerPhiL]
    rw [h]; exact thinLayerB_cont d

private theorem thinLayerPhiL'_cont (r : Fin 4) : Continuous (thinLayerPhiL' r) := by
  refine Fin.cases ?_ (fun d => ?_) r
  · have h : thinLayerPhiL' 0 = fun _ : ℝ => (1 : ℝ) := funext fun s => by simp [thinLayerPhiL']
    rw [h]; exact continuous_const
  · have h : thinLayerPhiL' d.succ = thinLayerB' d := funext fun s => by simp [thinLayerPhiL']
    rw [h]; exact thinLayerB'_cont d

private theorem thinLayerPhiR_cont (r : Fin 4) : Continuous (thinLayerPhiR r) := by
  refine Fin.cases ?_ (fun d => ?_) r
  · have h : thinLayerPhiR 0 = fun s : ℝ => 1 - s := funext fun s => by simp [thinLayerPhiR]
    rw [h]; fun_prop
  · have h : thinLayerPhiR d.succ = thinLayerB d := funext fun s => by simp [thinLayerPhiR]
    rw [h]; exact thinLayerB_cont d

private theorem thinLayerPhiR'_cont (r : Fin 4) : Continuous (thinLayerPhiR' r) := by
  refine Fin.cases ?_ (fun d => ?_) r
  · have h : thinLayerPhiR' 0 = fun _ : ℝ => (-1 : ℝ) := funext fun s => by simp [thinLayerPhiR']
    rw [h]; exact continuous_const
  · have h : thinLayerPhiR' d.succ = thinLayerB' d := funext fun s => by simp [thinLayerPhiR']
    rw [h]; exact thinLayerB'_cont d

/-- **Conforming `H_0^1(Ω)^3` Verification Theorem for `ConformingTwoCellQ4`**:
Every `u : ConformingTwoCellQ4` reconstructs a globally continuous vector field `u.evalField ε` on
`ℝ^3` (including across the internal interface `z = ε`), vanishes identically on all 6 outer faces
of `[0, 1]^3`, and has exact cellwise partial derivatives `evalDx`, `evalDy`, `evalDz` on `z < ε`
and `ε < z` (so `evalDiv` and `evalGradSq` are its exact weak divergence and gradient norm squared
a.e. on `Ω = (0, 1)^3`). -/
theorem ConformingTwoCellQ4.evalField_conforming (u : ConformingTwoCellQ4)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (m : Fin 3) :
    Continuous (fun pt : ℝ × ℝ × ℝ => u.evalField ε m pt.1 pt.2.1 pt.2.2) ∧
      (∀ y z, u.evalField ε m 0 y z = 0 ∧ u.evalField ε m 1 y z = 0) ∧
      (∀ x z, u.evalField ε m x 0 z = 0 ∧ u.evalField ε m x 1 z = 0) ∧
      (∀ x y, u.evalField ε m x y 0 = 0 ∧ u.evalField ε m x y 1 = 0) ∧
      (∀ x y z, z < ε →
        HasDerivAt (fun x' => u.evalField ε m x' y z) (u.evalDx ε m x y z) x ∧
        HasDerivAt (fun y' => u.evalField ε m x y' z) (u.evalDy ε m x y z) y ∧
        HasDerivAt (fun z' => u.evalField ε m x y z') (u.evalDz ε m x y z) z) ∧
      (∀ x y z, ε < z →
        HasDerivAt (fun x' => u.evalField ε m x' y z) (u.evalDx ε m x y z) x ∧
        HasDerivAt (fun y' => u.evalField ε m x y' z) (u.evalDy ε m x y z) y ∧
        HasDerivAt (fun z' => u.evalField ε m x y z') (u.evalDz ε m x y z) z) := by
  have h1d := conforming_fem_1d_basis_integrals
  have hzc := conforming_fem_z_cell_integrals
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have h1mε_ne : 1 - ε ≠ 0 := by linarith
  have hcont1 : Continuous (fun pt : ℝ × ℝ × ℝ => u.evalCell1 m pt.1 pt.2.1 (pt.2.2 / ε)) := by
    unfold ConformingTwoCellQ4.evalCell1
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun r _ => ?_
    exact (((continuous_const.mul ((thinLayerB_cont a).comp continuous_fst)).mul
      ((thinLayerB_cont b).comp (continuous_fst.comp continuous_snd))).mul
      ((thinLayerPhiL_cont r).comp ((continuous_snd.comp continuous_snd).div_const ε)))
  have hcont2 : Continuous (fun pt : ℝ × ℝ × ℝ => u.evalCell2 m pt.1 pt.2.1 ((pt.2.2 - ε) / (1 - ε))) := by
    unfold ConformingTwoCellQ4.evalCell2
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_finsetSum _ fun r _ => ?_
    exact (((continuous_const.mul ((thinLayerB_cont a).comp continuous_fst)).mul
      ((thinLayerB_cont b).comp (continuous_fst.comp continuous_snd))).mul
      ((thinLayerPhiR_cont r).comp (((continuous_snd.comp continuous_snd).sub continuous_const).div_const (1 - ε))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConformingTwoCellQ4.evalField
    refine Continuous.if_le hcont1 hcont2 (continuous_snd.comp continuous_snd) continuous_const ?_
    intro pt hpt
    have hz : pt.2.2 = ε := hpt
    rw [hz, div_self hεne, sub_self, zero_div]
    unfold ConformingTwoCellQ4.evalCell1 ConformingTwoCellQ4.evalCell2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_succ]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : u.cell1 m a b 0 = u.cell2 m a b 0 := rfl
    have hp0 : thinLayerPhiL 0 1 = thinLayerPhiR 0 0 := (hzc.1 0).2.2.1
    have htail : ∀ d : Fin 3, thinLayerPhiL d.succ 1 = 0 ∧ thinLayerPhiR d.succ 0 = 0 := fun d =>
      ⟨by simpa [thinLayerPhiL] using (h1d.1 d).2.1, by simpa [thinLayerPhiR] using (h1d.1 d).1⟩
    rw [h0, hp0]
    congr 1
    trans (0 : ℝ)
    · exact Finset.sum_eq_zero fun d _ => by rw [(htail d).1]; ring
    · exact (Finset.sum_eq_zero fun d _ => by rw [(htail d).2]; ring).symm
  · intro y z
    unfold ConformingTwoCellQ4.evalField ConformingTwoCellQ4.evalCell1 ConformingTwoCellQ4.evalCell2
    constructor <;> split_ifs <;>
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
        simp [(h1d.1 a).1, (h1d.1 a).2.1]
  · intro x z
    unfold ConformingTwoCellQ4.evalField ConformingTwoCellQ4.evalCell1 ConformingTwoCellQ4.evalCell2
    constructor <;> split_ifs <;>
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
        simp [(h1d.1 b).1, (h1d.1 b).2.1]
  · intro x y
    unfold ConformingTwoCellQ4.evalField ConformingTwoCellQ4.evalCell1 ConformingTwoCellQ4.evalCell2
    constructor
    · rw [if_pos (le_of_lt hε0), zero_div]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
        simp [(hzc.1 r).1]
    · rw [if_neg (not_le_of_gt hε1), div_self h1mε_ne]
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
        simp [(hzc.1 r).2.1]
  · intro x y z hz
    have hzle : z ≤ ε := le_of_lt hz
    have hdx : HasDerivAt (fun x' => u.evalCell1 m x' y (z / ε))
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)) x := by
      unfold ConformingTwoCellQ4.evalCell1
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
      exact ((((h1d.1 a).2.2 x).const_mul (u.cell1 m a b r)).mul_const (thinLayerB b y)).mul_const (thinLayerPhiL r (z / ε))
    have hdy : HasDerivAt (fun y' => u.evalCell1 m x y' (z / ε))
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)) y := by
      unfold ConformingTwoCellQ4.evalCell1
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
      have h := ((((h1d.1 b).2.2 y).const_mul (u.cell1 m a b r * thinLayerB a x)).mul_const (thinLayerPhiL r (z / ε)))
      exact h.congr_deriv (by ring)
    have hdz : HasDerivAt (fun z' => u.evalCell1 m x y (z' / ε))
        ((1 / ε) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL' r (z / ε)) z := by
      unfold ConformingTwoCellQ4.evalCell1
      have hsum : HasDerivAt (fun z' => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL r (z' / ε))
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell1 m a b r * thinLayerB a x * thinLayerB b y * (thinLayerPhiL' r (z / ε) * (1 / ε))) z := by
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
        have hcomp := ((hzc.1 r).2.2.2.1 (z / ε)).comp z ((hasDerivAt_id z).div_const ε)
        exact hcomp.const_mul (u.cell1 m a b r * thinLayerB a x * thinLayerB b y)
      refine hsum.congr_deriv ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · unfold ConformingTwoCellQ4.evalDx; rw [if_pos hzle]
      refine hdx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => ?_)
      simp [ConformingTwoCellQ4.evalField, hzle]
    · unfold ConformingTwoCellQ4.evalDy; rw [if_pos hzle]
      refine hdy.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
      simp [ConformingTwoCellQ4.evalField, hzle]
    · have hev : (fun z' => u.evalField ε m x y z') =ᶠ[nhds z] (fun z' => u.evalCell1 m x y (z' / ε)) := by
        filter_upwards [Iio_mem_nhds hz] with z' hz'
        simp [ConformingTwoCellQ4.evalField, le_of_lt (Set.mem_Iio.mp hz')]
      simpa [ConformingTwoCellQ4.evalDz, hzle] using hdz.congr_of_eventuallyEq hev
  · intro x y z hz
    have hznle : ¬ z ≤ ε := not_le_of_gt hz
    have hdx : HasDerivAt (fun x' => u.evalCell2 m x' y ((z - ε) / (1 - ε)))
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) x := by
      unfold ConformingTwoCellQ4.evalCell2
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
      exact ((((h1d.1 a).2.2 x).const_mul (u.cell2 m a b r)).mul_const (thinLayerB b y)).mul_const
        (thinLayerPhiR r ((z - ε) / (1 - ε)))
    have hdy : HasDerivAt (fun y' => u.evalCell2 m x y' ((z - ε) / (1 - ε)))
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) y := by
      unfold ConformingTwoCellQ4.evalCell2
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
      have h := (((h1d.1 b).2.2 y).const_mul (u.cell2 m a b r * thinLayerB a x)).mul_const
        (thinLayerPhiR r ((z - ε) / (1 - ε)))
      exact h.congr_deriv (by ring)
    have hdz : HasDerivAt (fun z' => u.evalCell2 m x y ((z' - ε) / (1 - ε)))
        ((1 / (1 - ε)) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR' r ((z - ε) / (1 - ε))) z := by
      unfold ConformingTwoCellQ4.evalCell2
      have hlin : HasDerivAt (fun z' => (z' - ε) / (1 - ε)) (1 / (1 - ε)) z := by
        simpa using (((hasDerivAt_id z).sub_const ε).div_const (1 - ε))
      have hsum : HasDerivAt (fun z' => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR r ((z' - ε) / (1 - ε)))
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell2 m a b r * thinLayerB a x * thinLayerB b y * (thinLayerPhiR' r ((z - ε) / (1 - ε)) * (1 / (1 - ε)))) z := by
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
        have hcomp := ((hzc.1 r).2.2.2.2 ((z - ε) / (1 - ε))).comp z hlin
        exact hcomp.const_mul (u.cell2 m a b r * thinLayerB a x * thinLayerB b y)
      refine hsum.congr_deriv ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · unfold ConformingTwoCellQ4.evalDx; rw [if_neg hznle]
      refine hdx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => ?_)
      simp [ConformingTwoCellQ4.evalField, hznle]
    · unfold ConformingTwoCellQ4.evalDy; rw [if_neg hznle]
      refine hdy.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
      simp [ConformingTwoCellQ4.evalField, hznle]
    · have hev : (fun z' => u.evalField ε m x y z') =ᶠ[nhds z]
          (fun z' => u.evalCell2 m x y ((z' - ε) / (1 - ε))) := by
        filter_upwards [Ioi_mem_nhds hz] with z' hz'
        simp [ConformingTwoCellQ4.evalField, not_le_of_gt (Set.mem_Ioi.mp hz')]
      simpa [ConformingTwoCellQ4.evalDz, hznle] using hdz.congr_of_eventuallyEq hev

private theorem integral_unit_of_hasUnitIntegral {f : ℝ → ℝ} {val : ℝ}
    (h : HasUnitIntegral f val) (hf : Continuous f) :
    ∫ s in (0 : ℝ)..1, f s = val := by
  rcases h with ⟨F, hF, hFv⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable 0 1), hFv]

private def CubeIteratedIntegrable (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y, IntervalIntegrable (f x y) MeasureTheory.volume 0 1) ∧
  (∀ x, IntervalIntegrable (fun y => ∫ z in (0 : ℝ)..1, f x y z) MeasureTheory.volume 0 1) ∧
  IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f x y z) MeasureTheory.volume 0 1

private theorem cubeIteratedIntegrable_add {f1 f2 : ℝ → ℝ → ℝ → ℝ}
    (h1 : CubeIteratedIntegrable f1) (h2 : CubeIteratedIntegrable f2) :
    CubeIteratedIntegrable (fun x y z => f1 x y z + f2 x y z) ∧
      physicalCubeIntegral (fun x y z => f1 x y z + f2 x y z) =
        physicalCubeIntegral f1 + physicalCubeIntegral f2 := by
  have hz : ∀ x y, IntervalIntegrable (fun z => f1 x y z + f2 x y z) MeasureTheory.volume 0 1 :=
    fun x y => (h1.1 x y).add (h2.1 x y)
  have hzeq : ∀ x y, (∫ z in (0 : ℝ)..1, f1 x y z + f2 x y z) =
      (∫ z in (0 : ℝ)..1, f1 x y z) + (∫ z in (0 : ℝ)..1, f2 x y z) := fun x y =>
    intervalIntegral.integral_add (h1.1 x y) (h2.1 x y)
  have hy : ∀ x, IntervalIntegrable (fun y => ∫ z in (0 : ℝ)..1, f1 x y z + f2 x y z) MeasureTheory.volume 0 1 := by
    intro x; simp_rw [hzeq]; exact (h1.2.1 x).add (h2.2.1 x)
  have hyeq : ∀ x, (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f1 x y z + f2 x y z) =
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f1 x y z) +
      (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f2 x y z) := fun x => by
    simp_rw [hzeq]; exact intervalIntegral.integral_add (h1.2.1 x) (h2.2.1 x)
  have hx : IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f1 x y z + f2 x y z)
      MeasureTheory.volume 0 1 := by
    simp_rw [hyeq]; exact h1.2.2.add h2.2.2
  refine ⟨⟨hz, hy, hx⟩, ?_⟩
  unfold physicalCubeIntegral
  simp_rw [hyeq]
  exact intervalIntegral.integral_add h1.2.2 h2.2.2

private theorem integral_z_piecewise_with_int {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {g1 g2 : ℝ → ℝ} (hg1 : Continuous g1) (hg2 : Continuous g2) :
    IntervalIntegrable (fun z => if z ≤ ε then g1 (z / ε) else g2 ((z - ε) / (1 - ε))) MeasureTheory.volume 0 1 ∧
      (∫ z in (0 : ℝ)..1, if z ≤ ε then g1 (z / ε) else g2 ((z - ε) / (1 - ε))) =
        ε * (∫ s in (0 : ℝ)..1, g1 s) + (1 - ε) * (∫ s in (0 : ℝ)..1, g2 s) := by
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have h1mε_ne : 1 - ε ≠ 0 := by linarith
  let h : ℝ → ℝ := fun z => if z ≤ ε then g1 (z / ε) else g2 ((z - ε) / (1 - ε))
  have hc1 : Continuous (fun z => g1 (z / ε)) := hg1.comp (continuous_id.div_const ε)
  have hc2 : Continuous (fun z => g2 ((z - ε) / (1 - ε))) :=
    hg2.comp ((continuous_id.sub continuous_const).div_const (1 - ε))
  have heq1 : ∀ z ∈ Set.uIoc (0 : ℝ) ε, h z = g1 (z / ε) := fun z hz => by
    rw [Set.uIoc_of_le (le_of_lt hε0)] at hz
    simp [h, hz.2]
  have heq2 : ∀ z ∈ Set.uIoc ε (1 : ℝ), h z = g2 ((z - ε) / (1 - ε)) := fun z hz => by
    rw [Set.uIoc_of_le (le_of_lt hε1)] at hz
    simp [h, not_le_of_gt hz.1]
  have hi1 : IntervalIntegrable h MeasureTheory.volume 0 ε :=
    (hc1.intervalIntegrable 0 ε).congr (fun z hz => (heq1 z hz).symm)
  have hi2 : IntervalIntegrable h MeasureTheory.volume ε 1 :=
    (hc2.intervalIntegrable ε 1).congr (fun z hz => (heq2 z hz).symm)
  refine ⟨hi1.trans hi2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hint1 : ∫ z in (0 : ℝ)..ε, h z = ε * ∫ s in (0 : ℝ)..1, g1 s := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq1)]
    have hdiv := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := ε) g1 hεne
    simpa [zero_div, div_self hεne, smul_eq_mul] using hdiv
  have hint2 : ∫ z in ε..(1 : ℝ), h z = (1 - ε) * ∫ s in (0 : ℝ)..1, g2 s := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq2)]
    have hsub := intervalIntegral.integral_comp_sub_right (a := ε) (b := (1 : ℝ))
      (fun w => g2 (w / (1 - ε))) ε
    have hdiv := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := 1 - ε) g2 h1mε_ne
    rw [hsub, sub_self, hdiv]
    simp [zero_div, div_self h1mε_ne, smul_eq_mul]
  rw [hint1, hint2]

private theorem physicalCubeIntegral_piecewise_sep_prod_with_int {ι1 ι2 : Type} [Fintype ι1] [Fintype ι2]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (c1L c1R : ι1 → ℝ) (fx1 fy1 fz1L fz1R : ι1 → ℝ → ℝ)
    (c2L c2R : ι2 → ℝ) (fx2 fy2 fz2L fz2R : ι2 → ℝ → ℝ)
    (Mx My MzL MzR : ι1 → ι2 → ℝ)
    (hcx1 : ∀ i, Continuous (fx1 i)) (hcy1 : ∀ i, Continuous (fy1 i))
    (hcz1L : ∀ i, Continuous (fz1L i)) (hcz1R : ∀ i, Continuous (fz1R i))
    (hcx2 : ∀ j, Continuous (fx2 j)) (hcy2 : ∀ j, Continuous (fy2 j))
    (hcz2L : ∀ j, Continuous (fz2L j)) (hcz2R : ∀ j, Continuous (fz2R j))
    (hMx : ∀ i j, HasUnitIntegral (fun s => fx1 i s * fx2 j s) (Mx i j))
    (hMy : ∀ i j, HasUnitIntegral (fun s => fy1 i s * fy2 j s) (My i j))
    (hMzL : ∀ i j, HasUnitIntegral (fun s => fz1L i s * fz2L j s) (MzL i j))
    (hMzR : ∀ i j, HasUnitIntegral (fun s => fz1R i s * fz2R j s) (MzR i j)) :
    let F : ℝ → ℝ → ℝ → ℝ := fun x y z =>
      if z ≤ ε then
        (∑ i : ι1, c1L i * fx1 i x * fy1 i y * fz1L i (z / ε)) *
        (∑ j : ι2, c2L j * fx2 j x * fy2 j y * fz2L j (z / ε))
      else
        (∑ i : ι1, c1R i * fx1 i x * fy1 i y * fz1R i ((z - ε) / (1 - ε))) *
        (∑ j : ι2, c2R j * fx2 j x * fy2 j y * fz2R j ((z - ε) / (1 - ε)))
    CubeIteratedIntegrable F ∧
      physicalCubeIntegral F =
        ε * (∑ i : ι1, ∑ j : ι2, c1L i * c2L j * Mx i j * My i j * MzL i j) +
        (1 - ε) * (∑ i : ι1, ∑ j : ι2, c1R i * c2R j * Mx i j * My i j * MzR i j) := by
  have hz_cell : ∀ (c1 : ι1 → ℝ) (c2 : ι2 → ℝ) (fz1 : ι1 → ℝ → ℝ) (fz2 : ι2 → ℝ → ℝ) (Mz : ι1 → ι2 → ℝ),
      (∀ i, Continuous (fz1 i)) → (∀ j, Continuous (fz2 j)) →
      (∀ i j, HasUnitIntegral (fun s => fz1 i s * fz2 j s) (Mz i j)) →
      ∀ x y : ℝ, (∫ s in (0 : ℝ)..1,
        (∑ i : ι1, c1 i * fx1 i x * fy1 i y * fz1 i s) *
        (∑ j : ι2, c2 j * fx2 j x * fy2 j y * fz2 j s)) =
      ∑ i : ι1, ∑ j : ι2, c1 i * c2 j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * Mz i j := by
    intro c1 c2 fz1 fz2 Mz h1 h2 hM x y
    have hrew : (fun s : ℝ => (∑ i : ι1, c1 i * fx1 i x * fy1 i y * fz1 i s) *
        (∑ j : ι2, c2 j * fx2 j x * fy2 j y * fz2 j s)) =
        fun s : ℝ => ∑ i : ι1, ∑ j : ι2,
          (c1 i * c2 j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y)) * (fz1 i s * fz2 j s) := by
      ext s; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul,
          integral_unit_of_hasUnitIntegral (hM i j) ((h1 i).mul (h2 j))]
      · intro j _; exact (continuous_const.mul ((h1 i).mul (h2 j))).intervalIntegrable 0 1
    · intro i _; exact (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((h1 i).mul (h2 j))).intervalIntegrable 0 1
  have hy_cell : ∀ (c1 : ι1 → ℝ) (c2 : ι2 → ℝ) (Mz : ι1 → ι2 → ℝ) (x : ℝ),
      (∫ y in (0 : ℝ)..1, ∑ i : ι1, ∑ j : ι2,
        c1 i * c2 j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * Mz i j) =
      ∑ i : ι1, ∑ j : ι2, c1 i * c2 j * (fx1 i x * fx2 j x) * My i j * Mz i j := by
    intro c1 c2 Mz x
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hpull : (fun y : ℝ => c1 i * c2 j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * Mz i j) =
            fun y : ℝ => (c1 i * c2 j * (fx1 i x * fx2 j x) * Mz i j) * (fy1 i y * fy2 j y) := by
          ext y; ring
        rw [hpull, intervalIntegral.integral_const_mul,
          integral_unit_of_hasUnitIntegral (hMy i j) ((hcy1 i).mul (hcy2 j))]
        ring
      · intro j _; exact ((continuous_const.mul ((hcy1 i).mul (hcy2 j))).mul continuous_const).intervalIntegrable 0 1
    · intro i _; exact (continuous_finsetSum _ fun j _ =>
        (continuous_const.mul ((hcy1 i).mul (hcy2 j))).mul continuous_const).intervalIntegrable 0 1
  have hx_cell : ∀ (c1 : ι1 → ℝ) (c2 : ι2 → ℝ) (Mz : ι1 → ι2 → ℝ),
      (∫ x in (0 : ℝ)..1, ∑ i : ι1, ∑ j : ι2, c1 i * c2 j * (fx1 i x * fx2 j x) * My i j * Mz i j) =
      ∑ i : ι1, ∑ j : ι2, c1 i * c2 j * Mx i j * My i j * Mz i j := by
    intro c1 c2 Mz
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hpull : (fun x : ℝ => c1 i * c2 j * (fx1 i x * fx2 j x) * My i j * Mz i j) =
            fun x : ℝ => (c1 i * c2 j * My i j * Mz i j) * (fx1 i x * fx2 j x) := by
          ext x; ring
        rw [hpull, intervalIntegral.integral_const_mul,
          integral_unit_of_hasUnitIntegral (hMx i j) ((hcx1 i).mul (hcx2 j))]
        ring
      · intro j _; exact (((continuous_const.mul ((hcx1 i).mul (hcx2 j))).mul continuous_const).mul
          continuous_const).intervalIntegrable 0 1
    · intro i _; exact (continuous_finsetSum _ fun j _ =>
        ((continuous_const.mul ((hcx1 i).mul (hcx2 j))).mul continuous_const).mul
          continuous_const).intervalIntegrable 0 1
  have hz_both : ∀ x y : ℝ,
      IntervalIntegrable (fun z =>
        if z ≤ ε then
          (∑ i : ι1, c1L i * fx1 i x * fy1 i y * fz1L i (z / ε)) *
          (∑ j : ι2, c2L j * fx2 j x * fy2 j y * fz2L j (z / ε))
        else
          (∑ i : ι1, c1R i * fx1 i x * fy1 i y * fz1R i ((z - ε) / (1 - ε))) *
          (∑ j : ι2, c2R j * fx2 j x * fy2 j y * fz2R j ((z - ε) / (1 - ε)))) MeasureTheory.volume 0 1 ∧
      (∫ z in (0 : ℝ)..1,
        if z ≤ ε then
          (∑ i : ι1, c1L i * fx1 i x * fy1 i y * fz1L i (z / ε)) *
          (∑ j : ι2, c2L j * fx2 j x * fy2 j y * fz2L j (z / ε))
        else
          (∑ i : ι1, c1R i * fx1 i x * fy1 i y * fz1R i ((z - ε) / (1 - ε))) *
          (∑ j : ι2, c2R j * fx2 j x * fy2 j y * fz2R j ((z - ε) / (1 - ε)))) =
        ε * (∑ i : ι1, ∑ j : ι2, c1L i * c2L j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * MzL i j) +
        (1 - ε) * (∑ i : ι1, ∑ j : ι2, c1R i * c2R j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * MzR i j) := by
    intro x y
    have hg1 : Continuous (fun s : ℝ =>
        (∑ i : ι1, c1L i * fx1 i x * fy1 i y * fz1L i s) *
        (∑ j : ι2, c2L j * fx2 j x * fy2 j y * fz2L j s)) :=
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hcz1L i)).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (hcz2L j))
    have hg2 : Continuous (fun s : ℝ =>
        (∑ i : ι1, c1R i * fx1 i x * fy1 i y * fz1R i s) *
        (∑ j : ι2, c2R j * fx2 j x * fy2 j y * fz2R j s)) :=
      (continuous_finsetSum _ fun i _ => continuous_const.mul (hcz1R i)).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (hcz2R j))
    have hp := integral_z_piecewise_with_int hε0 hε1 hg1 hg2
    refine ⟨hp.1, ?_⟩
    rw [hp.2, hz_cell c1L c2L fz1L fz2L MzL hcz1L hcz2L hMzL x y,
      hz_cell c1R c2R fz1R fz2R MzR hcz1R hcz2R hMzR x y]
  have hcy_term : ∀ (c1 : ι1 → ℝ) (c2 : ι2 → ℝ) (Mz : ι1 → ι2 → ℝ) (x : ℝ),
      Continuous (fun y : ℝ => ∑ i : ι1, ∑ j : ι2,
        c1 i * c2 j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * Mz i j) := fun c1 c2 Mz x =>
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((hcy1 i).mul (hcy2 j))).mul continuous_const
  have hcx_term : ∀ (c1 : ι1 → ℝ) (c2 : ι2 → ℝ) (Mz : ι1 → ι2 → ℝ),
      Continuous (fun x : ℝ => ∑ i : ι1, ∑ j : ι2,
        c1 i * c2 j * (fx1 i x * fx2 j x) * My i j * Mz i j) := fun c1 c2 Mz =>
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_const.mul ((hcx1 i).mul (hcx2 j))).mul continuous_const).mul continuous_const
  have hy_eval : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1,
        ε * (∑ i : ι1, ∑ j : ι2, c1L i * c2L j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * MzL i j) +
        (1 - ε) * (∑ i : ι1, ∑ j : ι2, c1R i * c2R j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * MzR i j)) =
      ε * (∑ i : ι1, ∑ j : ι2, c1L i * c2L j * (fx1 i x * fx2 j x) * My i j * MzL i j) +
      (1 - ε) * (∑ i : ι1, ∑ j : ι2, c1R i * c2R j * (fx1 i x * fx2 j x) * My i j * MzR i j) := by
    intro x
    have hiL : IntervalIntegrable (fun y : ℝ =>
        ε * ∑ i : ι1, ∑ j : ι2, c1L i * c2L j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * MzL i j)
        MeasureTheory.volume 0 1 := (continuous_const.mul (hcy_term c1L c2L MzL x)).intervalIntegrable 0 1
    have hiR : IntervalIntegrable (fun y : ℝ =>
        (1 - ε) * ∑ i : ι1, ∑ j : ι2, c1R i * c2R j * (fx1 i x * fx2 j x) * (fy1 i y * fy2 j y) * MzR i j)
        MeasureTheory.volume 0 1 := (continuous_const.mul (hcy_term c1R c2R MzR x)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hiL hiR,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hy_cell c1L c2L MzL x, hy_cell c1R c2R MzR x]
  refine ⟨⟨fun x y => (hz_both x y).1, fun x => ?_, ?_⟩, ?_⟩
  · simp_rw [fun y => (hz_both x y).2]
    exact ((continuous_const.mul (hcy_term c1L c2L MzL x)).add
      (continuous_const.mul (hcy_term c1R c2R MzR x))).intervalIntegrable 0 1
  · simp_rw [fun x y => (hz_both x y).2, hy_eval]
    exact ((continuous_const.mul (hcx_term c1L c2L MzL)).add
      (continuous_const.mul (hcx_term c1R c2R MzR))).intervalIntegrable 0 1
  · unfold physicalCubeIntegral
    simp_rw [fun x y => (hz_both x y).2, hy_eval]
    have hiL : IntervalIntegrable (fun x : ℝ =>
        ε * ∑ i : ι1, ∑ j : ι2, c1L i * c2L j * (fx1 i x * fx2 j x) * My i j * MzL i j)
        MeasureTheory.volume 0 1 := (continuous_const.mul (hcx_term c1L c2L MzL)).intervalIntegrable 0 1
    have hiR : IntervalIntegrable (fun x : ℝ =>
        (1 - ε) * ∑ i : ι1, ∑ j : ι2, c1R i * c2R j * (fx1 i x * fx2 j x) * My i j * MzR i j)
        MeasureTheory.volume 0 1 := (continuous_const.mul (hcx_term c1R c2R MzR)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hiL hiR,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hx_cell c1L c2L MzL, hx_cell c1R c2R MzR]

/-- **Physical `L^2(Ω)` Inner Product Transfer Theorem**:
The exact 3D Lebesgue cube integral `∫_Ω q(x, y, z) p(x, y, z) dx dy dz` of the reconstructed
piecewise-`Q_2` pressure fields equals `twoCellL2Inner ε q p`. -/
theorem twoCellL2Inner_eq_physicalCubeIntegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (q p : TwoCellQ2) :
    physicalCubeIntegral (fun x y z => q.evalField ε x y z * p.evalField ε x y z) =
      twoCellL2Inner ε q p := by
  have h1d := conforming_fem_1d_basis_integrals
  have hpw : (fun x y z => q.evalField ε x y z * p.evalField ε x y z) =
      (fun x y z => if z ≤ ε then
        (∑ α : Fin 3 × Fin 3 × Fin 3, q.q1 α.1 α.2.1 α.2.2 * thinLayerL α.1 x * thinLayerL α.2.1 y * thinLayerL α.2.2 (z / ε)) *
        (∑ β : Fin 3 × Fin 3 × Fin 3, p.q1 β.1 β.2.1 β.2.2 * thinLayerL β.1 x * thinLayerL β.2.1 y * thinLayerL β.2.2 (z / ε))
      else
        (∑ α : Fin 3 × Fin 3 × Fin 3, q.q2 α.1 α.2.1 α.2.2 * thinLayerL α.1 x * thinLayerL α.2.1 y * thinLayerL α.2.2 ((z - ε) / (1 - ε))) *
        (∑ β : Fin 3 × Fin 3 × Fin 3, p.q2 β.1 β.2.1 β.2.2 * thinLayerL β.1 x * thinLayerL β.2.1 y * thinLayerL β.2.2 ((z - ε) / (1 - ε)))) := by
    ext x y z
    unfold TwoCellQ2.evalField TwoCellQ2.evalCell1 TwoCellQ2.evalCell2
    split_ifs <;> simp [Fintype.sum_prod_type]
  rw [hpw, (physicalCubeIntegral_piecewise_sep_prod_with_int hε0 hε1
      (fun α : Fin 3 × Fin 3 × Fin 3 => q.q1 α.1 α.2.1 α.2.2)
      (fun α : Fin 3 × Fin 3 × Fin 3 => q.q2 α.1 α.2.1 α.2.2)
      (fun α => thinLayerL α.1) (fun α => thinLayerL α.2.1) (fun α => thinLayerL α.2.2) (fun α => thinLayerL α.2.2)
      (fun β : Fin 3 × Fin 3 × Fin 3 => p.q1 β.1 β.2.1 β.2.2)
      (fun β : Fin 3 × Fin 3 × Fin 3 => p.q2 β.1 β.2.1 β.2.2)
      (fun β => thinLayerL β.1) (fun β => thinLayerL β.2.1) (fun β => thinLayerL β.2.2) (fun β => thinLayerL β.2.2)
      (fun α β => thinLayerQ1 α.1 β.1) (fun α β => thinLayerQ1 α.2.1 β.2.1)
      (fun α β => thinLayerQ1 α.2.2 β.2.2) (fun α β => thinLayerQ1 α.2.2 β.2.2)
      (fun α => thinLayerL_cont α.1) (fun α => thinLayerL_cont α.2.1)
      (fun α => thinLayerL_cont α.2.2) (fun α => thinLayerL_cont α.2.2)
      (fun β => thinLayerL_cont β.1) (fun β => thinLayerL_cont β.2.1)
      (fun β => thinLayerL_cont β.2.2) (fun β => thinLayerL_cont β.2.2)
      (fun α β => h1d.2.2.1 α.1 β.1) (fun α β => h1d.2.2.1 α.2.1 β.2.1)
      (fun α β => h1d.2.2.1 α.2.2 β.2.2) (fun α β => h1d.2.2.1 α.2.2 β.2.2)).2]
  have hQoff : ∀ i j : Fin 3, j ≠ i → thinLayerQ1 i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [thinLayerQ1]
  have hcollapse : ∀ f g : Fin 3 → Fin 3 → Fin 3 → ℝ,
      (∑ α : Fin 3 × Fin 3 × Fin 3, ∑ β : Fin 3 × Fin 3 × Fin 3,
        f α.1 α.2.1 α.2.2 * g β.1 β.2.1 β.2.2 * thinLayerQ1 α.1 β.1 * thinLayerQ1 α.2.1 β.2.1 * thinLayerQ1 α.2.2 β.2.2) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        thinLayerQ1 i i * thinLayerQ1 j j * thinLayerQ1 k k * f i j k * g i j k := by
    intro f g
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          rw [hQoff i i' hi']; ring) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun _ _ => by
          rw [hQoff j j' hj']; ring) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single k (fun k' _ hk' => by
          rw [hQoff k k' hk']; ring) (fun h => absurd (Finset.mem_univ _) h)]
    ring
  unfold twoCellL2Inner
  rw [hcollapse q.q1 p.q1, hcollapse q.q2 p.q2]

/-- **Physical Divergence Pairing Transfer Theorem**:
The exact 3D Lebesgue cube integral `∫_Ω (div u)(x, y, z) p(x, y, z) dx dy dz` of the reconstructed
conforming velocity field `u` and piecewise-`Q_2` pressure `p` equals `conformingDivB ε u p`. -/
theorem conformingDivB_eq_physicalCubeIntegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (u : ConformingTwoCellQ4) (p : TwoCellQ2) :
    physicalCubeIntegral (fun x y z => u.evalDiv ε x y z * p.evalField ε x y z) =
      conformingDivB ε u p := by
  have h1d := conforming_fem_1d_basis_integrals
  have hzc := conforming_fem_z_cell_integrals
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have h1mε_ne : 1 - ε ≠ 0 := by linarith
  have hcomm : ∀ (f g : ℝ → ℝ) (v : ℝ), HasUnitIntegral (fun s => f s * g s) v →
      HasUnitIntegral (fun s => g s * f s) v := fun f g v ⟨F, hF, hFv⟩ =>
    ⟨F, fun s => (hF s).congr_deriv (mul_comm (f s) (g s)), hFv⟩
  have hcomp_eval :
      ∀ (uL uR : Fin 3 → Fin 3 → Fin 4 → ℝ) (sL sR : ℝ)
        (fx fy : Fin 3 → ℝ → ℝ) (gzL gzR : Fin 4 → ℝ → ℝ)
        (Ax Ay : Matrix (Fin 3) (Fin 3) ℝ) (AzL AzR : Matrix (Fin 3) (Fin 4) ℝ),
        (∀ a, Continuous (fx a)) → (∀ b, Continuous (fy b)) →
        (∀ r, Continuous (gzL r)) → (∀ r, Continuous (gzR r)) →
        (∀ i a, HasUnitIntegral (fun s => thinLayerL i s * fx a s) (Ax i a)) →
        (∀ j b, HasUnitIntegral (fun s => thinLayerL j s * fy b s) (Ay j b)) →
        (∀ k r, HasUnitIntegral (fun s => thinLayerL k s * gzL r s) (AzL k r)) →
        (∀ k r, HasUnitIntegral (fun s => thinLayerL k s * gzR r s) (AzR k r)) →
        let F : ℝ → ℝ → ℝ → ℝ := fun x y z =>
          (if z ≤ ε then sL * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uL a b r * fx a x * fy b y * gzL r (z / ε)
           else sR * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uR a b r * fx a x * fy b y * gzR r ((z - ε) / (1 - ε))) *
          p.evalField ε x y z
        CubeIteratedIntegrable F ∧
          physicalCubeIntegral F =
            ε * sL * thinLayerDivComp Ax Ay AzL uL p.q1 + (1 - ε) * sR * thinLayerDivComp Ax Ay AzR uR p.q2 := by
    intro uL uR sL sR fx fy gzL gzR Ax Ay AzL AzR hfx hfy hgzL hgzR hAx hAy hAzL hAzR
    have hpw : (fun x y z =>
          (if z ≤ ε then sL * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uL a b r * fx a x * fy b y * gzL r (z / ε)
           else sR * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uR a b r * fx a x * fy b y * gzR r ((z - ε) / (1 - ε))) *
          p.evalField ε x y z) =
        (fun x y z => if z ≤ ε then
          (∑ α : Fin 3 × Fin 3 × Fin 4, (sL * uL α.1 α.2.1 α.2.2) * fx α.1 x * fy α.2.1 y * gzL α.2.2 (z / ε)) *
          (∑ β : Fin 3 × Fin 3 × Fin 3, p.q1 β.1 β.2.1 β.2.2 * thinLayerL β.1 x * thinLayerL β.2.1 y * thinLayerL β.2.2 (z / ε))
        else
          (∑ α : Fin 3 × Fin 3 × Fin 4, (sR * uR α.1 α.2.1 α.2.2) * fx α.1 x * fy α.2.1 y * gzR α.2.2 ((z - ε) / (1 - ε))) *
          (∑ β : Fin 3 × Fin 3 × Fin 3, p.q2 β.1 β.2.1 β.2.2 * thinLayerL β.1 x * thinLayerL β.2.1 y * thinLayerL β.2.2 ((z - ε) / (1 - ε)))) := by
      ext x y z
      unfold TwoCellQ2.evalField TwoCellQ2.evalCell1 TwoCellQ2.evalCell2
      split_ifs
      · congr 1
        · simp only [Fintype.sum_prod_type, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        · simp only [Fintype.sum_prod_type]
      · congr 1
        · simp only [Fintype.sum_prod_type, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
        · simp only [Fintype.sum_prod_type]
    have hmain := physicalCubeIntegral_piecewise_sep_prod_with_int hε0 hε1
        (fun α : Fin 3 × Fin 3 × Fin 4 => sL * uL α.1 α.2.1 α.2.2)
        (fun α : Fin 3 × Fin 3 × Fin 4 => sR * uR α.1 α.2.1 α.2.2)
        (fun α => fx α.1) (fun α => fy α.2.1) (fun α => gzL α.2.2) (fun α => gzR α.2.2)
        (fun β : Fin 3 × Fin 3 × Fin 3 => p.q1 β.1 β.2.1 β.2.2)
        (fun β : Fin 3 × Fin 3 × Fin 3 => p.q2 β.1 β.2.1 β.2.2)
        (fun β => thinLayerL β.1) (fun β => thinLayerL β.2.1) (fun β => thinLayerL β.2.2) (fun β => thinLayerL β.2.2)
        (fun α β => Ax β.1 α.1) (fun α β => Ay β.2.1 α.2.1)
        (fun α β => AzL β.2.2 α.2.2) (fun α β => AzR β.2.2 α.2.2)
        (fun α => hfx α.1) (fun α => hfy α.2.1) (fun α => hgzL α.2.2) (fun α => hgzR α.2.2)
        (fun β => thinLayerL_cont β.1) (fun β => thinLayerL_cont β.2.1)
        (fun β => thinLayerL_cont β.2.2) (fun β => thinLayerL_cont β.2.2)
        (fun α β => hcomm _ _ _ (hAx β.1 α.1)) (fun α β => hcomm _ _ _ (hAy β.2.1 α.2.1))
        (fun α β => hcomm _ _ _ (hAzL β.2.2 α.2.2)) (fun α β => hcomm _ _ _ (hAzR β.2.2 α.2.2))
    refine ⟨by rw [hpw]; exact hmain.1, ?_⟩
    rw [hpw, hmain.2]
    have hreord : ∀ (sc : ℝ) (u0 : Fin 3 → Fin 3 → Fin 4 → ℝ) (Az : Matrix (Fin 3) (Fin 4) ℝ)
        (q0 : Fin 3 → Fin 3 → Fin 3 → ℝ),
        (∑ α : Fin 3 × Fin 3 × Fin 4, ∑ β : Fin 3 × Fin 3 × Fin 3,
          (sc * u0 α.1 α.2.1 α.2.2) * q0 β.1 β.2.1 β.2.2 * Ax β.1 α.1 * Ay β.2.1 α.2.1 * Az β.2.2 α.2.2) =
        sc * thinLayerDivComp Ax Ay Az u0 q0 := by
      intro sc u0 Az q0
      rw [Finset.sum_comm]
      unfold thinLayerDivComp
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hreord sL uL AzL p.q1, hreord sR uR AzR p.q2]; ring
  have hc0 := hcomp_eval (u.cell1 0) (u.cell2 0) 1 1 thinLayerB' thinLayerB thinLayerPhiL thinLayerPhiR
    thinLayerD1Full thinLayerG1 thinLayerG4L thinLayerG4R thinLayerB'_cont thinLayerB_cont thinLayerPhiL_cont thinLayerPhiR_cont
    hzc.2.2.2.2.2.2.2.2.2 h1d.2.2.2.1 hzc.2.2.2.2.2.1 hzc.2.2.2.2.2.2.1
  have hc1 := hcomp_eval (u.cell1 1) (u.cell2 1) 1 1 thinLayerB thinLayerB' thinLayerPhiL thinLayerPhiR
    thinLayerG1 thinLayerD1Full thinLayerG4L thinLayerG4R thinLayerB_cont thinLayerB'_cont thinLayerPhiL_cont thinLayerPhiR_cont
    h1d.2.2.2.1 hzc.2.2.2.2.2.2.2.2.2 hzc.2.2.2.2.2.1 hzc.2.2.2.2.2.2.1
  have hc2 := hcomp_eval (u.cell1 2) (u.cell2 2) (1 / ε) (1 / (1 - ε)) thinLayerB thinLayerB thinLayerPhiL' thinLayerPhiR'
    thinLayerG1 thinLayerG1 thinLayerD4L thinLayerD4R thinLayerB_cont thinLayerB_cont thinLayerPhiL'_cont thinLayerPhiR'_cont
    h1d.2.2.2.1 h1d.2.2.2.1 hzc.2.2.2.2.2.2.2.1 hzc.2.2.2.2.2.2.2.2.1
  have hadd01 := cubeIteratedIntegrable_add hc0.1 hc1.1
  have hadd012 := cubeIteratedIntegrable_add hadd01.1 hc2.1
  have hrew : (fun x y z => u.evalDiv ε x y z * p.evalField ε x y z) =
      (fun x y z =>
        (((if z ≤ ε then (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 0 a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)
           else (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 0 a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) *
          p.evalField ε x y z) +
         ((if z ≤ ε then (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 1 a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)
           else (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 1 a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) *
          p.evalField ε x y z)) +
        ((if z ≤ ε then (1 / ε) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 2 a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL' r (z / ε)
          else (1 / (1 - ε)) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 2 a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR' r ((z - ε) / (1 - ε))) *
         p.evalField ε x y z)) := by
    ext x y z
    unfold ConformingTwoCellQ4.evalDiv ConformingTwoCellQ4.evalDx ConformingTwoCellQ4.evalDy
      ConformingTwoCellQ4.evalDz
    split_ifs <;> ring
  rw [hrew, hadd012.2, hadd01.2, hc0.2, hc1.2, hc2.2]
  unfold conformingDivB
  have h1 : ε * (1 / ε) = 1 := mul_one_div_cancel hεne
  have h2 : (1 - ε) * (1 / (1 - ε)) = 1 := mul_one_div_cancel h1mε_ne
  rw [h1, h2]; ring

/-- **Physical `H^1(Ω)` Gradient Energy Transfer Theorem**:
The exact 3D Lebesgue cube integral `∫_Ω |∇ u(x, y, z)|_F^2 dx dy dz` of the reconstructed
conforming velocity field `u` equals `conformingH1Inner ε u u`. -/
theorem conformingH1Inner_eq_physicalCubeIntegral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (u : ConformingTwoCellQ4) :
    physicalCubeIntegral (fun x y z => u.evalGradSq ε x y z) = conformingH1Inner ε u u := by
  have h1d := conforming_fem_1d_basis_integrals
  have hzc := conforming_fem_z_cell_integrals
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have h1mε_ne : 1 - ε ≠ 0 := by linarith
  have hsq_eval :
      ∀ (uL uR : Fin 3 → Fin 3 → Fin 4 → ℝ) (sL sR : ℝ)
        (fx fy : Fin 3 → ℝ → ℝ) (gzL gzR : Fin 4 → ℝ → ℝ)
        (Ax Ay : Matrix (Fin 3) (Fin 3) ℝ) (AzL AzR : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ a, Continuous (fx a)) → (∀ b, Continuous (fy b)) →
        (∀ r, Continuous (gzL r)) → (∀ r, Continuous (gzR r)) →
        (∀ a1 a2, HasUnitIntegral (fun s => fx a1 s * fx a2 s) (Ax a1 a2)) →
        (∀ b1 b2, HasUnitIntegral (fun s => fy b1 s * fy b2 s) (Ay b1 b2)) →
        (∀ r1 r2, HasUnitIntegral (fun s => gzL r1 s * gzL r2 s) (AzL r1 r2)) →
        (∀ r1 r2, HasUnitIntegral (fun s => gzR r1 s * gzR r2 s) (AzR r1 r2)) →
        let F : ℝ → ℝ → ℝ → ℝ := fun x y z =>
          (if z ≤ ε then sL * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uL a b r * fx a x * fy b y * gzL r (z / ε)
           else sR * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uR a b r * fx a x * fy b y * gzR r ((z - ε) / (1 - ε))) ^ 2
        CubeIteratedIntegrable F ∧
          physicalCubeIntegral F =
            ε * sL ^ 2 * thinLayerBil34 Ax Ay AzL uL uL + (1 - ε) * sR ^ 2 * thinLayerBil34 Ax Ay AzR uR uR := by
    intro uL uR sL sR fx fy gzL gzR Ax Ay AzL AzR hfx hfy hgzL hgzR hAx hAy hAzL hAzR
    have hpw : (fun x y z =>
          (if z ≤ ε then sL * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uL a b r * fx a x * fy b y * gzL r (z / ε)
           else sR * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, uR a b r * fx a x * fy b y * gzR r ((z - ε) / (1 - ε))) ^ 2) =
        (fun x y z => if z ≤ ε then
          (∑ α : Fin 3 × Fin 3 × Fin 4, (sL * uL α.1 α.2.1 α.2.2) * fx α.1 x * fy α.2.1 y * gzL α.2.2 (z / ε)) *
          (∑ β : Fin 3 × Fin 3 × Fin 4, (sL * uL β.1 β.2.1 β.2.2) * fx β.1 x * fy β.2.1 y * gzL β.2.2 (z / ε))
        else
          (∑ α : Fin 3 × Fin 3 × Fin 4, (sR * uR α.1 α.2.1 α.2.2) * fx α.1 x * fy α.2.1 y * gzR α.2.2 ((z - ε) / (1 - ε))) *
          (∑ β : Fin 3 × Fin 3 × Fin 4, (sR * uR β.1 β.2.1 β.2.2) * fx β.1 x * fy β.2.1 y * gzR β.2.2 ((z - ε) / (1 - ε)))) := by
      ext x y z
      split_ifs <;>
        (rw [sq]; congr 1 <;>
         (simp only [Fintype.sum_prod_type, Finset.mul_sum];
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring))
    have hmain := physicalCubeIntegral_piecewise_sep_prod_with_int hε0 hε1
        (fun α : Fin 3 × Fin 3 × Fin 4 => sL * uL α.1 α.2.1 α.2.2)
        (fun α : Fin 3 × Fin 3 × Fin 4 => sR * uR α.1 α.2.1 α.2.2)
        (fun α => fx α.1) (fun α => fy α.2.1) (fun α => gzL α.2.2) (fun α => gzR α.2.2)
        (fun β : Fin 3 × Fin 3 × Fin 4 => sL * uL β.1 β.2.1 β.2.2)
        (fun β : Fin 3 × Fin 3 × Fin 4 => sR * uR β.1 β.2.1 β.2.2)
        (fun β => fx β.1) (fun β => fy β.2.1) (fun β => gzL β.2.2) (fun β => gzR β.2.2)
        (fun α β => Ax α.1 β.1) (fun α β => Ay α.2.1 β.2.1)
        (fun α β => AzL α.2.2 β.2.2) (fun α β => AzR α.2.2 β.2.2)
        (fun α => hfx α.1) (fun α => hfy α.2.1) (fun α => hgzL α.2.2) (fun α => hgzR α.2.2)
        (fun β => hfx β.1) (fun β => hfy β.2.1) (fun β => hgzL β.2.2) (fun β => hgzR β.2.2)
        (fun α β => hAx α.1 β.1) (fun α β => hAy α.2.1 β.2.1)
        (fun α β => hAzL α.2.2 β.2.2) (fun α β => hAzR α.2.2 β.2.2)
    refine ⟨by rw [hpw]; exact hmain.1, ?_⟩
    rw [hpw, hmain.2]
    have hreord : ∀ (sc : ℝ) (u0 : Fin 3 → Fin 3 → Fin 4 → ℝ) (Az : Matrix (Fin 4) (Fin 4) ℝ),
        (∑ α : Fin 3 × Fin 3 × Fin 4, ∑ β : Fin 3 × Fin 3 × Fin 4,
          (sc * u0 α.1 α.2.1 α.2.2) * (sc * u0 β.1 β.2.1 β.2.2) * Ax α.1 β.1 * Ay α.2.1 β.2.1 * Az α.2.2 β.2.2) =
        sc ^ 2 * thinLayerBil34 Ax Ay Az u0 u0 := by
      intro sc u0 Az
      unfold thinLayerBil34
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      calc (∑ a1, ∑ b1, ∑ r1, ∑ a2, ∑ b2, ∑ r2,
              sc * u0 a1 b1 r1 * (sc * u0 a2 b2 r2) * Ax a1 a2 * Ay b1 b2 * Az r1 r2)
          = ∑ a1, ∑ b1, ∑ a2, ∑ r1, ∑ b2, ∑ r2,
              sc * u0 a1 b1 r1 * (sc * u0 a2 b2 r2) * Ax a1 a2 * Ay b1 b2 * Az r1 r2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1, ∑ a2, ∑ b1, ∑ r1, ∑ b2, ∑ r2,
              sc * u0 a1 b1 r1 * (sc * u0 a2 b2 r2) * Ax a1 a2 * Ay b1 b2 * Az r1 r2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a1, ∑ a2, ∑ b1, ∑ b2, ∑ r1, ∑ r2,
              sc * u0 a1 b1 r1 * (sc * u0 a2 b2 r2) * Ax a1 a2 * Ay b1 b2 * Az r1 r2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hreord sL uL AzL, hreord sR uR AzR]; ring
  have hcomp_grad : ∀ m : Fin 3,
      CubeIteratedIntegrable (fun x y z => (u.evalDx ε m x y z) ^ 2 + (u.evalDy ε m x y z) ^ 2 + (u.evalDz ε m x y z) ^ 2) ∧
      physicalCubeIntegral (fun x y z => (u.evalDx ε m x y z) ^ 2 + (u.evalDy ε m x y z) ^ 2 + (u.evalDz ε m x y z) ^ 2) =
        ε * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4L (u.cell1 m) (u.cell1 m) +
             thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4L (u.cell1 m) (u.cell1 m)) +
        (1 / ε) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4 (u.cell1 m) (u.cell1 m) +
        (1 - ε) * (thinLayerBil34 thinLayerK1 thinLayerM1 thinLayerM4R (u.cell2 m) (u.cell2 m) +
                   thinLayerBil34 thinLayerM1 thinLayerK1 thinLayerM4R (u.cell2 m) (u.cell2 m)) +
        (1 / (1 - ε)) * thinLayerBil34 thinLayerM1 thinLayerM1 thinLayerK4 (u.cell2 m) (u.cell2 m) := by
    intro m
    have hcx := hsq_eval (u.cell1 m) (u.cell2 m) 1 1 thinLayerB' thinLayerB thinLayerPhiL thinLayerPhiR
      thinLayerK1 thinLayerM1 thinLayerM4L thinLayerM4R thinLayerB'_cont thinLayerB_cont thinLayerPhiL_cont thinLayerPhiR_cont
      h1d.2.2.2.2.2.1 h1d.2.2.2.2.1 hzc.2.1 hzc.2.2.1
    have hcy := hsq_eval (u.cell1 m) (u.cell2 m) 1 1 thinLayerB thinLayerB' thinLayerPhiL thinLayerPhiR
      thinLayerM1 thinLayerK1 thinLayerM4L thinLayerM4R thinLayerB_cont thinLayerB'_cont thinLayerPhiL_cont thinLayerPhiR_cont
      h1d.2.2.2.2.1 h1d.2.2.2.2.2.1 hzc.2.1 hzc.2.2.1
    have hcz := hsq_eval (u.cell1 m) (u.cell2 m) (1 / ε) (1 / (1 - ε)) thinLayerB thinLayerB thinLayerPhiL' thinLayerPhiR'
      thinLayerM1 thinLayerM1 thinLayerK4 thinLayerK4 thinLayerB_cont thinLayerB_cont thinLayerPhiL'_cont thinLayerPhiR'_cont
      h1d.2.2.2.2.1 h1d.2.2.2.2.1 hzc.2.2.2.1 hzc.2.2.2.2.1
    have hxy := cubeIteratedIntegrable_add hcx.1 hcy.1
    have hxyz := cubeIteratedIntegrable_add hxy.1 hcz.1
    have hrew : (fun x y z => (u.evalDx ε m x y z) ^ 2 + (u.evalDy ε m x y z) ^ 2 + (u.evalDz ε m x y z) ^ 2) =
        (fun x y z =>
          ((if z ≤ ε then (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)
            else (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) ^ 2 +
           (if z ≤ ε then (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)
            else (1 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) ^ 2) +
          (if z ≤ ε then (1 / ε) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL' r (z / ε)
           else (1 / (1 - ε)) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR' r ((z - ε) / (1 - ε))) ^ 2) := by
      ext x y z
      unfold ConformingTwoCellQ4.evalDx ConformingTwoCellQ4.evalDy ConformingTwoCellQ4.evalDz
      split_ifs <;> ring
    refine ⟨by rw [hrew]; exact hxyz.1, ?_⟩
    rw [hrew, hxyz.2, hxy.2, hcx.2, hcy.2, hcz.2]
    have h1 : ε * (1 / ε) ^ 2 = 1 / ε := by field_simp [hεne]
    have h2 : (1 - ε) * (1 / (1 - ε)) ^ 2 = 1 / (1 - ε) := by field_simp [h1mε_ne]
    rw [h1, h2]; ring
  unfold ConformingTwoCellQ4.evalGradSq conformingH1Inner
  simp_rw [Fin.sum_univ_three]
  have hc0 := hcomp_grad 0
  have hc1 := hcomp_grad 1
  have hc2 := hcomp_grad 2
  have h01 := cubeIteratedIntegrable_add hc0.1 hc1.1
  have h012 := cubeIteratedIntegrable_add h01.1 hc2.1
  rw [h012.2, h01.2, hc0.2, hc1.2, hc2.2]

/-- Smooth (`C^1(ℝ^3)`) scalar test function packaged with its continuous first partial derivatives
(with NO compact-support requirement, so integration-by-parts identities without boundary terms
directly witness zero-trace Sobolev `H_0^1(Ω)` membership). -/
structure C1TestFunction3D where
  val : ℝ → ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ → ℝ
  dy : ℝ → ℝ → ℝ → ℝ
  dz : ℝ → ℝ → ℝ → ℝ
  cont_val : Continuous (fun pt : ℝ × ℝ × ℝ => val pt.1 pt.2.1 pt.2.2)
  cont_dx : Continuous (fun pt : ℝ × ℝ × ℝ => dx pt.1 pt.2.1 pt.2.2)
  cont_dy : Continuous (fun pt : ℝ × ℝ × ℝ => dy pt.1 pt.2.1 pt.2.2)
  cont_dz : Continuous (fun pt : ℝ × ℝ × ℝ => dz pt.1 pt.2.1 pt.2.2)
  hasDeriv_x : ∀ x y z, HasDerivAt (fun x' => val x' y z) (dx x y z) x
  hasDeriv_y : ∀ x y z, HasDerivAt (fun y' => val x y' z) (dy x y z) y
  hasDeriv_z : ∀ x y z, HasDerivAt (fun z' => val x y z') (dz x y z) z

private theorem intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [MeasureTheory.Measure.prod_restrict]
  have hint : MeasureTheory.IntegrableOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private theorem continuous_param_int_z {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun pt : ℝ × ℝ × ℝ => g pt.1 pt.2.1 pt.2.2)) (c d : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ z in c..d, g p.1 p.2 z) := by
  have hunc : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (z : ℝ) => g p.1 p.2 z)) := by
    exact hg.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc c d

private theorem continuous_param_int_y {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun pt : ℝ × ℝ × ℝ => g pt.1 pt.2.1 pt.2.2)) (c d : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ y in c..d, g p.1 y p.2) := by
  have hunc : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (y : ℝ) => g p.1 y p.2)) := by
    exact hg.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc c d

private theorem continuous_param_int_x {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun pt : ℝ × ℝ × ℝ => g pt.1 pt.2.1 pt.2.2)) (c d : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ x in c..d, g x p.1 p.2) := by
  have hunc : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (x : ℝ) => g x p.1 p.2)) := by
    exact hg.comp (continuous_snd.prodMk
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hunc c d

private theorem physicalCubeIntegral_split_z {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {g1 g2 : ℝ → ℝ → ℝ → ℝ}
    (hg1 : Continuous (fun pt : ℝ × ℝ × ℝ => g1 pt.1 pt.2.1 pt.2.2))
    (hg2 : Continuous (fun pt : ℝ × ℝ × ℝ => g2 pt.1 pt.2.1 pt.2.2)) :
    let F : ℝ → ℝ → ℝ → ℝ := fun x y z => if z ≤ ε then g1 x y z else g2 x y z
    CubeIteratedIntegrable F ∧
      physicalCubeIntegral F =
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..ε, g1 x y z) +
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in ε..(1 : ℝ), g2 x y z) := by
  have hz_both : ∀ x y : ℝ,
      IntervalIntegrable (fun z => if z ≤ ε then g1 x y z else g2 x y z) MeasureTheory.volume 0 1 ∧
      (∫ z in (0 : ℝ)..1, if z ≤ ε then g1 x y z else g2 x y z) =
        (∫ z in (0 : ℝ)..ε, g1 x y z) + (∫ z in ε..(1 : ℝ), g2 x y z) := by
    intro x y
    have hc1 : Continuous (fun z => g1 x y z) :=
      hg1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun z => g2 x y z) :=
      hg2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have heq1 : ∀ z ∈ Set.uIoc (0 : ℝ) ε, (if z ≤ ε then g1 x y z else g2 x y z) = g1 x y z := fun z hz => by
      rw [Set.uIoc_of_le (le_of_lt hε0)] at hz; simp [hz.2]
    have heq2 : ∀ z ∈ Set.uIoc ε (1 : ℝ), (if z ≤ ε then g1 x y z else g2 x y z) = g2 x y z := fun z hz => by
      rw [Set.uIoc_of_le (le_of_lt hε1)] at hz; simp [not_le_of_gt hz.1]
    have hi1 : IntervalIntegrable (fun z => if z ≤ ε then g1 x y z else g2 x y z) MeasureTheory.volume 0 ε :=
      (hc1.intervalIntegrable 0 ε).congr fun z hz => (heq1 z hz).symm
    have hi2 : IntervalIntegrable (fun z => if z ≤ ε then g1 x y z else g2 x y z) MeasureTheory.volume ε 1 :=
      (hc2.intervalIntegrable ε 1).congr fun z hz => (heq2 z hz).symm
    refine ⟨hi1.trans hi2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq1),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq2)]
  have hc1_xy : Continuous (fun p : ℝ × ℝ => ∫ z in (0 : ℝ)..ε, g1 p.1 p.2 z) :=
    continuous_param_int_z hg1 0 ε
  have hc2_xy : Continuous (fun p : ℝ × ℝ => ∫ z in ε..(1 : ℝ), g2 p.1 p.2 z) :=
    continuous_param_int_z hg2 ε 1
  have hc1_x : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..ε, g1 x y z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1_xy 0 1
  have hc2_x : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, ∫ z in ε..(1 : ℝ), g2 x y z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2_xy 0 1
  have hy_split : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, (∫ z in (0 : ℝ)..ε, g1 x y z) + (∫ z in ε..(1 : ℝ), g2 x y z)) =
        (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..ε, g1 x y z) +
        (∫ y in (0 : ℝ)..1, ∫ z in ε..(1 : ℝ), g2 x y z) := fun x => by
    have h1y : Continuous (fun y : ℝ => ∫ z in (0 : ℝ)..ε, g1 x y z) :=
      hc1_xy.comp (continuous_const.prodMk continuous_id)
    have h2y : Continuous (fun y : ℝ => ∫ z in ε..(1 : ℝ), g2 x y z) :=
      hc2_xy.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add (h1y.intervalIntegrable 0 1) (h2y.intervalIntegrable 0 1)
  refine ⟨⟨fun x y => (hz_both x y).1, fun x => ?_, ?_⟩, ?_⟩
  · simp_rw [fun y => (hz_both x y).2]
    have h1y : Continuous (fun y : ℝ => ∫ z in (0 : ℝ)..ε, g1 x y z) :=
      hc1_xy.comp (continuous_const.prodMk continuous_id)
    have h2y : Continuous (fun y : ℝ => ∫ z in ε..(1 : ℝ), g2 x y z) :=
      hc2_xy.comp (continuous_const.prodMk continuous_id)
    exact (h1y.add h2y).intervalIntegrable 0 1
  · simp_rw [fun x y => (hz_both x y).2, hy_split]
    exact (hc1_x.add hc2_x).intervalIntegrable 0 1
  · unfold physicalCubeIntegral
    simp_rw [fun x y => (hz_both x y).2, hy_split]
    exact intervalIntegral.integral_add (hc1_x.intervalIntegrable 0 1) (hc2_x.intervalIntegrable 0 1)

private theorem boxIntegral_swap_y {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun pt : ℝ × ℝ × ℝ => g pt.1 pt.2.1 pt.2.2)) {c d : ℝ} (hcd : c ≤ d) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in c..d, g x y z) =
      ∫ x in (0 : ℝ)..1, ∫ z in c..d, ∫ y in (0 : ℝ)..1, g x y z := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  exact intervalIntegral_swap_continuous zero_le_one hcd
    (hg.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))

private theorem boxIntegral_swap_x {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Continuous (fun pt : ℝ × ℝ × ℝ => g pt.1 pt.2.1 pt.2.2)) {c d : ℝ} (hcd : c ≤ d) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in c..d, g x y z) =
      ∫ z in c..d, ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g x y z := by
  have h1 : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in c..d, g x y z) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ z in c..d, g x y z :=
    intervalIntegral_swap_continuous zero_le_one zero_le_one (continuous_param_int_z hg c d)
  have h2 : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ z in c..d, g x y z) =
      ∫ y in (0 : ℝ)..1, ∫ z in c..d, ∫ x in (0 : ℝ)..1, g x y z := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact intervalIntegral_swap_continuous zero_le_one hcd
      (hg.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  have h3 : (∫ y in (0 : ℝ)..1, ∫ z in c..d, ∫ x in (0 : ℝ)..1, g x y z) =
      ∫ z in c..d, ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, g x y z :=
    intervalIntegral_swap_continuous zero_le_one hcd (continuous_param_int_x hg 0 1)
  rw [h1, h2, h3]

private theorem ibp_1d_zero_endpoints {a b : ℝ} {u u' φ φ' : ℝ → ℝ}
    (hu : Continuous u) (hu' : Continuous u') (hφ : Continuous φ) (hφ' : Continuous φ')
    (hdu : ∀ s, HasDerivAt u (u' s) s) (hdφ : ∀ s, HasDerivAt φ (φ' s) s)
    (ha : u a = 0) (hb : u b = 0) :
    (∫ s in a..b, u s * φ' s) = -(∫ s in a..b, u' s * φ s) := by
  have hi1 : IntervalIntegrable (fun s => u' s * φ s) MeasureTheory.volume a b :=
    (hu'.mul hφ).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun s => u s * φ' s) MeasureTheory.volume a b :=
    (hu.mul hφ').intervalIntegrable a b
  have hprod : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t => u t * φ t) (u' s * φ s + u s * φ' s) s := fun s _ =>
    (hdu s).mul (hdφ s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hi1.add hi2)
  rw [ha, hb, zero_mul, zero_mul, sub_self, intervalIntegral.integral_add hi1 hi2] at hftc
  linarith

private theorem ibp_1d_piecewise_z {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {u1 u1' u2 u2' φ φ' : ℝ → ℝ}
    (hu1 : Continuous u1) (hu1' : Continuous u1')
    (hu2 : Continuous u2) (hu2' : Continuous u2')
    (hφ : Continuous φ) (hφ' : Continuous φ')
    (hdu1 : ∀ z, HasDerivAt u1 (u1' z) z) (hdu2 : ∀ z, HasDerivAt u2 (u2' z) z)
    (hdφ : ∀ z, HasDerivAt φ (φ' z) z)
    (h0 : u1 0 = 0) (h1 : u2 1 = 0) (hiface : u1 ε = u2 ε) :
    (∫ z in (0 : ℝ)..1, (if z ≤ ε then u1 z else u2 z) * φ' z) =
      -(∫ z in (0 : ℝ)..1, (if z ≤ ε then u1' z else u2' z) * φ z) := by
  have hsplit : ∀ (a1 a2 : ℝ → ℝ), Continuous a1 → Continuous a2 →
      (∫ z in (0 : ℝ)..1, if z ≤ ε then a1 z else a2 z) =
        (∫ z in (0 : ℝ)..ε, a1 z) + (∫ z in ε..(1 : ℝ), a2 z) := by
    intro a1 a2 ha1 ha2
    have heq1 : ∀ z ∈ Set.uIoc (0 : ℝ) ε, (if z ≤ ε then a1 z else a2 z) = a1 z := fun z hz => by
      rw [Set.uIoc_of_le (le_of_lt hε0)] at hz; simp [hz.2]
    have heq2 : ∀ z ∈ Set.uIoc ε (1 : ℝ), (if z ≤ ε then a1 z else a2 z) = a2 z := fun z hz => by
      rw [Set.uIoc_of_le (le_of_lt hε1)] at hz; simp [not_le_of_gt hz.1]
    have hi1 : IntervalIntegrable (fun z => if z ≤ ε then a1 z else a2 z) MeasureTheory.volume 0 ε :=
      (ha1.intervalIntegrable 0 ε).congr fun z hz => (heq1 z hz).symm
    have hi2 : IntervalIntegrable (fun z => if z ≤ ε then a1 z else a2 z) MeasureTheory.volume ε 1 :=
      (ha2.intervalIntegrable ε 1).congr fun z hz => (heq2 z hz).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq1),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall heq2)]
  have hrewL : (fun z => (if z ≤ ε then u1 z else u2 z) * φ' z) =
      fun z => if z ≤ ε then u1 z * φ' z else u2 z * φ' z := by ext z; split_ifs <;> rfl
  have hrewR : (fun z => (if z ≤ ε then u1' z else u2' z) * φ z) =
      fun z => if z ≤ ε then u1' z * φ z else u2' z * φ z := by ext z; split_ifs <;> rfl
  rw [hrewL, hrewR,
    hsplit (fun z => u1 z * φ' z) (fun z => u2 z * φ' z) (hu1.mul hφ') (hu2.mul hφ'),
    hsplit (fun z => u1' z * φ z) (fun z => u2' z * φ z) (hu1'.mul hφ) (hu2'.mul hφ)]
  have hi1a : IntervalIntegrable (fun z => u1' z * φ z) MeasureTheory.volume 0 ε :=
    (hu1'.mul hφ).intervalIntegrable 0 ε
  have hi1b : IntervalIntegrable (fun z => u1 z * φ' z) MeasureTheory.volume 0 ε :=
    (hu1.mul hφ').intervalIntegrable 0 ε
  have hi2a : IntervalIntegrable (fun z => u2' z * φ z) MeasureTheory.volume ε 1 :=
    (hu2'.mul hφ).intervalIntegrable ε 1
  have hi2b : IntervalIntegrable (fun z => u2 z * φ' z) MeasureTheory.volume ε 1 :=
    (hu2.mul hφ').intervalIntegrable ε 1
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => (hdu1 z).mul (hdφ z)) (hi1a.add hi1b)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => (hdu2 z).mul (hdφ z)) (hi2a.add hi2b)
  simp only [Pi.mul_apply, h0, zero_mul, sub_zero] at hftc1
  simp only [Pi.mul_apply, h1, zero_mul, zero_sub] at hftc2
  rw [intervalIntegral.integral_add hi1a hi1b] at hftc1
  rw [intervalIntegral.integral_add hi2a hi2b] at hftc2
  rw [hiface] at hftc1
  linarith

private theorem continuous_slice_x {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (y z : ℝ) :
    Continuous (fun x => f (x, y, z)) :=
  hf.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))

private theorem continuous_slice_y {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (x z : ℝ) :
    Continuous (fun y => f (x, y, z)) :=
  hf.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))

private theorem continuous_slice_z {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (x y : ℝ) :
    Continuous (fun z => f (x, y, z)) :=
  hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- **Two-Cell Iterated Integration-by-Parts & Interface-Cancellation Theorem for `ConformingTwoCellQ4`**:
Integrates by parts explicitly on both cells `K_1 = (0, 1)^2 × (0, ε)` and `K_2 = (0, 1)^2 × (ε, 1)`,
cancelling the internal interface trace at `z = ε` via conformity and the 6 outer faces via pointwise
zero boundary values. Establishes that for EVERY `C^1(ℝ^3)` test function `φ` (without compact support):
1. `(u.evalField ε m)^2` and `u.evalGradSq ε` satisfy `CubeIteratedIntegrable` on `[0, 1]^3`;
2. `(u.evalDx ε m, u.evalDy ε m, u.evalDz ε m)` satisfies the exact iterated `physicalCubeIntegral`
   integration-by-parts identities with zero boundary terms against `φ`;
3. `u.evalDiv ε` satisfies the exact iterated `physicalCubeIntegral` divergence integration-by-parts
   identity against `φ`. -/
theorem ConformingTwoCellQ4.evalField_sobolev_H01 (u : ConformingTwoCellQ4)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ m : Fin 3, CubeIteratedIntegrable (fun x y z => (u.evalField ε m x y z) ^ 2)) ∧
    CubeIteratedIntegrable (fun x y z => u.evalGradSq ε x y z) ∧
    (∀ (m : Fin 3) (φ : C1TestFunction3D),
      physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dx x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDx ε m x y z * φ.val x y z) ∧
      physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dy x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDy ε m x y z * φ.val x y z) ∧
      physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dz x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDz ε m x y z * φ.val x y z)) ∧
    (∀ φ : C1TestFunction3D,
      physicalCubeIntegral (fun x y z =>
        u.evalField ε 0 x y z * φ.dx x y z +
        u.evalField ε 1 x y z * φ.dy x y z +
        u.evalField ε 2 x y z * φ.dz x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDiv ε x y z * φ.val x y z)) := by
  have h1d := conforming_fem_1d_basis_integrals
  have hzc := conforming_fem_z_cell_integrals
  have hεne : ε ≠ 0 := ne_of_gt hε0
  have h1mε_ne : 1 - ε ≠ 0 := by linarith
  have hcont_cell1 : ∀ (m : Fin 3) (fx fy : Fin 3 → ℝ → ℝ) (gz : Fin 4 → ℝ → ℝ),
      (∀ a, Continuous (fx a)) → (∀ b, Continuous (fy b)) → (∀ r, Continuous (gz r)) →
      Continuous (fun pt : ℝ × ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
        u.cell1 m a b r * fx a pt.1 * fy b pt.2.1 * gz r (pt.2.2 / ε)) := fun m fx fy gz hfx hfy hgz =>
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun r _ =>
      (((continuous_const.mul ((hfx a).comp continuous_fst)).mul
        ((hfy b).comp (continuous_fst.comp continuous_snd))).mul
        ((hgz r).comp ((continuous_snd.comp continuous_snd).div_const ε)))
  have hcont_cell2 : ∀ (m : Fin 3) (fx fy : Fin 3 → ℝ → ℝ) (gz : Fin 4 → ℝ → ℝ),
      (∀ a, Continuous (fx a)) → (∀ b, Continuous (fy b)) → (∀ r, Continuous (gz r)) →
      Continuous (fun pt : ℝ × ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
        u.cell2 m a b r * fx a pt.1 * fy b pt.2.1 * gz r ((pt.2.2 - ε) / (1 - ε))) := fun m fx fy gz hfx hfy hgz =>
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun r _ =>
      (((continuous_const.mul ((hfx a).comp continuous_fst)).mul
        ((hfy b).comp (continuous_fst.comp continuous_snd))).mul
        ((hgz r).comp (((continuous_snd.comp continuous_snd).sub continuous_const).div_const (1 - ε))))
  have hu_cont1 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => u.evalCell1 m pt.1 pt.2.1 (pt.2.2 / ε)) :=
    fun m => hcont_cell1 m thinLayerB thinLayerB thinLayerPhiL thinLayerB_cont thinLayerB_cont thinLayerPhiL_cont
  have hu_cont2 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => u.evalCell2 m pt.1 pt.2.1 ((pt.2.2 - ε) / (1 - ε))) :=
    fun m => hcont_cell2 m thinLayerB thinLayerB thinLayerPhiR thinLayerB_cont thinLayerB_cont thinLayerPhiR_cont
  have hdx_cont1 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell1 m a b r * thinLayerB' a pt.1 * thinLayerB b pt.2.1 * thinLayerPhiL r (pt.2.2 / ε)) :=
    fun m => hcont_cell1 m thinLayerB' thinLayerB thinLayerPhiL thinLayerB'_cont thinLayerB_cont thinLayerPhiL_cont
  have hdx_cont2 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell2 m a b r * thinLayerB' a pt.1 * thinLayerB b pt.2.1 * thinLayerPhiR r ((pt.2.2 - ε) / (1 - ε))) :=
    fun m => hcont_cell2 m thinLayerB' thinLayerB thinLayerPhiR thinLayerB'_cont thinLayerB_cont thinLayerPhiR_cont
  have hdy_cont1 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell1 m a b r * thinLayerB a pt.1 * thinLayerB' b pt.2.1 * thinLayerPhiL r (pt.2.2 / ε)) :=
    fun m => hcont_cell1 m thinLayerB thinLayerB' thinLayerPhiL thinLayerB_cont thinLayerB'_cont thinLayerPhiL_cont
  have hdy_cont2 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell2 m a b r * thinLayerB a pt.1 * thinLayerB' b pt.2.1 * thinLayerPhiR r ((pt.2.2 - ε) / (1 - ε))) :=
    fun m => hcont_cell2 m thinLayerB thinLayerB' thinLayerPhiR thinLayerB_cont thinLayerB'_cont thinLayerPhiR_cont
  have hdz_cont1 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => (1 / ε) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell1 m a b r * thinLayerB a pt.1 * thinLayerB b pt.2.1 * thinLayerPhiL' r (pt.2.2 / ε)) :=
    fun m => continuous_const.mul (hcont_cell1 m thinLayerB thinLayerB thinLayerPhiL' thinLayerB_cont thinLayerB_cont thinLayerPhiL'_cont)
  have hdz_cont2 : ∀ m, Continuous (fun pt : ℝ × ℝ × ℝ => (1 / (1 - ε)) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
      u.cell2 m a b r * thinLayerB a pt.1 * thinLayerB b pt.2.1 * thinLayerPhiR' r ((pt.2.2 - ε) / (1 - ε))) :=
    fun m => continuous_const.mul (hcont_cell2 m thinLayerB thinLayerB thinLayerPhiR' thinLayerB_cont thinLayerB_cont thinLayerPhiR'_cont)
  have h_ibp_comp : ∀ (m : Fin 3) (φ : C1TestFunction3D),
      physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dx x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDx ε m x y z * φ.val x y z) ∧
      physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dy x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDy ε m x y z * φ.val x y z) ∧
      physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dz x y z) =
        -physicalCubeIntegral (fun x y z => u.evalDz ε m x y z * φ.val x y z) := by
    intro m φ
    have hcell1_dx : ∀ y z,
        (∫ x in (0 : ℝ)..1, u.evalCell1 m x y (z / ε) * φ.dx x y z) =
        -(∫ x in (0 : ℝ)..1, (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)) * φ.val x y z) := fun y z =>
      ibp_1d_zero_endpoints
        (u := fun x => u.evalCell1 m x y (z / ε))
        (u' := fun x => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε))
        (φ := fun x => φ.val x y z)
        (φ' := fun x => φ.dx x y z)
        (continuous_slice_x (hu_cont1 m) y z)
        (continuous_slice_x (hdx_cont1 m) y z)
        (continuous_slice_x φ.cont_val y z)
        (continuous_slice_x φ.cont_dx y z)
        (fun x => by
          unfold ConformingTwoCellQ4.evalCell1
          refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
          exact ((((h1d.1 a).2.2 x).const_mul (u.cell1 m a b r)).mul_const (thinLayerB b y)).mul_const
            (thinLayerPhiL r (z / ε)))
        (fun x => φ.hasDeriv_x x y z)
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 a).1])
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 a).2.1])
    have hcell2_dx : ∀ y z,
        (∫ x in (0 : ℝ)..1, u.evalCell2 m x y ((z - ε) / (1 - ε)) * φ.dx x y z) =
        -(∫ x in (0 : ℝ)..1, (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) * φ.val x y z) := fun y z =>
      ibp_1d_zero_endpoints
        (u := fun x => u.evalCell2 m x y ((z - ε) / (1 - ε)))
        (u' := fun x => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε)))
        (φ := fun x => φ.val x y z)
        (φ' := fun x => φ.dx x y z)
        (continuous_slice_x (hu_cont2 m) y z)
        (continuous_slice_x (hdx_cont2 m) y z)
        (continuous_slice_x φ.cont_val y z)
        (continuous_slice_x φ.cont_dx y z)
        (fun x => by
          unfold ConformingTwoCellQ4.evalCell2
          refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
          exact ((((h1d.1 a).2.2 x).const_mul (u.cell2 m a b r)).mul_const (thinLayerB b y)).mul_const
            (thinLayerPhiR r ((z - ε) / (1 - ε))))
        (fun x => φ.hasDeriv_x x y z)
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 a).1])
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 a).2.1])
    have hcell1_dy : ∀ x z,
        (∫ y in (0 : ℝ)..1, u.evalCell1 m x y (z / ε) * φ.dy x y z) =
        -(∫ y in (0 : ℝ)..1, (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)) * φ.val x y z) := fun x z =>
      ibp_1d_zero_endpoints
        (u := fun y => u.evalCell1 m x y (z / ε))
        (u' := fun y => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε))
        (φ := fun y => φ.val x y z)
        (φ' := fun y => φ.dy x y z)
        (continuous_slice_y (hu_cont1 m) x z)
        (continuous_slice_y (hdy_cont1 m) x z)
        (continuous_slice_y φ.cont_val x z)
        (continuous_slice_y φ.cont_dy x z)
        (fun y => by
          unfold ConformingTwoCellQ4.evalCell1
          refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
          exact ((((h1d.1 b).2.2 y).const_mul (u.cell1 m a b r * thinLayerB a x)).mul_const
            (thinLayerPhiL r (z / ε))).congr_deriv (by ring))
        (fun y => φ.hasDeriv_y x y z)
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 b).1])
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 b).2.1])
    have hcell2_dy : ∀ x z,
        (∫ y in (0 : ℝ)..1, u.evalCell2 m x y ((z - ε) / (1 - ε)) * φ.dy x y z) =
        -(∫ y in (0 : ℝ)..1, (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
            u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) * φ.val x y z) := fun x z =>
      ibp_1d_zero_endpoints
        (u := fun y => u.evalCell2 m x y ((z - ε) / (1 - ε)))
        (u' := fun y => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
          u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε)))
        (φ := fun y => φ.val x y z)
        (φ' := fun y => φ.dy x y z)
        (continuous_slice_y (hu_cont2 m) x z)
        (continuous_slice_y (hdy_cont2 m) x z)
        (continuous_slice_y φ.cont_val x z)
        (continuous_slice_y φ.cont_dy x z)
        (fun y => by
          unfold ConformingTwoCellQ4.evalCell2
          refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
          exact ((((h1d.1 b).2.2 y).const_mul (u.cell2 m a b r * thinLayerB a x)).mul_const
            (thinLayerPhiR r ((z - ε) / (1 - ε)))).congr_deriv (by ring))
        (fun y => φ.hasDeriv_y x y z)
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 b).1])
        (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => by
          simp [(h1d.1 b).2.1])
    refine ⟨?_, ?_, ?_⟩
    · have hL : (fun x y z => u.evalField ε m x y z * φ.dx x y z) =
          fun x y z => if z ≤ ε then u.evalCell1 m x y (z / ε) * φ.dx x y z
            else u.evalCell2 m x y ((z - ε) / (1 - ε)) * φ.dx x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalField; split_ifs <;> rfl
      have hR : (fun x y z => u.evalDx ε m x y z * φ.val x y z) =
          fun x y z => if z ≤ ε then
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
              u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)) * φ.val x y z
          else
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
              u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) * φ.val x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalDx; split_ifs <;> rfl
      rw [hL, hR,
        (physicalCubeIntegral_split_z hε0 hε1 ((hu_cont1 m).mul φ.cont_dx) ((hu_cont2 m).mul φ.cont_dx)).2,
        (physicalCubeIntegral_split_z hε0 hε1 ((hdx_cont1 m).mul φ.cont_val) ((hdx_cont2 m).mul φ.cont_val)).2,
        boxIntegral_swap_x ((hu_cont1 m).mul φ.cont_dx) (le_of_lt hε0),
        boxIntegral_swap_x ((hu_cont2 m).mul φ.cont_dx) (le_of_lt hε1),
        boxIntegral_swap_x ((hdx_cont1 m).mul φ.cont_val) (le_of_lt hε0),
        boxIntegral_swap_x ((hdx_cont2 m).mul φ.cont_val) (le_of_lt hε1)]
      simp_rw [hcell1_dx, hcell2_dx, intervalIntegral.integral_neg]
      ring
    · have hL : (fun x y z => u.evalField ε m x y z * φ.dy x y z) =
          fun x y z => if z ≤ ε then u.evalCell1 m x y (z / ε) * φ.dy x y z
            else u.evalCell2 m x y ((z - ε) / (1 - ε)) * φ.dy x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalField; split_ifs <;> rfl
      have hR : (fun x y z => u.evalDy ε m x y z * φ.val x y z) =
          fun x y z => if z ≤ ε then
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
              u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)) * φ.val x y z
          else
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
              u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) * φ.val x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalDy; split_ifs <;> rfl
      rw [hL, hR,
        (physicalCubeIntegral_split_z hε0 hε1 ((hu_cont1 m).mul φ.cont_dy) ((hu_cont2 m).mul φ.cont_dy)).2,
        (physicalCubeIntegral_split_z hε0 hε1 ((hdy_cont1 m).mul φ.cont_val) ((hdy_cont2 m).mul φ.cont_val)).2,
        boxIntegral_swap_y ((hu_cont1 m).mul φ.cont_dy) (le_of_lt hε0),
        boxIntegral_swap_y ((hu_cont2 m).mul φ.cont_dy) (le_of_lt hε1),
        boxIntegral_swap_y ((hdy_cont1 m).mul φ.cont_val) (le_of_lt hε0),
        boxIntegral_swap_y ((hdy_cont2 m).mul φ.cont_val) (le_of_lt hε1)]
      simp_rw [hcell1_dy, hcell2_dy, intervalIntegral.integral_neg]
      ring
    · have hz_ibp : ∀ x y : ℝ,
          (∫ z in (0 : ℝ)..1, u.evalField ε m x y z * φ.dz x y z) =
          -(∫ z in (0 : ℝ)..1, u.evalDz ε m x y z * φ.val x y z) := by
        intro x y
        unfold ConformingTwoCellQ4.evalField ConformingTwoCellQ4.evalDz
        refine ibp_1d_piecewise_z hε0 hε1
          (continuous_slice_z (hu_cont1 m) x y)
          (continuous_slice_z (hdz_cont1 m) x y)
          (continuous_slice_z (hu_cont2 m) x y)
          (continuous_slice_z (hdz_cont2 m) x y)
          (continuous_slice_z φ.cont_val x y)
          (continuous_slice_z φ.cont_dz x y)
          (fun z => by
            unfold ConformingTwoCellQ4.evalCell1
            have hsum : HasDerivAt (fun z' => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
                  u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL r (z' / ε))
                (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
                  u.cell1 m a b r * thinLayerB a x * thinLayerB b y * (thinLayerPhiL' r (z / ε) * (1 / ε))) z := by
              refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
              have hcomp := ((hzc.1 r).2.2.2.1 (z / ε)).comp z ((hasDerivAt_id z).div_const ε)
              exact hcomp.const_mul (u.cell1 m a b r * thinLayerB a x * thinLayerB b y)
            refine hsum.congr_deriv ?_
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring)
          (fun z => by
            unfold ConformingTwoCellQ4.evalCell2
            have hlin : HasDerivAt (fun z' => (z' - ε) / (1 - ε)) (1 / (1 - ε)) z := by
              simpa using (((hasDerivAt_id z).sub_const ε).div_const (1 - ε))
            have hsum : HasDerivAt (fun z' => ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
                  u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR r ((z' - ε) / (1 - ε)))
                (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4,
                  u.cell2 m a b r * thinLayerB a x * thinLayerB b y * (thinLayerPhiR' r ((z - ε) / (1 - ε)) * (1 / (1 - ε)))) z := by
              refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun r _ => ?_
              have hcomp := ((hzc.1 r).2.2.2.2 ((z - ε) / (1 - ε))).comp z hlin
              exact hcomp.const_mul (u.cell2 m a b r * thinLayerB a x * thinLayerB b y)
            refine hsum.congr_deriv ?_
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring)
          (fun z => φ.hasDeriv_z x y z)
          (by rw [zero_div]; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
                Finset.sum_eq_zero fun r _ => by simp [(hzc.1 r).1])
          (by rw [div_self h1mε_ne]; exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
                Finset.sum_eq_zero fun r _ => by simp [(hzc.1 r).2.1])
          (by
            rw [div_self hεne, sub_self, zero_div]
            unfold ConformingTwoCellQ4.evalCell1 ConformingTwoCellQ4.evalCell2
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Fin.sum_univ_succ]
            conv_rhs => rw [Fin.sum_univ_succ]
            have h0 : u.cell1 m a b 0 = u.cell2 m a b 0 := rfl
            have hp0 : thinLayerPhiL 0 1 = thinLayerPhiR 0 0 := (hzc.1 0).2.2.1
            have htail : ∀ d : Fin 3, thinLayerPhiL d.succ 1 = 0 ∧ thinLayerPhiR d.succ 0 = 0 := fun d =>
              ⟨by simpa [thinLayerPhiL] using (h1d.1 d).2.1, by simpa [thinLayerPhiR] using (h1d.1 d).1⟩
            rw [h0, hp0]
            congr 1
            trans (0 : ℝ)
            · exact Finset.sum_eq_zero fun d _ => by rw [(htail d).1]; ring
            · exact (Finset.sum_eq_zero fun d _ => by rw [(htail d).2]; ring).symm)
      unfold physicalCubeIntegral
      simp_rw [hz_ibp, intervalIntegral.integral_neg]
  refine ⟨?_, ?_, h_ibp_comp, ?_⟩
  · intro m
    have hrew : (fun x y z => (u.evalField ε m x y z) ^ 2) =
        fun x y z => if z ≤ ε then (u.evalCell1 m x y (z / ε)) ^ 2
          else (u.evalCell2 m x y ((z - ε) / (1 - ε))) ^ 2 := by
      ext x y z; unfold ConformingTwoCellQ4.evalField; split_ifs <;> rfl
    rw [hrew]
    exact (physicalCubeIntegral_split_z hε0 hε1 ((hu_cont1 m).pow 2) ((hu_cont2 m).pow 2)).1
  · have hrew : (fun x y z => u.evalGradSq ε x y z) =
        fun x y z => if z ≤ ε then
          ∑ m : Fin 3,
            ((∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)) ^ 2 +
             (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)) ^ 2 +
             ((1 / ε) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL' r (z / ε)) ^ 2)
        else
          ∑ m : Fin 3,
            ((∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) ^ 2 +
             (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) ^ 2 +
             ((1 / (1 - ε)) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 m a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR' r ((z - ε) / (1 - ε))) ^ 2) := by
      ext x y z
      unfold ConformingTwoCellQ4.evalGradSq ConformingTwoCellQ4.evalDx ConformingTwoCellQ4.evalDy
        ConformingTwoCellQ4.evalDz
      split_ifs <;> rfl
    rw [hrew]
    exact (physicalCubeIntegral_split_z hε0 hε1
      (continuous_finsetSum _ fun m _ => (((hdx_cont1 m).pow 2).add ((hdy_cont1 m).pow 2)).add ((hdz_cont1 m).pow 2))
      (continuous_finsetSum _ fun m _ => (((hdx_cont2 m).pow 2).add ((hdy_cont2 m).pow 2)).add ((hdz_cont2 m).pow 2))).1
  · intro φ
    have hi0L : CubeIteratedIntegrable (fun x y z => u.evalField ε 0 x y z * φ.dx x y z) := by
      have h : (fun x y z => u.evalField ε 0 x y z * φ.dx x y z) =
          fun x y z => if z ≤ ε then u.evalCell1 0 x y (z / ε) * φ.dx x y z
            else u.evalCell2 0 x y ((z - ε) / (1 - ε)) * φ.dx x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalField; split_ifs <;> rfl
      rw [h]; exact (physicalCubeIntegral_split_z hε0 hε1 ((hu_cont1 0).mul φ.cont_dx) ((hu_cont2 0).mul φ.cont_dx)).1
    have hi1L : CubeIteratedIntegrable (fun x y z => u.evalField ε 1 x y z * φ.dy x y z) := by
      have h : (fun x y z => u.evalField ε 1 x y z * φ.dy x y z) =
          fun x y z => if z ≤ ε then u.evalCell1 1 x y (z / ε) * φ.dy x y z
            else u.evalCell2 1 x y ((z - ε) / (1 - ε)) * φ.dy x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalField; split_ifs <;> rfl
      rw [h]; exact (physicalCubeIntegral_split_z hε0 hε1 ((hu_cont1 1).mul φ.cont_dy) ((hu_cont2 1).mul φ.cont_dy)).1
    have hi2L : CubeIteratedIntegrable (fun x y z => u.evalField ε 2 x y z * φ.dz x y z) := by
      have h : (fun x y z => u.evalField ε 2 x y z * φ.dz x y z) =
          fun x y z => if z ≤ ε then u.evalCell1 2 x y (z / ε) * φ.dz x y z
            else u.evalCell2 2 x y ((z - ε) / (1 - ε)) * φ.dz x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalField; split_ifs <;> rfl
      rw [h]; exact (physicalCubeIntegral_split_z hε0 hε1 ((hu_cont1 2).mul φ.cont_dz) ((hu_cont2 2).mul φ.cont_dz)).1
    have hi0R : CubeIteratedIntegrable (fun x y z => u.evalDx ε 0 x y z * φ.val x y z) := by
      have h : (fun x y z => u.evalDx ε 0 x y z * φ.val x y z) =
          fun x y z => if z ≤ ε then
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 0 a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiL r (z / ε)) * φ.val x y z
          else
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 0 a b r * thinLayerB' a x * thinLayerB b y * thinLayerPhiR r ((z - ε) / (1 - ε))) * φ.val x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalDx; split_ifs <;> rfl
      rw [h]; exact (physicalCubeIntegral_split_z hε0 hε1 ((hdx_cont1 0).mul φ.cont_val) ((hdx_cont2 0).mul φ.cont_val)).1
    have hi1R : CubeIteratedIntegrable (fun x y z => u.evalDy ε 1 x y z * φ.val x y z) := by
      have h : (fun x y z => u.evalDy ε 1 x y z * φ.val x y z) =
          fun x y z => if z ≤ ε then
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 1 a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiL r (z / ε)) * φ.val x y z
          else
            (∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 1 a b r * thinLayerB a x * thinLayerB' b y * thinLayerPhiR r ((z - ε) / (1 - ε))) * φ.val x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalDy; split_ifs <;> rfl
      rw [h]; exact (physicalCubeIntegral_split_z hε0 hε1 ((hdy_cont1 1).mul φ.cont_val) ((hdy_cont2 1).mul φ.cont_val)).1
    have hi2R : CubeIteratedIntegrable (fun x y z => u.evalDz ε 2 x y z * φ.val x y z) := by
      have h : (fun x y z => u.evalDz ε 2 x y z * φ.val x y z) =
          fun x y z => if z ≤ ε then
            ((1 / ε) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell1 2 a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiL' r (z / ε)) * φ.val x y z
          else
            ((1 / (1 - ε)) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ r : Fin 4, u.cell2 2 a b r * thinLayerB a x * thinLayerB b y * thinLayerPhiR' r ((z - ε) / (1 - ε))) * φ.val x y z := by
        ext x y z; unfold ConformingTwoCellQ4.evalDz; split_ifs <;> rfl
      rw [h]; exact (physicalCubeIntegral_split_z hε0 hε1 ((hdz_cont1 2).mul φ.cont_val) ((hdz_cont2 2).mul φ.cont_val)).1
    have hL01 := cubeIteratedIntegrable_add hi0L hi1L
    have hL012 := cubeIteratedIntegrable_add hL01.1 hi2L
    have hR01 := cubeIteratedIntegrable_add hi0R hi1R
    have hR012 := cubeIteratedIntegrable_add hR01.1 hi2R
    have hdiv_rew : (fun x y z => u.evalDiv ε x y z * φ.val x y z) =
        fun x y z => (u.evalDx ε 0 x y z * φ.val x y z + u.evalDy ε 1 x y z * φ.val x y z) +
          u.evalDz ε 2 x y z * φ.val x y z := by
      ext x y z; unfold ConformingTwoCellQ4.evalDiv; ring
    rw [hdiv_rew, hL012.2, hL01.2, hR012.2, hR01.2,
      (h_ibp_comp 0 φ).1, (h_ibp_comp 1 φ).2.1, (h_ibp_comp 2 φ).2.2]
    ring

/-- **Unconditional Physical Conforming `Q_4 / Q_2^{disc}` Uniform `β_h ≥ 1/18` Inf-Sup
Theorem (All `ε ∈ (0, 1/2]`, Zero External Hypotheses)**:
For EVERY layer thickness `ε ∈ (0, 1/2]` and EVERY mean-zero discrete pressure
`q ∈ Q_2^{disc}(K_1 ∪ K_2)`, constructs an explicit conforming piecewise-`Q_4` velocity
`u : ConformingTwoCellQ4` whose reconstructed 3D physical vector field `u.evalField ε` satisfies:
1. Global `C^0(ℝ^3)` continuity across the internal interface `z = ε` and exact pointwise zero
   boundary values on all 6 outer faces of `[0, 1]^3`.
2. Machine-checked two-cell iterated integration-by-parts identities with exact interface trace
   cancellation across `z = ε` and zero outer boundary terms: for EVERY `C^1(ℝ^3)` test function `φ`
   (without compact support), `physicalCubeIntegral` identifies `(evalDx, evalDy, evalDz)` and
   `evalDiv` as the iterated-integral distributional gradient and divergence of `u.evalField ε`.
3. Exact physical divergence pairing `∫_Ω (div u) p = ∫_Ω q p` for EVERY `p ∈ Q_2^{disc}`.
4. Uniform physical `H^1` energy bound `∫_Ω |∇ u|_F^2 ≤ (8522 / 27) * ∫_Ω q^2`.
5. Exact physical uniform discrete inf-sup bound `β_h ≥ 1/18`:
   `(1 / 18) * √(∫_Ω |∇ u|_F^2) * √(∫_Ω q^2) ≤ ∫_Ω (div u) q`. -/
theorem conforming_q4_q2_uniform_infsup_one_eighteenth
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (q : TwoCellQ2) (hmean : q.isMeanZero ε) :
    ∃ u : ConformingTwoCellQ4,
      (∀ m : Fin 3,
        Continuous (fun pt : ℝ × ℝ × ℝ => u.evalField ε m pt.1 pt.2.1 pt.2.2) ∧
        (∀ y z, u.evalField ε m 0 y z = 0 ∧ u.evalField ε m 1 y z = 0) ∧
        (∀ x z, u.evalField ε m x 0 z = 0 ∧ u.evalField ε m x 1 z = 0) ∧
        (∀ x y, u.evalField ε m x y 0 = 0 ∧ u.evalField ε m x y 1 = 0)) ∧
      (∀ (m : Fin 3) (φ : C1TestFunction3D),
        physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dx x y z) =
          -physicalCubeIntegral (fun x y z => u.evalDx ε m x y z * φ.val x y z) ∧
        physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dy x y z) =
          -physicalCubeIntegral (fun x y z => u.evalDy ε m x y z * φ.val x y z) ∧
        physicalCubeIntegral (fun x y z => u.evalField ε m x y z * φ.dz x y z) =
          -physicalCubeIntegral (fun x y z => u.evalDz ε m x y z * φ.val x y z)) ∧
      (∀ φ : C1TestFunction3D,
        physicalCubeIntegral (fun x y z =>
          u.evalField ε 0 x y z * φ.dx x y z +
          u.evalField ε 1 x y z * φ.dy x y z +
          u.evalField ε 2 x y z * φ.dz x y z) =
          -physicalCubeIntegral (fun x y z => u.evalDiv ε x y z * φ.val x y z)) ∧
      (∀ p : TwoCellQ2,
        physicalCubeIntegral (fun x y z => u.evalDiv ε x y z * p.evalField ε x y z) =
          physicalCubeIntegral (fun x y z => q.evalField ε x y z * p.evalField ε x y z)) ∧
      physicalCubeIntegral (fun x y z => u.evalGradSq ε x y z) ≤
        (8522 / 27) * physicalCubeIntegral (fun x y z => q.evalField ε x y z * q.evalField ε x y z) ∧
      (1 / 18) * Real.sqrt (physicalCubeIntegral (fun x y z => u.evalGradSq ε x y z)) *
          Real.sqrt (physicalCubeIntegral (fun x y z => q.evalField ε x y z * q.evalField ε x y z)) ≤
        physicalCubeIntegral (fun x y z => u.evalDiv ε x y z * q.evalField ε x y z) := by
  have hεlt1 : ε < 1 := by linarith
  rcases two_cell_q4_q2_uniform_infsup_one_eighteenth ε hε0 hε1
      (conformingTwoCellQ4StokesModel ε hε0 hε1) q hmean with ⟨u, hdiv, hE, hinf⟩
  have hsob := u.evalField_sobolev_H01 hε0 hεlt1
  refine ⟨u, fun m => ?_, hsob.2.2.1, hsob.2.2.2, fun p => ?_, ?_, ?_⟩
  · have hc := u.evalField_conforming hε0 hεlt1 m
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  · rw [conformingDivB_eq_physicalCubeIntegral hε0 hεlt1 u p,
      twoCellL2Inner_eq_physicalCubeIntegral hε0 hεlt1 q p]
    exact hdiv p
  · rw [conformingH1Inner_eq_physicalCubeIntegral hε0 hεlt1 u,
      twoCellL2Inner_eq_physicalCubeIntegral hε0 hεlt1 q q]
    exact hE
  · rw [conformingH1Inner_eq_physicalCubeIntegral hε0 hεlt1 u,
      twoCellL2Inner_eq_physicalCubeIntegral hε0 hεlt1 q q,
      conformingDivB_eq_physicalCubeIntegral hε0 hεlt1 u q]
    exact hinf

/-! ## Section 7: & Spline Repair Identities & `5/64` Non-Convexity -/

/-- Conditional scalar algebraic corollary of `T3.7(T3.10)` yielding `(T3.11)`: given
`b > 0`, `4 b ≤ N`, and the three-point scalar estimate `b ≤ 4 ε / √(b / N) + N (√(b / N))^2 / 3`,
concludes `b^{3/2} / (6 √N) ≤ ε`. -/
theorem peano_curvature_lower_bound {b N ε : ℝ}
    (hb : 0 < b) (hN : 4 * b ≤ N)
    (h3pt : b ≤ 4 * ε / Real.sqrt (b / N) + N * (Real.sqrt (b / N)) ^ 2 / 3) :
    b * Real.sqrt b / (6 * Real.sqrt N) ≤ ε := by
  have hNpos : 0 < N := by linarith
  have hbn : 0 < b / N := div_pos hb hNpos
  have hsq : (Real.sqrt (b / N)) ^ 2 = b / N := Real.sq_sqrt (le_of_lt hbn)
  have hsqrt_pos : 0 < Real.sqrt (b / N) := Real.sqrt_pos.mpr hbn
  have hsqrt_div : Real.sqrt (b / N) = Real.sqrt b / Real.sqrt N := Real.sqrt_div (le_of_lt hb) N
  rw [hsq] at h3pt
  have hN_mul : N * (b / N) / 3 = b / 3 := by field_simp [ne_of_gt hNpos]
  rw [hN_mul] at h3pt
  have hstep : 2 * b / 3 ≤ 4 * ε / Real.sqrt (b / N) := by linarith
  have hmul : (2 * b / 3) * Real.sqrt (b / N) ≤ 4 * ε := by
    exact (le_div_iff₀ hsqrt_pos).mp hstep
  rw [hsqrt_div] at hmul
  have hNsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have : b * Real.sqrt b / (6 * Real.sqrt N) = (2 * b / 3) * (Real.sqrt b / Real.sqrt N) / 4 := by
    field_simp [ne_of_gt hNsqrt]; ring
  linarith

/-- `C3.1` optimized symmetric degree-6 polynomial mask `w_0(t)`. -/
def boxW0 (t : ℝ) : ℝ :=
  (1257 / 250) * (t * (1 - t)) + (293 / 50) * (t * (1 - t)) ^ 2 - (14 / 3) * (t * (1 - t)) ^ 3

/-- Exact first derivative `w_0'(t)` of `boxW0`. -/
def boxW0' (t : ℝ) : ℝ :=
  (1 - 2 * t) * ((1257 / 250) + (293 / 25) * (t * (1 - t)) - 14 * (t * (1 - t)) ^ 2)

/-- Exact second derivative `w_0''(t)` of `boxW0`. -/
def boxW0'' (t : ℝ) : ℝ :=
  -2 * ((1257 / 250) + (293 / 25) * (t * (1 - t)) - 14 * (t * (1 - t)) ^ 2) +
    (1 - 2 * t) ^ 2 * ((293 / 25) - 28 * (t * (1 - t)))

/-- `C3.5` slope-repair ramp `V(s) = s - (5/2) s^4 + 3 s^5 - s^6` on `[0, 1]`. -/
def boxV (s : ℝ) : ℝ := s - (5 / 2) * s ^ 4 + 3 * s ^ 5 - s ^ 6
def boxV' (s : ℝ) : ℝ := 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5
def boxV'' (s : ℝ) : ℝ := -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4
def boxV''' (s : ℝ) : ℝ := -60 * s + 180 * s ^ 2 - 120 * s ^ 3

/-- `C3.5` curvature-repair ramp `U(s) = s^2 - (8/3) s^3 + 3 s^4 - (8/5) s^5 + (1/3) s^6`. -/
def boxU (s : ℝ) : ℝ := s ^ 2 - (8 / 3) * s ^ 3 + 3 * s ^ 4 - (8 / 5) * s ^ 5 + (1 / 3) * s ^ 6
def boxU' (s : ℝ) : ℝ := 2 * s - 8 * s ^ 2 + 12 * s ^ 3 - 8 * s ^ 4 + 2 * s ^ 5
def boxU'' (s : ℝ) : ℝ := 2 - 16 * s + 36 * s ^ 2 - 32 * s ^ 3 + 10 * s ^ 4
def boxU''' (s : ℝ) : ℝ := -16 + 72 * s - 96 * s ^ 2 + 40 * s ^ 3

/-- Piecewise constant-extended `C^3` slope-repair ramp `V_glued(s)`: equals `boxV s` on `s ≤ 1`
and constant `1/2` on `s > 1`. -/
def boxVGlued (s : ℝ) : ℝ := if s ≤ 1 then boxV s else 1 / 2

/-- Piecewise constant-extended `C^3` curvature-repair ramp `U_glued(s)`: equals `boxU s` on `s ≤ 1`
and constant `1/15` on `s > 1`. -/
def boxUGlued (s : ℝ) : ℝ := if s ≤ 1 then boxU s else 1 / 15

private theorem hasDerivAt_piecewise_const_right {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hval : f 1 = c) (hder : f' 1 = 0) :
    ∀ x : ℝ, HasDerivAt (fun t : ℝ => if t ≤ 1 then f t else c)
      (if x ≤ 1 then f' x else 0) x := by
  intro x
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · rw [if_pos (le_of_lt hlt)]
    have hev : (fun t : ℝ => if t ≤ 1 then f t else c) =ᶠ[nhds x] f :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => if_pos (le_of_lt ht)
    exact (hf x).congr_of_eventuallyEq hev
  · rw [if_pos le_rfl, hder]
    have hL : HasDerivWithinAt (fun t : ℝ => if t ≤ 1 then f t else c) 0 (Set.Iic 1) 1 := by
      have h1 : HasDerivWithinAt f 0 (Set.Iic 1) 1 := by
        simpa [hder] using (hf 1).hasDerivWithinAt (s := Set.Iic 1)
      exact h1.congr (fun t ht => if_pos ht) (by rw [if_pos le_rfl])
    have hR : HasDerivWithinAt (fun t : ℝ => if t ≤ 1 then f t else c) 0 (Set.Ici 1) 1 := by
      have h1 : HasDerivWithinAt (fun _ : ℝ => c) 0 (Set.Ici 1) 1 := hasDerivWithinAt_const 1 _ c
      refine h1.congr (fun t ht => ?_) (by rw [if_pos le_rfl, hval])
      by_cases hle : t ≤ 1
      · rw [if_pos hle, le_antisymm hle ht, hval]
      · rw [if_neg hle]
    exact (hL.union hR).hasDerivAt (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · rw [if_neg (not_le_of_gt hgt)]
    have hev : (fun t : ℝ => if t ≤ 1 then f t else c) =ᶠ[nhds x] (fun _ => c) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => if_neg (not_le_of_gt ht)
    exact (hasDerivAt_const x c).congr_of_eventuallyEq hev

private theorem contDiff_three_of_derivs {g g1 g2 g3 : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt g (g1 x) x)
    (h2 : ∀ x, HasDerivAt g1 (g2 x) x)
    (h3 : ∀ x, HasDerivAt g2 (g3 x) x)
    (hc3 : Continuous g3) : ContDiff ℝ 3 g := by
  have hd1 : deriv g = g1 := funext fun x => (h1 x).deriv
  have hd2 : deriv g1 = g2 := funext fun x => (h2 x).deriv
  have hd3 : deriv g2 = g3 := funext fun x => (h3 x).deriv
  rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [hd1, show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h2 x).differentiableAt, by simp, ?_⟩
  rw [hd2, show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h3 x).differentiableAt, by simp, ?_⟩
  rw [hd3, show ((0 : ℕ) : WithTop ℕ∞) = 0 by rfl, contDiff_zero]
  exact hc3

/-- `C3.1` & `C3.5` full profile theorem: proves `HasDerivAt` for `w_0, w_0', V, V', V'', U, U', U''`,
admissibility of `boxW0` (`w_0(0)=w_0(1)=0`, symmetry, nonnegativity on `[0,1]`, unit integral),
exact endpoint jets (`w_0'(0)=1257/250`, `w_0''(0)=208/125`, `V` and `U` at `0` and `1`), and exact
antiderivative integrals `∫_0^1 w_0 = 1`, `∫_0^1 V = 5/14`, `∫_0^1 U = 1/21`. -/
theorem w0_and_repair_moments :
    (∀ t : ℝ, HasDerivAt boxW0 (boxW0' t) t ∧ HasDerivAt boxW0' (boxW0'' t) t) ∧
      (boxW0 0 = 0 ∧ boxW0 1 = 0 ∧ boxW0' 0 = 1257 / 250 ∧ boxW0'' 0 = 208 / 125 ∧
        (∀ t : ℝ, boxW0 (1 - t) = boxW0 t) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ boxW0 t)) ∧
      (∃ F : ℝ → ℝ, (∀ t : ℝ, HasDerivAt F (boxW0 t) t) ∧ F 1 - F 0 = 1) ∧
      (∀ s : ℝ, HasDerivAt boxV (boxV' s) s ∧ HasDerivAt boxV' (boxV'' s) s ∧
        HasDerivAt boxV'' (boxV''' s) s) ∧
      (boxV 0 = 0 ∧ boxV' 0 = 1 ∧ boxV'' 0 = 0 ∧ boxV''' 0 = 0 ∧
        boxV 1 = 1 / 2 ∧ boxV' 1 = 0 ∧ boxV'' 1 = 0 ∧ boxV''' 1 = 0) ∧
      (∃ FV : ℝ → ℝ, (∀ s : ℝ, HasDerivAt FV (boxV s) s) ∧ FV 1 - FV 0 = 5 / 14) ∧
      (∀ s : ℝ, HasDerivAt boxU (boxU' s) s ∧ HasDerivAt boxU' (boxU'' s) s ∧
        HasDerivAt boxU'' (boxU''' s) s) ∧
      (boxU 0 = 0 ∧ boxU' 0 = 0 ∧ boxU'' 0 = 2 ∧
        boxU 1 = 1 / 15 ∧ boxU' 1 = 0 ∧ boxU'' 1 = 0 ∧ boxU''' 1 = 0) ∧
      (∃ FU : ℝ → ℝ, (∀ s : ℝ, HasDerivAt FU (boxU s) s) ∧ FU 1 - FU 0 = 1 / 21) := by
  have hdz : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
    intro t
    have h2 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact ((hasDerivAt_id' t).mul h2).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · have h1 := (hdz t).const_mul (1257 / 250 : ℝ)
      have h2 := ((hdz t).pow 2).const_mul (293 / 50 : ℝ)
      have h3 := ((hdz t).pow 3).const_mul (14 / 3 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by unfold boxW0'; ring)
    · have hlin : HasDerivAt (fun x : ℝ => (1 : ℝ) - 2 * x) (-2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (2 : ℝ))).congr_deriv (by ring)
      have hmid : HasDerivAt
          (fun x : ℝ => (1257 / 250 : ℝ) + (293 / 25) * (x * (1 - x)) - 14 * (x * (1 - x)) ^ 2)
          ((1 - 2 * t) * ((293 / 25) - 28 * (t * (1 - t)))) t := by
        have ha := (hasDerivAt_const t (1257 / 250 : ℝ)).add ((hdz t).const_mul (293 / 25 : ℝ))
        have hb := ((hdz t).pow 2).const_mul (14 : ℝ)
        exact (ha.sub hb).congr_deriv (by ring)
      exact (hlin.mul hmid).congr_deriv (by unfold boxW0''; ring)
  · refine ⟨by norm_num [boxW0], by norm_num [boxW0], by norm_num [boxW0'],
      by norm_num [boxW0''], fun t => by unfold boxW0; ring, ?_⟩
    intro t ht0 ht1
    unfold boxW0
    set z := t * (1 - t)
    have hz0 : 0 ≤ z := mul_nonneg ht0 (by linarith)
    have hz1 : z ≤ 1 / 4 := by dsimp only [z]; nlinarith only [sq_nonneg (t - 1 / 2)]
    have hfac : (1257 / 250 : ℝ) * z + (293 / 50) * z ^ 2 - (14 / 3) * z ^ 3 =
        z * ((1257 / 250) + (293 / 50) * z - (14 / 3) * z ^ 2) := by ring
    rw [hfac]
    have hinner : 0 ≤ (1257 / 250 : ℝ) + (293 / 50) * z - (14 / 3) * z ^ 2 := by
      have hz2 : z ^ 2 ≤ 1 / 16 := by nlinarith only [hz0, hz1]
      linarith
    exact mul_nonneg hz0 hinner
  · refine ⟨fun t =>
        (1257 / 500 : ℝ) * t ^ 2 + (104 / 375) * t ^ 3 - (1229 / 300) * t ^ 4 +
          (993 / 250) * t ^ 5 - (7 / 3) * t ^ 6 + (2 / 3) * t ^ 7, ?_, by norm_num⟩
    intro t
    have h2 := (hasDerivAt_pow 2 t).const_mul (1257 / 500 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (104 / 375 : ℝ)
    have h4 := (hasDerivAt_pow 4 t).const_mul (1229 / 300 : ℝ)
    have h5 := (hasDerivAt_pow 5 t).const_mul (993 / 250 : ℝ)
    have h6 := (hasDerivAt_pow 6 t).const_mul (7 / 3 : ℝ)
    have h7 := (hasDerivAt_pow 7 t).const_mul (2 / 3 : ℝ)
    exact (((((h2.add h3).sub h4).add h5).sub h6).add h7).congr_deriv (by unfold boxW0; ring)
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hasDerivAt_id s
      have h4 := (hasDerivAt_pow 4 s).const_mul (5 / 2 : ℝ)
      have h5 := (hasDerivAt_pow 5 s).const_mul (3 : ℝ)
      have h6 := hasDerivAt_pow 6 s
      exact (((h1.sub h4).add h5).sub h6).congr_deriv (by unfold boxV'; ring)
    · have h0 := hasDerivAt_const s (1 : ℝ)
      have h3 := (hasDerivAt_pow 3 s).const_mul (10 : ℝ)
      have h4 := (hasDerivAt_pow 4 s).const_mul (15 : ℝ)
      have h5 := (hasDerivAt_pow 5 s).const_mul (6 : ℝ)
      exact (((h0.sub h3).add h4).sub h5).congr_deriv (by unfold boxV''; ring)
    · have h2 := (hasDerivAt_pow 2 s).const_mul (-30 : ℝ)
      have h3 := (hasDerivAt_pow 3 s).const_mul (60 : ℝ)
      have h4 := (hasDerivAt_pow 4 s).const_mul (30 : ℝ)
      exact ((h2.add h3).sub h4).congr_deriv (by unfold boxV'''; ring)
  · norm_num [boxV, boxV', boxV'', boxV''']
  · refine ⟨fun s => (1 / 2 : ℝ) * s ^ 2 - (1 / 2) * s ^ 5 + (1 / 2) * s ^ 6 - (1 / 7) * s ^ 7,
      ?_, by norm_num⟩
    intro s
    have h2 := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
    have h5 := (hasDerivAt_pow 5 s).const_mul (1 / 2 : ℝ)
    have h6 := (hasDerivAt_pow 6 s).const_mul (1 / 2 : ℝ)
    have h7 := (hasDerivAt_pow 7 s).const_mul (1 / 7 : ℝ)
    exact (((h2.sub h5).add h6).sub h7).congr_deriv (by unfold boxV; ring)
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · have h2 := hasDerivAt_pow 2 s
      have h3 := (hasDerivAt_pow 3 s).const_mul (8 / 3 : ℝ)
      have h4 := (hasDerivAt_pow 4 s).const_mul (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 s).const_mul (8 / 5 : ℝ)
      have h6 := (hasDerivAt_pow 6 s).const_mul (1 / 3 : ℝ)
      exact ((((h2.sub h3).add h4).sub h5).add h6).congr_deriv (by unfold boxU'; ring)
    · have h1 := (hasDerivAt_id s).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).const_mul (8 : ℝ)
      have h3 := (hasDerivAt_pow 3 s).const_mul (12 : ℝ)
      have h4 := (hasDerivAt_pow 4 s).const_mul (8 : ℝ)
      have h5 := (hasDerivAt_pow 5 s).const_mul (2 : ℝ)
      exact ((((h1.sub h2).add h3).sub h4).add h5).congr_deriv (by unfold boxU''; ring)
    · have h0 := hasDerivAt_const s (2 : ℝ)
      have h1 := (hasDerivAt_id s).const_mul (16 : ℝ)
      have h2 := (hasDerivAt_pow 2 s).const_mul (36 : ℝ)
      have h3 := (hasDerivAt_pow 3 s).const_mul (32 : ℝ)
      have h4 := (hasDerivAt_pow 4 s).const_mul (10 : ℝ)
      exact ((((h0.sub h1).add h2).sub h3).add h4).congr_deriv (by unfold boxU'''; ring)
  · norm_num [boxU, boxU', boxU'', boxU''']
  · refine ⟨fun s => (1 / 3 : ℝ) * s ^ 3 - (2 / 3) * s ^ 4 + (3 / 5) * s ^ 5 -
        (4 / 15) * s ^ 6 + (1 / 21) * s ^ 7, ?_, by norm_num⟩
    intro s
    have h3 := (hasDerivAt_pow 3 s).const_mul (1 / 3 : ℝ)
    have h4 := (hasDerivAt_pow 4 s).const_mul (2 / 3 : ℝ)
    have h5 := (hasDerivAt_pow 5 s).const_mul (3 / 5 : ℝ)
    have h6 := (hasDerivAt_pow 6 s).const_mul (4 / 15 : ℝ)
    have h7 := (hasDerivAt_pow 7 s).const_mul (1 / 21 : ℝ)
    exact ((((h3.sub h4).add h5).sub h6).add h7).congr_deriv (by unfold boxU; ring)

/-- Machine-checked global `C^3` regularity (`ContDiff ℝ 3`) of the constant-extended glued repair
ramps `boxVGlued` (glued to `1/2` at `s = 1`) and `boxUGlued` (glued to `1/15` at `s = 1`). -/
theorem glued_ramps_contDiff_three :
    ContDiff ℝ 3 boxVGlued ∧ ContDiff ℝ 3 boxUGlued := by
  have hm := w0_and_repair_moments
  have hVd := hm.2.2.2.1
  have hVj := hm.2.2.2.2.1
  have hUd := hm.2.2.2.2.2.2.1
  have hUj := hm.2.2.2.2.2.2.2.1
  constructor
  · have h1 := hasDerivAt_piecewise_const_right (fun s => (hVd s).1) hVj.2.2.2.2.1 hVj.2.2.2.2.2.1
    have h2 := hasDerivAt_piecewise_const_right (fun s => (hVd s).2.1) hVj.2.2.2.2.2.1 hVj.2.2.2.2.2.2.1
    have h3 := hasDerivAt_piecewise_const_right (fun s => (hVd s).2.2) hVj.2.2.2.2.2.2.1 hVj.2.2.2.2.2.2.2
    have hc3 : Continuous (fun s : ℝ => if s ≤ 1 then boxV''' s else 0) :=
      Continuous.if_le (by unfold boxV'''; fun_prop) continuous_const continuous_id continuous_const
        fun x hx => by rw [hx, hVj.2.2.2.2.2.2.2]
    exact contDiff_three_of_derivs h1 h2 h3 hc3
  · have h1 := hasDerivAt_piecewise_const_right (fun s => (hUd s).1) hUj.2.2.2.1 hUj.2.2.2.2.1
    have h2 := hasDerivAt_piecewise_const_right (fun s => (hUd s).2.1) hUj.2.2.2.2.1 hUj.2.2.2.2.2.1
    have h3 := hasDerivAt_piecewise_const_right (fun s => (hUd s).2.2) hUj.2.2.2.2.2.1 hUj.2.2.2.2.2.2
    have hc3 : Continuous (fun s : ℝ => if s ≤ 1 then boxU''' s else 0) :=
      Continuous.if_le (by unfold boxU'''; fun_prop) continuous_const continuous_id continuous_const
        fun x hx => by rw [hx, hUj.2.2.2.2.2.2]
    exact contDiff_three_of_derivs h1 h2 h3 hc3

/-- Cone-1 and Cone-2 zero-negative-monomial barycentric bound proving
`u(3 - u^2)(1 - v^2)(5 - v^2) + v(3 - v^2)(1 - u^2)(5 - u^2) ≤ 10` for all `u, v ∈ [0, 1]`. -/
private theorem wp_kernel_le_ten {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u * (3 - u ^ 2) * (1 - v ^ 2) * (5 - v ^ 2) +
      v * (3 - v ^ 2) * (1 - u ^ 2) * (5 - u ^ 2) ≤ 10 := by
  -- WLOG u ≤ v by symmetry
  suffices hsym : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      u * (3 - u ^ 2) * (1 - v ^ 2) * (5 - v ^ 2) +
        v * (3 - v ^ 2) * (1 - u ^ 2) * (5 - u ^ 2) ≤ 10 by
    rcases le_total u v with h | h
    · exact hsym u v hu0 h hv1
    · have := hsym v u hv0 h hu1; linarith
  intro u v hu0 huv hv1
  let x := u
  let y := 1 - v
  let c := 1 - x - y
  have hx0 : 0 ≤ x := hu0
  have hy0 : 0 ≤ y := by linarith
  have hc0 : 0 ≤ c := by dsimp [x, y, c]; linarith
  by_cases hxy : x ≤ y
  · let a := x
    let b := y - x
    have ha0 : 0 ≤ a := hx0
    have hb0 : 0 ≤ b := by linarith
    have hsum : 2 * a + b + c = 1 := by dsimp [a, b, c, x, y]; ring
    have hu_eq : u = a := rfl
    have hv_eq : v = 1 - (a + b) := by dsimp [a, b, x, y]; ring
    have hpos1 : 0 ≤
        26*a^7 + 120*a^6*b + 91*a^6*c + 606*a^5*b^2 + 360*a^5*b*c + 123*a^5*c^2 +
        1168*a^4*b^3 + 1515*a^4*b^2*c := by positivity
    have hpos2 : 0 ≤
        414*a^4*b*c^2 + 80*a^4*c^3 +
        1046*a^3*b^4 + 2336*a^3*b^3*c + 1482*a^3*b^2*c^2 + 228*a^3*b*c^3 + 25*a^3*c^4 +
        480*a^2*b^5 := by positivity
    have hpos3 : 0 ≤
        1569*a^2*b^4*c + 1740*a^2*b^3*c^2 + 708*a^2*b^2*c^3 + 60*a^2*b*c^4 + 3*a^2*c^5 +
        110*a*b^6 + 480*a*b^5*c + 783*a*b^4*c^2 := by positivity
    have hpos4 : 0 ≤
        572*a*b^3*c^3 + 165*a*b^2*c^4 + 6*a*b*c^5 +
        10*b^7 + 55*b^6*c + 120*b^5*c^2 + 130*b^4*c^3 + 70*b^3*c^4 + 15*b^2*c^5 := by positivity
    have hid :
        10 - (u * (3 - u ^ 2) * (1 - v ^ 2) * (5 - v ^ 2) +
          v * (3 - v ^ 2) * (1 - u ^ 2) * (5 - u ^ 2)) =
        (26*a^7 + 120*a^6*b + 91*a^6*c + 606*a^5*b^2 + 360*a^5*b*c + 123*a^5*c^2 +
         1168*a^4*b^3 + 1515*a^4*b^2*c) +
        (414*a^4*b*c^2 + 80*a^4*c^3 +
         1046*a^3*b^4 + 2336*a^3*b^3*c + 1482*a^3*b^2*c^2 + 228*a^3*b*c^3 + 25*a^3*c^4 +
         480*a^2*b^5) +
        (1569*a^2*b^4*c + 1740*a^2*b^3*c^2 + 708*a^2*b^2*c^3 + 60*a^2*b*c^4 + 3*a^2*c^5 +
         110*a*b^6 + 480*a*b^5*c + 783*a*b^4*c^2) +
        (572*a*b^3*c^3 + 165*a*b^2*c^4 + 6*a*b*c^5 +
         10*b^7 + 55*b^6*c + 120*b^5*c^2 + 130*b^4*c^3 + 70*b^3*c^4 + 15*b^2*c^5) := by
      rw [hu_eq, hv_eq]
      have hc_eq : c = 1 - 2 * a - b := by linarith
      rw [hc_eq]; ring
    linarith [hpos1, hpos2, hpos3, hpos4, hid]
  · let a := y
    let b := x - y
    have ha0 : 0 ≤ a := hy0
    have hb0 : 0 ≤ b := by linarith
    have hu_eq : u = a + b := by dsimp [a, b, x, y]; ring
    have hv_eq : v = 1 - a := by dsimp [a, y]; ring
    have hpos1 : 0 ≤
        26*a^7 + 62*a^6*b + 91*a^6*c + 432*a^5*b^2 + 186*a^5*b*c + 123*a^5*c^2 +
        972*a^4*b^3 + 1080*a^4*b^2*c := by positivity
    have hpos2 : 0 ≤
        201*a^4*b*c^2 + 80*a^4*c^3 +
        944*a^3*b^4 + 1944*a^3*b^3*c + 1056*a^3*b^2*c^2 + 92*a^3*b*c^3 + 25*a^3*c^4 +
        456*a^2*b^5 := by positivity
    have hpos3 : 0 ≤
        1416*a^2*b^4*c + 1452*a^2*b^3*c^2 + 504*a^2*b^2*c^3 + 15*a^2*b*c^4 + 3*a^2*c^5 +
        108*a*b^6 + 456*a*b^5*c + 708*a*b^4*c^2 := by positivity
    have hpos4 : 0 ≤
        480*a*b^3*c^3 + 120*a*b^2*c^4 +
        10*b^7 + 54*b^6*c + 114*b^5*c^2 + 118*b^4*c^3 + 60*b^3*c^4 + 12*b^2*c^5 := by positivity
    have hid :
        10 - (u * (3 - u ^ 2) * (1 - v ^ 2) * (5 - v ^ 2) +
          v * (3 - v ^ 2) * (1 - u ^ 2) * (5 - u ^ 2)) =
        (26*a^7 + 62*a^6*b + 91*a^6*c + 432*a^5*b^2 + 186*a^5*b*c + 123*a^5*c^2 +
         972*a^4*b^3 + 1080*a^4*b^2*c) +
        (201*a^4*b*c^2 + 80*a^4*c^3 +
         944*a^3*b^4 + 1944*a^3*b^3*c + 1056*a^3*b^2*c^2 + 92*a^3*b*c^3 + 25*a^3*c^4 +
         456*a^2*b^5) +
        (1416*a^2*b^4*c + 1452*a^2*b^3*c^2 + 504*a^2*b^2*c^3 + 15*a^2*b*c^4 + 3*a^2*c^5 +
         108*a*b^6 + 456*a*b^5*c + 708*a*b^4*c^2) +
        (480*a*b^3*c^3 + 120*a*b^2*c^4 +
         10*b^7 + 54*b^6*c + 114*b^5*c^2 + 118*b^4*c^3 + 60*b^3*c^4 + 12*b^2*c^5) := by
      rw [hu_eq, hv_eq]
      have hc_eq : c = 1 - 2 * a - b := by dsimp [a, b, c, x, y]; ring
      rw [hc_eq]; ring
    linarith [hpos1, hpos2, hpos3, hpos4, hid]

/-- Cone-1 and Cone-2 zero-negative-monomial barycentric bound proving
`u(9 + 5 u^2)(1 - v^2)(23 + 5 v^2) + v(9 + 5 v^2)(1 - u^2)(23 + 5 u^2) ≤ 322` on `[0, 1]^2`. -/
private theorem wm_kernel_le_322 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u * (9 + 5 * u ^ 2) * (1 - v ^ 2) * (23 + 5 * v ^ 2) +
      v * (9 + 5 * v ^ 2) * (1 - u ^ 2) * (23 + 5 * u ^ 2) ≤ 322 := by
  suffices hsym : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      u * (9 + 5 * u ^ 2) * (1 - v ^ 2) * (23 + 5 * v ^ 2) +
        v * (9 + 5 * v ^ 2) * (1 - u ^ 2) * (23 + 5 * u ^ 2) ≤ 322 by
    rcases le_total u v with h | h
    · exact hsym u v hu0 h hv1
    · have := hsym v u hv0 h hu1; linarith
  intro u v hu0 huv hv1
  let x := u
  let y := 1 - v
  let c := 1 - x - y
  have hx0 : 0 ≤ x := hu0
  have hy0 : 0 ≤ y := by linarith
  have hc0 : 0 ≤ c := by dsimp [x, y, c]; linarith
  by_cases hxy : x ≤ y
  · let a := x
    let b := y - x
    have ha0 : 0 ≤ a := hx0
    have hb0 : 0 ≤ b := by linarith
    have hu_eq : u = a := rfl
    have hv_eq : v = 1 - (a + b) := by dsimp [a, b, x, y]; ring
    have hpos1 : 0 ≤
        17354*a^7 + 68856*a^6*b + 60739*a^6*c + 119550*a^5*b^2 + 206568*a^5*b*c + 86835*a^5*c^2 +
        114832*a^4*b^3 + 298875*a^4*b^2*c + 249918*a^4*b*c^2 := by positivity
    have hpos2 : 0 ≤
        65240*a^4*c^3 +
        65414*a^3*b^4 + 229664*a^3*b^3*c + 292746*a^3*b^2*c^2 + 155556*a^3*b*c^3 + 27265*a^3*c^4 +
        22080*a^2*b^5 + 98121*a^2*b^4*c + 170220*a^2*b^3*c^2 := by positivity
    have hpos3 : 0 ≤
        140244*a^2*b^2*c^3 + 52092*a^2*b*c^4 + 6027*a^2*c^5 +
        4094*a*b^6 + 22080*a*b^5*c + 48807*a*b^4*c^2 + 55388*a*b^3*c^3 + 32757*a*b^2*c^4 +
        8742*a*b*c^5 := by positivity
    have hpos4 : 0 ≤
        552*a*c^6 +
        322*b^7 + 2047*b^6*c + 5520*b^5*c^2 + 8050*b^4*c^3 + 6670*b^3*c^4 + 2967*b^2*c^5 +
        552*b*c^6 := by positivity
    have hid :
        322 - (u * (9 + 5 * u ^ 2) * (1 - v ^ 2) * (23 + 5 * v ^ 2) +
          v * (9 + 5 * v ^ 2) * (1 - u ^ 2) * (23 + 5 * u ^ 2)) =
        (17354*a^7 + 68856*a^6*b + 60739*a^6*c + 119550*a^5*b^2 + 206568*a^5*b*c + 86835*a^5*c^2 +
         114832*a^4*b^3 + 298875*a^4*b^2*c + 249918*a^4*b*c^2) +
        (65240*a^4*c^3 +
         65414*a^3*b^4 + 229664*a^3*b^3*c + 292746*a^3*b^2*c^2 + 155556*a^3*b*c^3 + 27265*a^3*c^4 +
         22080*a^2*b^5 + 98121*a^2*b^4*c + 170220*a^2*b^3*c^2) +
        (140244*a^2*b^2*c^3 + 52092*a^2*b*c^4 + 6027*a^2*c^5 +
         4094*a*b^6 + 22080*a*b^5*c + 48807*a*b^4*c^2 + 55388*a*b^3*c^3 + 32757*a*b^2*c^4 +
         8742*a*b*c^5) +
        (552*a*c^6 +
         322*b^7 + 2047*b^6*c + 5520*b^5*c^2 + 8050*b^4*c^3 + 6670*b^3*c^4 + 2967*b^2*c^5 +
         552*b*c^6) := by
      rw [hu_eq, hv_eq]
      have hc_eq : c = 1 - 2 * a - b := by dsimp [a, b, c, x, y]; ring
      rw [hc_eq]; ring
    linarith [hpos1, hpos2, hpos3, hpos4, hid]
  · let a := y
    let b := x - y
    have ha0 : 0 ≤ a := hy0
    have hb0 : 0 ≤ b := by linarith
    have hu_eq : u = a + b := by dsimp [a, b, x, y]; ring
    have hv_eq : v = 1 - a := by dsimp [a, y]; ring
    have hpos1 : 0 ≤
        17354*a^7 + 52622*a^6*b + 60739*a^6*c + 70848*a^5*b^2 + 157866*a^5*b*c + 86835*a^5*c^2 +
        57468*a^4*b^3 + 177120*a^4*b^2*c + 184257*a^4*b*c^2 := by positivity
    have hpos2 : 0 ≤
        65240*a^4*c^3 +
        31856*a^3*b^4 + 114936*a^3*b^3*c + 161424*a^3*b^2*c^2 + 105404*a^3*b*c^3 + 27265*a^3*c^4 +
        12264*a^2*b^5 + 47784*a^2*b^4*c + 76860*a^2*b^3*c^2 := by positivity
    have hpos3 : 0 ≤
        65016*a^2*b^2*c^3 + 29703*a^2*b*c^4 + 6027*a^2*c^5 +
        2940*a*b^6 + 12264*a*b^5*c + 21108*a*b^4*c^2 + 19392*a*b^3*c^3 + 10368*a*b^2*c^4 +
        3312*a*b*c^5 := by positivity
    have hpos4 : 0 ≤
        552*a*c^6 +
        322*b^7 + 1470*b^6*c + 2730*b^5*c^2 + 2590*b^4*c^3 + 1260*b^3*c^4 + 252*b^2*c^5 := by
      positivity
    have hid :
        322 - (u * (9 + 5 * u ^ 2) * (1 - v ^ 2) * (23 + 5 * v ^ 2) +
          v * (9 + 5 * v ^ 2) * (1 - u ^ 2) * (23 + 5 * u ^ 2)) =
        (17354*a^7 + 52622*a^6*b + 60739*a^6*c + 70848*a^5*b^2 + 157866*a^5*b*c + 86835*a^5*c^2 +
         57468*a^4*b^3 + 177120*a^4*b^2*c + 184257*a^4*b*c^2) +
        (65240*a^4*c^3 +
         31856*a^3*b^4 + 114936*a^3*b^3*c + 161424*a^3*b^2*c^2 + 105404*a^3*b*c^3 + 27265*a^3*c^4 +
         12264*a^2*b^5 + 47784*a^2*b^4*c + 76860*a^2*b^3*c^2) +
        (65016*a^2*b^2*c^3 + 29703*a^2*b*c^4 + 6027*a^2*c^5 +
         2940*a*b^6 + 12264*a*b^5*c + 21108*a*b^4*c^2 + 19392*a*b^3*c^3 + 10368*a*b^2*c^4 +
         3312*a*b*c^5) +
        (552*a*c^6 +
         322*b^7 + 1470*b^6*c + 2730*b^5*c^2 + 2590*b^4*c^3 + 1260*b^3*c^4 + 252*b^2*c^5) := by
      rw [hu_eq, hv_eq]
      have hc_eq : c = 1 - 2 * a - b := by dsimp [a, b, c, x, y]; ring
      rw [hc_eq]; ring
    linarith [hpos1, hpos2, hpos3, hpos4, hid]

/-- Admissible `C^1` symmetric conducting-box wall-normal mask: `w` has continuous derivative `dw`
everywhere on `ℝ` (guaranteeing that the `flow2` kernel is continuous and hence bounded on
`[0, 1]^2`), vanishes at both walls `w(0) = w(1) = 0`, is symmetric `w(t) = w(1 - t)`, is
nonnegative on `[0, 1]`, and has unit integral witnessed by an antiderivative `F` with
`HasDerivAt F (w t) t` and `F 1 - F 0 = 1`. -/
def IsAdmissibleBoxMask (w dw : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt w (dw t) t) ∧
    Continuous dw ∧
    w 0 = 0 ∧ w 1 = 0 ∧
    (∀ t : ℝ, w t = w (1 - t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t) ∧
    (∃ F : ℝ → ℝ, (∀ t : ℝ, HasDerivAt F (w t) t) ∧ F 1 - F 0 = 1)

/-- Exact conducting-box midpoint-plane `flow2` supremum observable
`M_2(w) = sup_{(y, z) ∈ [0, 1]^2} (5/4)(|w'(y) w(z)| + |w(y) w'(z)|)`. -/
noncomputable def flow2Observable (w dw : ℝ → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Set.Icc (0 : ℝ) 1,
    v = (5 / 4 : ℝ) * (|dw y * w z| + |w y * dw z|) }

/-- Well-posedness of `flow2Observable` on `IsAdmissibleBoxMask`: for EVERY admissible `C^1` mask
`(w, dw)`, the `flow2` kernel image on `[0, 1]^2` is bounded above (so `sSup` never degenerates to
`0` on an unbounded set), and every point evaluation is bounded by `flow2Observable w dw`. -/
theorem IsAdmissibleBoxMask.le_flow2Observable {w dw : ℝ → ℝ} (hadm : IsAdmissibleBoxMask w dw)
    {y z : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (5 / 4 : ℝ) * (|dw y * w z| + |w y * dw z|) ≤ flow2Observable w dw := by
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t => (hadm.1 t).continuousAt
  have hdw_cont : Continuous dw := hadm.2.1
  let f : ℝ × ℝ → ℝ := fun p => (5 / 4 : ℝ) * (|dw p.1 * w p.2| + |w p.1 * dw p.2|)
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hbdd_img : BddAbove (f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (hcomp.image hf_cont).bddAbove
  have hset_eq :
      { v : ℝ | ∃ y ∈ Set.Icc (0 : ℝ) 1, ∃ z ∈ Set.Icc (0 : ℝ) 1,
        v = (5 / 4 : ℝ) * (|dw y * w z| + |w y * dw z|) } =
      f '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext v; constructor
    · rintro ⟨y', hy', z', hz', rfl⟩; exact ⟨(y', z'), ⟨hy', hz'⟩, rfl⟩
    · rintro ⟨⟨y', z'⟩, ⟨hy', hz'⟩, rfl⟩; exact ⟨y', hy', z', hz', rfl⟩
  unfold flow2Observable
  rw [hset_eq]
  exact le_csSup hbdd_img ⟨(y, z), ⟨hy, hz⟩, rfl⟩

/-- **Main Theorem (Exact `5/64` Non-Convexity of the Conducting-Box `flow2` Observable)**:
For the symmetric degree-4 admissible masks `w_+(t) = 5 t(1-t) + 5 t^2(1-t)^2`,
`w_-(t) = 7 t(1-t) - 5 t^2(1-t)^2`, and midpoint `w_0(t) = 6 t(1-t) = (w_+ + w_-)/2`:
1. All three masks satisfy `IsAdmissibleBoxMask` (exact `HasDerivAt` derivative identities, wall
   vanishing, symmetry, nonnegativity on `[0, 1]`, and unit integral via exact antiderivatives),
2. `w_0 = (w_+ + w_-) / 2` and `w_0' = (w_+' + w_-') / 2`,
3. `flow2Observable w_+ w_+' ≤ 625/64`, `flow2Observable w_- w_-' ≤ 805/64`, and
   `720/64 ≤ flow2Observable w_0 w_0'`,
4. Strict midpoint non-convexity gap:
   `5/64 ≤ flow2Observable w_0 w_0' - (flow2Observable w_+ w_+' + flow2Observable w_- w_-') / 2`. -/
theorem flow2_exact_nonconvexity_five_sixty_fourths :
    let wp := fun t : ℝ => 5 * (t * (1 - t)) + 5 * (t * (1 - t)) ^ 2
    let dwp := fun t : ℝ => (1 - 2 * t) * (5 + 10 * (t * (1 - t)))
    let wm := fun t : ℝ => 7 * (t * (1 - t)) - 5 * (t * (1 - t)) ^ 2
    let dwm := fun t : ℝ => (1 - 2 * t) * (7 - 10 * (t * (1 - t)))
    let w0 := fun t : ℝ => 6 * (t * (1 - t))
    let dw0 := fun t : ℝ => 6 * (1 - 2 * t)
    IsAdmissibleBoxMask wp dwp ∧
      IsAdmissibleBoxMask wm dwm ∧
      IsAdmissibleBoxMask w0 dw0 ∧
      (∀ t : ℝ, (wp t + wm t) / 2 = w0 t ∧ (dwp t + dwm t) / 2 = dw0 t) ∧
      flow2Observable wp dwp ≤ 625 / 64 ∧
      flow2Observable wm dwm ≤ 805 / 64 ∧
      720 / 64 ≤ flow2Observable w0 dw0 ∧
      (5 : ℝ) / 64 ≤
        flow2Observable w0 dw0 - (flow2Observable wp dwp + flow2Observable wm dwm) / 2 := by
  intro wp dwp wm dwm w0 dw0
  have hdz : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hwp_adm : IsAdmissibleBoxMask wp dwp := by
    refine ⟨?_, by dsimp only [dwp]; fun_prop, by norm_num [wp], by norm_num [wp],
      fun t => by dsimp [wp]; ring, ?_, ?_⟩
    · intro t
      have h1 := (hdz t).const_mul (5 : ℝ)
      have h2 := ((hdz t).pow 2).const_mul (5 : ℝ)
      exact (h1.add h2).congr_deriv (by dsimp only [dwp]; ring)
    · rintro t ⟨ht0, ht1⟩
      dsimp [wp]
      have hz : 0 ≤ t * (1 - t) := by nlinarith
      positivity
    · refine ⟨fun t => (5 / 2 : ℝ) * t ^ 2 - (5 / 2) * t ^ 4 + t ^ 5, ?_, by norm_num⟩
      intro t
      have h2 := ((hasDerivAt_pow 2 t).const_mul (5 / 2 : ℝ))
      have h4 := ((hasDerivAt_pow 4 t).const_mul (5 / 2 : ℝ))
      have h5 := hasDerivAt_pow 5 t
      exact ((h2.sub h4).add h5).congr_deriv (by dsimp only [wp]; ring)
  have hwm_adm : IsAdmissibleBoxMask wm dwm := by
    refine ⟨?_, by dsimp only [dwm]; fun_prop, by norm_num [wm], by norm_num [wm],
      fun t => by dsimp [wm]; ring, ?_, ?_⟩
    · intro t
      have h1 := (hdz t).const_mul (7 : ℝ)
      have h2 := ((hdz t).pow 2).const_mul (5 : ℝ)
      exact (h1.sub h2).congr_deriv (by dsimp only [dwm]; ring)
    · rintro t ⟨ht0, ht1⟩
      dsimp [wm]
      have hz0 : 0 ≤ t * (1 - t) := by nlinarith
      have hz1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      nlinarith
    · refine ⟨fun t => (7 / 2 : ℝ) * t ^ 2 - 4 * t ^ 3 + (5 / 2) * t ^ 4 - t ^ 5, ?_, by norm_num⟩
      intro t
      have h2 := ((hasDerivAt_pow 2 t).const_mul (7 / 2 : ℝ))
      have h3 := ((hasDerivAt_pow 3 t).const_mul (4 : ℝ))
      have h4 := ((hasDerivAt_pow 4 t).const_mul (5 / 2 : ℝ))
      have h5 := hasDerivAt_pow 5 t
      exact (((h2.sub h3).add h4).sub h5).congr_deriv (by dsimp only [wm]; ring)
  have hw0_adm : IsAdmissibleBoxMask w0 dw0 := by
    refine ⟨?_, by dsimp only [dw0]; fun_prop, by norm_num [w0], by norm_num [w0],
      fun t => by dsimp [w0]; ring, ?_, ?_⟩
    · intro t
      exact (hdz t).const_mul (6 : ℝ)
    · rintro t ⟨ht0, ht1⟩
      dsimp [w0]; nlinarith
    · refine ⟨fun t => 3 * t ^ 2 - 2 * t ^ 3, ?_, by norm_num⟩
      intro t
      have h2 := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
      have h3 := ((hasDerivAt_pow 3 t).const_mul (2 : ℝ))
      exact (h2.sub h3).congr_deriv (by dsimp only [w0]; ring)
  have hwp_pt : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      (5 / 4) * (|dwp y * wp z| + |wp y * dwp z|) ≤ 625 / 64 := by
    intro y z hy0 hy1 hz0 hz1
    let u := |1 - 2 * y|
    let v := |1 - 2 * z|
    have hu0 : 0 ≤ u := abs_nonneg _
    have hv0 : 0 ≤ v := abs_nonneg _
    have hu1 : u ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv1 : v ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hyz : y * (1 - y) = (1 - u ^ 2) / 4 := by
      dsimp [u]; rw [sq_abs]; ring
    have hzz : z * (1 - z) = (1 - v ^ 2) / 4 := by
      dsimp [v]; rw [sq_abs]; ring
    have hwp_y : 0 ≤ 5 * (y * (1 - y)) + 5 * (y * (1 - y)) ^ 2 := by
      have : 0 ≤ y * (1 - y) := by nlinarith
      positivity
    have hwp_z : 0 ≤ 5 * (z * (1 - z)) + 5 * (z * (1 - z)) ^ 2 := by
      have : 0 ≤ z * (1 - z) := by nlinarith
      positivity
    have h5_y : 0 ≤ 5 + 10 * (y * (1 - y)) := by
      have : 0 ≤ y * (1 - y) := by nlinarith
      linarith
    have h5_z : 0 ≤ 5 + 10 * (z * (1 - z)) := by
      have : 0 ≤ z * (1 - z) := by nlinarith
      linarith
    have habs1 : |((1 - 2 * y) * (5 + 10 * (y * (1 - y)))) *
        (5 * (z * (1 - z)) + 5 * (z * (1 - z)) ^ 2)| =
        (25 / 32) * (u * (3 - u ^ 2) * (1 - v ^ 2) * (5 - v ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h5_y, abs_of_nonneg hwp_z]
      change u * (5 + 10 * (y * (1 - y))) * (5 * (z * (1 - z)) + 5 * (z * (1 - z)) ^ 2) = _
      rw [hyz, hzz]; ring
    have habs2 : |(5 * (y * (1 - y)) + 5 * (y * (1 - y)) ^ 2) *
        ((1 - 2 * z) * (5 + 10 * (z * (1 - z))))| =
        (25 / 32) * (v * (3 - v ^ 2) * (1 - u ^ 2) * (5 - u ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hwp_y, abs_of_nonneg h5_z]
      change (5 * (y * (1 - y)) + 5 * (y * (1 - y)) ^ 2) * (v * (5 + 10 * (z * (1 - z)))) = _
      rw [hyz, hzz]; ring
    dsimp only [wp, dwp]
    rw [habs1, habs2]
    have hker := wp_kernel_le_ten hu0 hu1 hv0 hv1
    linarith
  have hwm_pt : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
      (5 / 4) * (|dwm y * wm z| + |wm y * dwm z|) ≤ 805 / 64 := by
    intro y z hy0 hy1 hz0 hz1
    let u := |1 - 2 * y|
    let v := |1 - 2 * z|
    have hu0 : 0 ≤ u := abs_nonneg _
    have hv0 : 0 ≤ v := abs_nonneg _
    have hu1 : u ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hv1 : v ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hyz : y * (1 - y) = (1 - u ^ 2) / 4 := by
      dsimp [u]; rw [sq_abs]; ring
    have hzz : z * (1 - z) = (1 - v ^ 2) / 4 := by
      dsimp [v]; rw [sq_abs]; ring
    have hpy : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hpz : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hny : 0 ≤ y * (1 - y) := by nlinarith
    have hnz : 0 ≤ z * (1 - z) := by nlinarith
    have hwm_y : 0 ≤ 7 * (y * (1 - y)) - 5 * (y * (1 - y)) ^ 2 := by nlinarith
    have hwm_z : 0 ≤ 7 * (z * (1 - z)) - 5 * (z * (1 - z)) ^ 2 := by nlinarith
    have h7_y : 0 ≤ 7 - 10 * (y * (1 - y)) := by linarith
    have h7_z : 0 ≤ 7 - 10 * (z * (1 - z)) := by linarith
    have habs1 : |((1 - 2 * y) * (7 - 10 * (y * (1 - y)))) *
        (7 * (z * (1 - z)) - 5 * (z * (1 - z)) ^ 2)| =
        (1 / 32) * (u * (9 + 5 * u ^ 2) * (1 - v ^ 2) * (23 + 5 * v ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h7_y, abs_of_nonneg hwm_z]
      change u * (7 - 10 * (y * (1 - y))) * (7 * (z * (1 - z)) - 5 * (z * (1 - z)) ^ 2) = _
      rw [hyz, hzz]; ring
    have habs2 : |(7 * (y * (1 - y)) - 5 * (y * (1 - y)) ^ 2) *
        ((1 - 2 * z) * (7 - 10 * (z * (1 - z))))| =
        (1 / 32) * (v * (9 + 5 * v ^ 2) * (1 - u ^ 2) * (23 + 5 * u ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hwm_y, abs_of_nonneg h7_z]
      change (7 * (y * (1 - y)) - 5 * (y * (1 - y)) ^ 2) * (v * (7 - 10 * (z * (1 - z)))) = _
      rw [hyz, hzz]; ring
    dsimp only [wm, dwm]
    rw [habs1, habs2]
    have hker := wm_kernel_le_322 hu0 hu1 hv0 hv1
    linarith
  have hobs_wp : flow2Observable wp dwp ≤ 625 / 64 := by
    unfold flow2Observable
    apply csSup_le
    · exact ⟨0, 0, ⟨le_rfl, by norm_num⟩, 0, ⟨le_rfl, by norm_num⟩, by norm_num [wp, dwp]⟩
    · rintro v ⟨y, ⟨hy0, hy1⟩, z, ⟨hz0, hz1⟩, rfl⟩
      exact hwp_pt y z hy0 hy1 hz0 hz1
  have hobs_wm : flow2Observable wm dwm ≤ 805 / 64 := by
    unfold flow2Observable
    apply csSup_le
    · exact ⟨0, 0, ⟨le_rfl, by norm_num⟩, 0, ⟨le_rfl, by norm_num⟩, by norm_num [wm, dwm]⟩
    · rintro v ⟨y, ⟨hy0, hy1⟩, z, ⟨hz0, hz1⟩, rfl⟩
      exact hwm_pt y z hy0 hy1 hz0 hz1
  have hobs_w0 : 720 / 64 ≤ flow2Observable w0 dw0 := by
    unfold flow2Observable
    apply le_csSup
    · refine ⟨45 / 2, ?_⟩
      rintro v ⟨y, ⟨hy0, hy1⟩, z, ⟨hz0, hz1⟩, rfl⟩
      have hwy : 0 ≤ w0 y ∧ w0 y ≤ 3 / 2 := by
        dsimp [w0]; constructor <;> nlinarith [sq_nonneg (y - 1 / 2)]
      have hwz : 0 ≤ w0 z ∧ w0 z ≤ 3 / 2 := by
        dsimp [w0]; constructor <;> nlinarith [sq_nonneg (z - 1 / 2)]
      have hdy : |dw0 y| ≤ 6 := by
        dsimp [dw0]; rw [abs_le]; constructor <;> linarith
      have hdz' : |dw0 z| ≤ 6 := by
        dsimp [dw0]; rw [abs_le]; constructor <;> linarith
      have h1 : |dw0 y * w0 z| ≤ 9 := by
        rw [abs_mul, abs_of_nonneg hwz.1]; nlinarith [abs_nonneg (dw0 y)]
      have h2 : |w0 y * dw0 z| ≤ 9 := by
        rw [abs_mul, abs_of_nonneg hwy.1]; nlinarith [abs_nonneg (dw0 z)]
      linarith
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num [w0, dw0]⟩
  refine ⟨hwp_adm, hwm_adm, hw0_adm, fun t => ⟨by dsimp [wp, wm, w0]; ring, by dsimp [dwp, dwm, dw0]; ring⟩,
    hobs_wp, hobs_wm, hobs_w0, by linarith⟩

end

end Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers
