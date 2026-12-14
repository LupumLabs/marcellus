import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mhd.Frontiers.GyroscopicKypPeanoSplineFrontiers
import Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Band KYP, Anisotropic Corner Stokes, and Conducting-Box Frontiers

Machine-checked real-algebraic, matrix-analytic, and variational theorems covering Beltrami-Hall
symbols, oblique unimodular Lyapunov collapse, finite-band KYP barriers, Gram-anchored periodic
Stein stability, two-temperature shock radii extractors, anisotropic corner Stokes bounds, and
relaxed single-cell conducting-box row-sum observables, with zero `sorry` and zero external axioms:

1. **Section 1 (Beltrami-Hall & 2A + signed-staggered Nyquist Hall Schur Algebra)**:
   - Exact zero-free Beltrami benchmark `B_nv` minimum `2 - 1 / sqrt 2` (`beltrami_nonvanishing_field_min_norm`).
   - Exact `3 x 3` Hall symbol inverse `M(k)^{-1}` (`hall_pointwise_exact_inverse`).
   - All-`m` Chebyshev Pell identity and reciprocal parity identity
     (`chebyshev_pell_identity`, `chebyshev_reciprocal_parity`).
   - **Centered vs. Signed-Staggered Normal Hall Symbol Nyquist Dichotomy**:
     exact instantiation with `s_3(k) = 2 sin(pi k / (2m))` vs. centered `sin(2 pi k / (2m))`,
     proving the normalized alternating Nyquist sum equals `(-1)^m * (-1) / (m * (17 + 4 t))`
     (algebraic magnitude `1 / (m * (17 + 4 t)) > 0`) for signed-staggered vs. exact `0` for
     centered (`signed_staggered_hall_nyquist_dichotomy`).
2. **Section 2 (All-Even-`d` Unimodular Mixing, Treewidth Collapse & Conditioning Obstruction)**:
   - Infinite-family Theorem TW for ALL even dimensions `d = 2 * m >= 4`: unimodular
     `W_d = e e^T + diag(0, 1, ..., 1)` (`unimodularMixingW_mul_inv`), `J_d = diag(J_2, 2 J_2, ..., m J_2)`,
     uniform `K_d` metric `M_d = W_d^T W_d`, exact `2 x 2` off-diagonal commutator coercivity
     `||[J_d, D]||_F^2 >= ||D_perp||_F^2` (`all_even_commutator_coercivity`), and total
     relabeling-invariant treewidth-`(d - 1)` collapse for EVERY `|K| >= 4 (d + 3)`
     (`all_even_treewidth_total_collapse`).
   - Unconditional impossibility of `d`-uniform conditioning (`kappa_2(W^T W) >= d / 2`) for any
     integer unimodular matrix `W` (`W * WInv = 1`) enforcing total off-diagonal Lyapunov collapse
     against `J_d`: derives block support from total collapse (`total_collapse_implies_block_support`),
     derives `lam_min <= 1` from integer unimodularity (`unimodular_min_rayleigh_le_one`),
     and composes them into `total_collapse_unimodular_conditioning_lower_bound`.
3. **Section 3 (Finite-Band KYP Barriers, Intertwined Trace Compression & Period-4 Cyclic Stein)**:
   - Exact lifted `6 x 6` linear KYP dual `(K10b)` directly on `gyroKypBlock6` along the rational
     dual-barrier curve `(W(h), V(h), lambda(h))` obeying `64 W^2 rho (7 - 5 rho) = 147`, proving
     simultaneous PSD infeasibility of the endpoint pair `(W(h), V(h))` for every `t < 4/3`
     (`finite_band_kyp_lifted_dual_and_crossover`).
   - Exact onset primal witness (`W^2 > 147/128`), `c2 = 1/2` midpoint infeasibility lemma
     (`finite_band_kyp_onset_and_midpoint_witness`), and strict primal `W = 4, rho = 4/3, t = 1333/1000`
     witness with certified margin `>= 1/144000` at both `omega = 4` and `omega = 16/3`
     (`finite_band_kyp_strict_primal_witness_w4`).
   - **Universal All-Even-`d` Intertwined Trace-Compression Theorem & Simultaneous Infeasibility**:
     for EVERY `m >= 1`, EVERY symmetric `C_11, C_22`, EVERY skew-symmetric `S_11, S_22`, EVERY
     orthogonal `Q` (`Q^T Q = Q Q^T = I_m`) intertwining `S_11, S_22` (`Q S_22 = S_11 Q`), and
     EVERY `sigma : ℝ`, trace averaging over `(e_i, Q^T e_i)` compresses the full `6m x 6m`
     coupled gyroscopic KYP quadratic form (using both actual off-diagonal blocks `A_12` and
     `A_21 = A_12^T`) identically to `m` times `gyroKypBlock6` at frequency `sigma * omega`
     (`all_even_intertwined_kyp_trace_compression`), immediately refuting simultaneous `6m x 6m`
     PSD at `(W(h)/sigma, V(h)/sigma)` for every `t < 4/3`
     (`all_even_intertwined_kyp_simultaneous_infeasibility`).
   - **Anti-Intertwined `d = 4` Skew-Storage Obstruction**: exact `4 x 4` real Hermitian
     Schur complement identities for `S = [[a J_2, -I_2], [I_2, -a J_2]]` and
     `C = [[c1 I_2, g I_2 + h J_2], [g I_2 - h J_2, c2 I_2]]`, proving the exact `-4 a g omega`
     imaginary drift (under `J_2 = [[0, -1], [1, 0]]` representing `+i`) and strict determinant
     penalty `-16 a^2 g^2 omega^2` (`anti_intertwined_d4_hermitian_schur_obstruction`).
   - Full period-4, `d = 4` Gram-anchored cyclic Stein witness: all four factors
     `A_0..3`, exact 4-phase monodromy `T_3 T_2 T_1 T_0 = (1/16) I_4`, all four cyclic SPD metrics
     `N_0..3` via their exact 4-block Gram sums anchored by `16 U`, all four exact cyclic Stein
     identities `4 N_j - A_j^T N_{(j+1)%4} A_j = 1020 R` (`R = U^T U`, row-0 Gershgorin margin `-1`),
     and rank-2 dual refutation of every constant SPD metric `P`
     (`period4_gram_anchored_stein_and_constant_metric_refutation`).
4. **Section 4 (Two-Temperature Shock Envelopes, Radii-Polynomial Extractor & Sonic Algebra)**:
   - Parameter-uniform nonlocal envelopes on `a ∈ [1/4, 3/4]` and positive radii-polynomial
     threshold extractor (`two_temp_shock_envelopes_and_radii_extractor`).
   - Exact interior sonic surface `D = (8 u^2 - 5 J u + 2 T) / 3 = 0`, downstream
     `D_+(s) = (s + 3)(19 - 15 s) / (80 s^2)` with exact derivative `D_+'(19/15) = -180 / 361`,
     and blocking-equilibria counterexample `g(x) = x (1 - x) (1 - 8 x (1 - x))` with matching
     endpoint values and derivatives `g'(0) = f'(0) = 1`, `g'(1) = f'(1) = -1` yet interior roots
     `(2 ± sqrt 2) / 4 ∈ (0, 1)` (`two_temp_sonic_surface_and_blocking_counterexample`).
5. **Section 5 (Anisotropic Stokes Moment Map, Conditional Fortin Assembly `3/118`, Hanging Face `268 I`, & Anisotropic Corner)**:
   - Exact shifted-Legendre `Q_4` moment map basis `G_0, G_1, G_2` vanishing at `{0, 1}`, all 36
     exact `[0, 1]` Gram integral identities for `N, M, D`, PSD certificates `(5/3) N - M >= 0`
     and `171 N - D >= 0`, transverse lift constant `880/9 < 100` (`C_1 <= 10`), and a
     **conditional** two-stage Fortin assembly estimate yielding
     `(3/118) <= b v_tot q / (normQ q * normV v_tot)` (strictly sharpening `1/40`) given supplied
     bubble/layer lifts obeying the bubble energy bound (`<= (8/3) * normQ q`), divergence bound
     (`div0 <= normV v_0`), residual bound (`res <= normQ q + div0`), layer-lift energy bound
     (`<= 10 * res`), triangle inequality, and exact pairing `b v_tot q = normQ q ^ 2` (yielding
     an inf-sup lower bound `beta_h >= 3/118` whenever such a lift exists for every nonzero
     pressure `q`; `q4_moment_map_and_two_stage_layer_fortin_bound`).
   - Exact 1D cubic hanging-face basis `f_0, f_1` vanishing at `{0, 1}` with sub-interval Kronecker
     fluxes on `[0, 1/2]` and `[1/2, 1]`, exact `[0, 1]` mass/stiffness Gram integrals `M_f, D_f`,
     exact tensor-product assembly `E = 3 (M_f ⊗ M_f) + (1/2) (D_f ⊗ M_f + M_f ⊗ D_f)`, and
     Hadamard diagonalization with eigenvalues `{1872/25, 29696/175, 29696/175, 65536/245}` proving
     `E <= 268 I` (`hanging_face_five_cell_hadamard_bound`).
   - Exact degree-`k` Christoffel sum `(k + 1)^2`, 1D degree-4 Christoffel trace inequality on
     arbitrary `[a, b]`, 1D zero-boundary Poincare-flux inequality on `[0, L]`, a **conditional**
     2D corner-pressure pairing estimate `b_vq^2 / ((ex ey (1 - ex ey)) E_tot) <= cornerUpper4 ex ey`
     given wing-cell flux/energy premises (`flux_x^2 <= (25/3)*(ey^3/(1-ex))*E_x`,
     `flux_y^2 <= (25/3)*(ex^3/(1-ey))*E_y`, `E_x + E_y <= E_tot`), independent-width ceiling
     `(200/9) * (ey^2 / ex + ex^2 / ey)`, isotropic specialization `<= (400/9) eps` (and
     `<= (400/7) eps` in 3D), and breakdown `25/3 < cornerUpper4 (eps^2) eps` along the parabolic
     Hartmann-Shercliff curve (`christoffel_corner_and_hartmann_shercliff_scaling`).
6. **Section 6 (Relaxed Single-Cell Conducting-Box Row-Sum Observable, Finite Sampling, Peano Kernel, & Degree-10 Mask)**:
   - Exact relaxed single-cell 3D conducting-box Jacobian row-sum observable `conductingBoxRowSum`
     (which maximizes independently over all 36 unit-bounded cell-local face-flux coefficients,
     without enforcing a global divergence-free circulation or the `w'(0) = 2` seam condition),
     reflection symmetry reducing `[0, 1]^3` to `[0, 1/2]^3`, and **Finite Spatial Sampling Theorem**
     quantifying over ANY finite sample set `S : Finset (ℝ × ℝ × ℝ)` and constructing an admissible
     symmetric `C^1` mask `(w_S, dw_S)` (satisfying `IsAdmissibleBoxMask`, constructed from a
     piecewise degree-8 bump, with `dw_S 0 = 0` and `w_S, dw_S` vanishing at every coordinate of `S`)
     such that `conductingBoxRowSum <= 4` at every point in `S` (`finite_spatial_sampling_theorem`).
   - Exact function-space 3-point Peano kernel identity (`K >= 0`, `int K = h^2 / 3`) on `[0, 2 h]`
     for any `C^3` function `g` (`e'`), deriving `b^{3/2} / (6 sqrt N) <= e_max` at the valid step
     `h = sqrt(b / N) <= 1/2` (`2 h <= 1`), plus the `J_1` vs. `J_2` activity-vs-exponent separation
     (`peano_curvature_distance_and_pareto_separation`).
   - Full `IsAdmissibleBoxMask degree10BoxMask degree10BoxMask'` proof (`w'(0) = 98237/19250`,
     exact `HasDerivAt`, continuity, wall vanishing, symmetry, strict positivity on `(0, 1)`, exact
     antiderivative `degree10BoxAntideriv` with `degree10BoxAntideriv 1 - degree10BoxAntideriv 0 = 1`),
     exact 3D reflection symmetry of `conductingBoxRowSum degree10BoxMask`, an exact **single-point**
     observable witness `10 < conductingBoxRowSum ... (1/4) (1/4) (1/4) < 1318/125`, and a
     **conditional** Bernstein convex-hull inequality for any nonnegative partition-of-unity
     combination (`degree10_conducting_box_mask_admissible_and_witness`,
     `bernstein_convex_hull_enclosure_sound`). Applying any such mask to an actual conducting-box
     spline infimum additionally requires an external all-cube `[0, 1/2]^3` enclosure, a globally
     divergence-free flux circulation, and the seam condition `w'(0) = 2`.
-/

namespace Mhd.FiniteBandKypCornerStokesBoxFrontiers

open Matrix BigOperators

set_option autoImplicit false

/-! ## Section 1: Beltrami-Hall Symbol & Signed-Staggered Nyquist Algebra -/

/-- Beltrami-Hall zero-free Beltrami benchmark `B_nv(x, y, z)`. -/
noncomputable def beltramiNonvanishingField (x y z : ℝ) : Fin 3 → ℝ :=
  ![2 * Real.sin z + (1 / 2) * Real.cos y,
    (1 / 2) * Real.sin x + 2 * Real.cos z,
    (1 / 2) * Real.sin y + (1 / 2) * Real.cos x]

/-- **Benchmark Lower Bound & Attainment**:
For every `(x, y, z) ∈ ℝ^3`, `||B_nv(x, y, z)||_2^2 ≥ (2 - 1 / √2)^2`, with exact attainment at
`(π/2, 0, 5π/4)`. -/
theorem beltrami_nonvanishing_field_min_norm :
    (∀ x y z : ℝ, (2 - 1 / Real.sqrt 2) ^ 2 ≤ dotProduct (beltramiNonvanishingField x y z) (beltramiNonvanishingField x y z)) ∧
    dotProduct (beltramiNonvanishingField (Real.pi / 2) 0 (5 * Real.pi / 4))
      (beltramiNonvanishingField (Real.pi / 2) 0 (5 * Real.pi / 4)) = (2 - 1 / Real.sqrt 2) ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro x y z
    have htrig_z : Real.sin z ^ 2 + Real.cos z ^ 2 = 1 := Real.sin_sq_add_cos_sq z
    have htrig_x : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have htrig_y : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
    -- Split B_nv = u + v with u = (2 sin z, 2 cos z, 0) (||u|| = 2) and
    -- v = ((1/2) cos y, (1/2) sin x, (1/2)(sin y + cos x)) (||v||^2 = 1/2 + (1/2) sin y cos x <= 1/2 + ... wait:
    -- ||v||^2 = (1/4)(cos^2 y + sin^2 x + sin^2 y + 2 sin y cos x + cos^2 x) = (1/2)(1 + sin y cos x) <= 1).
    -- Tighter: write dot(B_nv, B_nv) directly via Cauchy-Schwarz on 2*(sin z cos y + cos z sin x):
    -- (2 sin z + (1/2) cos y)^2 + ((1/2) sin x + 2 cos z)^2 + (1/4)(sin y + cos x)^2
    -- = 4 + (1/4)(cos^2 y + sin^2 x + sin^2 y + cos^2 x) + (1/2) sin y cos x + 2(sin z cos y + cos z sin x)
    -- = 9/2 + (1/2) sin y cos x + 2(sin z cos y + cos z sin x).
    -- Note 2 (sin z cos y + cos z sin x) >= -2 sqrt(cos^2 y + sin^2 x), and
    -- let r = sqrt(cos^2 y + sin^2 x) in [0, sqrt 2]; sin^2 y + cos^2 x = 2 - r^2,
    -- so sin y cos x >= -(sin^2 y + cos^2 x)/2 = -(2 - r^2)/2 = r^2/2 - 1!
    -- Therefore dot(B_nv, B_nv) >= 9/2 + (r^2/4 - 1/2) - 2 r = 4 + r^2/4 - 2 r = (2 - r/2)^2 >= (2 - sqrt 2 / 2)^2 = (2 - 1/sqrt 2)^2!
    set r := Real.sqrt (Real.cos y ^ 2 + Real.sin x ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = Real.cos y ^ 2 + Real.sin x ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hr_le : r ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      have hcy : Real.cos y ^ 2 ≤ 1 := by nlinarith [htrig_y, sq_nonneg (Real.sin y)]
      have hsx : Real.sin x ^ 2 ≤ 1 := by nlinarith [htrig_x, sq_nonneg (Real.cos x)]
      linarith
    have hcs : -(r) ≤ Real.sin z * Real.cos y + Real.cos z * Real.sin x := by
      have hsq : (Real.sin z * Real.cos y + Real.cos z * Real.sin x) ^ 2 ≤ r ^ 2 := by
        have hid : (Real.sin z * Real.cos y + Real.cos z * Real.sin x) ^ 2 +
            (Real.sin z * Real.sin x - Real.cos z * Real.cos y) ^ 2 =
            (Real.sin z ^ 2 + Real.cos z ^ 2) * (Real.cos y ^ 2 + Real.sin x ^ 2) := by ring
        rw [htrig_z, one_mul, ← hr_sq] at hid
        nlinarith [sq_nonneg (Real.sin z * Real.sin x - Real.cos z * Real.cos y)]
      nlinarith [sq_nonneg (Real.sin z * Real.cos y + Real.cos z * Real.sin x + r)]
    have hsycx : -(Real.sin y ^ 2 + Real.cos x ^ 2) / 2 ≤ Real.sin y * Real.cos x := by
      nlinarith [sq_nonneg (Real.sin y + Real.cos x)]
    have hdot : dotProduct (beltramiNonvanishingField x y z) (beltramiNonvanishingField x y z) =
        9 / 2 + (1 / 2) * (Real.sin y * Real.cos x) +
          2 * (Real.sin z * Real.cos y + Real.cos z * Real.sin x) := by
      simp [beltramiNonvanishingField, dotProduct, Fin.sum_univ_three]
      linear_combination 4 * htrig_z + (1 / 4) * htrig_x + (1 / 4) * htrig_y
    have hquad : (2 - r / 2) ^ 2 ≤ dotProduct (beltramiNonvanishingField x y z) (beltramiNonvanishingField x y z) := by
      have hsum : Real.sin y ^ 2 + Real.cos x ^ 2 = 2 - r ^ 2 := by
        linarith only [htrig_x, htrig_y, hr_sq]
      rw [hsum] at hsycx
      linarith only [hdot, hcs, hsycx, show (2 - r / 2) ^ 2 = 4 - 2 * r + r ^ 2 / 4 by ring]
    have hmono : 2 - 1 / Real.sqrt 2 ≤ 2 - r / 2 := by
      have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
        field_simp [ne_of_gt hsqrt_pos]; linarith only [hsq2]
      rw [hinv]; linarith only [hr_le]
    have hpos_rhs : 0 ≤ 2 - 1 / Real.sqrt 2 := by
      have hlt : (1 : ℝ) < Real.sqrt 2 := by
        nlinarith only [hsq2, hsqrt_pos]
      have hinv : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one hsqrt_pos]; exact hlt
      linarith only [hinv]
    nlinarith only [hquad, hmono, hpos_rhs]
  · have hsin54 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h1 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
      rw [h1, Real.sin_add_pi, Real.sin_pi_div_four]
    have hcos54 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have h1 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
      rw [h1, Real.cos_add_pi, Real.cos_pi_div_four]
    simp [beltramiNonvanishingField, dotProduct, Fin.sum_univ_three, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_zero, Real.cos_zero, hsin54, hcos54]
    field_simp [ne_of_gt hsqrt_pos]
    nlinarith [hsq2]

/-- Exact `3 x 3` Hall symbol matrix `M(x, y, r; beta, lam) = lam I + beta [v]_x`. -/
def hallPointwiseOperator (x y r beta lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![lam, -beta * r, beta * y],
    ![beta * r, lam, -beta * x],
    ![-beta * y, beta * x, lam]]

/-- Exact adjugate numerator `N = lam^2 I - lam beta [v]_x + beta^2 v v^T`. -/
def hallPointwiseAdjugate (x y r beta lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![lam ^ 2 + beta ^ 2 * x ^ 2, lam * beta * r + beta ^ 2 * x * y, -lam * beta * y + beta ^ 2 * x * r],
    ![-lam * beta * r + beta ^ 2 * y * x, lam ^ 2 + beta ^ 2 * y ^ 2, lam * beta * x + beta ^ 2 * y * r],
    ![lam * beta * y + beta ^ 2 * r * x, -lam * beta * x + beta ^ 2 * r * y, lam ^ 2 + beta ^ 2 * r ^ 2]]

/-- **Exact `3 x 3` Hall Symbol Inverse Identity**:
`M(x, y, r; beta, lam) * N(x, y, r; beta, lam) = (lam * (lam^2 + beta^2 (x^2 + y^2 + r^2))) • I_3`. -/
theorem hall_pointwise_exact_inverse (x y r beta lam : ℝ) :
    hallPointwiseOperator x y r beta lam * hallPointwiseAdjugate x y r beta lam =
      (lam * (lam ^ 2 + beta ^ 2 * (x ^ 2 + y ^ 2 + r ^ 2))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hallPointwiseOperator, hallPointwiseAdjugate, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Chebyshev polynomials of the first and second kind (`T_m`, `U_m`) via exact 3-term recurrences. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | n + 2, z => 2 * z * chebT (n + 1) z - chebT n z

def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => 2 * z
  | n + 2, z => 2 * z * chebU (n + 1) z - chebU n z

/-- Exact Chebyshev Pell identity `T_{m+1}(z)^2 - (z^2 - 1) U_m(z)^2 = 1` and coupled identity
`T_{m+1}(z) = z U_m(z) - U_{m-1}(z)` for all `m : ℕ` and `z : ℝ`. -/
theorem chebyshev_pell_identity (z : ℝ) :
    ∀ m : ℕ,
      chebT (m + 1) z ^ 2 - (z ^ 2 - 1) * chebU m z ^ 2 = 1 ∧
      chebT (m + 1) z * chebU (m + 1) z - chebT (m + 2) z * chebU m z = 1 ∧
      z * chebT (m + 1) z - (z ^ 2 - 1) * chebU m z = chebT m z := by
  have hTU : ∀ n : ℕ, chebU (n + 1) z = chebT (n + 1) z + z * chebU n z ∧
      chebT (n + 2) z = z * chebU (n + 1) z - chebU n z := by
    intro n
    induction n with
    | zero => constructor <;> simp [chebT, chebU] <;> ring
    | succ r ihr =>
      rcases ihr with ⟨ha, hb⟩
      have hT_r3 : chebT (r + 3) z = 2 * z * chebT (r + 2) z - chebT (r + 1) z := rfl
      have hU_r2 : chebU (r + 2) z = 2 * z * chebU (r + 1) z - chebU r z := rfl
      have h1 : chebU (r + 2) z = chebT (r + 2) z + z * chebU (r + 1) z := by linarith only [hb, hU_r2]
      have h2 : chebT (r + 3) z = z * chebU (r + 2) z - chebU (r + 1) z := by
        linear_combination hT_r3 - z * hU_r2 + 2 * z * hb + ha
      exact ⟨h1, h2⟩
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [chebT, chebU] <;> ring
  | succ k ih =>
    rcases ih with ⟨hpell, hcas, hstep⟩
    have hT2 : chebT (k + 2) z = 2 * z * chebT (k + 1) z - chebT k z := rfl
    have hT3 : chebT (k + 3) z = 2 * z * chebT (k + 2) z - chebT (k + 1) z := rfl
    have hU2 : chebU (k + 2) z = 2 * z * chebU (k + 1) z - chebU k z := rfl
    have hU1_rel : chebU (k + 1) z = chebT (k + 1) z + z * chebU k z := (hTU k).1
    have hT2_alt : chebT (k + 2) z = z * chebT (k + 1) z + (z ^ 2 - 1) * chebU k z := by
      linarith only [hT2, hstep]
    refine ⟨?_, ?_, ?_⟩
    · show chebT (k + 2) z ^ 2 - (z ^ 2 - 1) * chebU (k + 1) z ^ 2 = 1
      rw [hT2_alt, hU1_rel]; linear_combination hpell
    · show chebT (k + 2) z * chebU (k + 2) z - chebT (k + 3) z * chebU (k + 1) z = 1
      rw [hU2, hT3]; linear_combination hcas
    · show z * chebT (k + 2) z - (z ^ 2 - 1) * chebU (k + 1) z = chebT (k + 1) z
      rw [hT2_alt, hU1_rel]; ring

/-- **Reciprocal Chebyshev Parity Identity (All `m >= 1`)**:
With `a = 1 + 2 u`, `F_E = (T_m(a) + 1) / (2 U_{m-1}(a))` and `F_O = (T_m(a) - 1) / (2 U_{m-1}(a))`
satisfy `1 / F_E - 1 / F_O = -1 / (u * (1 + u) * U_{m-1}(a))` (equivalently
`F_E * F_O = u * (1 + u)` and `F_E - F_O = 1 / U_{m-1}(a)`). -/
theorem chebyshev_reciprocal_parity (u : ℝ) (m : ℕ)
    (hu : 0 < u) (hU : chebU m (1 + 2 * u) ≠ 0) :
    let a := 1 + 2 * u
    let FE := (chebT (m + 1) a + 1) / (2 * chebU m a)
    let FO := (chebT (m + 1) a - 1) / (2 * chebU m a)
    FE * FO = u * (1 + u) ∧
    FE - FO = 1 / chebU m a ∧
    1 / FE - 1 / FO = -(1 / (u * (1 + u) * chebU m a)) := by
  intro a FE FO
  have hpell := (chebyshev_pell_identity a m).1
  have ha2 : a ^ 2 - 1 = 4 * u * (1 + u) := by dsimp [a]; ring
  have hprod : FE * FO = u * (1 + u) := by
    dsimp [FE, FO]
    rw [div_mul_div_comm]
    have hden : (2 * chebU m a) * (2 * chebU m a) ≠ 0 := by positivity
    rw [div_eq_iff hden]
    nlinarith only [hpell, ha2]
  have hdiff : FE - FO = 1 / chebU m a := by
    dsimp [FE, FO]
    field_simp [hU]
    ring
  have hFE_ne : FE ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    nlinarith
  have hFO_ne : FO ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    nlinarith
  refine ⟨hprod, hdiff, ?_⟩
  have hu1 : u * (1 + u) ≠ 0 := by nlinarith
  calc 1 / FE - 1 / FO = -(FE - FO) / (FE * FO) := by field_simp [hFE_ne, hFO_ne]; ring
    _ = -(1 / chebU m a) / (u * (1 + u)) := by rw [hdiff, hprod]
    _ = -(1 / (u * (1 + u) * chebU m a)) := by field_simp [hu1, hU]

/-- **Centered vs. Signed-Staggered Normal Hall Symbol Nyquist Dichotomy (`lambda = 1`)**:
1. For any odd sequence `g : ℤ → ℝ` (`g (-k) = -g k`), the alternating sum on `{-m, ..., m - 1}`
   collapses to the single unpaired Nyquist boundary term `(-1)^m * g (-m)`.
2. Instantiating with the signed-staggered Hall symbol `s_stag(k) = 2 sin(π k / (2 m))` and
   `g_stag(k) = s_stag(k) / (1 + s_stag(k)^2 * (t + s_stag(k)^2))` (`t >= 0`), the normalized
   alternating Fourier coefficient equals `(-1)^m * (-1) / (m * (17 + 4 t))` with exact algebraic
   magnitude `1 / (m * (17 + 4 t)) > 0` (`Theta(1 / n)` decay at fixed `lambda = 1`).
3. Instantiating with the centered Hall symbol `s_cent(k) = sin(2 π k / (2 m))` and
   `g_cent(k) = s_cent(k) / (1 + s_cent(k)^2 * (t + s_cent(k)^2))`, `s_cent(-m) = 0`, so the
   normalized alternating Nyquist sum vanishes identically (`0`). -/
theorem signed_staggered_hall_nyquist_dichotomy (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) :
    (∀ g : ℤ → ℝ, (∀ k : ℤ, g (-k) = -g k) →
      (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ((-1 : ℝ) ^ k.natAbs) * g k) =
        ((-1 : ℝ) ^ m) * g (-(m : ℤ))) ∧
    (let sStag : ℤ → ℝ := fun k => 2 * Real.sin (Real.pi * (k : ℝ) / (2 * (m : ℝ)))
     let gStag : ℤ → ℝ := fun k => sStag k / (1 + sStag k ^ 2 * (t + sStag k ^ 2))
     (1 / (2 * (m : ℝ))) *
       (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ((-1 : ℝ) ^ k.natAbs) * gStag k) =
       ((-1 : ℝ) ^ m) * (-1) / ((m : ℝ) * (17 + 4 * t)) ∧
     |((1 / (2 * (m : ℝ))) *
       (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ((-1 : ℝ) ^ k.natAbs) * gStag k))| =
       1 / ((m : ℝ) * (17 + 4 * t))) ∧
    (let sCent : ℤ → ℝ := fun k => Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ)))
     let gCent : ℤ → ℝ := fun k => sCent k / (1 + sCent k ^ 2 * (t + sCent k ^ 2))
     (1 / (2 * (m : ℝ))) *
       (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ((-1 : ℝ) ^ k.natAbs) * gCent k) = 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hgen : ∀ g : ℤ → ℝ, (∀ k : ℤ, g (-k) = -g k) →
      (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ((-1 : ℝ) ^ k.natAbs) * g k) =
        ((-1 : ℝ) ^ m) * g (-(m : ℤ)) := by
    intro g hodd
    have hsplit : Finset.Ico (-(m : ℤ)) (m : ℤ) =
        insert (-(m : ℤ)) (Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (-(m : ℤ)) ∉ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hsym_zero :
        (∑ k ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), ((-1 : ℝ) ^ k.natAbs) * g k) = 0 := by
      have hbij :
          (∑ k ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), ((-1 : ℝ) ^ k.natAbs) * g k) =
          ∑ k ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), ((-1 : ℝ) ^ (-k).natAbs) * g (-k) := by
        refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ hab; omega
        · intro b hb; refine ⟨-b, ?_, by ring⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro k _; simp
      have hneg :
          (∑ k ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), ((-1 : ℝ) ^ (-k).natAbs) * g (-k)) =
          -(∑ k ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1), ((-1 : ℝ) ^ k.natAbs) * g k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Int.natAbs_neg, hodd k]; ring
      linarith
    have habs : (-(m : ℤ)).natAbs = m := by simp
    rw [hsym_zero, add_zero, habs]
  refine ⟨hgen, ?_, ?_⟩
  · dsimp only
    let sStag : ℤ → ℝ := fun k => 2 * Real.sin (Real.pi * (k : ℝ) / (2 * (m : ℝ)))
    let gStag : ℤ → ℝ := fun k => sStag k / (1 + sStag k ^ 2 * (t + sStag k ^ 2))
    have hodd_s : ∀ k : ℤ, gStag (-k) = -gStag k := by
      intro k
      have hs : sStag (-k) = -sStag k := by
        dsimp [sStag]
        have harg : Real.pi * ((-k : ℤ) : ℝ) / (2 * (m : ℝ)) =
            -(Real.pi * (k : ℝ) / (2 * (m : ℝ))) := by push_cast; ring
        rw [harg, Real.sin_neg]; ring
      dsimp [gStag]; rw [hs]; ring
    have hval_nyq : gStag (-(m : ℤ)) = -2 / (17 + 4 * t) := by
      have hs : sStag (-(m : ℤ)) = -2 := by
        dsimp [sStag]
        have harg : Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ)) = -(Real.pi / 2) := by
          push_cast; field_simp [hm_ne]
        rw [harg, Real.sin_neg, Real.sin_pi_div_two]; ring
      dsimp [gStag]; rw [hs]; ring
    have hsum_eq :
        (1 / (2 * (m : ℝ))) *
          (∑ k ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), ((-1 : ℝ) ^ k.natAbs) * gStag k) =
          ((-1 : ℝ) ^ m) * (-1) / ((m : ℝ) * (17 + 4 * t)) := by
      rw [hgen gStag hodd_s, hval_nyq]
      have h17 : (17 + 4 * t : ℝ) ≠ 0 := by linarith
      field_simp [hm_ne, h17]
    refine ⟨hsum_eq, ?_⟩
    rw [hsum_eq, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (mul_pos hm_pos (by linarith : (0 : ℝ) < 17 + 4 * t))]
  · dsimp only
    let sCent : ℤ → ℝ := fun k => Real.sin (2 * Real.pi * (k : ℝ) / (2 * (m : ℝ)))
    let gCent : ℤ → ℝ := fun k => sCent k / (1 + sCent k ^ 2 * (t + sCent k ^ 2))
    have hodd_c : ∀ k : ℤ, gCent (-k) = -gCent k := by
      intro k
      have hs : sCent (-k) = -sCent k := by
        dsimp [sCent]
        have harg : 2 * Real.pi * ((-k : ℤ) : ℝ) / (2 * (m : ℝ)) =
            -(2 * Real.pi * (k : ℝ) / (2 * (m : ℝ))) := by push_cast; ring
        rw [harg, Real.sin_neg]
      dsimp [gCent]; rw [hs]; ring
    have hval_nyq : gCent (-(m : ℤ)) = 0 := by
      have hs : sCent (-(m : ℤ)) = 0 := by
        dsimp [sCent]
        have harg : 2 * Real.pi * ((-(m : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ)) = -Real.pi := by
          push_cast; field_simp [hm_ne]
        rw [harg, Real.sin_neg, Real.sin_pi, neg_zero]
      dsimp [gCent]; rw [hs]; ring
    rw [hgen gCent hodd_c, hval_nyq, mul_zero, mul_zero]

/-! ## Section 2: All-Even-`d` Unimodular Mixing, Treewidth Collapse & Conditioning Obstruction -/

/-- Unimodular `d x d` matrix `W_d = e e^T + diag(0, 1, ..., 1)` for `d = 2 * m`. -/
def unimodularMixingW (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j => if i = j ∧ i.val ≠ 0 then 2 else 1

/-- Exact integer inverse `W_d^{-1}`: row 0 is `(d, -1, ..., -1)`, col 0 is `(d, -1, ..., -1)^T`,
and the trailing `(d - 1) x (d - 1)` block is `I_{d-1}`. -/
def unimodularMixingWInv (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then (2 * m : ℝ)
    else if i.val = 0 ∨ j.val = 0 then -1
    else if i = j then 1
    else 0

/-- Multi-frequency block-skew matrix `J_d = diag(J_2, 2 J_2, ..., m J_2)`. -/
def blockSkewFrequencyJ (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then -((i.val / 2 + 1 : ℕ) : ℝ)
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then ((i.val / 2 + 1 : ℕ) : ℝ)
      else 0
    else 0

/-- Exact inverse identity `W_d * W_d^{-1} = I_d` and `W_d^{-1} * W_d = I_d` for ALL `m >= 1`. -/
theorem unimodularMixingW_mul_inv (m : ℕ) (hm : 1 ≤ m) :
    unimodularMixingW m * unimodularMixingWInv m = 1 ∧ unimodularMixingWInv m * unimodularMixingW m = 1 := by
  have hd_pos : 0 < 2 * m := by omega
  let z0 : Fin (2 * m) := ⟨0, hd_pos⟩
  constructor
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hj0 : j.val = 0
    · have hj_eq : j = z0 := Fin.ext hj0
      subst hj_eq
      by_cases hi0 : i.val = 0
      · have hi_eq : i = z0 := Fin.ext hi0
        subst hi_eq
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        have h0 : unimodularMixingW m z0 z0 * unimodularMixingWInv m z0 z0 = (2 * m : ℝ) := by
          simp [unimodularMixingW, unimodularMixingWInv, z0]
        have hrest : ∑ k ∈ Finset.univ.erase z0, unimodularMixingW m z0 k * unimodularMixingWInv m k z0 = -(2 * m - 1 : ℝ) := by
          have hterm : ∀ k ∈ Finset.univ.erase z0, unimodularMixingW m z0 k * unimodularMixingWInv m k z0 = -1 := by
            intro k hk
            have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
            simp [unimodularMixingW, unimodularMixingWInv, z0, hk0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
            Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_neg, mul_one]
          have hcast : ((2 * m - 1 : ℕ) : ℝ) = (2 * m : ℝ) - 1 := by
            have h1 : 1 ≤ 2 * m := by omega
            rw [Nat.cast_sub h1]; push_cast; ring
          rw [hcast]
        rw [h0, hrest]; ring
      · have hi_ne : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
        simp only [hi_ne, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩)]
        have h0 : unimodularMixingW m i z0 * unimodularMixingWInv m z0 z0 = (2 * m : ℝ) := by
          simp [unimodularMixingW, unimodularMixingWInv, z0, hi0, hi_ne]
        have hi_t : unimodularMixingW m i i * unimodularMixingWInv m i z0 = -2 := by
          simp [unimodularMixingW, unimodularMixingWInv, z0, hi0]
        have hrest : ∑ k ∈ (Finset.univ.erase z0).erase i, unimodularMixingW m i k * unimodularMixingWInv m k z0 =
            -((2 * m - 2 : ℕ) : ℝ) := by
          have hterm : ∀ k ∈ (Finset.univ.erase z0).erase i, unimodularMixingW m i k * unimodularMixingWInv m k z0 = -1 := by
            intro k hk
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
            simp [unimodularMixingW, unimodularMixingWInv, z0, hk0, hki.symm]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩),
            Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_neg, mul_one]
          rfl
        have hcast : ((2 * m - 2 : ℕ) : ℝ) = (2 * m : ℝ) - 2 := by
          have h2 : 2 ≤ 2 * m := by omega
          rw [Nat.cast_sub h2]; push_cast; ring
        rw [h0, hi_t, hrest, hcast]; ring
    · have hj_ne : j ≠ z0 := fun h => hj0 (congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase z0).erase j, unimodularMixingW m i k * unimodularMixingWInv m k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
        simp [unimodularMixingWInv, hk0, hj0, hkj]
      rw [hzero, add_zero]
      by_cases hij : i = j
      · subst hij
        simp [unimodularMixingW, unimodularMixingWInv, z0, hj0, hj_ne]; norm_num
      · have h0 : unimodularMixingW m i z0 * unimodularMixingWInv m z0 j = -1 := by
          have : ¬ (i = z0 ∧ i.val ≠ 0) := fun h => h.2 (congrArg Fin.val h.1)
          simp [unimodularMixingW, unimodularMixingWInv, z0, hj0, this]
        have hj_t : unimodularMixingW m i j * unimodularMixingWInv m j j = 1 := by
          simp [unimodularMixingW, unimodularMixingWInv, hj0, hij]
        simp only [hij, ↓reduceIte]
        rw [h0, hj_t]; ring
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = z0 := Fin.ext hi0
      subst hi_eq
      by_cases hj0 : j.val = 0
      · have hj_eq : j = z0 := Fin.ext hj0
        subst hj_eq
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        have h0 : unimodularMixingWInv m z0 z0 * unimodularMixingW m z0 z0 = (2 * m : ℝ) := by
          simp [unimodularMixingW, unimodularMixingWInv, z0]
        have hrest : ∑ k ∈ Finset.univ.erase z0, unimodularMixingWInv m z0 k * unimodularMixingW m k z0 = -(2 * m - 1 : ℝ) := by
          have hterm : ∀ k ∈ Finset.univ.erase z0, unimodularMixingWInv m z0 k * unimodularMixingW m k z0 = -1 := by
            intro k hk
            have hk_ne : k ≠ z0 := (Finset.mem_erase.mp hk).1
            have hk0 : k.val ≠ 0 := fun h => hk_ne (Fin.ext h)
            simp [unimodularMixingW, unimodularMixingWInv, z0, hk0, hk_ne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
            Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_neg, mul_one]
          have h1 : 1 ≤ 2 * m := by omega
          rw [Nat.cast_sub h1]; push_cast; ring
        rw [h0, hrest]; ring
      · have hj_ne : j ≠ z0 := fun h => hj0 (congrArg Fin.val h)
        simp only [hj_ne.symm, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)]
        have h0 : unimodularMixingWInv m z0 z0 * unimodularMixingW m z0 j = (2 * m : ℝ) := by
          simp [unimodularMixingW, unimodularMixingWInv, z0, hj_ne.symm]
        have hj_t : unimodularMixingWInv m z0 j * unimodularMixingW m j j = -2 := by
          simp [unimodularMixingW, unimodularMixingWInv, z0, hj0]
        have hrest : ∑ k ∈ (Finset.univ.erase z0).erase j, unimodularMixingWInv m z0 k * unimodularMixingW m k j =
            -((2 * m - 2 : ℕ) : ℝ) := by
          have hterm : ∀ k ∈ (Finset.univ.erase z0).erase j, unimodularMixingWInv m z0 k * unimodularMixingW m k j = -1 := by
            intro k hk
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
            simp [unimodularMixingW, unimodularMixingWInv, z0, hk0, hkj]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, mul_neg, mul_one]
          rfl
        have h2 : 2 ≤ 2 * m := by omega
        have hcast : ((2 * m - 2 : ℕ) : ℝ) = (2 * m : ℝ) - 2 := by
          rw [Nat.cast_sub h2]; push_cast; ring
        rw [h0, hj_t, hrest, hcast]; ring
    · have hi_ne : i ≠ z0 := fun h => hi0 (congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩)]
      have hzero : ∑ k ∈ (Finset.univ.erase z0).erase i, unimodularMixingWInv m i k * unimodularMixingW m k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
        simp [unimodularMixingWInv, hi0, hk0, hki.symm]
      rw [hzero, add_zero]
      by_cases hij : i = j
      · subst hij
        simp [unimodularMixingW, unimodularMixingWInv, z0, hi0, hi_ne.symm]; norm_num
      · have h0 : unimodularMixingWInv m i z0 * unimodularMixingW m z0 j = -1 := by
          simp [unimodularMixingW, unimodularMixingWInv, z0, hi0]
        have hi_t : unimodularMixingWInv m i i * unimodularMixingW m i j = 1 := by
          simp [unimodularMixingW, unimodularMixingWInv, hi0, hij]
        simp only [hij, ↓reduceIte]
        rw [h0, hi_t]; ring

/-- Block-diagonal projection `D_comm` of a symmetric `(2m) x (2m)` matrix `D` onto the `m`
scalar `2 x 2` diagonal blocks of `J_d = diag(J_2, 2 J_2, ..., m J_2)`. -/
noncomputable def blockDiag2x2 (m : ℕ) (D : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j =>
    if i = j then
      let r := i.val / 2
      (D ⟨2 * r, by omega⟩ ⟨2 * r, by omega⟩ + D ⟨2 * r + 1, by omega⟩ ⟨2 * r + 1, by omega⟩) / 2
    else 0

/-- Exact Frobenius inner product of two `n x n` real matrices. -/
def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Exact Frobenius norm squared of an `n x n` real matrix. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner A A

/-- **All-Even-`d` Commutator Coercivity & Frobenius Orthogonality**:
For ANY `m >= 1` and ANY symmetric `D : Matrix (Fin (2*m)) (Fin (2*m)) ℝ`:
1. `frobInner D (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) = 0`,
2. `frobNormSq (D - blockDiag2x2 m D) ≤ frobNormSq (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m)`. -/
theorem all_even_commutator_coercivity (m : ℕ)
    (D : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (hDsym : Dᵀ = D) :
    frobInner D (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) = 0 ∧
    frobNormSq (D - blockDiag2x2 m D) ≤ frobNormSq (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) := by
  have hJskew : (blockSkewFrequencyJ m)ᵀ = -blockSkewFrequencyJ m := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkewFrequencyJ, Matrix.of_apply]
    by_cases hdiv : j.val / 2 = i.val / 2
    · rw [if_pos hdiv, if_pos hdiv.symm]
      rcases (show j.val % 2 = 0 ∨ j.val % 2 = 1 by omega) with hj | hj <;>
      rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with hi | hi <;>
        simp [hj, hi, hdiv]
    · have hdiv' : ¬ (i.val / 2 = j.val / 2) := fun h => hdiv h.symm
      rw [if_neg hdiv, if_neg hdiv', neg_zero]
  -- Helper: evaluate (J * D - D * J) on every 2x2 block (r, s)!
  have hJD_entry : ∀ (r s : Fin m) (a b : Fin 2),
      let ir : Fin (2 * m) := ⟨2 * r.val + a.val, by omega⟩
      let js : Fin (2 * m) := ⟨2 * s.val + b.val, by omega⟩
      let ir' : Fin (2 * m) := ⟨2 * r.val + (1 - a.val), by omega⟩
      let js' : Fin (2 * m) := ⟨2 * s.val + (1 - b.val), by omega⟩
      (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) ir js =
        (if a.val = 0 then -((r.val + 1 : ℕ) : ℝ) else ((r.val + 1 : ℕ) : ℝ)) * D ir' js -
        D ir js' * (if b.val = 0 then ((s.val + 1 : ℕ) : ℝ) else -((s.val + 1 : ℕ) : ℝ)) := by
    intro r s a b ir js ir' js'
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hsum1 : ∑ k : Fin (2 * m), blockSkewFrequencyJ m ir k * D k js =
        (if a.val = 0 then -((r.val + 1 : ℕ) : ℝ) else ((r.val + 1 : ℕ) : ℝ)) * D ir' js := by
      rw [Finset.sum_eq_single ir']
      · have hdiv : ir.val / 2 = r.val := by dsimp [ir]; omega
        have hdiv' : ir'.val / 2 = r.val := by dsimp [ir']; omega
        have hmod : ir.val % 2 = a.val := by dsimp [ir]; omega
        have hmod' : ir'.val % 2 = 1 - a.val := by dsimp [ir']; omega
        fin_cases a <;> simp [blockSkewFrequencyJ, hdiv, hdiv', hmod, hmod']
      · intro k _ hkne
        have : blockSkewFrequencyJ m ir k = 0 := by
          simp only [blockSkewFrequencyJ, Matrix.of_apply]
          split_ifs with h1 h2 h3
          · exfalso; apply hkne; apply Fin.ext; dsimp [ir, ir'] at h1 h2 ⊢; omega
          · exfalso; apply hkne; apply Fin.ext; dsimp [ir, ir'] at h1 h3 ⊢; omega
          · rfl
          · rfl
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ ir') h
    have hsum2 : ∑ k : Fin (2 * m), D ir k * blockSkewFrequencyJ m k js =
        D ir js' * (if b.val = 0 then ((s.val + 1 : ℕ) : ℝ) else -((s.val + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_eq_single js']
      · have hdiv : js.val / 2 = s.val := by dsimp [js]; omega
        have hdiv' : js'.val / 2 = s.val := by dsimp [js']; omega
        have hmod : js.val % 2 = b.val := by dsimp [js]; omega
        have hmod' : js'.val % 2 = 1 - b.val := by dsimp [js']; omega
        fin_cases b <;> simp [blockSkewFrequencyJ, hdiv, hdiv', hmod, hmod']
      · intro k _ hkne
        have : blockSkewFrequencyJ m k js = 0 := by
          simp only [blockSkewFrequencyJ, Matrix.of_apply]
          split_ifs with h1 h2 h3
          · exfalso; apply hkne; apply Fin.ext; dsimp [js, js'] at h1 h2 ⊢; omega
          · exfalso; apply hkne; apply Fin.ext; dsimp [js, js'] at h1 h3 ⊢; omega
          · rfl
          · rfl
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ js') h
    rw [hsum1, hsum2]
  -- Equivalence between Fin (2 * m) and Fin m × Fin 2
  let e2 : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := fun ⟨r, a⟩ => by ext <;> simp <;> omega
      right_inv := fun i => by ext; simp; omega }
  have hsum_split : ∀ f : Fin (2 * m) → ℝ,
      (∑ i : Fin (2 * m), f i) = ∑ r : Fin m, (f (e2 (r, 0)) + f (e2 (r, 1))) := by
    intro f
    rw [← Equiv.sum_comp e2 f, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_two]
  constructor
  · -- Frobenius orthogonality: <D, J D - D J>_F = 0 directly from symmetry of D and skew-symmetry of J!
    unfold frobInner
    have h1 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), D i j * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) i j =
        (∑ i, ∑ j, D i j * (blockSkewFrequencyJ m * D) i j) - ∑ i, ∑ j, D i j * (D * blockSkewFrequencyJ m) i j := by
      simp_rw [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [h1]
    have hL0 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), D i j * (blockSkewFrequencyJ m * D) i j = 0 := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      have hswap : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ∑ k : Fin (2 * m),
          D i j * (blockSkewFrequencyJ m i k * D k j) =
          -(∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ∑ k : Fin (2 * m),
            D i j * (blockSkewFrequencyJ m i k * D k j)) := by
        calc ∑ i, ∑ j, ∑ k, D i j * (blockSkewFrequencyJ m i k * D k j)
            = ∑ i, ∑ k, ∑ j, D i j * (blockSkewFrequencyJ m i k * D k j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ i, ∑ j, D i j * (blockSkewFrequencyJ m i k * D k j) := Finset.sum_comm
          _ = ∑ k, ∑ j, ∑ i, D i j * (blockSkewFrequencyJ m i k * D k j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ k, ∑ j, ∑ i, -(D k j * (blockSkewFrequencyJ m k i * D i j)) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => ?_
              have hJik : blockSkewFrequencyJ m i k = -blockSkewFrequencyJ m k i := by
                have h := congrFun (congrFun hJskew k) i
                simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
              rw [hJik]; ring
          _ = -(∑ k, ∑ j, ∑ i, D k j * (blockSkewFrequencyJ m k i * D i j)) := by
              simp_rw [Finset.sum_neg_distrib]
      linarith
    have hR0 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), D i j * (D * blockSkewFrequencyJ m) i j = 0 := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      have hswap : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ∑ k : Fin (2 * m),
          D i j * (D i k * blockSkewFrequencyJ m k j) =
          -(∑ i : Fin (2 * m), ∑ j : Fin (2 * m), ∑ k : Fin (2 * m),
            D i j * (D i k * blockSkewFrequencyJ m k j)) := by
        calc ∑ i, ∑ j, ∑ k, D i j * (D i k * blockSkewFrequencyJ m k j)
            = ∑ i, ∑ k, ∑ j, D i j * (D i k * blockSkewFrequencyJ m k j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i, ∑ k, ∑ j, -(D i k * (D i j * blockSkewFrequencyJ m j k)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
                Finset.sum_congr rfl fun j _ => ?_
              have hJkj : blockSkewFrequencyJ m k j = -blockSkewFrequencyJ m j k := by
                have h := congrFun (congrFun hJskew j) k
                simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; exact h
              rw [hJkj]; ring
          _ = -(∑ i, ∑ k, ∑ j, D i k * (D i j * blockSkewFrequencyJ m j k)) := by
              simp_rw [Finset.sum_neg_distrib]
      linarith
    rw [hL0, hR0, sub_self]
  · -- Blockwise commutator coercivity on each 2x2 block (r, s)!
    unfold frobNormSq frobInner
    rw [hsum_split]
    conv_rhs => rw [hsum_split]
    have hsplit2 : ∀ F : Fin (2 * m) → Fin (2 * m) → ℝ,
        (∑ r : Fin m, ((∑ j, F (e2 (r, 0)) j) + ∑ j, F (e2 (r, 1)) j)) =
        ∑ r : Fin m, ∑ s : Fin m,
          (F (e2 (r, 0)) (e2 (s, 0)) + F (e2 (r, 0)) (e2 (s, 1)) +
           F (e2 (r, 1)) (e2 (s, 0)) + F (e2 (r, 1)) (e2 (s, 1))) := by
      intro F
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsum_split (F (e2 (r, 0))), hsum_split (F (e2 (r, 1))), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit2 (fun i j => (D - blockDiag2x2 m D) i j * (D - blockDiag2x2 m D) i j),
      hsplit2 (fun i j => (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) i j * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) i j)]
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
    set a00 := D (e2 (r, 0)) (e2 (s, 0))
    set a01 := D (e2 (r, 0)) (e2 (s, 1))
    set a10 := D (e2 (r, 1)) (e2 (s, 0))
    set a11 := D (e2 (r, 1)) (e2 (s, 1))
    have hc00 := hJD_entry r s 0 0
    have hc01 := hJD_entry r s 0 1
    have hc10 := hJD_entry r s 1 0
    have hc11 := hJD_entry r s 1 1
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, one_ne_zero,
      ↓reduceIte] at hc00 hc01 hc10 hc11
    have hr0 : (⟨2 * r.val + 0, by omega⟩ : Fin (2 * m)) = e2 (r, 0) := rfl
    have hr1 : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * m)) = e2 (r, 1) := rfl
    have hs0 : (⟨2 * s.val + 0, by omega⟩ : Fin (2 * m)) = e2 (s, 0) := rfl
    have hs1 : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * m)) = e2 (s, 1) := rfl
    rw [hr0, hr1, hs0, hs1] at hc00 hc01 hc10 hc11
    rw [hc00, hc01, hc10, hc11]
    set wr : ℝ := ((r.val + 1 : ℕ) : ℝ)
    set ws : ℝ := ((s.val + 1 : ℕ) : ℝ)
    by_cases hrs : r = s
    · subst hrs
      have hne01 : e2 (r, 0) ≠ e2 (r, 1) := fun h => by
        have := congrArg Fin.val h; dsimp [e2] at this; omega
      have hne10 : e2 (r, 1) ≠ e2 (r, 0) := hne01.symm
      have hbd00 : blockDiag2x2 m D (e2 (r, 0)) (e2 (r, 0)) = (a00 + a11) / 2 := by
        simp [blockDiag2x2, e2, a00, a11]
      have hbd11 : blockDiag2x2 m D (e2 (r, 1)) (e2 (r, 1)) = (a00 + a11) / 2 := by
        simp [blockDiag2x2, e2, a00, a11, show (2 * r.val + 1) / 2 = r.val by omega]
      have hbd01 : blockDiag2x2 m D (e2 (r, 0)) (e2 (r, 1)) = 0 := by
        simp [blockDiag2x2, hne01]
      have hbd10 : blockDiag2x2 m D (e2 (r, 1)) (e2 (r, 0)) = 0 := by
        simp [blockDiag2x2, hne10]
      simp only [Matrix.sub_apply, hbd00, hbd11, hbd01, hbd10, sub_zero]
      have hwr1 : (1 : ℝ) ≤ wr := by dsimp [wr]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le r.val))
      have hwr2 : (1 : ℝ) ≤ wr ^ 2 := by nlinarith only [hwr1]
      have ha_sym : a10 = a01 := by
        have h := congrFun (congrFun hDsym (e2 (r, 0))) (e2 (r, 1))
        simp only [Matrix.transpose_apply] at h; exact h
      change (a00 - (a00 + a11) / 2) * (a00 - (a00 + a11) / 2) + a01 * a01 + a10 * a10 +
          (a11 - (a00 + a11) / 2) * (a11 - (a00 + a11) / 2) ≤
        (-wr * a10 - a01 * wr) * (-wr * a10 - a01 * wr) +
        (-wr * a11 - a00 * -wr) * (-wr * a11 - a00 * -wr) +
        (wr * a00 - a11 * wr) * (wr * a00 - a11 * wr) +
        (wr * a01 - a10 * -wr) * (wr * a01 - a10 * -wr)
      rw [ha_sym]
      nlinarith only [hwr2, sq_nonneg (a00 - a11), sq_nonneg a01]
    · have hne00 : e2 (r, 0) ≠ e2 (s, 0) := fun h => hrs (Fin.ext (by
        have := congrArg Fin.val h; dsimp [e2] at this; omega))
      have hne01 : e2 (r, 0) ≠ e2 (s, 1) := fun h => hrs (Fin.ext (by
        have := congrArg Fin.val h; dsimp [e2] at this; omega))
      have hne10 : e2 (r, 1) ≠ e2 (s, 0) := fun h => hrs (Fin.ext (by
        have := congrArg Fin.val h; dsimp [e2] at this; omega))
      have hne11 : e2 (r, 1) ≠ e2 (s, 1) := fun h => hrs (Fin.ext (by
        have := congrArg Fin.val h; dsimp [e2] at this; omega))
      simp only [Matrix.sub_apply, blockDiag2x2, Matrix.of_apply, hne00, hne01, hne10, hne11,
        ↓reduceIte, sub_zero]
      have hdiff1 : (1 : ℝ) ≤ (wr - ws) ^ 2 := by
        have hne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
        have hgap : (1 : ℤ) ≤ |(r.val : ℤ) - (s.val : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
        have hgap_r : (1 : ℝ) ≤ |wr - ws| := by
          dsimp [wr, ws]
          have h1 : ((r.val + 1 : ℕ) : ℝ) - ((s.val + 1 : ℕ) : ℝ) = (r.val : ℝ) - (s.val : ℝ) := by
            push_cast; ring
          rw [h1]
          have h2 : (1 : ℝ) ≤ |((r.val : ℤ) - (s.val : ℤ) : ℝ)| := by exact_mod_cast hgap
          simpa using h2
        have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |wr - ws| by simpa using hgap_r)
        simpa using this
      have hsum1 : (1 : ℝ) ≤ (wr + ws) ^ 2 := by
        have hr1' : (1 : ℝ) ≤ wr := by dsimp [wr]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le r.val))
        have hs1' : (1 : ℝ) ≤ ws := by dsimp [ws]; exact_mod_cast (Nat.succ_le_succ (Nat.zero_le s.val))
        nlinarith only [hr1', hs1']
      change a00 * a00 + a01 * a01 + a10 * a10 + a11 * a11 ≤
        (-wr * a10 - a01 * ws) * (-wr * a10 - a01 * ws) +
        (-wr * a11 - a00 * -ws) * (-wr * a11 - a00 * -ws) +
        (wr * a00 - a11 * ws) * (wr * a00 - a11 * ws) +
        (wr * a01 - a10 * -ws) * (wr * a01 - a10 * -ws)
      have hident :
          (-wr * a10 - a01 * ws) * (-wr * a10 - a01 * ws) +
          (-wr * a11 - a00 * -ws) * (-wr * a11 - a00 * -ws) +
          (wr * a00 - a11 * ws) * (wr * a00 - a11 * ws) +
          (wr * a01 - a10 * -ws) * (wr * a01 - a10 * -ws) =
          (wr - ws) ^ 2 * ((a00 + a11) ^ 2 + (a01 - a10) ^ 2) / 2 +
          (wr + ws) ^ 2 * ((a00 - a11) ^ 2 + (a01 + a10) ^ 2) / 2 := by ring
      have hnorm :
          a00 * a00 + a01 * a01 + a10 * a10 + a11 * a11 =
          ((a00 + a11) ^ 2 + (a01 - a10) ^ 2) / 2 +
          ((a00 - a11) ^ 2 + (a01 + a10) ^ 2) / 2 := by ring
      rw [hident, hnorm]
      nlinarith only [hdiff1, hsum1, sq_nonneg (a00 + a11), sq_nonneg (a01 - a10),
        sq_nonneg (a00 - a11), sq_nonneg (a01 + a10)]

/-- Helper: trace-vs-Frobenius strict inequality `frobNormSq X < (∑ i, X i i)^2` is unnecessary when
we just use `frobNormSq Q < (tr Q)^2`? Actually `Q` is SPD (`Q = 2 D + K [J_d, D]`):
for any symmetric positive definite `n x n` matrix `Q` with `n >= 2`, `frobNormSq Q < (∑ i, Q i i)^2`
because `Q_{ii} > 0` and for `i != j`, `Q_{ij}^2 < Q_{ii} Q_{jj}` (2x2 principal minor > 0)! -/
theorem spd_frobNormSq_lt_trace_sq {n : ℕ} (hn : 2 ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQsym : Qᵀ = Q)
    (hQpd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Q.mulVec v)) :
    frobNormSq Q < (∑ i : Fin n, Q i i) ^ 2 := by
  have hdiag : ∀ i : Fin n, 0 < Q i i := by
    intro i
    have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp at this
    have h := hQpd (Pi.single i 1) hne
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hoff : ∀ i j : Fin n, i ≠ j → Q i j ^ 2 < Q i i * Q j j := by
    intro i j hij
    let v : Fin n → ℝ := fun k => if k = i then Q j j else if k = j then -Q i j else 0
    have hvne : v ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [v] at this
      linarith [hdiag j]
    have hpos := hQpd v hvne
    have hQji : Q j i = Q i j := by
      have h := congrFun (congrFun hQsym i) j
      simp only [Matrix.transpose_apply] at h; exact h
    have hval : dotProduct v (Q.mulVec v) = Q j j * (Q i i * Q j j - Q i j ^ 2) := by
      simp only [dotProduct, Matrix.mulVec]
      have hrow : ∀ r : Fin n, ∑ c : Fin n, Q r c * v c = Q r i * Q j j - Q r j * Q i j := by
        intro r
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hz : ∑ c ∈ (Finset.univ.erase i).erase j, Q r c * v c = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hcj : c ≠ j := (Finset.mem_erase.mp hc).1
          have hci : c ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [v, hci, hcj]
        rw [hz, add_zero]
        simp [v, hij.symm]; ring
      simp_rw [hrow]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hz : ∑ r ∈ (Finset.univ.erase i).erase j, v r * (Q r i * Q j j - Q r j * Q i j) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [v, hri, hrj]
      rw [hz, add_zero]
      simp [v, hij.symm, hQji]; ring
    rw [hval] at hpos
    nlinarith [hdiag j]
  have htr_sq : (∑ i : Fin n, Q i i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, Q i i * Q j j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [htr_sq]
  unfold frobNormSq frobInner
  have hex : ∃ p : Fin n × Fin n, p.1 ≠ p.2 :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  have hle : ∀ i j : Fin n, Q i j * Q i j ≤ Q i i * Q j j := by
    intro i j
    by_cases h : i = j
    · subst h; exact le_rfl
    · exact le_of_lt (by simpa [sq] using hoff i j h)
  rcases hex with ⟨⟨i0, j0⟩, hne0⟩
  have hlt0 : Q i0 j0 * Q i0 j0 < Q i0 i0 * Q j0 j0 := by simpa [sq] using hoff i0 j0 hne0
  have hrow_lt : ∑ j : Fin n, Q i0 j * Q i0 j < ∑ j : Fin n, Q i0 i0 * Q j j :=
    Finset.sum_lt_sum (fun j _ => hle i0 j) ⟨j0, Finset.mem_univ j0, hlt0⟩
  exact Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hle i j)
    ⟨i0, Finset.mem_univ i0, hrow_lt⟩

/-- **Theorem TW (Unconditional All-Even-`d` Relabeling-Invariant Treewidth-`(d - 1)` Collapse)**:
For EVERY even dimension `d = 2 * m >= 4` (`m >= 2`), let `S_d = W_d^{-1} J_d W_d`,
`A_K = -I_d + K S_d`, and `M_d = W_d^T W_d`. Then:
1. The dense `K_d` metric `M_d` solves `-(A_K^T M_d + M_d A_K) = 2 M_d` uniformly for ALL `K : ℝ`.
2. For EVERY `|K| >= 4 (d + 3)`, EVERY symmetric `P` solving `-(A_K^T P + P A_K) ≻ 0` (with
   `D = W_d^{-T} P W_d^{-1}` SPD) CANNOT have ANY zero entry `P i j = 0` (`i ≠ j`), forcing the
   complete graph `K_d` and treewidth `d - 1` under EVERY vertex relabeling! -/
theorem all_even_treewidth_total_collapse (m : ℕ) (hm : 2 ≤ m) (K : ℝ) :
    let S := unimodularMixingWInv m * blockSkewFrequencyJ m * unimodularMixingW m
    let A := -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) + K • S
    let M := (unimodularMixingW m)ᵀ * unimodularMixingW m
    (-(Aᵀ * M + M * A) = (2 : ℝ) • M) ∧
    (4 * ((2 * m : ℝ) + 3) ≤ |K| →
      ∀ P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ, Pᵀ = P →
        (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) →
        (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v ((-(Aᵀ * P + P * A)).mulVec v)) →
        ∀ i j : Fin (2 * m), i ≠ j → P i j ≠ 0) := by
  intro S A M
  have hm1 : 1 ≤ m := by omega
  have hWinv := unimodularMixingW_mul_inv m hm1
  have hJskew : (blockSkewFrequencyJ m)ᵀ = -blockSkewFrequencyJ m := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkewFrequencyJ, Matrix.of_apply]
    by_cases hdiv : j.val / 2 = i.val / 2
    · rw [if_pos hdiv, if_pos hdiv.symm]
      rcases (show j.val % 2 = 0 ∨ j.val % 2 = 1 by omega) with hj | hj <;>
      rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with hi | hi <;>
        simp [hj, hi, hdiv]
    · have hdiv' : ¬ (i.val / 2 = j.val / 2) := fun h => hdiv h.symm
      rw [if_neg hdiv, if_neg hdiv', neg_zero]
  have hSM_skew : Sᵀ * M + M * S = 0 := by
    dsimp [S, M]
    have h1 : (unimodularMixingWInv m * blockSkewFrequencyJ m * unimodularMixingW m)ᵀ * ((unimodularMixingW m)ᵀ * unimodularMixingW m) =
        (unimodularMixingW m)ᵀ * (blockSkewFrequencyJ m)ᵀ * unimodularMixingW m := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have ht : (unimodularMixingWInv m)ᵀ * (unimodularMixingW m)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hWinv.1, Matrix.transpose_one]
      calc (unimodularMixingW m)ᵀ * ((blockSkewFrequencyJ m)ᵀ * ((unimodularMixingWInv m)ᵀ * ((unimodularMixingW m)ᵀ * unimodularMixingW m)))
          = (unimodularMixingW m)ᵀ * ((blockSkewFrequencyJ m)ᵀ * (((unimodularMixingWInv m)ᵀ * (unimodularMixingW m)ᵀ) * unimodularMixingW m)) := by
            simp only [Matrix.mul_assoc]
        _ = (unimodularMixingW m)ᵀ * ((blockSkewFrequencyJ m)ᵀ * unimodularMixingW m) := by rw [ht, Matrix.one_mul]
    have h2 : ((unimodularMixingW m)ᵀ * unimodularMixingW m) * (unimodularMixingWInv m * blockSkewFrequencyJ m * unimodularMixingW m) =
        (unimodularMixingW m)ᵀ * blockSkewFrequencyJ m * unimodularMixingW m := by
      calc (unimodularMixingW m)ᵀ * unimodularMixingW m * (unimodularMixingWInv m * blockSkewFrequencyJ m * unimodularMixingW m)
          = (unimodularMixingW m)ᵀ * ((unimodularMixingW m * unimodularMixingWInv m) * blockSkewFrequencyJ m) * unimodularMixingW m := by
            simp only [Matrix.mul_assoc]
        _ = (unimodularMixingW m)ᵀ * blockSkewFrequencyJ m * unimodularMixingW m := by rw [hWinv.1, Matrix.one_mul]
    rw [h1, h2, hJskew]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_add_cancel]
  constructor
  · dsimp [A]
    have hAt : (-(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) + K • S)ᵀ = -1 + K • Sᵀ := by
      simp [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul]
    rw [hAt]
    have hcalc : -((-1 + K • Sᵀ) * M + M * (-1 + K • S)) =
        (2 : ℝ) • M - K • (Sᵀ * M + M * S) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, neg_add, neg_neg,
        two_smul, smul_add]
      abel
    rw [hcalc, hSM_skew, smul_zero, sub_zero]
  · intro hK P hPsym hPpd hLpd i j hij hPij0
    -- Transform to D = W^{-T} P W^{-1} (so P = W^T D W) and Q = 2 D + K (J D - D J) = W^{-T} (-(A^T P + P A)) W^{-1}!
    let D : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m
    let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (2 : ℝ) • D + K • (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m)
    have hDsym : Dᵀ = D := by
      dsimp [D]; simp [Matrix.transpose_mul, hPsym, Matrix.mul_assoc]
    have hQsym : Qᵀ = Q := by
      change ((2 : ℝ) • D + K • (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m))ᵀ =
        (2 : ℝ) • D + K • (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m)
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_sub, hDsym, Matrix.transpose_mul (blockSkewFrequencyJ m) D,
        Matrix.transpose_mul D (blockSkewFrequencyJ m), hDsym, hJskew]
      simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, smul_sub, smul_add, smul_neg]
      abel
    have hP_eq : P = (unimodularMixingW m)ᵀ * D * unimodularMixingW m := by
      dsimp [D]
      have ht : (unimodularMixingW m)ᵀ * (unimodularMixingWInv m)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hWinv.2, Matrix.transpose_one]
      calc P = 1 * P * 1 := by simp
        _ = ((unimodularMixingW m)ᵀ * (unimodularMixingWInv m)ᵀ) * P * (unimodularMixingWInv m * unimodularMixingW m) := by rw [ht, hWinv.2]
        _ = (unimodularMixingW m)ᵀ * ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) * unimodularMixingW m := by simp only [Matrix.mul_assoc]
    have hQ_eq : Q = (unimodularMixingWInv m)ᵀ * (-(Aᵀ * P + P * A)) * unimodularMixingWInv m := by
      have hAt : Aᵀ = -1 + K • Sᵀ := by
        dsimp [A]; simp [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul]
      have hAP : -(Aᵀ * P + P * A) = (2 : ℝ) • P - K • (Sᵀ * P + P * S) := by
        rw [hAt]; dsimp [A]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, neg_add, neg_neg,
          two_smul, smul_add]
        abel
      rw [hAP]
      have hS1 : (unimodularMixingWInv m)ᵀ * (Sᵀ * P) * unimodularMixingWInv m = -blockSkewFrequencyJ m * D := by
        dsimp [S, D]
        have ht : (unimodularMixingWInv m)ᵀ * (unimodularMixingW m)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, hWinv.1, Matrix.transpose_one]
        calc (unimodularMixingWInv m)ᵀ * ((unimodularMixingWInv m * blockSkewFrequencyJ m * unimodularMixingW m)ᵀ * P) * unimodularMixingWInv m
            = ((unimodularMixingWInv m)ᵀ * (unimodularMixingW m)ᵀ) * (blockSkewFrequencyJ m)ᵀ * ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = -blockSkewFrequencyJ m * ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) := by rw [ht, Matrix.one_mul, hJskew]
      have hS2 : (unimodularMixingWInv m)ᵀ * (P * S) * unimodularMixingWInv m = D * blockSkewFrequencyJ m := by
        dsimp [S, D]
        calc (unimodularMixingWInv m)ᵀ * (P * (unimodularMixingWInv m * blockSkewFrequencyJ m * unimodularMixingW m)) * unimodularMixingWInv m
            = ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) * blockSkewFrequencyJ m * (unimodularMixingW m * unimodularMixingWInv m) := by
              simp only [Matrix.mul_assoc]
          _ = ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) * blockSkewFrequencyJ m := by rw [hWinv.1, Matrix.mul_one]
      dsimp [Q, D]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Matrix.mul_add, Matrix.add_mul]
      -- Use hS1 and hS2 directly!
      have h1' : (unimodularMixingWInv m)ᵀ * (Sᵀ * P) * unimodularMixingWInv m = -blockSkewFrequencyJ m * ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) := hS1
      have h2' : (unimodularMixingWInv m)ᵀ * (P * S) * unimodularMixingWInv m = ((unimodularMixingWInv m)ᵀ * P * unimodularMixingWInv m) * blockSkewFrequencyJ m := hS2
      simp only [Matrix.mul_assoc] at h1' h2' ⊢
      rw [h1', h2']
      simp only [Matrix.neg_mul, sub_eq_add_neg, smul_add, smul_neg]
      abel
    have hWInv_inj : ∀ v : Fin (2 * m) → ℝ, v ≠ 0 → (unimodularMixingWInv m).mulVec v ≠ 0 := by
      intro v hv h0
      apply hv
      have h := congrArg (unimodularMixingW m).mulVec h0
      rw [Matrix.mulVec_mulVec, hWinv.1, Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have hDpd : ∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v (D.mulVec v) := by
      intro v hv
      have h := hPpd ((unimodularMixingWInv m).mulVec v) (hWInv_inj v hv)
      have heq : dotProduct v (D.mulVec v) =
          dotProduct ((unimodularMixingWInv m).mulVec v) (P.mulVec ((unimodularMixingWInv m).mulVec v)) := by
        dsimp [D]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [heq]; exact h
    have hQpd : ∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v (Q.mulVec v) := by
      intro v hv
      have h := hLpd ((unimodularMixingWInv m).mulVec v) (hWInv_inj v hv)
      have heq : dotProduct v (Q.mulVec v) =
          dotProduct ((unimodularMixingWInv m).mulVec v) ((-(Aᵀ * P + P * A)).mulVec ((unimodularMixingWInv m).mulVec v)) := by
        rw [hQ_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [heq]; exact h
    -- 1. Strict Frobenius bound: ||Q||_F^2 < (tr Q)^2 = 4 (tr D)^2!
    have htrQ : ∑ r : Fin (2 * m), Q r r = 2 * ∑ r : Fin (2 * m), D r r := by
      have hcomm_tr : ∑ r : Fin (2 * m), (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r r = 0 := by
        simp_rw [Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.mul_apply]
        have : ∑ r : Fin (2 * m), ∑ k : Fin (2 * m), blockSkewFrequencyJ m r k * D k r =
            ∑ r : Fin (2 * m), ∑ k : Fin (2 * m), D r k * blockSkewFrequencyJ m k r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
        linarith
      have hQentry : ∀ r c : Fin (2 * m),
          Q r c = 2 * D r c + K * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c := fun r c => rfl
      have hQtr : ∑ r : Fin (2 * m), Q r r =
          2 * (∑ r : Fin (2 * m), D r r) +
          K * (∑ r : Fin (2 * m), (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r r) := by
        simp_rw [hQentry, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hQtr, hcomm_tr, mul_zero, add_zero]
    have hQ_frob : frobNormSq Q < 4 * (∑ r : Fin (2 * m), D r r) ^ 2 := by
      have h := spd_frobNormSq_lt_trace_sq (by omega : 2 ≤ 2 * m) Q hQsym hQpd
      rw [htrQ] at h; nlinarith
    -- 2. Orthogonal expansion: ||Q||_F^2 = 4 ||D||_F^2 + K^2 ||[J, D]||_F^2 >= K^2 ||D - D_bd||_F^2!
    have hcoerc := all_even_commutator_coercivity m D hDsym
    have hQ_exp : frobNormSq Q = 4 * frobNormSq D + K ^ 2 * frobNormSq (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) := by
      have hQentry : ∀ r c : Fin (2 * m),
          Q r c = 2 * D r c + K * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c := fun r c => rfl
      have hperp : ∑ r : Fin (2 * m), ∑ c : Fin (2 * m),
          D r c * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c = 0 := hcoerc.1
      unfold frobNormSq frobInner
      simp_rw [hQentry]
      calc ∑ r, ∑ c, (2 * D r c + K * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c) *
              (2 * D r c + K * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c)
          = 4 * (∑ r, ∑ c, D r c * D r c) +
            4 * K * (∑ r, ∑ c, D r c * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c) +
            K ^ 2 * (∑ r, ∑ c, (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c) := by
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = 4 * (∑ r, ∑ c, D r c * D r c) +
            K ^ 2 * (∑ r, ∑ c, (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c * (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) r c) := by
              rw [hperp, mul_zero, add_zero]
    have hD_frob_nonneg : 0 ≤ frobNormSq D := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hperp_ub : K ^ 2 * frobNormSq (D - blockDiag2x2 m D) < 4 * (∑ r : Fin (2 * m), D r r) ^ 2 := by
      have h1 : K ^ 2 * frobNormSq (D - blockDiag2x2 m D) ≤
          K ^ 2 * frobNormSq (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m) :=
        mul_le_mul_of_nonneg_left hcoerc.2 (sq_nonneg K)
      linarith
    -- 3. Now evaluate P_{ij} = w_i^T D w_j = w_i^T D_bd w_j + w_i^T (D - D_bd) w_j = 0!
    -- Since every 2x2 block of W_d has entries >= 1, w_{2r, i} w_{2r, j} + w_{2r+1, i} w_{2r+1, j} >= 2,
    -- so w_i^T D_bd w_j >= sum_r 2 * (D_{2r,2r} + D_{2r+1,2r+1})/2 = tr D!
    -- Meanwhile |w_i^T (D - D_bd) w_j| <= ||w_i|| ||w_j|| ||D - D_bd||_F <= (d + 3) ||D - D_bd||_F!
    have hPij_split :
        (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), unimodularMixingW m a i * blockDiag2x2 m D a b * unimodularMixingW m b j) +
        (∑ a : Fin (2 * m), ∑ b : Fin (2 * m), unimodularMixingW m a i * (D - blockDiag2x2 m D) a b * unimodularMixingW m b j) = 0 := by
      have hsum : ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), unimodularMixingW m a i * D a b * unimodularMixingW m b j = 0 := by
        have hP := congrFun (congrFun hP_eq i) j
        rw [hPij0] at hP
        have hrew : ((unimodularMixingW m)ᵀ * D * unimodularMixingW m) i j =
            ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), unimodularMixingW m a i * D a b * unimodularMixingW m b j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        linarith only [hP, hrew]
      rw [← hsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.sub_apply]; ring
    have hDdiag_pos : ∀ r : Fin (2 * m), 0 < D r r := by
      intro r
      have hne : (Pi.single r (1 : ℝ) : Fin (2 * m) → ℝ) ≠ 0 := fun h0 => by
        have := congrFun h0 r; simp at this
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hDpd (Pi.single r 1) hne
    have hbd_ge_tr : ∑ r : Fin (2 * m), D r r ≤
        ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), unimodularMixingW m a i * blockDiag2x2 m D a b * unimodularMixingW m b j := by
      have hdiag_sum :
          ∑ a : Fin (2 * m), ∑ b : Fin (2 * m), unimodularMixingW m a i * blockDiag2x2 m D a b * unimodularMixingW m b j =
          ∑ a : Fin (2 * m), unimodularMixingW m a i * unimodularMixingW m a j * blockDiag2x2 m D a a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · ring
        · intro b _ hba; simp [blockDiag2x2, hba.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hdiag_sum]
      have hpair : ∀ a : Fin (2 * m), (1 : ℝ) ≤ unimodularMixingW m a i * unimodularMixingW m a j := by
        intro a
        have h1 : (1 : ℝ) ≤ unimodularMixingW m a i := by simp [unimodularMixingW]; split_ifs <;> norm_num
        have h2 : (1 : ℝ) ≤ unimodularMixingW m a j := by simp [unimodularMixingW]; split_ifs <;> norm_num
        nlinarith
      have hbd_nonneg : ∀ a : Fin (2 * m), 0 ≤ blockDiag2x2 m D a a := by
        intro a
        simp only [blockDiag2x2, Matrix.of_apply, ↓reduceIte]
        have h1 := hDdiag_pos ⟨2 * (a.val / 2), by omega⟩
        have h2 := hDdiag_pos ⟨2 * (a.val / 2) + 1, by omega⟩
        linarith
      have htr_bd : ∑ a : Fin (2 * m), blockDiag2x2 m D a a = ∑ a : Fin (2 * m), D a a := by
        let e2 : Fin m × Fin 2 ≃ Fin (2 * m) :=
          { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
            invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
            left_inv := fun ⟨r, a⟩ => by ext <;> simp <;> omega
            right_inv := fun k => by ext; simp; omega }
        rw [← Equiv.sum_comp e2, ← Equiv.sum_comp e2, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [blockDiag2x2, Matrix.of_apply, ↓reduceIte, e2, Equiv.coe_fn_mk,
          Fin.val_zero, Fin.val_one, Nat.add_zero, show (2 * r.val) / 2 = r.val by omega,
          show (2 * r.val + 1) / 2 = r.val by omega]
        ring
      rw [← htr_bd]
      refine Finset.sum_le_sum fun a _ => ?_
      nlinarith [hpair a, hbd_nonneg a]
    -- Column norm bound: ∑ a, (W_{a, k})^2 <= d + 3!
    have hcol_norm : ∀ k : Fin (2 * m), ∑ a : Fin (2 * m), unimodularMixingW m a k ^ 2 ≤ (2 * m : ℝ) + 3 := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hself : unimodularMixingW m k k ^ 2 ≤ 4 := by
        simp only [unimodularMixingW, Matrix.of_apply, true_and]; split_ifs <;> norm_num
      have hrest : ∑ a ∈ Finset.univ.erase k, unimodularMixingW m a k ^ 2 = ((2 * m - 1 : ℕ) : ℝ) := by
        have ht : ∀ a ∈ Finset.univ.erase k, unimodularMixingW m a k ^ 2 = 1 := by
          intro a ha
          have hne : a ≠ k := (Finset.mem_erase.mp ha).1
          simp [unimodularMixingW, hne]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
        simp
      have h1 : 1 ≤ 2 * m := by omega
      rw [hrest, Nat.cast_sub h1]; push_cast; linarith
    -- Cauchy-Schwarz: (∑ a b W_{a,i} R_{a,b} W_{b,j})^2 <= (∑ a W_{a,i}^2) (∑ b W_{b,j}^2) ||R||_F^2!
    have hcs_mat :
        (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
          unimodularMixingW m a i * (D - blockDiag2x2 m D) a b * unimodularMixingW m b j) ^ 2 ≤
        (∑ a : Fin (2 * m), unimodularMixingW m a i ^ 2) * (∑ b : Fin (2 * m), unimodularMixingW m b j ^ 2) *
          frobNormSq (D - blockDiag2x2 m D) := by
      have hprod :
          (∑ a : Fin (2 * m), unimodularMixingW m a i ^ 2) * (∑ b : Fin (2 * m), unimodularMixingW m b j ^ 2) =
          ∑ p : Fin (2 * m) × Fin (2 * m), (unimodularMixingW m p.1 i * unimodularMixingW m p.2 j) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hlhs :
          (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
            unimodularMixingW m a i * (D - blockDiag2x2 m D) a b * unimodularMixingW m b j) =
          ∑ p : Fin (2 * m) × Fin (2 * m),
            (unimodularMixingW m p.1 i * unimodularMixingW m p.2 j) * (D - blockDiag2x2 m D) p.1 p.2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hrf : frobNormSq (D - blockDiag2x2 m D) =
          ∑ p : Fin (2 * m) × Fin (2 * m), ((D - blockDiag2x2 m D) p.1 p.2) ^ 2 := by
        unfold frobNormSq frobInner
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hprod, hlhs, hrf]
      exact Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))))
        (f := fun p => unimodularMixingW m p.1 i * unimodularMixingW m p.2 j)
        (g := fun p => (D - blockDiag2x2 m D) p.1 p.2)
    -- Combine: (tr D)^2 <= (d + 3)^2 ||D - D_bd||_F^2, while K^2 >= 16 (d + 3)^2 and K^2 ||D - D_bd||_F^2 < 4 (tr D)^2!
    have htr_pos : 0 < ∑ r : Fin (2 * m), D r r :=
      Finset.sum_pos (fun r _ => hDdiag_pos r) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hfn : 0 ≤ frobNormSq (D - blockDiag2x2 m D) := by
      unfold frobNormSq frobInner
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hsq_tr : (∑ r : Fin (2 * m), D r r) ^ 2 ≤
        ((2 * m : ℝ) + 3) ^ 2 * frobNormSq (D - blockDiag2x2 m D) := by
      have h1 : (∑ r : Fin (2 * m), D r r) ^ 2 ≤
          (∑ a : Fin (2 * m), ∑ b : Fin (2 * m),
            unimodularMixingW m a i * (D - blockDiag2x2 m D) a b * unimodularMixingW m b j) ^ 2 := by
        nlinarith only [hPij_split, hbd_ge_tr, htr_pos]
      have hc1 := hcol_norm i
      have hc2 := hcol_norm j
      have hcn1 : 0 ≤ ∑ a : Fin (2 * m), unimodularMixingW m a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcn2 : 0 ≤ ∑ b : Fin (2 * m), unimodularMixingW m b j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hprod_le : (∑ a : Fin (2 * m), unimodularMixingW m a i ^ 2) * (∑ b : Fin (2 * m), unimodularMixingW m b j ^ 2) ≤
          ((2 * m : ℝ) + 3) ^ 2 := by nlinarith only [hc1, hc2, hcn1, hcn2]
      exact le_trans h1 (le_trans hcs_mat (mul_le_mul_of_nonneg_right hprod_le hfn))
    have hKsq : 16 * ((2 * m : ℝ) + 3) ^ 2 ≤ K ^ 2 := by
      have := sq_le_sq.mpr (show |4 * ((2 * m : ℝ) + 3)| ≤ |K| by
        rw [abs_of_nonneg (by positivity)]; exact hK)
      nlinarith only [this]
    nlinarith only [hperp_ub, hsq_tr, hKsq, hfn, htr_pos]

/-- **Impossibility of `d`-Uniform Conditioning (`kappa_2(W^T W) >= d / 2`)**:
For any even `d = 2 * m >= 2` and any integer matrix `W : Matrix (Fin (2*m)) (Fin (2*m)) ℤ`
whose every column has at least one nonzero entry in every `2 x 2` frequency block `{2 r, 2 r + 1}`
(a necessary condition for total off-diagonal Lyapunov collapse against `J_d`), the Frobenius norm
satisfies `tr(W^T W) >= d * m = d^2 / 2`; hence for any `lam_max, lam_min > 0` bounding the
Rayleigh quotient of `M = W^T W` with `det M = 1` (so `lam_min <= 1`), `lam_max / lam_min >= d / 2`. -/
theorem unimodular_block_support_rayleigh_bound (m : ℕ) (hm : 1 ≤ m)
    (W : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)
    (hblock : ∀ (j : Fin (2 * m)) (r : Fin m),
      W ⟨2 * r.val, by omega⟩ j ≠ 0 ∨ W ⟨2 * r.val + 1, by omega⟩ j ≠ 0)
    (lam_max lam_min : ℝ) (hmin_pos : 0 < lam_min) (hmin_le1 : lam_min ≤ 1)
    (hray_max : ∀ v : Fin (2 * m) → ℝ,
      ∑ i : Fin (2 * m), (∑ j : Fin (2 * m), (W i j : ℝ) * v j) ^ 2 ≤
        lam_max * ∑ j : Fin (2 * m), v j ^ 2) :
    (2 * m : ℝ) / 2 ≤ lam_max / lam_min := by
  have hcol_ge : ∀ j : Fin (2 * m), (m : ℝ) ≤ ∑ i : Fin (2 * m), ((W i j : ℝ)) ^ 2 := by
    intro j
    let e2 : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
        left_inv := fun ⟨r, a⟩ => by ext <;> simp <;> omega
        right_inv := fun k => by ext; simp; omega }
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    have h1 : ∀ r : Fin m, (1 : ℝ) ≤
        ((W (e2 (r, 0)) j : ℝ)) ^ 2 + ((W (e2 (r, 1)) j : ℝ)) ^ 2 := by
      intro r
      rcases hblock j r with h0 | h1
      · have hz : (1 : ℤ) ≤ (W ⟨2 * r.val, by omega⟩ j) ^ 2 := by
          have := Int.one_le_abs h0; nlinarith [abs_mul_abs_self (W ⟨2 * r.val, by omega⟩ j)]
        have hr : (1 : ℝ) ≤ ((W (e2 (r, 0)) j : ℝ)) ^ 2 := by exact_mod_cast hz
        nlinarith [sq_nonneg (W (e2 (r, 1)) j : ℝ)]
      · have hz : (1 : ℤ) ≤ (W ⟨2 * r.val + 1, by omega⟩ j) ^ 2 := by
          have := Int.one_le_abs h1; nlinarith [abs_mul_abs_self (W ⟨2 * r.val + 1, by omega⟩ j)]
        have hr : (1 : ℝ) ≤ ((W (e2 (r, 1)) j : ℝ)) ^ 2 := by exact_mod_cast hz
        nlinarith [sq_nonneg (W (e2 (r, 0)) j : ℝ)]
    have hsum : (m : ℝ) = ∑ _r : Fin m, (1 : ℝ) := by simp
    rw [hsum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Fin.sum_univ_two]; exact h1 r
  have hmax_ge : (m : ℝ) ≤ lam_max := by
    let j0 : Fin (2 * m) := ⟨0, by omega⟩
    let e0 : Fin (2 * m) → ℝ := Pi.single j0 (1 : ℝ)
    have h := hray_max e0
    have hrhs : ∑ j : Fin (2 * m), e0 j ^ 2 = 1 := by
      rw [Finset.sum_eq_single j0]
      · simp [e0]
      · intro b _ hb; simp [e0, hb]
      · intro hc; exact absurd (Finset.mem_univ j0) hc
    have hlhs : ∑ i : Fin (2 * m), (∑ j : Fin (2 * m), (W i j : ℝ) * e0 j) ^ 2 =
        ∑ i : Fin (2 * m), ((W i j0 : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j0]
      · simp [e0]
      · intro b _ hb; simp [e0, hb]
      · intro hc; exact absurd (Finset.mem_univ j0) hc
    rw [hlhs, hrhs, mul_one] at h
    exact le_trans (hcol_ge j0) h
  have hdiv : (2 * m : ℝ) / 2 = (m : ℝ) := by ring
  rw [hdiv, le_div_iff₀ hmin_pos]
  nlinarith

/-- **Block-Support Necessity from Total Off-Diagonal Collapse**:
If an invertible real matrix `W` (`W * WInv = 1`, `WInv * W = 1`) forces EVERY SPD Lyapunov
solution `P` of `-((-I + K W^{-1} J_d W)^T P + P (-I + K W^{-1} J_d W)) ≻ 0` to have all
off-diagonal entries nonzero (`∀ i ≠ j, P i j ≠ 0`), then EVERY column `j` of `W` must have a
nonzero entry in EVERY `2 x 2` frequency block `r : Fin m`. -/
theorem total_collapse_implies_block_support (m : ℕ) (_hm : 1 ≤ m) (K : ℝ)
    (W WInv : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hWW : W * WInv = 1) (hWInvW : WInv * W = 1)
    (htot :
      let S := WInv * blockSkewFrequencyJ m * W
      let A := -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) + K • S
      ∀ P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ, Pᵀ = P →
        (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) →
        (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v ((-(Aᵀ * P + P * A)).mulVec v)) →
        ∀ i j : Fin (2 * m), i ≠ j → P i j ≠ 0) :
    ∀ (i0 : Fin (2 * m)) (r : Fin m),
      W ⟨2 * r.val, by omega⟩ i0 ≠ 0 ∨ W ⟨2 * r.val + 1, by omega⟩ i0 ≠ 0 := by
  intro i0 r
  by_contra hvan
  push Not at hvan
  rcases hvan with ⟨h0, h1⟩
  have hJskew : (blockSkewFrequencyJ m)ᵀ = -blockSkewFrequencyJ m := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkewFrequencyJ, Matrix.of_apply]
    by_cases hdiv : b.val / 2 = a.val / 2
    · rw [if_pos hdiv, if_pos hdiv.symm]
      rcases (show b.val % 2 = 0 ∨ b.val % 2 = 1 by omega) with hb | hb <;>
      rcases (show a.val % 2 = 0 ∨ a.val % 2 = 1 by omega) with ha | ha <;>
        simp [hb, ha, hdiv]
    · have hdiv' : ¬ (a.val / 2 = b.val / 2) := fun h => hdiv h.symm
      rw [if_neg hdiv, if_neg hdiv', neg_zero]
  -- Find a column j0 nonzero in row 2*r (exists because (W * WInv) (2r) (2r) = 1).
  let r0 : Fin (2 * m) := ⟨2 * r.val, by omega⟩
  have hex_j0 : ∃ j0 : Fin (2 * m), W r0 j0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdiag := congrFun (congrFun hWW r0) r0
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    have hz : ∑ k : Fin (2 * m), W r0 k * WInv k r0 = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
    linarith
  rcases hex_j0 with ⟨j0, hj0_nz⟩
  have hij : i0 ≠ j0 := fun heq => hj0_nz (heq ▸ h0)
  -- Block projection onto frequency block r:
  let Pi : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun a b => if a = b ∧ a.val / 2 = r.val then 1 else 0
  let u : Fin (2 * m) → ℝ := fun a => W a i0
  let v : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then W a j0 else 0
  have hu_in_comp : ∀ a : Fin (2 * m), a.val / 2 = r.val → u a = 0 := by
    intro a ha
    have : a = ⟨2 * r.val, by omega⟩ ∨ a = ⟨2 * r.val + 1, by omega⟩ := by
      rcases (show a.val % 2 = 0 ∨ a.val % 2 = 1 by omega) with hm0 | hm1
      · left; ext; simp; omega
      · right; ext; simp; omega
    rcases this with h' | h' <;> rw [h'] <;> assumption
  have hu_nz : 0 < dotProduct u u := by
    have hex_a : ∃ a : Fin (2 * m), u a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdiag := congrFun (congrFun hWInvW i0) i0
      simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hdiag
      have hz : ∑ k : Fin (2 * m), WInv i0 k * W k i0 = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hk := hall k; dsimp [u] at hk; rw [hk, mul_zero]
      linarith
    rcases hex_a with ⟨a0, ha0⟩
    exact Finset.sum_pos' (fun a _ => mul_self_nonneg (u a))
      ⟨a0, Finset.mem_univ a0, mul_self_pos.mpr ha0⟩
  have hv_nz : 0 < dotProduct v v := by
    refine Finset.sum_pos' (fun a _ => mul_self_nonneg (v a)) ⟨r0, Finset.mem_univ r0, ?_⟩
    have hr0_div : r0.val / 2 = r.val := by dsimp [r0]; omega
    have hv_r0 : v r0 = W r0 j0 := by dsimp [v]; rw [if_pos hr0_div]
    rw [hv_r0]; exact mul_self_pos.mpr hj0_nz
  let alpha : ℝ := ∑ a : Fin (2 * m), if a.val / 2 = r.val then 0 else W a i0 * W a j0
  let beta : ℝ := dotProduct u u * dotProduct v v
  have hbeta_pos : 0 < beta := mul_pos hu_nz hv_nz
  let tau : ℝ := -(alpha / beta)
  let E : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun a b => u a * v b + v a * u b
  -- Bound ||Ju||, ||Jv||, ||u||, ||v|| cleanly without sqrt via squared norms:
  let Ju : Fin (2 * m) → ℝ := (blockSkewFrequencyJ m).mulVec u
  let Jv : Fin (2 * m) → ℝ := (blockSkewFrequencyJ m).mulVec v
  have hJu_in_comp : ∀ a : Fin (2 * m), a.val / 2 = r.val → Ju a = 0 := by
    intro a ha
    dsimp [Ju, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hdiv : a.val / 2 = k.val / 2
    · rw [hu_in_comp k (hdiv.symm.trans ha), mul_zero]
    · simp [blockSkewFrequencyJ, hdiv]
  have hJv_in_blk : ∀ a : Fin (2 * m), a.val / 2 ≠ r.val → Jv a = 0 := by
    intro a ha
    dsimp [Jv, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hdiv : a.val / 2 = k.val / 2
    · have hk : k.val / 2 ≠ r.val := fun h => ha (hdiv.trans h)
      simp [v, hk]
    · simp [blockSkewFrequencyJ, hdiv]
  let S2 : ℝ := dotProduct u u * dotProduct v v +
    dotProduct Ju Ju * dotProduct v v + dotProduct u u * dotProduct Jv Jv
  have hS2_nn : 0 ≤ S2 := by
    have h1 : 0 ≤ dotProduct Ju Ju := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2 : 0 ≤ dotProduct Jv Jv := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    dsimp [S2]; nlinarith [hu_nz, hv_nz]
  let eps : ℝ := 1 / (1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2))
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  let D : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Pi + eps • (1 - Pi) + (tau * eps) • E
  have hDsym : Dᵀ = D := by
    ext a b
    simp only [D, Pi, E, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; ring
    · have hba : b ≠ a := Ne.symm hab
      simp only [hab, hba, false_and, ↓reduceIte]; ring
  have hPi_comm : blockSkewFrequencyJ m * Pi = Pi * blockSkewFrequencyJ m := by
    ext a b
    simp only [Matrix.mul_apply, Pi, blockSkewFrequencyJ, Matrix.of_apply]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · by_cases hdiv : a.val / 2 = b.val / 2
      · by_cases har : a.val / 2 = r.val
        · have hbr : b.val / 2 = r.val := hdiv.symm.trans har
          simp only [har, hbr, ↓reduceIte, and_true]; ring
        · have hbr : b.val / 2 ≠ r.val := fun h => har (hdiv.trans h)
          simp only [har, hbr, ↓reduceIte, and_false]; ring
      · simp [hdiv]
    · intro k _ hka; simp [hka.symm]
    · intro hc; exact absurd (Finset.mem_univ a) hc
    · intro k _ hkb; simp [hkb]
    · intro hc; exact absurd (Finset.mem_univ b) hc
  -- Helper: split any x into block-r part x1 and complement part x2.
  have hE_quad : ∀ x : Fin (2 * m) → ℝ,
      let x1 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then x a else 0
      let x2 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then 0 else x a
      dotProduct x (E.mulVec x) = 2 * dotProduct u x2 * dotProduct v x1 := by
    intro x x1 x2
    have hux : dotProduct u x = dotProduct u x2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · simp [x2, ha, hu_in_comp a ha]
      · simp [x2, ha]
    have hvx : dotProduct v x = dotProduct v x1 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · simp [x1, ha]
      · simp [v, x1, ha]
    rw [← hux, ← hvx]
    simp only [dotProduct, Matrix.mulVec, E, Matrix.of_apply]
    have hlhs : ∑ a, x a * ∑ b, (u a * v b + v a * u b) * x b =
        ∑ a, ∑ b, x a * ((u a * v b + v a * u b) * x b) :=
      Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    have hswap : ∑ a, ∑ b, x a * (u a * v b * x b) = ∑ a, ∑ b, x a * (v a * u b * x b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hsplit : ∑ a, ∑ b, x a * ((u a * v b + v a * u b) * x b) =
        (∑ a, ∑ b, x a * (u a * v b * x b)) + ∑ a, ∑ b, x a * (v a * u b * x b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hprod : 2 * (∑ a, u a * x a) * (∑ b, v b * x b) =
        (∑ a, ∑ b, x a * (u a * v b * x b)) + ∑ a, ∑ b, x a * (u a * v b * x b) := by
      rw [mul_assoc, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hlhs, hsplit, ← hswap, ← hprod]
  have hJE_quad : ∀ x : Fin (2 * m) → ℝ,
      let x1 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then x a else 0
      let x2 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then 0 else x a
      dotProduct x ((blockSkewFrequencyJ m * E - E * blockSkewFrequencyJ m).mulVec x) =
        2 * (dotProduct Ju x2 * dotProduct v x1 + dotProduct u x2 * dotProduct Jv x1) := by
    intro x x1 x2
    -- Note x^T (J E - E J) x = 2 * x^T (J E) x since (J E)^T = -E J!
    have hanti : dotProduct x ((E * blockSkewFrequencyJ m).mulVec x) = -dotProduct x ((blockSkewFrequencyJ m * E).mulVec x) := by
      have hsymE : Eᵀ = E := by
        ext a b; simp [E]; ring
      have htr : (E * blockSkewFrequencyJ m)ᵀ = -(blockSkewFrequencyJ m * E) := by
        rw [Matrix.transpose_mul, hJskew, hsymE, Matrix.neg_mul]
      calc dotProduct x ((E * blockSkewFrequencyJ m).mulVec x)
          = dotProduct x (((E * blockSkewFrequencyJ m)ᵀ).mulVec x) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = dotProduct x ((-(blockSkewFrequencyJ m * E)).mulVec x) := by rw [htr]
        _ = -dotProduct x ((blockSkewFrequencyJ m * E).mulVec x) := by
            simp [Matrix.neg_mulVec, dotProduct_neg]
    have hsub : dotProduct x ((blockSkewFrequencyJ m * E - E * blockSkewFrequencyJ m).mulVec x) =
        2 * dotProduct x ((blockSkewFrequencyJ m * E).mulVec x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hanti]; ring
    rw [hsub]
    have hJE_entry : ∀ a b : Fin (2 * m), (blockSkewFrequencyJ m * E) a b = Ju a * v b + Jv a * u b := by
      intro a b
      simp only [Matrix.mul_apply, E, Ju, Jv, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hJE_val : dotProduct x ((blockSkewFrequencyJ m * E).mulVec x) =
        dotProduct Ju x * dotProduct v x + dotProduct Jv x * dotProduct u x := by
      simp only [dotProduct, Matrix.mulVec, hJE_entry]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hux : dotProduct u x = dotProduct u x2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · simp [x2, ha, hu_in_comp a ha]
      · simp [x2, ha]
    have hvx : dotProduct v x = dotProduct v x1 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · simp [x1, ha]
      · simp [v, x1, ha]
    have hJux : dotProduct Ju x = dotProduct Ju x2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · simp [x2, ha, hJu_in_comp a ha]
      · simp [x2, ha]
    have hJvx : dotProduct Jv x = dotProduct Jv x1 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · simp [x1, ha]
      · simp [x1, ha, hJv_in_blk a ha]
    rw [hJE_val, hux, hvx, hJux, hJvx]; ring
  have hPi_quad : ∀ x : Fin (2 * m) → ℝ,
      let x1 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then x a else 0
      let x2 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then 0 else x a
      dotProduct x (Pi.mulVec x) = dotProduct x1 x1 ∧
      dotProduct x (((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - Pi).mulVec x) = dotProduct x2 x2 := by
    intro x x1 x2
    constructor
    · simp only [dotProduct, Matrix.mulVec, Pi, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · by_cases ha : a.val / 2 = r.val <;> simp [x1, ha]
      · intro b _ hba; simp [Ne.symm hba]
      · intro hc; exact absurd (Finset.mem_univ a) hc
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : dotProduct x (Pi.mulVec x) = dotProduct x1 x1 := by
        simp only [dotProduct, Matrix.mulVec, Pi, Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · by_cases ha : a.val / 2 = r.val <;> simp [x1, ha]
        · intro b _ hba; simp [Ne.symm hba]
        · intro hc; exact absurd (Finset.mem_univ a) hc
      rw [h1]
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val <;> simp [x1, x2, ha]
  -- Cauchy-Schwarz helper on dotProduct: (a ⬝ᵥ b)^2 <= (a ⬝ᵥ a) * (b ⬝ᵥ b)
  have hcs_dot : ∀ a b : Fin (2 * m) → ℝ,
      dotProduct a b ^ 2 ≤ dotProduct a a * dotProduct b b := by
    intro a b
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * m))) a b
  -- Prove D is SPD and Q = 2 D + K [J, D] is SPD!
  have hDpd : ∀ x : Fin (2 * m) → ℝ, x ≠ 0 → 0 < dotProduct x (D.mulVec x) := by
    intro x hx
    let x1 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then x a else 0
    let x2 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then 0 else x a
    have hsplit_norm : dotProduct x1 x1 + dotProduct x2 x2 = dotProduct x x := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val <;> simp [x1, x2, ha]
    have hx_pos : 0 < dotProduct x x := by
      have : ∃ a, x a ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      rcases this with ⟨a0, ha0⟩
      exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a0, Finset.mem_univ a0, mul_self_pos.mpr ha0⟩
    have hn1 : 0 ≤ dotProduct x1 x1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hn2 : 0 ≤ dotProduct x2 x2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h12 : 0 ≤ dotProduct x2 x2 * dotProduct x1 x1 := mul_nonneg hn2 hn1
    have hDval : dotProduct x (D.mulVec x) =
        dotProduct x1 x1 + eps * dotProduct x2 x2 +
        2 * tau * eps * (dotProduct u x2 * dotProduct v x1) := by
      dsimp only [D]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        (hPi_quad x).1, (hPi_quad x).2, hE_quad x]
      ring
    have hcs_u := hcs_dot u x2
    have hcs_v := hcs_dot v x1
    have hcross_sq : (dotProduct u x2 * dotProduct v x1) ^ 2 ≤
        S2 * dotProduct x2 x2 * dotProduct x1 x1 := by
      have h1 : (dotProduct u x2 * dotProduct v x1) ^ 2 ≤
          (dotProduct u u * dotProduct v v) * dotProduct x2 x2 * dotProduct x1 x1 := by
        have := mul_le_mul hcs_u hcs_v (sq_nonneg _) (mul_nonneg (le_of_lt hu_nz) hn2)
        nlinarith only [this]
      have h2 : dotProduct u u * dotProduct v v ≤ S2 := by
        have hJu_nn : 0 ≤ dotProduct Ju Ju := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hJv_nn : 0 ≤ dotProduct Jv Jv := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        dsimp [S2]; nlinarith only [hJu_nn, hJv_nn, hu_nz, hv_nz]
      nlinarith only [h1, h2, h12]
    have heps_small : 4 * tau ^ 2 * eps * S2 < 1 / 2 := by
      dsimp only [eps]
      have hden : (0 : ℝ) < 1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2) := by positivity
      rw [show 4 * tau ^ 2 * (1 / (1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2))) * S2 =
          (4 * tau ^ 2 * S2) / (1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2)) by ring,
        div_lt_iff₀ hden]
      have ha1 : 0 ≤ tau ^ 2 * K ^ 2 * S2 := by positivity
      have ha2 : 0 ≤ tau ^ 2 * K ^ 2 := by positivity
      have ha3 : 0 ≤ tau ^ 2 * S2 := by positivity
      nlinarith only [hS2_nn, sq_nonneg tau, sq_nonneg K, ha1, ha2, ha3]
    -- AM-GM: |2 tau eps * c| <= (1/2) n1 + 2 tau^2 eps^2 S2 n2 <= (1/2) n1 + (eps/4) n2!
    have hbd : -(1 / 2 : ℝ) * dotProduct x1 x1 - (eps / 4) * dotProduct x2 x2 ≤
        2 * tau * eps * (dotProduct u x2 * dotProduct v x1) := by
      have hsq_term : (2 * tau * eps * (dotProduct u x2 * dotProduct v x1)) ^ 2 ≤
          (1 / 2 * dotProduct x1 x1) * ((eps / 4) * dotProduct x2 x2) * 4 := by
        have hmul : 4 * tau ^ 2 * eps ^ 2 * S2 ≤ (1 / 2) * eps := by
          nlinarith only [heps_small, heps_pos]
        have hle : (2 * tau * eps * (dotProduct u x2 * dotProduct v x1)) ^ 2 ≤
            4 * tau ^ 2 * eps ^ 2 * S2 * dotProduct x2 x2 * dotProduct x1 x1 := by
          have hsq' : (2 * tau * eps * (dotProduct u x2 * dotProduct v x1)) ^ 2 =
              4 * tau ^ 2 * eps ^ 2 * (dotProduct u x2 * dotProduct v x1) ^ 2 := by ring
          have hcoef : 0 ≤ 4 * tau ^ 2 * eps ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_left hcross_sq hcoef
          linarith only [hsq', hm,
            show 4 * tau ^ 2 * eps ^ 2 * (S2 * dotProduct x2 x2 * dotProduct x1 x1) =
              4 * tau ^ 2 * eps ^ 2 * S2 * dotProduct x2 x2 * dotProduct x1 x1 by ring]
        nlinarith only [hle, hmul, h12]
      have hBC : 0 ≤ (1 / 2 : ℝ) * dotProduct x1 x1 + (eps / 4) * dotProduct x2 x2 := by
        nlinarith only [hn1, hn2, heps_pos]
      by_contra hlt
      push Not at hlt
      nlinarith only [hsq_term, hlt, hBC,
        sq_nonneg ((1 / 2 : ℝ) * dotProduct x1 x1 - (eps / 4) * dotProduct x2 x2)]
    rw [hDval]
    by_cases h1 : 0 < dotProduct x1 x1
    · nlinarith only [hbd, h1, hn2, heps_pos]
    · have h2 : 0 < dotProduct x2 x2 := by linarith only [h1, hn1, hsplit_norm, hx_pos]
      have he2 : 0 < eps * dotProduct x2 x2 := mul_pos heps_pos h2
      linarith only [hbd, hn1, he2]
  let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    (2 : ℝ) • D + K • (blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m)
  have hQpd : ∀ x : Fin (2 * m) → ℝ, x ≠ 0 → 0 < dotProduct x (Q.mulVec x) := by
    intro x hx
    let x1 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then x a else 0
    let x2 : Fin (2 * m) → ℝ := fun a => if a.val / 2 = r.val then 0 else x a
    have hsplit_norm : dotProduct x1 x1 + dotProduct x2 x2 = dotProduct x x := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val <;> simp [x1, x2, ha]
    have hx_pos : 0 < dotProduct x x := by
      have : ∃ a, x a ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      rcases this with ⟨a0, ha0⟩
      exact Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a0, Finset.mem_univ a0, mul_self_pos.mpr ha0⟩
    have hn1 : 0 ≤ dotProduct x1 x1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hn2 : 0 ≤ dotProduct x2 x2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h12 : 0 ≤ dotProduct x2 x2 * dotProduct x1 x1 := mul_nonneg hn2 hn1
    have hJcommD : blockSkewFrequencyJ m * D - D * blockSkewFrequencyJ m = (tau * eps) • (blockSkewFrequencyJ m * E - E * blockSkewFrequencyJ m) := by
      dsimp only [D]
      have h1 : blockSkewFrequencyJ m * (Pi + eps • (1 - Pi) + (tau * eps) • E) =
          blockSkewFrequencyJ m * Pi + eps • (blockSkewFrequencyJ m - blockSkewFrequencyJ m * Pi) + (tau * eps) • (blockSkewFrequencyJ m * E) := by
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      have h2 : (Pi + eps • (1 - Pi) + (tau * eps) • E) * blockSkewFrequencyJ m =
          Pi * blockSkewFrequencyJ m + eps • (blockSkewFrequencyJ m - Pi * blockSkewFrequencyJ m) + (tau * eps) • (E * blockSkewFrequencyJ m) := by
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [h1, h2, hPi_comm]
      simp only [smul_sub]
      abel
    have hQval : dotProduct x (Q.mulVec x) =
        2 * dotProduct x1 x1 + 2 * eps * dotProduct x2 x2 +
        2 * tau * eps * (2 * (dotProduct u x2 * dotProduct v x1) +
          K * (dotProduct Ju x2 * dotProduct v x1 + dotProduct u x2 * dotProduct Jv x1)) := by
      dsimp only [Q]
      rw [hJcommD, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hJE_quad x]
      have hDval : dotProduct x (D.mulVec x) =
          dotProduct x1 x1 + eps * dotProduct x2 x2 +
          2 * tau * eps * (dotProduct u x2 * dotProduct v x1) := by
        dsimp only [D]
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          (hPi_quad x).1, (hPi_quad x).2, hE_quad x]
        ring
      rw [hDval]; ring
    set T : ℝ := 2 * (dotProduct u x2 * dotProduct v x1) +
      K * (dotProduct Ju x2 * dotProduct v x1 + dotProduct u x2 * dotProduct Jv x1)
    have hT_sq : T ^ 2 ≤ 12 * (1 + K ^ 2) * S2 * dotProduct x2 x2 * dotProduct x1 x1 := by
      have h1 : (dotProduct u x2 * dotProduct v x1) ^ 2 ≤
          dotProduct u u * dotProduct v v * dotProduct x2 x2 * dotProduct x1 x1 := by
        have := mul_le_mul (hcs_dot u x2) (hcs_dot v x1) (sq_nonneg _) (mul_nonneg (le_of_lt hu_nz) hn2)
        nlinarith only [this]
      have h2 : (dotProduct Ju x2 * dotProduct v x1) ^ 2 ≤
          dotProduct Ju Ju * dotProduct v v * dotProduct x2 x2 * dotProduct x1 x1 := by
        have hJu_nn : 0 ≤ dotProduct Ju Ju := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have := mul_le_mul (hcs_dot Ju x2) (hcs_dot v x1) (sq_nonneg _) (mul_nonneg hJu_nn hn2)
        nlinarith only [this]
      have h3 : (dotProduct u x2 * dotProduct Jv x1) ^ 2 ≤
          dotProduct u u * dotProduct Jv Jv * dotProduct x2 x2 * dotProduct x1 x1 := by
        have := mul_le_mul (hcs_dot u x2) (hcs_dot Jv x1) (sq_nonneg _) (mul_nonneg (le_of_lt hu_nz) hn2)
        nlinarith only [this]
      -- (a + b + c)^2 <= 3 (a^2 + b^2 + c^2)
      have h3sq : T ^ 2 ≤ 3 * ((2 * (dotProduct u x2 * dotProduct v x1)) ^ 2 +
          (K * (dotProduct Ju x2 * dotProduct v x1)) ^ 2 +
          (K * (dotProduct u x2 * dotProduct Jv x1)) ^ 2) := by
        dsimp only [T]
        nlinarith only [sq_nonneg (2 * (dotProduct u x2 * dotProduct v x1) - K * (dotProduct Ju x2 * dotProduct v x1)),
          sq_nonneg (2 * (dotProduct u x2 * dotProduct v x1) - K * (dotProduct u x2 * dotProduct Jv x1)),
          sq_nonneg (K * (dotProduct Ju x2 * dotProduct v x1) - K * (dotProduct u x2 * dotProduct Jv x1))]
      have hbound1 : (2 * (dotProduct u x2 * dotProduct v x1)) ^ 2 ≤
          4 * (1 + K ^ 2) * (dotProduct u u * dotProduct v v) * dotProduct x2 x2 * dotProduct x1 x1 := by
        have hnn : 0 ≤ dotProduct u u * dotProduct v v * dotProduct x2 x2 * dotProduct x1 x1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hu_nz) (le_of_lt hv_nz)) hn2) hn1
        nlinarith only [h1, hnn, sq_nonneg K]
      have hbound2 : (K * (dotProduct Ju x2 * dotProduct v x1)) ^ 2 ≤
          4 * (1 + K ^ 2) * (dotProduct Ju Ju * dotProduct v v) * dotProduct x2 x2 * dotProduct x1 x1 := by
        have hJu_nn : 0 ≤ dotProduct Ju Ju := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hmul : K ^ 2 * (dotProduct Ju x2 * dotProduct v x1) ^ 2 ≤
            K ^ 2 * (dotProduct Ju Ju * dotProduct v v * dotProduct x2 x2 * dotProduct x1 x1) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
        have hnn : 0 ≤ dotProduct Ju Ju * dotProduct v v * dotProduct x2 x2 * dotProduct x1 x1 :=
          mul_nonneg (mul_nonneg (mul_nonneg hJu_nn (le_of_lt hv_nz)) hn2) hn1
        nlinarith only [hmul, hnn, sq_nonneg K]
      have hbound3 : (K * (dotProduct u x2 * dotProduct Jv x1)) ^ 2 ≤
          4 * (1 + K ^ 2) * (dotProduct u u * dotProduct Jv Jv) * dotProduct x2 x2 * dotProduct x1 x1 := by
        have hJv_nn : 0 ≤ dotProduct Jv Jv := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have hmul : K ^ 2 * (dotProduct u x2 * dotProduct Jv x1) ^ 2 ≤
            K ^ 2 * (dotProduct u u * dotProduct Jv Jv * dotProduct x2 x2 * dotProduct x1 x1) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg K)
        have hnn : 0 ≤ dotProduct u u * dotProduct Jv Jv * dotProduct x2 x2 * dotProduct x1 x1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hu_nz) hJv_nn) hn2) hn1
        nlinarith only [hmul, hnn, sq_nonneg K]
      dsimp only [S2]
      nlinarith only [h3sq, hbound1, hbound2, hbound3]
    have heps_Q : 48 * tau ^ 2 * eps * (1 + K ^ 2) * S2 < 3 := by
      dsimp only [eps]
      have hden : (0 : ℝ) < 1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2) := by positivity
      rw [show 48 * tau ^ 2 * (1 / (1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2))) * (1 + K ^ 2) * S2 =
          (48 * tau ^ 2 * (1 + K ^ 2) * S2) / (1 + 16 * tau ^ 2 * (1 + K ^ 2) * (1 + S2)) by ring]
      rw [div_lt_iff₀ hden]
      nlinarith only [hS2_nn, sq_nonneg tau, sq_nonneg K]
    have hbd : -dotProduct x1 x1 - eps * dotProduct x2 x2 ≤ 2 * tau * eps * T := by
      have hsq_term : (2 * tau * eps * T) ^ 2 ≤ 4 * (dotProduct x1 x1 * (eps * dotProduct x2 x2)) := by
        have h1 : (2 * tau * eps * T) ^ 2 = 4 * tau ^ 2 * eps ^ 2 * T ^ 2 := by ring
        have h2 : 4 * tau ^ 2 * eps ^ 2 * T ^ 2 ≤
            (48 * tau ^ 2 * eps * (1 + K ^ 2) * S2) * (eps * dotProduct x2 x2 * dotProduct x1 x1) := by
          have := mul_le_mul_of_nonneg_left hT_sq (show 0 ≤ 4 * tau ^ 2 * eps ^ 2 by positivity)
          linarith only [this,
            show 4 * tau ^ 2 * eps ^ 2 * (12 * (1 + K ^ 2) * S2 * dotProduct x2 x2 * dotProduct x1 x1) =
              48 * tau ^ 2 * eps * (1 + K ^ 2) * S2 * (eps * dotProduct x2 x2 * dotProduct x1 x1) by ring]
        have hnn_e12 : 0 ≤ eps * dotProduct x2 x2 * dotProduct x1 x1 :=
          mul_nonneg (mul_nonneg (le_of_lt heps_pos) hn2) hn1
        nlinarith only [h1, h2, heps_Q, hnn_e12]
      have hBC : 0 ≤ dotProduct x1 x1 + eps * dotProduct x2 x2 := by
        nlinarith only [hn1, hn2, heps_pos]
      by_contra hlt
      push Not at hlt
      nlinarith only [hsq_term, hlt, hBC, sq_nonneg (dotProduct x1 x1 - eps * dotProduct x2 x2)]
    rw [hQval]
    by_cases h1 : 0 < dotProduct x1 x1
    · nlinarith only [hbd, h1, hn2, heps_pos]
    · have h2 : 0 < dotProduct x2 x2 := by linarith only [h1, hn1, hsplit_norm, hx_pos]
      have he2 : 0 < eps * dotProduct x2 x2 := mul_pos heps_pos h2
      linarith only [hbd, hn1, he2]
  -- Pull back to P = W^T D W and contradict htot!
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Wᵀ * D * W
  have hPsym : Pᵀ = P := by dsimp [P]; simp [Matrix.transpose_mul, hDsym, Matrix.mul_assoc]
  have hW_inj : ∀ x : Fin (2 * m) → ℝ, x ≠ 0 → W.mulVec x ≠ 0 := by
    intro x hx h0; apply hx
    have h := congrArg WInv.mulVec h0
    rw [Matrix.mulVec_mulVec, hWInvW, Matrix.one_mulVec, Matrix.mulVec_zero] at h; exact h
  have hPpd : ∀ x : Fin (2 * m) → ℝ, x ≠ 0 → 0 < dotProduct x (P.mulVec x) := by
    intro x hx
    have heq : dotProduct x (P.mulVec x) = dotProduct (W.mulVec x) (D.mulVec (W.mulVec x)) := by
      dsimp [P]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [heq]; exact hDpd (W.mulVec x) (hW_inj x hx)
  let S := WInv * blockSkewFrequencyJ m * W
  let A := -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) + K • S
  have hL_eq : -(Aᵀ * P + P * A) = Wᵀ * Q * W := by
    have hAt : Aᵀ = -1 + K • Sᵀ := by
      dsimp [A]; simp [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_smul]
    have hAP : -(Aᵀ * P + P * A) = (2 : ℝ) • P - K • (Sᵀ * P + P * S) := by
      rw [hAt]; dsimp [A]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, neg_add, neg_neg,
        two_smul, smul_add]
      abel
    have hSP : Sᵀ * P = Wᵀ * (-blockSkewFrequencyJ m * D) * W := by
      dsimp [S, P]
      have ht : WInvᵀ * Wᵀ = 1 := by rw [← Matrix.transpose_mul, hWW, Matrix.transpose_one]
      calc (WInv * blockSkewFrequencyJ m * W)ᵀ * (Wᵀ * D * W)
          = Wᵀ * ((blockSkewFrequencyJ m)ᵀ * ((WInvᵀ * Wᵀ) * D)) * W := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Wᵀ * (-blockSkewFrequencyJ m * D) * W := by rw [ht, Matrix.one_mul, hJskew]
    have hPS : P * S = Wᵀ * (D * blockSkewFrequencyJ m) * W := by
      dsimp [S, P]
      calc (Wᵀ * D * W) * (WInv * blockSkewFrequencyJ m * W)
          = Wᵀ * (D * ((W * WInv) * blockSkewFrequencyJ m)) * W := by simp only [Matrix.mul_assoc]
        _ = Wᵀ * (D * blockSkewFrequencyJ m) * W := by rw [hWW, Matrix.one_mul]
    rw [hAP, hSP, hPS]
    dsimp only [Q, P]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, smul_add, smul_sub, smul_neg]
    abel
  have hLpd : ∀ x : Fin (2 * m) → ℝ, x ≠ 0 → 0 < dotProduct x ((-(Aᵀ * P + P * A)).mulVec x) := by
    intro x hx
    rw [hL_eq]
    have heq : dotProduct x ((Wᵀ * Q * W).mulVec x) = dotProduct (W.mulVec x) (Q.mulVec (W.mulVec x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [heq]; exact hQpd (W.mulVec x) (hW_inj x hx)
  have hPij_nz : P i0 j0 ≠ 0 := htot P hPsym hPpd hLpd i0 j0 hij
  apply hPij_nz
  -- Show P i0 j0 = u ⬝ᵥ (D *ᵥ w_j) = 0!
  have hPij_val : P i0 j0 = dotProduct u (D.mulVec (fun a => W a j0)) := by
    dsimp [P, u]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hPij_val]
  dsimp only [D]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hPi_zero : dotProduct u (Pi.mulVec (fun a => W a j0)) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Pi, Matrix.of_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · by_cases ha : a.val / 2 = r.val
      · simp [hu_in_comp a ha]
      · simp [ha]
    · intro b _ hba; simp [Ne.symm hba]
    · intro hc; exact absurd (Finset.mem_univ a) hc
  have hComp_val : dotProduct u (((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) - Pi).mulVec (fun a => W a j0)) = alpha := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hPi_zero, sub_zero]
    dsimp [alpha, dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val / 2 = r.val
    · rw [if_pos ha, hu_in_comp a ha, zero_mul]
    · rw [if_neg ha]
  have hE_val : dotProduct u (E.mulVec (fun a => W a j0)) = beta := by
    have huv : dotProduct u v = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a.val / 2 = r.val
      · rw [hu_in_comp a ha, zero_mul]
      · simp [v, ha]
    have hvw : dotProduct v (fun a => W a j0) = dotProduct v v := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a.val / 2 = r.val <;> simp [v, ha]
    dsimp [beta]
    have hexp : dotProduct u (E.mulVec (fun a => W a j0)) =
        dotProduct u u * dotProduct v (fun a => W a j0) +
        dotProduct u v * dotProduct u (fun a => W a j0) := by
      simp only [dotProduct, Matrix.mulVec, E, Matrix.of_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, hvw, huv, zero_mul, add_zero]
  rw [hPi_zero, hComp_val, hE_val, zero_add]
  dsimp [tau]; field_simp [ne_of_gt hbeta_pos]; ring

/-- **Unimodular Minimum Rayleigh Bound (`lam_min <= 1`)**:
For ANY integer unimodular matrix `W` (`W * WInv = 1` over `ℤ`), evaluating the Rayleigh quotient
of `W^T W` on column 0 of the integer inverse `WInv` gives `||W u_0||_2^2 = 1 <= ||u_0||_2^2`,
forcing `lam_min <= 1` unconditionally without spectral machinery. -/
theorem unimodular_min_rayleigh_le_one {n : ℕ} (hn : 1 ≤ n)
    (W WInv : Matrix (Fin n) (Fin n) ℤ) (hWW : W * WInv = 1)
    (lam_min : ℝ)
    (hray_min : ∀ v : Fin n → ℝ,
      lam_min * ∑ j : Fin n, v j ^ 2 ≤ ∑ i : Fin n, (∑ j : Fin n, (W i j : ℝ) * v j) ^ 2) :
    lam_min ≤ 1 := by
  let j0 : Fin n := ⟨0, by omega⟩
  let u : Fin n → ℤ := fun i => WInv i j0
  let ur : Fin n → ℝ := fun i => (u i : ℝ)
  have hWu : ∀ i : Fin n, ∑ k : Fin n, (W i k : ℝ) * ur k = if i = j0 then 1 else 0 := by
    intro i
    have h := congrFun (congrFun hWW i) j0
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    have hcast : ((∑ k : Fin n, W i k * WInv k j0 : ℤ) : ℝ) = ((if i = j0 then (1 : ℤ) else 0) : ℝ) := by
      exact_mod_cast h
    rw [Int.cast_sum] at hcast
    simpa [ur, u, apply_ite] using hcast
  have hnum : ∑ i : Fin n, (∑ k : Fin n, (W i k : ℝ) * ur k) ^ 2 = 1 := by
    simp_rw [hWu]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro b _ hb; simp [hb]
    · intro hc; exact absurd (Finset.mem_univ j0) hc
  have hden : (1 : ℝ) ≤ ∑ k : Fin n, ur k ^ 2 := by
    have hex : ∃ k : Fin n, u k ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hWu j0
      simp only [↓reduceIte] at h0
      have hz : ∑ k : Fin n, (W j0 k : ℝ) * ur k = 0 :=
        Finset.sum_eq_zero fun k _ => by dsimp [ur]; rw [hall k]; simp
      linarith
    rcases hex with ⟨k0, hk0⟩
    have hz : (1 : ℤ) ≤ u k0 ^ 2 := by
      have := Int.one_le_abs hk0; nlinarith [abs_mul_abs_self (u k0)]
    have hr : (1 : ℝ) ≤ ur k0 ^ 2 := by
      dsimp only [ur]; exact_mod_cast hz
    calc (1 : ℝ) ≤ ur k0 ^ 2 := hr
      _ ≤ ∑ k : Fin n, ur k ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (ur k)) (Finset.mem_univ k0)
  have h := hray_min ur
  rw [hnum] at h
  nlinarith

/-- **Composed Unconditional Conditioning Obstruction (`kappa_2(W^T W) >= d / 2`)**:
For ANY even `d = 2 * m >= 2` and ANY integer unimodular matrix `W` (`W * WInv = 1`, `WInv * W = 1`
over `ℤ`) that enforces total off-diagonal Lyapunov collapse at some real `K` against `J_d`, EVERY
pair `(lam_min, lam_max)` enclosing the Rayleigh quotient of `W^T W` satisfies
`lam_max / lam_min >= d / 2`. -/
theorem total_collapse_unimodular_conditioning_lower_bound (m : ℕ) (hm : 1 ≤ m) (K : ℝ)
    (W WInv : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ)
    (hWW : W * WInv = 1) (hWInvW : WInv * W = 1)
    (htot :
      let Wr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := W.map Int.cast
      let WInvr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := WInv.map Int.cast
      let S := WInvr * blockSkewFrequencyJ m * Wr
      let A := -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) + K • S
      ∀ P : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ, Pᵀ = P →
        (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) →
        (∀ v : Fin (2 * m) → ℝ, v ≠ 0 → 0 < dotProduct v ((-(Aᵀ * P + P * A)).mulVec v)) →
        ∀ i j : Fin (2 * m), i ≠ j → P i j ≠ 0)
    (lam_max lam_min : ℝ) (hmin_pos : 0 < lam_min)
    (hray_min : ∀ v : Fin (2 * m) → ℝ,
      lam_min * ∑ j : Fin (2 * m), v j ^ 2 ≤ ∑ i : Fin (2 * m), (∑ j : Fin (2 * m), (W i j : ℝ) * v j) ^ 2)
    (hray_max : ∀ v : Fin (2 * m) → ℝ,
      ∑ i : Fin (2 * m), (∑ j : Fin (2 * m), (W i j : ℝ) * v j) ^ 2 ≤
        lam_max * ∑ j : Fin (2 * m), v j ^ 2) :
    (2 * m : ℝ) / 2 ≤ lam_max / lam_min := by
  let Wr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := W.map Int.cast
  let WInvr : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := WInv.map Int.cast
  have hWWr : Wr * WInvr = 1 := by
    ext i j
    have h := congrFun (congrFun hWW i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    have hcast : ((∑ k : Fin (2 * m), W i k * WInv k j : ℤ) : ℝ) =
        ((if i = j then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast h
    rw [Int.cast_sum] at hcast
    simpa [Wr, WInvr, apply_ite] using hcast
  have hWInvWr : WInvr * Wr = 1 := by
    ext i j
    have h := congrFun (congrFun hWInvW i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    have hcast : ((∑ k : Fin (2 * m), WInv i k * W k j : ℤ) : ℝ) =
        ((if i = j then (1 : ℤ) else 0) : ℝ) := by exact_mod_cast h
    rw [Int.cast_sum] at hcast
    simpa [Wr, WInvr, apply_ite] using hcast
  have hblock_r := total_collapse_implies_block_support m hm K Wr WInvr hWWr hWInvWr htot
  have hblock : ∀ (j : Fin (2 * m)) (r : Fin m),
      W ⟨2 * r.val, by omega⟩ j ≠ 0 ∨ W ⟨2 * r.val + 1, by omega⟩ j ≠ 0 := by
    intro j r
    rcases hblock_r j r with h0 | h1
    · left; intro hz; apply h0; simp [Wr, hz]
    · right; intro hz; apply h1; simp [Wr, hz]
  have hmin_le1 : lam_min ≤ 1 :=
    unimodular_min_rayleigh_le_one (by omega) W WInv hWW lam_min hray_min
  exact unimodular_block_support_rayleigh_bound m hm W hblock lam_max lam_min hmin_pos hmin_le1 hray_max

/-! ## Section 3: Finite-Band KYP Barriers, Intertwined Trace Compression & Period-4 Cyclic Stein -/

/-- **Exact Lifted `6 x 6` Linear KYP Dual `(K10b)` (Direct on `gyroKypBlock6`)**:
For EVERY `h ∈ (0, √6 / 9)`, let `W(h) = (5 + 27 h^2) / (24 h)`, `V(h) = 7 / (24 h)`,
`lambda(h) = (5 - 27 h^2) / 7 > 0`, and `gamma(h) = (11 - 9 h^2)(13 + 27 h^2) / 28 > 0`.
Then for EVERY real `(c1, c2, g, t)` (with NO lower cutoff on `t`, NO Schur-complement detour):
`z1^T L(W(h)) z1 + lambda(h) * z2^T L(V(h)) z2 = gamma(h) * (t - 4/3)`,
and the endpoint pair obeys the exact dual-barrier curve `64 W^2 rho (7 - 5 rho) = 147`
with `rho = V(h) / W(h)`. Consequently, NO `(c1, c2, g)` can make both `L(W(h))` and `L(V(h))` PSD
for any `t < 4/3` (see `finite_band_kyp_onset_and_midpoint_witness` and
`finite_band_kyp_strict_primal_witness_w4` for primal witnesses strictly beyond this barrier). -/
theorem finite_band_kyp_lifted_dual_and_crossover (h : ℝ) (hh0 : 0 < h) (hh2 : 27 * h ^ 2 < 2) :
    let W := (5 + 27 * h ^ 2) / (24 * h)
    let V := 7 / (24 * h)
    let rho := V / W
    let lam := (5 - 27 * h ^ 2) / 7
    let gam := (11 - 9 * h ^ 2) * (13 + 27 * h ^ 2) / 28
    let z1 : Fin 6 → ℝ := ![1, h, 7 / 6, 13 * h / 2, -(3 / 2), 9 * h / 2]
    let z2 : Fin 6 → ℝ := ![h, 1, 2 * h, 19 / 6, -(3 * h / 2), 2]
    0 < W ∧ 1 < rho ∧ rho < 7 / 5 ∧ 0 < lam ∧ 0 < gam ∧
    64 * W ^ 2 * rho * (7 - 5 * rho) = 147 ∧
    (∀ c1 c2 g t : ℝ,
      dotProduct z1 ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec z1) +
        lam * dotProduct z2 ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g V 2 (1 / 2) 0 (-1) t).mulVec z2) =
      gam * (t - 4 / 3)) ∧
    (∀ t : ℝ, t < 4 / 3 → ∀ c1 c2 g : ℝ,
      ¬ ((∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec v)) ∧
         (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g V 2 (1 / 2) 0 (-1) t).mulVec v)))) := by
  intro W V rho lam gam z1 z2
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have h527_pos : 0 < 5 + 27 * h ^ 2 := by positivity
  have hrho_eq : rho = 7 / (5 + 27 * h ^ 2) := by
    dsimp [rho, V, W]; field_simp [ne_of_gt hh0, ne_of_gt h527_pos]
  have hrho_gt1 : 1 < rho := by
    rw [hrho_eq, one_lt_div h527_pos]; linarith
  have hrho_lt75 : rho < 7 / 5 := by
    rw [hrho_eq, div_lt_div_iff₀ h527_pos (by norm_num : (0 : ℝ) < 5)]
    nlinarith [sq_pos_of_pos hh0]
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hgam_pos : 0 < gam := by dsimp [gam]; nlinarith
  have hcross : 64 * W ^ 2 * rho * (7 - 5 * rho) = 147 := by
    rw [hrho_eq]; dsimp [W]
    field_simp [ne_of_gt hh0, ne_of_gt h527_pos]; ring
  have hquad6 : ∀ (c1 c2 g om t : ℝ) (v : Fin 6 → ℝ),
      dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g om 2 (1 / 2) 0 (-1) t).mulVec v) =
      (4 * c1 - 1 + 4 * om * g) * v 0 ^ 2 +
      2 * (4 * g - 2 * om * (c1 - c2)) * v 0 * v 1 +
      (4 * c2 - 1 - 4 * om * g) * v 1 ^ 2 -
      2 * (c1 * v 0 * v 2 + g * v 0 * v 3 + g * v 1 * v 2 + c2 * v 1 * v 3) +
      v 2 ^ 2 + v 3 ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
      t * (v 4 ^ 2 + v 5 ^ 2) := by
    intro c1 c2 g om t v
    simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
      Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
    ring
  have hdual : ∀ c1 c2 g t : ℝ,
      dotProduct z1 ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec z1) +
        lam * dotProduct z2 ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g V 2 (1 / 2) 0 (-1) t).mulVec z2) =
      gam * (t - 4 / 3) := by
    intro c1 c2 g t
    rw [hquad6 c1 c2 g W t z1, hquad6 c1 c2 g V t z2]
    have hz1_0 : z1 0 = 1 := rfl
    have hz1_1 : z1 1 = h := rfl
    have hz1_2 : z1 2 = 7 / 6 := rfl
    have hz1_3 : z1 3 = 13 * h / 2 := rfl
    have hz1_4 : z1 4 = -(3 / 2) := rfl
    have hz1_5 : z1 5 = 9 * h / 2 := rfl
    have hz2_0 : z2 0 = h := rfl
    have hz2_1 : z2 1 = 1 := rfl
    have hz2_2 : z2 2 = 2 * h := rfl
    have hz2_3 : z2 3 = 19 / 6 := rfl
    have hz2_4 : z2 4 = -(3 * h / 2) := rfl
    have hz2_5 : z2 5 = 2 := rfl
    rw [hz1_0, hz1_1, hz1_2, hz1_3, hz1_4, hz1_5, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5]
    dsimp only [W, V, lam, gam]
    field_simp [ne_of_gt hh0]
    ring
  refine ⟨hW_pos, hrho_gt1, hrho_lt75, hlam_pos, hgam_pos, hcross, hdual, ?_⟩
  intro t ht c1 c2 g ⟨h1, h2⟩
  have hge1 := h1 z1
  have hge2 := h2 z2
  have hid := hdual c1 c2 g t
  nlinarith

/-- **Exact Onset Primal Witness (`W^2 > 147/128`) & Repaired `d = 1/2` Infeasibility**:
1. For EVERY `omega > 0` with `147 / 128 < omega^2`, the explicit storage
   `C = [[11/10, 21/(80 omega)], [21/(80 omega), 11/10]]` makes `kypSchurAtFourThirds` strictly
   positive definite with exact diagonal form `(3/50) (1 - 147 / (128 omega^2)) diag(4, 1)`.
2. Midpoint `c2 = 1/2` infeasibility lemma: at `c2 = 1/2`,
   `K_{22} = 3/4 - g^2 - 4 omega g`, yet NO `(c1, g)` can make
   `kypSchurAtFourThirds c1 (1/2) g omega` positive semidefinite for ANY `omega > 0`! -/
theorem finite_band_kyp_onset_and_midpoint_witness :
    (∀ omega : ℝ, omega ≠ 0 →
      let K := Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds (11 / 10) (11 / 10) (21 / (80 * omega)) omega
      K 0 0 = (6 / 25) * (1 - 147 / (128 * omega ^ 2)) ∧
      K 1 1 = (3 / 50) * (1 - 147 / (128 * omega ^ 2)) ∧
      K 0 1 = 0) ∧
    (∀ c1 g omega : ℝ, 0 < omega →
      let K := Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds c1 (1 / 2) g omega
      K 1 1 = 3 / 4 - g ^ 2 - 4 * omega * g ∧
      ¬ (∀ u0 u1 : ℝ, 0 ≤ Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2 K u0 u1)) := by
  constructor
  · intro omega hne
    dsimp [Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hne] <;> ring
  · intro c1 g omega hpos
    refine ⟨by dsimp [Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds]; ring, ?_⟩
    intro hpsd
    have h11 : 0 ≤ -(c1 ^ 2) + 4 * c1 - 4 - 4 * g ^ 2 + 4 * omega * g := by
      have h := hpsd 1 0
      dsimp [Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2, Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds] at h
      linarith
    have h22 : 0 ≤ 3 / 4 - g ^ 2 - 4 * omega * g := by
      have h := hpsd 0 1
      dsimp [Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2, Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds] at h
      linarith
    set K00 := -(c1 ^ 2) + 4 * c1 - 4 - 4 * g ^ 2 + 4 * omega * g
    set K11 := 3 / 4 - g ^ 2 - 4 * omega * g
    set K01 := -(2 * omega * (c1 - 1 / 2)) + g * (7 / 2 - c1)
    have hdet : K01 ^ 2 ≤ K00 * K11 := by
      have hq_gen : ∀ u0 u1 : ℝ,
          Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2
            (Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds c1 (1 / 2) g omega) u0 u1 =
          K00 * u0 ^ 2 + 2 * K01 * u0 * u1 + K11 * u1 ^ 2 := by
        intro u0 u1
        dsimp [Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.quad2, Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.kypSchurAtFourThirds,
          K00, K11, K01]
        ring
      by_cases hK11 : K11 = 0
      · by_contra hne
        have hK01_ne : K01 ≠ 0 := by
          intro h0; apply hne; rw [h0, hK11]; norm_num
        have hpos_t := hpsd 1 (-(K00 + 1) / (2 * K01))
        rw [hq_gen, hK11] at hpos_t
        have hneg : K00 * 1 ^ 2 + 2 * K01 * 1 * (-(K00 + 1) / (2 * K01)) +
            0 * (-(K00 + 1) / (2 * K01)) ^ 2 = -1 := by
          field_simp [hK01_ne]; ring
        linarith only [hpos_t, hneg]
      · have hK11_pos : 0 < K11 := lt_of_le_of_ne h22 (Ne.symm hK11)
        have htest := hpsd K11 (-K01)
        rw [hq_gen] at htest
        have hfac : K00 * K11 ^ 2 + 2 * K01 * K11 * (-K01) + K11 * (-K01) ^ 2 =
            K11 * (K00 * K11 - K01 ^ 2) := by ring
        rw [hfac] at htest
        nlinarith only [hK11_pos, htest]
    have hsum_nn : 0 ≤ 3 / 4 - (c1 - 2) ^ 2 - 5 * g ^ 2 := by
      have hKsum : K00 + K11 = 3 / 4 - (c1 - 2) ^ 2 - 5 * g ^ 2 := by dsimp [K00, K11]; ring
      linarith only [h11, h22, hKsum]
    have hc1_lo : 9 / 8 ≤ c1 := by nlinarith only [hsum_nn, sq_nonneg g]
    have hg_nonneg : 0 ≤ g := by
      have h4og : 0 ≤ 4 * omega * g := by
        have hK00_def : K00 = -(c1 - 2) ^ 2 - 4 * g ^ 2 + 4 * omega * g := by dsimp [K00]; ring
        nlinarith only [h11, hK00_def, sq_nonneg (c1 - 2), sq_nonneg g]
      nlinarith only [h4og, hpos]
    have hg_hi : g ≤ 2 / 5 := by nlinarith only [hsum_nn, sq_nonneg (c1 - 2)]
    set v : ℝ := c1 - 2
    have hK00_eq : K00 = 4 * omega * g - v ^ 2 - 4 * g ^ 2 := by dsimp [K00, v]; ring
    have hK01_eq : -K01 = 2 * omega * (3 / 2 + v) - g * (3 / 2 - v) := by dsimp [K01, v]; ring
    have hK00_K11 : K00 * K11 ≤ ((3 / 4 - v ^ 2 - 5 * g ^ 2) / 2) ^ 2 := by
      have hsum : K00 + K11 = 3 / 4 - v ^ 2 - 5 * g ^ 2 := by dsimp [K00, K11, v]; ring
      nlinarith only [hsum, sq_nonneg (K00 - K11)]
    by_cases hw1 : 3 / 4 ≤ omega
    · have hlin : 3 / 4 - v ^ 2 - 5 * g ^ 2 < 2 * (-K01) := by
        rw [hK01_eq]
        have hv_lo : -(7 / 8 : ℝ) ≤ v := by dsimp [v]; linarith only [hc1_lo]
        have h1 : (5 / 8 : ℝ) ^ 2 ≤ (v + 3 / 2) ^ 2 := by nlinarith only [hv_lo]
        have h2 : 0 ≤ (omega - 3 / 4) * (6 + 4 * v) := by nlinarith only [hw1, hv_lo]
        have h3 : -(7 / 4 : ℝ) * g ≤ 2 * g * v := by nlinarith only [hg_nonneg, hv_lo]
        have h4 : 0 ≤ (2 / 5 - g) * (11 / 4 - 5 * g) := by nlinarith only [hg_hi]
        linarith only [h1, h2, h3, h4,
          show 2 * (2 * omega * (3 / 2 + v) - g * (3 / 2 - v)) - (3 / 4 - v ^ 2 - 5 * g ^ 2) =
            (omega - 3 / 4) * (6 + 4 * v) + (v + 3 / 2) ^ 2 + (2 * g * v + (7 / 4) * g) +
            (2 / 5 - g) * (11 / 4 - 5 * g) + 2 / 5 by ring]
      nlinarith only [hdet, hK00_K11, hsum_nn, hlin]
    · by_cases hw2 : 1 / 2 ≤ omega
      · have hdisk : v ^ 2 + (2 * g - omega) ^ 2 ≤ omega ^ 2 := by
          have : K00 = omega ^ 2 - (v ^ 2 + (2 * g - omega) ^ 2) := by rw [hK00_eq]; ring
          linarith only [h11, this]
        have hw_lt : omega < 3 / 4 := not_le.mp hw1
        have hv_lo : -(3 / 4 : ℝ) ≤ v := by
          nlinarith only [hdisk, hw_lt, hpos, sq_nonneg (2 * g - omega)]
        have hlin : 3 / 4 - v ^ 2 - 5 * g ^ 2 < 2 * (-K01) := by
          rw [hK01_eq]
          have h1 : (1 / 4 : ℝ) ^ 2 ≤ (v + 1) ^ 2 := by nlinarith only [hv_lo]
          have h2 : 0 ≤ (omega - 1 / 2) * (6 + 4 * v) := by nlinarith only [hw2, hv_lo]
          have h3 : -(3 / 2 : ℝ) * g ≤ 2 * g * v := by nlinarith only [hg_nonneg, hv_lo]
          have h4 : 0 ≤ (2 / 5 - g) * (5 / 2 - 5 * g) := by nlinarith only [hg_hi]
          linarith only [h1, h2, h3, h4,
            show 2 * (2 * omega * (3 / 2 + v) - g * (3 / 2 - v)) - (3 / 4 - v ^ 2 - 5 * g ^ 2) =
              (omega - 1 / 2) * (6 + 4 * v) + (v + 1) ^ 2 + (2 * g * v + (3 / 2) * g) +
              (2 / 5 - g) * (5 / 2 - 5 * g) + 1 / 4 by ring]
        nlinarith only [hdet, hK00_K11, hsum_nn, hlin]
      · have hw_lt : omega < 1 / 2 := not_le.mp hw2
        set U : ℝ := (2 * g - omega) / omega
        set V : ℝ := v / omega
        have hU_eq : 2 * g - omega = omega * U := by dsimp [U]; field_simp [ne_of_gt hpos]
        have hV_eq : v = omega * V := by dsimp [V]; field_simp [ne_of_gt hpos]
        have hK00_UV : K00 = omega ^ 2 * (1 - U ^ 2 - V ^ 2) := by
          have h1 : K00 = omega ^ 2 - (2 * g - omega) ^ 2 - v ^ 2 := by rw [hK00_eq]; ring
          rw [h1, hU_eq, hV_eq]; ring
        have hUV_le1 : U ^ 2 + V ^ 2 ≤ 1 := by
          nlinarith only [h11, hK00_UV, sq_pos_of_pos hpos]
        have hK01_UV : -K01 = omega * (9 / 4 - (3 / 4) * U + (5 / 2) * omega * V + (1 / 2) * omega * U * V) := by
          rw [hK01_eq]
          have hg_eq : g = omega * (1 + U) / 2 := by linarith only [hU_eq]
          rw [hg_eq, hV_eq]; ring
        have hK11_le : K11 ≤ 3 / 4 := by
          dsimp [K11]; nlinarith only [hpos, hg_nonneg, sq_nonneg g]
        have hRHS : K00 * K11 ≤ (3 / 4) * omega ^ 2 * (1 - U ^ 2 - V ^ 2) := by
          have hnn : 0 ≤ K00 := h11
          nlinarith only [hnn, hK11_le, hK00_UV]
        have hUV_prod : -(U ^ 2 + V ^ 2) / 2 ≤ U * V := by nlinarith only [sq_nonneg (U + V)]
        have hV_abs : -(5 / 4 : ℝ) * |V| ≤ (5 / 2) * omega * V := by
          have h1 : -|V| ≤ V := neg_abs_le V
          nlinarith only [h1, hpos, hw_lt, abs_nonneg V]
        have hUV_term : -((U ^ 2 + V ^ 2) / 8) ≤ (1 / 2) * omega * U * V := by
          nlinarith only [hUV_prod, hpos, hw_lt, sq_nonneg U, sq_nonneg V]
        have hlin_cs : ((3 / 4) * U + (5 / 4) * |V|) ^ 2 ≤ (34 / 16) * (U ^ 2 + V ^ 2) := by
          have hsqV : |V| ^ 2 = V ^ 2 := sq_abs V
          nlinarith only [sq_nonneg ((5 / 4) * U - (3 / 4) * |V|), hsqV]
        by_cases hhalf : U ^ 2 + V ^ 2 ≤ 1 / 2
        · have hlin_ub : (3 / 4) * U + (5 / 4) * |V| ≤ 11 / 10 := by
            nlinarith only [hlin_cs, hhalf]
          have hK01_lb : omega ≤ -K01 := by
            rw [hK01_UV]
            have hbr : (1 : ℝ) ≤ 9 / 4 - (3 / 4) * U + (5 / 2) * omega * V + (1 / 2) * omega * U * V := by
              linarith only [hlin_ub, hV_abs, hUV_term, hhalf]
            nlinarith only [hpos, hbr]
          have hK01_sq : omega ^ 2 ≤ K01 ^ 2 := by nlinarith only [hpos, hK01_lb]
          nlinarith only [hdet, hRHS, hK01_sq, sq_pos_of_pos hpos, sq_nonneg U, sq_nonneg V]
        · have hge : 1 / 2 < U ^ 2 + V ^ 2 := not_le.mp hhalf
          have hlin_ub : (3 / 4) * U + (5 / 4) * |V| ≤ 3 / 2 := by
            nlinarith only [hlin_cs, hUV_le1]
          have hK01_lb : omega * (5 / 8 : ℝ) ≤ -K01 := by
            rw [hK01_UV]
            have hbr : (5 / 8 : ℝ) ≤ 9 / 4 - (3 / 4) * U + (5 / 2) * omega * V + (1 / 2) * omega * U * V := by
              linarith only [hlin_ub, hV_abs, hUV_term, hUV_le1]
            nlinarith only [hpos, hbr]
          have hK01_sq : (25 / 64) * omega ^ 2 ≤ K01 ^ 2 := by nlinarith only [hpos, hK01_lb]
          have hRHS2 : K00 * K11 < (3 / 8) * omega ^ 2 := by
            nlinarith only [hRHS, hge, sq_pos_of_pos hpos]
          nlinarith only [hdet, hK01_sq, hRHS2, sq_pos_of_pos hpos]

/-- **Strict Primal `6 x 6` KYP Witness at `W = 4, rho = 4/3, t = 1333/1000`**:
With explicit rational storage `c1 = c2 = 7/6, g = 9/200`, BOTH `L(4)` and `L(16/3)` at
`t = 1333/1000 < 4/3` satisfy `v^T L(omega) v >= (1 / 144000) * ||v||_2^2` for ALL `v : Fin 6 → ℝ`
(proved via exact rational pivoted `LDL^T` 6-square SOS identities), certifying a strict uniform
margin `>= 1/144000` across the entire frequency band `[4, 16/3]`. -/
theorem finite_band_kyp_strict_primal_witness_w4 :
    (∀ v : Fin 6 → ℝ,
      (1 / 144000 : ℝ) * dotProduct v v ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) 4 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v)) ∧
    (∀ v : Fin 6 → ℝ,
      (1 / 144000 : ℝ) * dotProduct v v ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) (16 / 3) 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v)) ∧
    (∀ om : ℝ, 4 ≤ om → om ≤ 16 / 3 → ∀ v : Fin 6 → ℝ,
      (1 / 144000 : ℝ) * dotProduct v v ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) om 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v)) := by
  have h4 : ∀ v : Fin 6 → ℝ,
      (1 / 144000 : ℝ) * dotProduct v v ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) 4 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) := by
    intro v
    have hsos :
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) 4 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) -
        (1 / 144000 : ℝ) * dotProduct v v =
        (191951 / 144000 : ℝ) * (v 4 + (288000 / 191951) * v 0) ^ 2 +
        (191951 / 144000 : ℝ) * (v 5 - (144000 / 191951) * v 3 + (72000 / 191951) * v 1) ^ 2 +
        (143999 / 144000 : ℝ) * (v 2 - (168000 / 143999) * v 0 - (6480 / 143999) * v 1) ^ 2 +
        (6904752049 / 27640944000 : ℝ) *
          (v 3 - (1243842480 / 6904752049) * v 0 - (21879768000 / 6904752049) * v 1) ^ 2 +
        (458052649717518247195679 / 27482765665857652569744000 : ℝ) *
          (v 0 - (414888006742184328166080 / 458052649717518247195679) * v 1) ^ 2 +
        (15506064453843314914700392801 / 65959581559322627596177776000 : ℝ) * v 1 ^ 2 := by
      simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
        Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
        Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
        dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
      ring
    have hnn : 0 ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) 4 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) -
        (1 / 144000 : ℝ) * dotProduct v v := by
      rw [hsos]; positivity
    linarith
  have h163 : ∀ v : Fin 6 → ℝ,
      (1 / 144000 : ℝ) * dotProduct v v ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) (16 / 3) 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) := by
    intro v
    have hsos :
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) (16 / 3) 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) -
        (1 / 144000 : ℝ) * dotProduct v v =
        (191951 / 144000 : ℝ) * (v 4 + (288000 / 191951) * v 0) ^ 2 +
        (191951 / 144000 : ℝ) * (v 5 - (144000 / 191951) * v 3 + (72000 / 191951) * v 1) ^ 2 +
        (143999 / 144000 : ℝ) * (v 2 - (168000 / 143999) * v 0 - (6480 / 143999) * v 1) ^ 2 +
        (6904752049 / 27640944000 : ℝ) *
          (v 3 - (1243842480 / 6904752049) * v 0 - (21879768000 / 6904752049) * v 1) ^ 2 +
        (7053916409523354863934239 / 27482765665857652569744000 : ℝ) *
          (v 0 - (414888006742184328166080 / 7053916409523354863934239) * v 1) ^ 2 +
        (7994182536075347882907957601 / 1015763962971363100406530416000 : ℝ) * v 1 ^ 2 := by
      simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
        Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
        Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
        dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
      ring
    have hnn : 0 ≤
        dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
          1 1 (7 / 6) (7 / 6) (9 / 200) (16 / 3) 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) -
        (1 / 144000 : ℝ) * dotProduct v v := by
      rw [hsos]; positivity
    linarith
  refine ⟨h4, h163, ?_⟩
  intro om hom1 hom2 v
  let θ : ℝ := (om - 4) / (4 / 3)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : 0 ≤ 1 - θ := by dsimp [θ]; linarith
  have haff :
      dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
        1 1 (7 / 6) (7 / 6) (9 / 200) om 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) =
      (1 - θ) * dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
        1 1 (7 / 6) (7 / 6) (9 / 200) 4 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) +
      θ * dotProduct v ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6
        1 1 (7 / 6) (7 / 6) (9 / 200) (16 / 3) 2 (1 / 2) 0 (-1) (1333 / 1000)).mulVec v) := by
    dsimp [θ]
    simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
      Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
    ring
  rw [haff]
  nlinarith [h4 v, h163 v]

/-- **Universal All-Even-`d` Intertwined KYP Trace-Compression Theorem**:
For ANY `m >= 1`, ANY `m x m` symmetric storage blocks `C11, C22` (`C11ᵀ = C11`, `C22ᵀ = C22`),
ANY `m x m` coupling block `C12`, ANY orthogonal `Q : Matrix (Fin m) (Fin m) ℝ`
(`Qᵀ * Q = 1` and `Q * Qᵀ = 1`), ANY `sigma : ℝ`, and ANY skew-symmetric generator blocks
`S11, S22` (`S11ᵀ = -S11`, `S22ᵀ = -S22`) intertwining `Q` (`Q * S22 = S11 * Q`), form the full
coupled gyroscopic `6m x 6m` KYP quadratic form associated with
`S = [[S11, -sigma Q], [sigma Q^T, S22]]` and `C = [[C11, C12], [C12^T, C22]]` (using both actual
off-diagonal blocks `A12` and `A21` of `4 C - I + 2 omega (C S - S C)`, with `A21 = A12ᵀ`).
Then averaging over the `m` orthonormal pairs `(e_i, Q^T e_i)` reproduces EXACTLY `m` times the
canonical `6 x 6` `gyroKypBlock6` quadratic form at effective storage `c1 = tr(C11) / m`,
`c2 = tr(C22) / m`, `g = tr(C12 * Q^T) / m` and effective frequency `sigma * omega`. See
`all_even_intertwined_kyp_simultaneous_infeasibility` below for the resulting simultaneous
`6m x 6m` PSD refutation at `W(h) / sigma` and `V(h) / sigma`. -/
theorem all_even_intertwined_kyp_trace_compression (m : ℕ) (hm : 1 ≤ m)
    (C11 C22 C12 Q S11 S22 : Matrix (Fin m) (Fin m) ℝ)
    (hC11 : C11ᵀ = C11) (hC22 : C22ᵀ = C22)
    (hS11 : S11ᵀ = -S11) (hS22 : S22ᵀ = -S22)
    (hQ : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1)
    (hinter : Q * S22 = S11 * Q)
    (sigma omega t : ℝ) :
    let c1 : ℝ := (∑ i : Fin m, C11 i i) / (m : ℝ)
    let c2 : ℝ := (∑ i : Fin m, C22 i i) / (m : ℝ)
    let g : ℝ := (∑ i : Fin m, (C12 * Qᵀ) i i) / (m : ℝ)
    let A11 : Matrix (Fin m) (Fin m) ℝ :=
      (4 : ℝ) • C11 - 1 + (2 * omega) • (C11 * S11 - S11 * C11 + sigma • (C12 * Qᵀ + Q * C12ᵀ))
    let A12 : Matrix (Fin m) (Fin m) ℝ :=
      (4 : ℝ) • C12 + (2 * omega) • (sigma • (Q * C22 - C11 * Q) + C12 * S22 - S11 * C12)
    let A21 : Matrix (Fin m) (Fin m) ℝ :=
      (4 : ℝ) • C12ᵀ + (2 * omega) • (sigma • (C22 * Qᵀ - Qᵀ * C11) + C12ᵀ * S11 - S22 * C12ᵀ)
    let A22 : Matrix (Fin m) (Fin m) ℝ :=
      (4 : ℝ) • C22 - 1 + (2 * omega) • (C22 * S22 - S22 * C22 - sigma • (C12ᵀ * Q + Qᵀ * C12))
    ∀ v : Fin 6 → ℝ,
      (∑ i : Fin m,
        let u1 : Fin m → ℝ := fun k => v 0 * (if k = i then 1 else 0)
        let u2 : Fin m → ℝ := fun k => v 1 * Q i k
        let y1 : Fin m → ℝ := fun k => v 2 * (if k = i then 1 else 0)
        let y2 : Fin m → ℝ := fun k => v 3 * Q i k
        let w1 : Fin m → ℝ := fun k => v 4 * (if k = i then 1 else 0)
        let w2 : Fin m → ℝ := fun k => v 5 * Q i k
        dotProduct u1 (A11.mulVec u1) + dotProduct u1 (A12.mulVec u2) +
        dotProduct u2 (A21.mulVec u1) + dotProduct u2 (A22.mulVec u2) -
        2 * (dotProduct u1 (C11.mulVec y1) + dotProduct u1 (C12.mulVec y2) +
             dotProduct u2 (C12ᵀ.mulVec y1) + dotProduct u2 (C22.mulVec y2)) +
        dotProduct y1 y1 + dotProduct y2 y2 +
        2 * (2 * dotProduct u1 w1 + (1 / 2) * dotProduct u2 w2 - dotProduct y2 w2) +
        t * (dotProduct w1 w1 + dotProduct w2 w2)) =
      (m : ℝ) * dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g (sigma * omega) 2 (1 / 2) 0 (-1) t).mulVec v) := by
  intro c1 c2 g A11 A12 A21 A22 v
  have hA21 : A21 = A12ᵀ := by
    dsimp [A12, A21]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_mul, hC11, hC22, hS11, hS22, Matrix.neg_mul, Matrix.mul_neg]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hcross_sym : ∀ u1 u2 : Fin m → ℝ,
      dotProduct u1 (A12.mulVec u2) + dotProduct u2 (A21.mulVec u1) =
        2 * dotProduct u1 (A12.mulVec u2) := by
    intro u1 u2
    rw [hA21]
    have htr : dotProduct u2 (A12ᵀ.mulVec u1) = dotProduct u1 (A12.mulVec u2) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    linarith
  have hrew_sum :
      (∑ i : Fin m,
        let u1 : Fin m → ℝ := fun k => v 0 * (if k = i then 1 else 0)
        let u2 : Fin m → ℝ := fun k => v 1 * Q i k
        let y1 : Fin m → ℝ := fun k => v 2 * (if k = i then 1 else 0)
        let y2 : Fin m → ℝ := fun k => v 3 * Q i k
        let w1 : Fin m → ℝ := fun k => v 4 * (if k = i then 1 else 0)
        let w2 : Fin m → ℝ := fun k => v 5 * Q i k
        dotProduct u1 (A11.mulVec u1) + dotProduct u1 (A12.mulVec u2) +
        dotProduct u2 (A21.mulVec u1) + dotProduct u2 (A22.mulVec u2) -
        2 * (dotProduct u1 (C11.mulVec y1) + dotProduct u1 (C12.mulVec y2) +
             dotProduct u2 (C12ᵀ.mulVec y1) + dotProduct u2 (C22.mulVec y2)) +
        dotProduct y1 y1 + dotProduct y2 y2 +
        2 * (2 * dotProduct u1 w1 + (1 / 2) * dotProduct u2 w2 - dotProduct y2 w2) +
        t * (dotProduct w1 w1 + dotProduct w2 w2)) =
      (∑ i : Fin m,
        let u1 : Fin m → ℝ := fun k => v 0 * (if k = i then 1 else 0)
        let u2 : Fin m → ℝ := fun k => v 1 * Q i k
        let y1 : Fin m → ℝ := fun k => v 2 * (if k = i then 1 else 0)
        let y2 : Fin m → ℝ := fun k => v 3 * Q i k
        let w1 : Fin m → ℝ := fun k => v 4 * (if k = i then 1 else 0)
        let w2 : Fin m → ℝ := fun k => v 5 * Q i k
        dotProduct u1 (A11.mulVec u1) + 2 * dotProduct u1 (A12.mulVec u2) + dotProduct u2 (A22.mulVec u2) -
        2 * (dotProduct u1 (C11.mulVec y1) + dotProduct u1 (C12.mulVec y2) +
             dotProduct u2 (C12ᵀ.mulVec y1) + dotProduct u2 (C22.mulVec y2)) +
        dotProduct y1 y1 + dotProduct y2 y2 +
        2 * (2 * dotProduct u1 w1 + (1 / 2) * dotProduct u2 w2 - dotProduct y2 w2) +
        t * (dotProduct w1 w1 + dotProduct w2 w2)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    linarith [hcross_sym (fun k => v 0 * (if k = i then 1 else 0)) (fun k => v 1 * Q i k)]
  rw [hrew_sum]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  -- Trace helper: ∑ i, (X * Y) i i = ∑ i, (Y * X) i i
  have htr_comm : ∀ X Y : Matrix (Fin m) (Fin m) ℝ,
      ∑ i : Fin m, (X * Y) i i = ∑ i : Fin m, (Y * X) i i := by
    intro X Y
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Helper: ∑ i, dotProduct (Q i) (X.mulVec (Q i)) = ∑ i, (Q * X * Qᵀ) i i = ∑ i, X i i
  have hQ_quad : ∀ X : Matrix (Fin m) (Fin m) ℝ,
      ∑ i : Fin m, dotProduct (fun k => Q i k) (X.mulVec (fun k => Q i k)) =
        ∑ i : Fin m, X i i := by
    intro X
    have h1 : ∀ i : Fin m, dotProduct (fun k => Q i k) (X.mulVec (fun k => Q i k)) =
        (Q * X * Qᵀ) i i := by
      intro i
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    calc ∑ i : Fin m, (Q * X * Qᵀ) i i = ∑ i : Fin m, (Qᵀ * (Q * X)) i i := htr_comm (Q * X) Qᵀ
      _ = ∑ i : Fin m, ((Qᵀ * Q) * X) i i := by simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin m, X i i := by rw [hQ, Matrix.one_mul]
  have hQ_cross : ∀ X : Matrix (Fin m) (Fin m) ℝ,
      ∑ i : Fin m, (X.mulVec (fun k => Q i k)) i = ∑ i : Fin m, (X * Qᵀ) i i := by
    intro X
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  have hQ_crossT : ∀ X : Matrix (Fin m) (Fin m) ℝ,
      ∑ i : Fin m, dotProduct (fun k => Q i k) (fun k => X k i) = ∑ i : Fin m, (Q * X) i i := by
    intro X
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [dotProduct, Matrix.mul_apply]
  have hQ_norm : ∀ i : Fin m, dotProduct (fun k => Q i k) (fun k => Q i k) = 1 := by
    intro i
    have h := congrFun (congrFun hQ2 i) i
    simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h
  -- Evaluate each of the 3 trace blocks A11, A12, A22!
  have htr_C12Q : ∑ i : Fin m, (Q * C12ᵀ) i i = ∑ i : Fin m, (C12 * Qᵀ) i i := by
    have h1 : ∀ i : Fin m, (Q * C12ᵀ) i i = (C12 * Qᵀ) i i := by
      intro i
      have := congrFun (congrFun (Matrix.transpose_mul C12 Qᵀ) i) i
      simp only [Matrix.transpose_apply, Matrix.transpose_transpose] at this
      exact this.symm
    exact Finset.sum_congr rfl fun i _ => h1 i
  have htr_C12TQ : ∑ i : Fin m, (C12ᵀ * Q) i i = ∑ i : Fin m, (C12 * Qᵀ) i i := by
    rw [htr_comm C12ᵀ Q, htr_C12Q]
  have htr_QTC12 : ∑ i : Fin m, (Qᵀ * C12) i i = ∑ i : Fin m, (C12 * Qᵀ) i i :=
    htr_comm Qᵀ C12
  have htr_A11 : ∑ i : Fin m, A11 i i =
      (m : ℝ) * (4 * c1 - 1 + 4 * sigma * omega * g) := by
    have hc_tr : ∑ i : Fin m, (C11 * S11 - S11 * C11) i i = 0 := by
      simp_rw [Matrix.sub_apply, Finset.sum_sub_distrib]
      linarith [htr_comm C11 S11]
    have hentry : ∀ i : Fin m, A11 i i =
        4 * C11 i i - 1 + 2 * omega * ((C11 * S11 - S11 * C11) i i +
          sigma * ((C12 * Qᵀ) i i + (Q * C12ᵀ) i i)) := by
      intro i; dsimp [A11]; simp
    have h1 : ∑ i : Fin m, A11 i i =
        4 * (∑ i, C11 i i) - (m : ℝ) +
        2 * omega * ((∑ i, (C11 * S11 - S11 * C11) i i) +
          sigma * ((∑ i, (C12 * Qᵀ) i i) + ∑ i, (Q * C12ᵀ) i i)) := by
      simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib]
    rw [h1, hc_tr, htr_C12Q]
    dsimp [c1, g]; field_simp [hm_ne]; ring
  have htr_A22 : ∑ i : Fin m, A22 i i =
      (m : ℝ) * (4 * c2 - 1 - 4 * sigma * omega * g) := by
    have hc_tr : ∑ i : Fin m, (C22 * S22 - S22 * C22) i i = 0 := by
      simp_rw [Matrix.sub_apply, Finset.sum_sub_distrib]
      linarith [htr_comm C22 S22]
    have hentry : ∀ i : Fin m, A22 i i =
        4 * C22 i i - 1 + 2 * omega * ((C22 * S22 - S22 * C22) i i -
          sigma * ((C12ᵀ * Q) i i + (Qᵀ * C12) i i)) := by
      intro i; dsimp [A22]; simp
    have h1 : ∑ i : Fin m, A22 i i =
        4 * (∑ i, C22 i i) - (m : ℝ) +
        2 * omega * ((∑ i, (C22 * S22 - S22 * C22) i i) -
          sigma * ((∑ i, (C12ᵀ * Q) i i) + ∑ i, (Qᵀ * C12) i i)) := by
      simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [h1, hc_tr, htr_C12TQ, htr_QTC12]
    dsimp [c2, g]; field_simp [hm_ne]; ring
  have htr_A12Q : ∑ i : Fin m, (A12 * Qᵀ) i i =
      (m : ℝ) * (4 * g - 2 * sigma * omega * (c1 - c2)) := by
    have hinter_tr : ∑ i : Fin m, ((C12 * S22 - S11 * C12) * Qᵀ) i i = 0 := by
      have hsub : (C12 * S22 - S11 * C12) * Qᵀ = C12 * (S22 * Qᵀ) - S11 * (C12 * Qᵀ) := by
        simp [Matrix.sub_mul, Matrix.mul_assoc]
      have hcomm_inter : S22 * Qᵀ = Qᵀ * S11 := by
        calc S22 * Qᵀ = (Qᵀ * Q) * S22 * Qᵀ := by rw [hQ, Matrix.one_mul]
          _ = Qᵀ * (Q * S22) * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * (S11 * Q) * Qᵀ := by rw [hinter]
          _ = Qᵀ * S11 * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * S11 := by rw [hQ2, Matrix.mul_one]
      rw [hsub, hcomm_inter]
      simp_rw [Matrix.sub_apply, Finset.sum_sub_distrib]
      have : ∑ i : Fin m, (C12 * (Qᵀ * S11)) i i = ∑ i : Fin m, (S11 * (C12 * Qᵀ)) i i := by
        calc ∑ i, (C12 * (Qᵀ * S11)) i i = ∑ i, ((C12 * Qᵀ) * S11) i i := by
              simp only [Matrix.mul_assoc]
          _ = ∑ i, (S11 * (C12 * Qᵀ)) i i := htr_comm (C12 * Qᵀ) S11
      linarith
    have hCQ_tr : ∑ i : Fin m, ((Q * C22 - C11 * Q) * Qᵀ) i i =
        (∑ i, C22 i i) - ∑ i, C11 i i := by
      have h1 : (Q * C22 - C11 * Q) * Qᵀ = Q * C22 * Qᵀ - C11 := by
        rw [Matrix.sub_mul, Matrix.mul_assoc C11 Q Qᵀ, hQ2, Matrix.mul_one]
      rw [h1]
      simp_rw [Matrix.sub_apply, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin m, (Q * C22 * Qᵀ) i i = ∑ i : Fin m, C22 i i := by
        calc ∑ i, (Q * C22 * Qᵀ) i i = ∑ i, (Qᵀ * (Q * C22)) i i := htr_comm (Q * C22) Qᵀ
          _ = ∑ i, ((Qᵀ * Q) * C22) i i := by simp only [Matrix.mul_assoc]
          _ = ∑ i, C22 i i := by rw [hQ, Matrix.one_mul]
      rw [h2]
    have hexp : A12 * Qᵀ =
        (4 : ℝ) • (C12 * Qᵀ) +
        (2 * omega) • (sigma • ((Q * C22 - C11 * Q) * Qᵀ) + (C12 * S22 - S11 * C12) * Qᵀ) := by
      dsimp only [A12]
      have hsub1 : (sigma • (Q * C22 - C11 * Q) + C12 * S22 - S11 * C12) * Qᵀ =
          sigma • ((Q * C22 - C11 * Q) * Qᵀ) + (C12 * S22 - S11 * C12) * Qᵀ := by
        rw [show sigma • (Q * C22 - C11 * Q) + C12 * S22 - S11 * C12 =
            sigma • (Q * C22 - C11 * Q) + (C12 * S22 - S11 * C12) by abel]
        rw [Matrix.add_mul, Matrix.smul_mul]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hsub1]
    have hA12_entry : ∀ i : Fin m, (A12 * Qᵀ) i i =
        4 * (C12 * Qᵀ) i i +
        2 * omega * (sigma * ((Q * C22 - C11 * Q) * Qᵀ) i i +
          ((C12 * S22 - S11 * C12) * Qᵀ) i i) := by
      intro i; rw [hexp]; rfl
    simp_rw [hA12_entry, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hCQ_tr, hinter_tr, add_zero]
    dsimp [c1, c2, g]; field_simp [hm_ne]; ring
  -- Now simplify each quadratic term inside the sum over i!
  have hsingle_dot : ∀ (X : Matrix (Fin m) (Fin m) ℝ) (a b : ℝ) (i : Fin m),
      dotProduct (fun k => a * if k = i then 1 else 0)
        (X.mulVec (fun k => b * if k = i then 1 else 0)) = a * b * X i i := by
    intro X a b i
    simp [dotProduct, Matrix.mulVec]; ring
  have hsingle_Q : ∀ (X : Matrix (Fin m) (Fin m) ℝ) (a b : ℝ) (i : Fin m),
      dotProduct (fun k => a * if k = i then 1 else 0)
        (X.mulVec (fun k => b * Q i k)) = a * b * (X.mulVec (fun k => Q i k)) i := by
    intro X a b i
    unfold dotProduct Matrix.mulVec
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · intro k _ hki; simp [hki]
    · intro hc; exact absurd (Finset.mem_univ i) hc
  have hQ_single : ∀ (X : Matrix (Fin m) (Fin m) ℝ) (a b : ℝ) (i : Fin m),
      dotProduct (fun k => a * Q i k)
        (X.mulVec (fun k => b * if k = i then 1 else 0)) =
        a * b * dotProduct (fun k => Q i k) (fun k => X k i) := by
    intro X a b i
    simp only [dotProduct, Matrix.mulVec, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hQ_Q : ∀ (X : Matrix (Fin m) (Fin m) ℝ) (a b : ℝ) (i : Fin m),
      dotProduct (fun k => a * Q i k) (X.mulVec (fun k => b * Q i k)) =
        a * b * dotProduct (fun k => Q i k) (X.mulVec (fun k => Q i k)) := by
    intro X a b i
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hss : ∀ (a b : ℝ) (i : Fin m),
      dotProduct (fun k => a * if k = i then 1 else 0)
        (fun k => b * if k = i then 1 else 0) = a * b := by
    intro a b i; simp [dotProduct]
  have hqq : ∀ (a b : ℝ) (i : Fin m),
      dotProduct (fun k => a * Q i k) (fun k => b * Q i k) = a * b := by
    intro a b i
    have h1 : dotProduct (fun k => a * Q i k) (fun k => b * Q i k) =
        (a * b) * dotProduct (fun k => Q i k) (fun k => Q i k) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hQ_norm i, mul_one]
  simp_rw [hsingle_dot, hsingle_Q, hQ_single, hQ_Q, hss, hqq]
  have hsum_all :
      (∑ i : Fin m,
        (v 0 * v 0 * A11 i i + 2 * (v 0 * v 1 * (A12.mulVec (fun k => Q i k)) i) +
          v 1 * v 1 * dotProduct (fun k => Q i k) (A22.mulVec (fun k => Q i k)) -
        2 * (v 0 * v 2 * C11 i i + v 0 * v 3 * (C12.mulVec (fun k => Q i k)) i +
             v 1 * v 2 * dotProduct (fun k => Q i k) (fun k => C12ᵀ k i) +
             v 1 * v 3 * dotProduct (fun k => Q i k) (C22.mulVec (fun k => Q i k))) +
        v 2 * v 2 + v 3 * v 3 +
        2 * (2 * (v 0 * v 4) + (1 / 2) * (v 1 * v 5) - v 3 * v 5) +
        t * (v 4 * v 4 + v 5 * v 5))) =
      v 0 * v 0 * (∑ i, A11 i i) +
      2 * (v 0 * v 1) * (∑ i, (A12.mulVec (fun k => Q i k)) i) +
      v 1 * v 1 * (∑ i, dotProduct (fun k => Q i k) (A22.mulVec (fun k => Q i k))) -
      2 * (v 0 * v 2 * (∑ i, C11 i i) +
           v 0 * v 3 * (∑ i, (C12.mulVec (fun k => Q i k)) i) +
           v 1 * v 2 * (∑ i, dotProduct (fun k => Q i k) (fun k => C12ᵀ k i)) +
           v 1 * v 3 * (∑ i, dotProduct (fun k => Q i k) (C22.mulVec (fun k => Q i k)))) +
      (m : ℝ) * (v 2 * v 2 + v 3 * v 3 +
        2 * (2 * (v 0 * v 4) + (1 / 2) * (v 1 * v 5) - v 3 * v 5) +
        t * (v 4 * v 4 + v 5 * v 5)) := by
    have hconst : ∑ _i : Fin m, (v 2 * v 2 + v 3 * v 3 +
        2 * (2 * (v 0 * v 4) + (1 / 2) * (v 1 * v 5) - v 3 * v 5) +
        t * (v 4 * v 4 + v 5 * v 5)) =
      (m : ℝ) * (v 2 * v 2 + v 3 * v 3 +
        2 * (2 * (v 0 * v 4) + (1 / 2) * (v 1 * v 5) - v 3 * v 5) +
        t * (v 4 * v 4 + v 5 * v 5)) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [← hconst]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_all]
  rw [hQ_cross A12, hQ_cross C12, hQ_crossT C12ᵀ, hQ_quad A22, hQ_quad C22,
    htr_A11, htr_A12Q, htr_A22, htr_C12Q]
  have hc1_sum : ∑ i : Fin m, C11 i i = (m : ℝ) * c1 := by dsimp [c1]; field_simp [hm_ne]
  have hc2_sum : ∑ i : Fin m, C22 i i = (m : ℝ) * c2 := by dsimp [c2]; field_simp [hm_ne]
  have hg_sum : ∑ i : Fin m, (C12 * Qᵀ) i i = (m : ℝ) * g := by dsimp [g]; field_simp [hm_ne]
  rw [hc1_sum, hc2_sum, hg_sum]
  simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
    Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
    Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
    dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
  ring

/-- **All-Even-`d` Intertwined KYP Simultaneous PSD Infeasibility Corollary**:
Under the symmetric-storage, skew-generator, and intertwining hypotheses of
`all_even_intertwined_kyp_trace_compression`, for EVERY `h ∈ (0, √6 / 9)`, EVERY `sigma ≠ 0`, and
EVERY `t < 4/3`, NO symmetric `2m x 2m` storage `C = [[C11, C12], [C12^T, C22]]` can make the full
`6m x 6m` coupled KYP quadratic form (with both actual off-diagonal blocks `A12` and `A21`)
nonnegative for all `(u1, u2, y1, y2, w1, w2)` at both `omega = W(h) / sigma` and
`omega = V(h) / sigma`. -/
theorem all_even_intertwined_kyp_simultaneous_infeasibility (m : ℕ) (hm : 1 ≤ m)
    (C11 C22 C12 Q S11 S22 : Matrix (Fin m) (Fin m) ℝ)
    (hC11 : C11ᵀ = C11) (hC22 : C22ᵀ = C22)
    (hS11 : S11ᵀ = -S11) (hS22 : S22ᵀ = -S22)
    (hQ : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1)
    (hinter : Q * S22 = S11 * Q)
    (sigma h t : ℝ) (hsigma : sigma ≠ 0) (hh0 : 0 < h) (hh2 : 27 * h ^ 2 < 2) (ht : t < 4 / 3) :
    let W := (5 + 27 * h ^ 2) / (24 * h)
    let V := 7 / (24 * h)
    let qForm : ℝ → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) →
        (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun om u1 u2 y1 y2 w1 w2 =>
      let A11 : Matrix (Fin m) (Fin m) ℝ :=
        (4 : ℝ) • C11 - 1 + (2 * om) • (C11 * S11 - S11 * C11 + sigma • (C12 * Qᵀ + Q * C12ᵀ))
      let A12 : Matrix (Fin m) (Fin m) ℝ :=
        (4 : ℝ) • C12 + (2 * om) • (sigma • (Q * C22 - C11 * Q) + C12 * S22 - S11 * C12)
      let A21 : Matrix (Fin m) (Fin m) ℝ :=
        (4 : ℝ) • C12ᵀ + (2 * om) • (sigma • (C22 * Qᵀ - Qᵀ * C11) + C12ᵀ * S11 - S22 * C12ᵀ)
      let A22 : Matrix (Fin m) (Fin m) ℝ :=
        (4 : ℝ) • C22 - 1 + (2 * om) • (C22 * S22 - S22 * C22 - sigma • (C12ᵀ * Q + Qᵀ * C12))
      dotProduct u1 (A11.mulVec u1) + dotProduct u1 (A12.mulVec u2) +
      dotProduct u2 (A21.mulVec u1) + dotProduct u2 (A22.mulVec u2) -
      2 * (dotProduct u1 (C11.mulVec y1) + dotProduct u1 (C12.mulVec y2) +
           dotProduct u2 (C12ᵀ.mulVec y1) + dotProduct u2 (C22.mulVec y2)) +
      dotProduct y1 y1 + dotProduct y2 y2 +
      2 * (2 * dotProduct u1 w1 + (1 / 2) * dotProduct u2 w2 - dotProduct y2 w2) +
      t * (dotProduct w1 w1 + dotProduct w2 w2)
    ¬ ((∀ u1 u2 y1 y2 w1 w2, 0 ≤ qForm (W / sigma) u1 u2 y1 y2 w1 w2) ∧
       (∀ u1 u2 y1 y2 w1 w2, 0 ≤ qForm (V / sigma) u1 u2 y1 y2 w1 w2)) := by
  intro W V qForm ⟨hPSD_W, hPSD_V⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let c1 : ℝ := (∑ i : Fin m, C11 i i) / (m : ℝ)
  let c2 : ℝ := (∑ i : Fin m, C22 i i) / (m : ℝ)
  let g : ℝ := (∑ i : Fin m, (C12 * Qᵀ) i i) / (m : ℝ)
  have hcomp_psd : ∀ (om : ℝ),
      (∀ u1 u2 y1 y2 w1 w2, 0 ≤ qForm om u1 u2 y1 y2 w1 w2) →
      ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g (sigma * om) 2 (1 / 2) 0 (-1) t).mulVec v) := by
    intro om hPSD v
    have hsum_eq := all_even_intertwined_kyp_trace_compression m hm C11 C22 C12 Q S11 S22
      hC11 hC22 hS11 hS22 hQ hQ2 hinter sigma om t v
    have hsum_nonneg : 0 ≤ (m : ℝ) * dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g (sigma * om) 2 (1 / 2) 0 (-1) t).mulVec v) := by
      rw [← hsum_eq]
      exact Finset.sum_nonneg fun i _ => hPSD _ _ _ _ _ _
    nlinarith
  have hW_psd : ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
      ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g W 2 (1 / 2) 0 (-1) t).mulVec v) := by
    intro v
    have hv := hcomp_psd (W / sigma) hPSD_W v
    rwa [mul_div_cancel₀ W hsigma] at hv
  have hV_psd : ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
      ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g V 2 (1 / 2) 0 (-1) t).mulVec v) := by
    intro v
    have hv := hcomp_psd (V / sigma) hPSD_V v
    rwa [mul_div_cancel₀ V hsigma] at hv
  exact (finite_band_kyp_lifted_dual_and_crossover h hh0 hh2).2.2.2.2.2.2.2 t ht c1 c2 g ⟨hW_psd, hV_psd⟩

/-- **Anti-Intertwined `d = 4` Skew-Storage Schur Complement & Determinant Obstruction**:
For the anti-intertwined `d = 4` generator `S = [[a J_2, -I_2], [I_2, -a J_2]]` (`Q = I_2`,
`S_22 = -S_11 = -a J_2`, violating `Q S_22 = S_11 Q` for `a != 0`) and `2 x 2`-complex-Hermitian
real storage `C = [[c1 I_2, g I_2 + h J_2], [g I_2 - h J_2, c2 I_2]]` (under the standard
identification `J_2 = [[0, -1], [1, 0]] <-> i`, so `a I_2 + b J_2` represents `a + i b` with
cross form `2 a (u_0 u_2 + u_1 u_3) - 2 b (u_0 u_3 - u_1 u_2)`):
1. The exact `4 x 4` real Schur complement `K = 4 C - I + 2 omega (C S - S C) - C^2 - 3 diag(I_2, 0) - 3 V^T V`
   has exact complex-Hermitian block entries `K_{01} = Re K01 • I_2 + Im K01 • J_2`:
   - `K00 = 4 c1 - 4 - c1^2 - 4 g^2 - 4 h^2 + 4 g omega`,
   - `K11 = 7 c2 - 7/4 - 4 c2^2 - g^2 - h^2 - 4 g omega`,
   - `Re K01 = (11/2 - c1 - 4 c2) g - 2 (c1 - c2 - 2 a h) omega`,
   - `Im K01 = (11/2 - c1 - 4 c2) h - 4 a g omega`.
2. For any `v : Fin 4 → ℝ`, `K ⪰ 0` implies `K00 >= 0`, `K11 >= 0`, and
   `(Re K01)^2 + (Im K01)^2 <= K00 * K11`.
3. Choosing `h = (c1 - c2) / (2 a)` (`a != 0`) cancels the `O(omega)` term in `Re K01`, yet
   shrinks both diagonals by `-4 h^2, -h^2` (strictly whenever `c1 != c2`) and leaves the exact
   linear drift `-4 a g omega` in `Im K01`; in the symmetric slice `c1 = c2, h = 0`,
   `K00 * K11 - (Re K01)^2 - (Im K01)^2` drops by `-16 a^2 g^2 omega^2 < 0` for every
   `a != 0, g != 0, omega != 0`. -/
theorem anti_intertwined_d4_hermitian_schur_obstruction (a c1 c2 g h om : ℝ) :
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![0, -a, -1, 0], ![a, 0, 0, -1], ![1, 0, 0, a], ![0, 1, -a, 0]]
    let C : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![c1, 0, g, -h], ![0, c1, h, g], ![g, h, c2, 0], ![-h, g, 0, c2]]
    let V : Matrix (Fin 2) (Fin 4) ℝ :=
      ![![g, h, c2 - 1 / 2, 0], ![-h, g, 0, c2 - 1 / 2]]
    let D0 : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    let K : Matrix (Fin 4) (Fin 4) ℝ :=
      (4 : ℝ) • C - 1 + (2 * om) • (C * S - S * C) - C * C - (3 : ℝ) • D0 - (3 : ℝ) • (Vᵀ * V)
    let K00 := 4 * c1 - 4 - c1 ^ 2 - 4 * g ^ 2 - 4 * h ^ 2 + 4 * g * om
    let K11 := 7 * c2 - 7 / 4 - 4 * c2 ^ 2 - g ^ 2 - h ^ 2 - 4 * g * om
    let ReK01 := (11 / 2 - c1 - 4 * c2) * g - 2 * (c1 - c2 - 2 * a * h) * om
    let ImK01 := (11 / 2 - c1 - 4 * c2) * h - 4 * a * g * om
    (∀ u : Fin 4 → ℝ,
      dotProduct u (K.mulVec u) =
        K00 * (u 0 ^ 2 + u 1 ^ 2) + K11 * (u 2 ^ 2 + u 3 ^ 2) +
        2 * ReK01 * (u 0 * u 2 + u 1 * u 3) - 2 * ImK01 * (u 0 * u 3 - u 1 * u 2)) ∧
    ((∀ u : Fin 4 → ℝ, 0 ≤ dotProduct u (K.mulVec u)) →
      0 ≤ K00 ∧ 0 ≤ K11 ∧ ReK01 ^ 2 + ImK01 ^ 2 ≤ K00 * K11) ∧
    (a ≠ 0 → h = (c1 - c2) / (2 * a) →
      ReK01 = (11 / 2 - c1 - 4 * c2) * g ∧
      ImK01 = -4 * a * g * om + (11 / 2 - c1 - 4 * c2) * (c1 - c2) / (2 * a)) ∧
    (c1 = c2 → h = 0 →
      K00 * K11 - (ReK01 ^ 2 + ImK01 ^ 2) =
        (4 * c1 - 4 - c1 ^ 2 - 4 * g ^ 2 + 4 * g * om) *
        (7 * c1 - 7 / 4 - 4 * c1 ^ 2 - g ^ 2 - 4 * g * om) -
        ((11 / 2 - 5 * c1) * g) ^ 2 - 16 * a ^ 2 * g ^ 2 * om ^ 2) := by
  intro S C V D0 K K00 K11 ReK01 ImK01
  have hquad : ∀ u : Fin 4 → ℝ,
      dotProduct u (K.mulVec u) =
        K00 * (u 0 ^ 2 + u 1 ^ 2) + K11 * (u 2 ^ 2 + u 3 ^ 2) +
        2 * ReK01 * (u 0 * u 2 + u 1 * u 3) - 2 * ImK01 * (u 0 * u 3 - u 1 * u 2) := by
    intro u
    simp [K, S, C, V, D0, K00, K11, ReK01, ImK01, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]
    ring
  refine ⟨hquad, ?_, ?_, ?_⟩
  · intro hpsd
    have h00 : 0 ≤ K00 := by
      have h := hpsd ![1, 0, 0, 0]; rw [hquad] at h; simpa using h
    have h11 : 0 ≤ K11 := by
      have h := hpsd ![0, 0, 1, 0]; rw [hquad] at h; simpa using h
    refine ⟨h00, h11, ?_⟩
    by_cases hK11 : K11 = 0
    · by_contra hgt
      have hne : ReK01 ^ 2 + ImK01 ^ 2 ≠ 0 := by
        intro h0; apply hgt; rw [h0, hK11]; norm_num
      let lam := -(K00 + 1) / (2 * (ReK01 ^ 2 + ImK01 ^ 2))
      have h := hpsd ![1, 0, lam * ReK01, -(lam * ImK01)]
      rw [hquad] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
      have hval : K00 * (1 ^ 2 + 0 ^ 2) + K11 * ((lam * ReK01) ^ 2 + (-(lam * ImK01)) ^ 2) +
          2 * ReK01 * (1 * (lam * ReK01) + 0 * (-(lam * ImK01))) -
          2 * ImK01 * (1 * (-(lam * ImK01)) - 0 * (lam * ReK01)) = -1 := by
        rw [hK11]; dsimp only [lam]; field_simp [hne]; ring
      linarith only [h, hval]
    · have hK11_pos : 0 < K11 := lt_of_le_of_ne h11 (Ne.symm hK11)
      have h := hpsd ![K11, 0, -ReK01, ImK01]
      rw [hquad] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
      have hfac : K00 * (K11 ^ 2 + 0 ^ 2) + K11 * ((-ReK01) ^ 2 + ImK01 ^ 2) +
          2 * ReK01 * (K11 * (-ReK01) + 0 * ImK01) -
          2 * ImK01 * (K11 * ImK01 - 0 * (-ReK01)) =
          K11 * (K00 * K11 - (ReK01 ^ 2 + ImK01 ^ 2)) := by ring
      rw [hfac] at h
      nlinarith only [hK11_pos, h]
  · intro ha hh
    dsimp only [ReK01, ImK01]
    rw [hh]
    constructor <;> field_simp [ha] <;> ring
  · intro hc hh
    dsimp only [K00, K11, ReK01, ImK01]
    rw [hc, hh]; ring

/-- **Full Period-4, `d = 4` Gram-Anchored Coupled Nonnormal Cyclic Stein Witness**:
Defines all four phase factors `A_0 = A`, `A_1 = A^T`, `A_2 = A^{-T}`, `A_3 = A^{-1}`
(`A = I + 3 N`, `T_j = (1/2) A_j`), all four cyclic metrics `N_0..3` together with their exact
4-block Gram decompositions `N_j = ∑_{t=0}^3 B_{j,t}^T B_{j,t}` anchored by `B_{j,0} = 16 U`, and
`R = U^T U` (row-0 Gershgorin margin `-1`), proving:
1. Exact inverse `A_0 * A_3 = I_4` and exact 4-phase monodromy `T_3 * T_2 * T_1 * T_0 = (1/16) • I_4`.
2. Strict SPD of `R = U^T U` and of ALL FOUR cyclic metrics `N_0, N_1, N_2, N_3` (via `B_{j,0} = 16 U`).
3. Non-diagonally-dominant row-0 Gershgorin margin `-1` of `R`.
4. ALL FOUR exact cyclic Stein residual identities `4 • N_j - A_jᵀ * N_{(j+1)%4} * A_j = 1020 • R`
   (equivalently `P_j - T_jᵀ * P_{(j+1)%4} * T_j = R ≻ 0` with `P_j = (1/255) N_j`).
5. Exact rank-2 dual refutation excluding EVERY constant SPD metric `P` for `(T_0, T_1, T_2, T_3)`. -/
def period4SteinA0Z : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 3, 0, 0], ![0, 1, 3, 0], ![0, 0, 1, 3], ![0, 0, 0, 1]]

def period4SteinA0InvZ : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, -3, 9, -27], ![0, 1, -3, 9], ![0, 0, 1, -3], ![0, 0, 0, 1]]

def period4SteinAZ (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  match j with
  | ⟨0, _⟩ => period4SteinA0Z
  | ⟨1, _⟩ => period4SteinA0Zᵀ
  | ⟨2, _⟩ => period4SteinA0InvZᵀ
  | ⟨3, _⟩ => period4SteinA0InvZ

def period4SteinUZ : Matrix (Fin 4) (Fin 4) ℤ :=
  ![![1, 2, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]

def period4SteinNZ (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  match j with
  | ⟨0, _⟩ => ![![1252, 4052, 1704, 144], ![4052, 14360, 8104, 1452],
                ![1704, 8104, 10244, 5152], ![144, 1452, 5152, 6728]]
  | ⟨1, _⟩ => ![![3988, 2204, 204, -36], ![2204, 3224, 1276, 252],
                ![204, 1276, 2264, 556], ![-36, 252, 556, 1160]]
  | ⟨2, _⟩ => ![![1888216, -627460, 206796, -62532], ![-627460, 210164, -68516, 20796],
                ![206796, -68516, 23192, -6596], ![-62532, 20796, -6596, 2600]]
  | ⟨3, _⟩ => ![![568, 584, 204, -576], ![584, 1604, 16, 972],
                ![204, 16, 1544, -2324], ![-576, 972, -2324, 8360]]

def period4SteinBZ (j t : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  match j, t with
  | _, ⟨0, _⟩ => (16 : ℤ) • period4SteinUZ
  | ⟨0, _⟩, ⟨1, _⟩ => ![![8, 40, 48, 0], ![0, 8, 32, 24], ![0, 0, 8, 32], ![0, 0, 0, 8]]
  | ⟨0, _⟩, ⟨2, _⟩ => ![![28, 92, 24, 0], ![12, 52, 52, 12], ![0, 12, 52, 52], ![0, 0, 12, 40]]
  | ⟨0, _⟩, ⟨3, _⟩ => ![![2, 10, 12, 0], ![0, 2, 8, 6], ![0, 0, 2, 8], ![0, 0, 0, 2]]
  | ⟨1, _⟩, ⟨1, _⟩ => ![![56, 16, 0, 0], ![24, 32, 8, 0], ![0, 24, 32, 8], ![0, 0, 24, 8]]
  | ⟨1, _⟩, ⟨2, _⟩ => ![![4, 8, 0, 0], ![0, 4, 4, 0], ![0, 0, 4, 4], ![0, 0, 0, 4]]
  | ⟨1, _⟩, ⟨3, _⟩ => ![![2, -2, 6, -18], ![0, 2, -4, 12], ![0, 0, 2, -4], ![0, 0, 0, 2]]
  | ⟨2, _⟩, ⟨1, _⟩ => ![![-40, 16, 0, 0], ![48, -16, 8, 0], ![-144, 48, -16, 8], ![-216, 72, -24, 8]]
  | ⟨2, _⟩, ⟨2, _⟩ => ![![1096, -364, 120, -36], ![-732, 244, -80, 24], ![252, -84, 28, -8], ![-108, 36, -12, 4]]
  | ⟨2, _⟩, ⟨3, _⟩ => ![![-10, 4, 0, 0], ![12, -4, 2, 0], ![-36, 12, -4, 2], ![-54, 18, -6, 2]]
  | ⟨3, _⟩, ⟨1, _⟩ => ![![8, -8, 24, -72], ![0, 8, -16, 48], ![0, 0, 8, -16], ![0, 0, 0, 8]]
  | ⟨3, _⟩, ⟨2, _⟩ => ![![4, 8, 0, 0], ![0, 4, 4, 0], ![0, 0, 4, 4], ![0, 0, 0, 4]]
  | ⟨3, _⟩, ⟨3, _⟩ => ![![14, 4, 0, 0], ![6, 8, 2, 0], ![0, 6, 8, 2], ![0, 0, 6, 2]]

def period4SteinA0 : Matrix (Fin 4) (Fin 4) ℝ := period4SteinA0Z.map Int.cast
def period4SteinA0Inv : Matrix (Fin 4) (Fin 4) ℝ := period4SteinA0InvZ.map Int.cast
def period4SteinA (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := (period4SteinAZ j).map Int.cast
def period4SteinU : Matrix (Fin 4) (Fin 4) ℝ := period4SteinUZ.map Int.cast
def period4SteinN (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := (period4SteinNZ j).map Int.cast
def period4SteinB (j t : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := (period4SteinBZ j t).map Int.cast

theorem period4_gram_anchored_stein_and_constant_metric_refutation :
    period4SteinA0 * period4SteinA0Inv = 1 ∧
    (((1 / 2 : ℝ) • period4SteinA 3) * ((1 / 2 : ℝ) • period4SteinA 2) *
      ((1 / 2 : ℝ) • period4SteinA 1) * ((1 / 2 : ℝ) • period4SteinA 0) =
      (1 / 16 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (∀ j : Fin 4, period4SteinN j = ∑ t : Fin 4, (period4SteinB j t)ᵀ * period4SteinB j t) ∧
    (∀ j : Fin 4, ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v ((period4SteinN j).mulVec v)) ∧
    (∀ j : Fin 4,
      (4 : ℝ) • period4SteinN j - (period4SteinA j)ᵀ * period4SteinN (j + 1) * period4SteinA j =
        (1020 : ℝ) • (period4SteinUᵀ * period4SteinU)) ∧
    (∀ v : Fin 4 → ℝ, v ≠ 0 →
      0 < dotProduct v ((period4SteinUᵀ * period4SteinU).mulVec v)) ∧
    ((period4SteinUᵀ * period4SteinU) 0 0 - |(period4SteinUᵀ * period4SteinU) 0 1| -
      |(period4SteinUᵀ * period4SteinU) 0 2| - |(period4SteinUᵀ * period4SteinU) 0 3| = -1) ∧
    (∀ P : Matrix (Fin 4) (Fin 4) ℝ, Pᵀ = P →
      (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (P.mulVec v)) →
      ¬ ((∀ v : Fin 4 → ℝ, v ≠ 0 →
            0 < dotProduct v ((P - ((1 / 2 : ℝ) • period4SteinA 0)ᵀ * P * ((1 / 2 : ℝ) • period4SteinA 0)).mulVec v)) ∧
         (∀ v : Fin 4 → ℝ, v ≠ 0 →
            0 < dotProduct v ((P - ((1 / 2 : ℝ) • period4SteinA 1)ᵀ * P * ((1 / 2 : ℝ) • period4SteinA 1)).mulVec v)))) := by
  have hinvZ : period4SteinA0Z * period4SteinA0InvZ = 1 := by decide
  have hmonoZ : period4SteinAZ 3 * period4SteinAZ 2 * period4SteinAZ 1 * period4SteinAZ 0 = 1 := by decide
  have hgramZ : ∀ j : Fin 4, period4SteinNZ j = ∑ t : Fin 4, (period4SteinBZ j t)ᵀ * period4SteinBZ j t := by
    decide
  have hsteinZ : ∀ j : Fin 4,
      (4 : ℤ) • period4SteinNZ j - (period4SteinAZ j)ᵀ * period4SteinNZ (j + 1) * period4SteinAZ j =
        (1020 : ℤ) • (period4SteinUZᵀ * period4SteinUZ) := by
    decide
  have hcast_mul : ∀ X Y : Matrix (Fin 4) (Fin 4) ℤ,
      X.map (Int.cast : ℤ → ℝ) * Y.map Int.cast = (X * Y).map Int.cast := fun X Y => by
    ext a b; simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have hcast_one : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  have hgram : ∀ j : Fin 4, period4SteinN j = ∑ t : Fin 4, (period4SteinB j t)ᵀ * period4SteinB j t := by
    intro j
    dsimp only [period4SteinN, period4SteinB]
    rw [hgramZ j]
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Int.cast_sum, Int.cast_mul]
  have hU_inj : ∀ v : Fin 4 → ℝ, period4SteinU.mulVec v = 0 → v = 0 := by
    intro v hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1
    have h2 := congrFun hv 2; have h3 := congrFun hv 3
    simp [period4SteinU, period4SteinUZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
    ext k; fin_cases k <;> simp <;> linarith
  have hR_pos : ∀ v : Fin 4 → ℝ, v ≠ 0 →
      0 < dotProduct v ((period4SteinUᵀ * period4SteinU).mulVec v) := by
    intro v hv
    have hquad : dotProduct v ((period4SteinUᵀ * period4SteinU).mulVec v) =
        dotProduct (period4SteinU.mulVec v) (period4SteinU.mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    have hUv_ne : period4SteinU.mulVec v ≠ 0 := fun h => hv (hU_inj v h)
    have hex : ∃ a : Fin 4, (period4SteinU.mulVec v) a ≠ 0 := by
      by_contra hall; push Not at hall; exact hUv_ne (funext hall)
    rcases hex with ⟨a0, ha0⟩
    refine Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a0, Finset.mem_univ a0, ?_⟩
    exact mul_self_pos.mpr ha0
  refine ⟨?_, ?_, hgram, ?_, ?_, hR_pos, ?_, ?_⟩
  · dsimp only [period4SteinA0, period4SteinA0Inv]
    rw [hcast_mul, hinvZ, hcast_one]
  · have hprod : period4SteinA 3 * period4SteinA 2 * period4SteinA 1 * period4SteinA 0 = 1 := by
      dsimp only [period4SteinA]
      rw [hcast_mul, hcast_mul, hcast_mul, hmonoZ, hcast_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hprod]; norm_num
  · intro j v hv
    rw [hgram j]
    have hsum_quad : dotProduct v ((∑ t : Fin 4, (period4SteinB j t)ᵀ * period4SteinB j t).mulVec v) =
        ∑ t : Fin 4, dotProduct ((period4SteinB j t).mulVec v) ((period4SteinB j t).mulVec v) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Matrix.add_mulVec, dotProduct_add]
      have hterm : ∀ B : Matrix (Fin 4) (Fin 4) ℝ,
          dotProduct v ((Bᵀ * B).mulVec v) = dotProduct (B.mulVec v) (B.mulVec v) := by
        intro B
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hterm, hterm, hterm, hterm]
    rw [hsum_quad, Fin.sum_univ_four]
    have hB0 : period4SteinB j 0 = (16 : ℝ) • period4SteinU := by
      ext a b
      have hz : period4SteinBZ j 0 a b = 16 * period4SteinUZ a b := by
        fin_cases j <;> simp [period4SteinBZ, Matrix.smul_apply]
      simp only [period4SteinB, period4SteinU, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        hz, Int.cast_mul, Int.cast_ofNat]
    have h0_pos : 0 < dotProduct ((period4SteinB j 0).mulVec v) ((period4SteinB j 0).mulVec v) := by
      rw [hB0, Matrix.smul_mulVec]
      have hUv_ne : period4SteinU.mulVec v ≠ 0 := fun h => hv (hU_inj v h)
      have hex : ∃ a : Fin 4, (period4SteinU.mulVec v) a ≠ 0 := by
        by_contra hall; push Not at hall; exact hUv_ne (funext hall)
      rcases hex with ⟨a0, ha0⟩
      refine Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨a0, Finset.mem_univ a0, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_self_pos.mpr (mul_ne_zero (by norm_num) ha0)
    have hnn1 : 0 ≤ dotProduct ((period4SteinB j 1).mulVec v) ((period4SteinB j 1).mulVec v) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hnn2 : 0 ≤ dotProduct ((period4SteinB j 2).mulVec v) ((period4SteinB j 2).mulVec v) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hnn3 : 0 ≤ dotProduct ((period4SteinB j 3).mulVec v) ((period4SteinB j 3).mulVec v) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  · intro j
    have hz := congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) (hsteinZ j)
    ext a b
    have hab := congrFun (congrFun hz a) b
    dsimp only [period4SteinN, period4SteinA, period4SteinU]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_sum,
      Int.cast_ofNat] at hab ⊢
    exact hab
  · simp [period4SteinU, period4SteinUZ, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  · intro P hPsym hPpd ⟨h0, h1⟩
    let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
    let e1 : Fin 4 → ℝ := ![0, 1, 0, 0]
    let w : Fin 4 → ℝ := ![1, 1, 0, 0]
    have he0 : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
    have he1 : e1 ≠ 0 := fun h => by have := congrFun h 1; simp [e1] at this
    have hw : w ≠ 0 := fun h => by have := congrFun h 0; simp [w] at this
    have hp0 := h0 e1 he1
    have hp1 := h1 e0 he0
    have hPw := hPpd w hw
    have hP01 : P 1 0 = P 0 1 := by
      have h := congrFun (congrFun hPsym 0) 1; simpa using h
    have hsum :
        dotProduct e1 ((P - ((1 / 2 : ℝ) • period4SteinA 0)ᵀ * P * ((1 / 2 : ℝ) • period4SteinA 0)).mulVec e1) +
        dotProduct e0 ((P - ((1 / 2 : ℝ) • period4SteinA 1)ᵀ * P * ((1 / 2 : ℝ) • period4SteinA 1)).mulVec e0) =
        -(3 / 2 : ℝ) * dotProduct w (P.mulVec w) := by
      simp [e0, e1, w, period4SteinA, period4SteinAZ, period4SteinA0Z, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Fin.sum_univ_four, hP01]
      ring
    linarith

/-! ## Section 4: Two-Temperature Shock Envelopes, Radii-Polynomial Extractor & Sonic Algebra -/

/-- **Parameter-Uniform Envelopes on `a ∈ [1/4, 3/4]` & Radii-Polynomial Threshold Extractor**:
1. On `a ∈ [1/4, 3/4]` with `theta = (1 - a) / a` and `ell = sqrt a * lam`, `theta <= 3`,
   `theta * ell <= (3/2) * lam`, and `theta * ell^2 <= (3/4) * lam^2`.
2. For any `r > 0`, `y0, y1, y2, z0, z1, z2 >= 0`, `L > 0` with `m := (1 - z0) * r - z2 * r^2 - y0 > 0`,
   every `lam ∈ [0, min L (m / (4 * (y1 + z1 * r + y2)))]` (when `y1 + z1 * r + y2 > 0`) satisfies
   the strict radii-polynomial inequality `(y0 + y1 * lam + y2 * lam^2) + (z0 + z1 * lam - 1) * r + z2 * r^2 < 0`
   (when `lam <= 1`). -/
theorem two_temp_shock_envelopes_and_radii_extractor :
    (∀ a lam : ℝ, 1 / 4 ≤ a → a ≤ 3 / 4 → 0 ≤ lam →
      let theta := (1 - a) / a
      let ell := Real.sqrt a * lam
      theta ≤ 3 ∧ theta * ell ≤ (3 / 2) * lam ∧ theta * ell ^ 2 ≤ (3 / 4) * lam ^ 2) ∧
    (∀ r y0 y1 y2 z0 z1 z2 L lam : ℝ,
      0 < r → 0 ≤ y0 → 0 ≤ y1 → 0 ≤ y2 → 0 ≤ z0 → 0 ≤ z1 → 0 ≤ z2 → 0 < L → L ≤ 1 →
      0 < y1 + z1 * r + y2 →
      let m := (1 - z0) * r - z2 * r ^ 2 - y0
      0 < m → 0 ≤ lam → lam ≤ min L (m / (4 * (y1 + z1 * r + y2))) →
      (y0 + y1 * lam + y2 * lam ^ 2) + (z0 + z1 * lam - 1) * r + z2 * r ^ 2 < 0) := by
  constructor
  · intro a lam ha1 ha2 hlam theta ell
    have ha_pos : 0 < a := by linarith
    have hth : theta ≤ 3 := by dsimp [theta]; rw [div_le_iff₀ ha_pos]; linarith
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha_pos)
    have hsqrt_le : Real.sqrt a ≥ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt a ^ 2 := by rw [hsqa]; linarith
      nlinarith [Real.sqrt_nonneg a]
    have hth_ell : theta * ell ≤ (3 / 2) * lam := by
      dsimp [theta, ell]
      have h1 : (1 - a) / a * Real.sqrt a ≤ 3 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ha_pos]
        have h2 : (1 - a) * Real.sqrt a ≤ (3 / 2) * a := by
          -- Equivalently (1 - a) <= (3/2) sqrt a, true since 1 - a <= 3/4 <= (3/2)*(1/2) <= (3/2) sqrt a!
          nlinarith [hsqrt_le, hsqa, Real.sqrt_nonneg a]
        exact h2
      nlinarith
    have hth_ell2 : theta * ell ^ 2 ≤ (3 / 4) * lam ^ 2 := by
      dsimp [theta, ell]
      have : (1 - a) / a * (Real.sqrt a * lam) ^ 2 = (1 - a) * lam ^ 2 := by
        rw [mul_pow, hsqa]; field_simp [ne_of_gt ha_pos]
      rw [this]; nlinarith [sq_nonneg lam]
    exact ⟨hth, hth_ell, hth_ell2⟩
  · intro r y0 y1 y2 z0 z1 z2 L lam hr hy0 hy1 hy2 hz0 hz1 hz2 hL0 hL1 hden m hm hlam0 hlam_ub
    have hlamL : lam ≤ L := le_trans hlam_ub (min_le_left _ _)
    have hlam_m : lam ≤ m / (4 * (y1 + z1 * r + y2)) := le_trans hlam_ub (min_le_right _ _)
    have hlam1 : lam ≤ 1 := le_trans hlamL hL1
    have hlam2 : lam ^ 2 ≤ lam := by nlinarith
    have hmul : 4 * (y1 + z1 * r + y2) * lam ≤ m := by
      have h4pos : 0 < 4 * (y1 + z1 * r + y2) := by linarith
      have := (le_div_iff₀ h4pos).mp hlam_m
      linarith
    have hpert : (y1 + z1 * r) * lam + y2 * lam ^ 2 ≤ (y1 + z1 * r + y2) * lam := by
      nlinarith
    dsimp [m] at hmul hm
    linarith

/-- **Exact Interior Sonic Surface, Downstream `D_+(s)` Derivative, and Blocking Counterexample**:
1. On `D(u, T) = (8 u^2 - 5 J u + 2 T) / 3 = 0`, `T = (5 J u - 8 u^2) / 2` gives exact downstream
   `D_+(s) = (s + 3) (19 - 15 s) / (80 s^2)`, vanishing at `s = 19/15` with exact derivative
   `HasDerivAt D_+ (-(180 / 361)) (19 / 15)`.
2. For `f(x) = x (1 - x)` and `g(x) = x (1 - x) (1 - 8 x (1 - x))`, both endpoint values
   (`f(0) = g(0) = 0`, `f(1) = g(1) = 0`) AND both endpoint derivatives (`f'(0) = g'(0) = 1`,
   `f'(1) = g'(1) = -1`) agree identically, yet `g` vanishes at the two interior blocking equilibria
   `x_± = (2 ± √2) / 4 ∈ (0, 1)` where `0 < f(x_±)`. -/
theorem two_temp_sonic_surface_and_blocking_counterexample :
    (∀ s : ℝ, s ≠ 0 →
      let J := (5 * s + 3) / (5 * s)
      let up := (s + 3) / (4 * s)
      let Tp := up * (J - up) / 2
      (8 * up ^ 2 - 5 * J * up + 2 * Tp) / 3 = (s + 3) * (19 - 15 * s) / (80 * s ^ 2)) ∧
    ((fun s : ℝ => (s + 3) * (19 - 15 * s) / (80 * s ^ 2)) (19 / 15) = 0) ∧
    HasDerivAt (fun s : ℝ => (s + 3) * (19 - 15 * s) / (80 * s ^ 2)) (-(180 / 361 : ℝ)) (19 / 15) ∧
    (let f : ℝ → ℝ := fun x => x * (1 - x)
     let g : ℝ → ℝ := fun x => x * (1 - x) * (1 - 8 * x * (1 - x))
     f 0 = 0 ∧ g 0 = 0 ∧ f 1 = 0 ∧ g 1 = 0 ∧
     HasDerivAt f 1 0 ∧ HasDerivAt g 1 0 ∧
     HasDerivAt f (-1) 1 ∧ HasDerivAt g (-1) 1 ∧
     (∀ x : ℝ, (x = (2 - Real.sqrt 2) / 4 ∨ x = (2 + Real.sqrt 2) / 4) →
       0 < x ∧ x < 1 ∧ 0 < f x ∧ g x = 0)) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt2 : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    dsimp only; field_simp [hs]; ring
  · norm_num
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun x : ℝ => -(15 * (19 / 15 + x + 3)) / (80 * (19 / 15 + x) ^ 2)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have htend : Filter.Tendsto (fun x : ℝ => -(15 * (19 / 15 + x + 3)) / (80 * (19 / 15 + x) ^ 2))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(180 / 361 : ℝ))) := by
      have h0 : Filter.Tendsto (fun x : ℝ => -(15 * (19 / 15 + x + 3)) / (80 * (19 / 15 + x) ^ 2))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (-(15 * (19 / 15 + (0 : ℝ) + 3)) / (80 * (19 / 15 + (0 : ℝ)) ^ 2))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hval : -(15 * (19 / 15 + (0 : ℝ) + 3)) / (80 * (19 / 15 + (0 : ℝ)) ^ 2) = -(180 / 361 : ℝ) := by
        norm_num
      rwa [hval] at h0
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_ne : x ≠ 0 := hx
    simp only [smul_eq_mul]
    field_simp [hx_ne]
    ring
  · dsimp only
    let f : ℝ → ℝ := fun x => x * (1 - x)
    let g : ℝ → ℝ := fun x => x * (1 - x) * (1 - 8 * x * (1 - x))
    have hdf : ∀ x : ℝ, HasDerivAt f (1 - 2 * x) x := by
      intro x
      have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      exact h.congr_deriv (by simp; ring)
    have hdg : ∀ x : ℝ, HasDerivAt g (1 - 18 * x + 48 * x ^ 2 - 32 * x ^ 3) x := by
      intro x
      have h1 := hdf x
      have h2 : HasDerivAt (fun t : ℝ => 1 - 8 * t * (1 - t)) (-8 * (1 - 2 * x)) x := by
        have hm := (h1.const_mul (8 : ℝ))
        have hs := (hasDerivAt_const x (1 : ℝ)).sub hm
        have heq : (fun t : ℝ => 1 - 8 * t * (1 - t)) = (fun t : ℝ => 1 - 8 * (t * (1 - t))) := by
          funext t; ring
        rw [heq]; exact hs.congr_deriv (by simp)
      exact (h1.mul h2).congr_deriv (by simp; ring)
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      (hdf 0).congr_deriv (by norm_num), (hdg 0).congr_deriv (by norm_num),
      (hdf 1).congr_deriv (by norm_num), (hdg 1).congr_deriv (by norm_num), ?_⟩
    intro x hx
    rcases hx with rfl | rfl
    · refine ⟨by linarith, by linarith, by nlinarith, ?_⟩
      have h1 : 1 - 8 * ((2 - Real.sqrt 2) / 4) * (1 - (2 - Real.sqrt 2) / 4) = 0 := by
        nlinarith [hsq2]
      rw [h1, mul_zero]
    · refine ⟨by linarith, by linarith, by nlinarith, ?_⟩
      have h1 : 1 - 8 * ((2 + Real.sqrt 2) / 4) * (1 - (2 + Real.sqrt 2) / 4) = 0 := by
        nlinarith [hsq2]
      rw [h1, mul_zero]

/-! ## Section 5: Anisotropic Stokes Moment Map, Two-Stage Layer Fortin `3/118`, Hanging Face `268 I`, & Anisotropic Corner -/

/-- Helper: exact degree-8 polynomial integral on `[a, b]` (`a < b`) in affine coordinate
`u = (x - a) / (b - a)`. -/
private theorem integral_poly8_affine (a b : ℝ) (hab : a < b)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ) :
    (∫ x in a..b,
      let u := (x - a) / (b - a)
      c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 +
      c5 * u ^ 5 + c6 * u ^ 6 + c7 * u ^ 7 + c8 * u ^ 8) =
    (b - a) * (c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 + c8 / 9) := by
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let F : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a)
    (b - a) * (c0 * u + c1 * u ^ 2 / 2 + c2 * u ^ 3 / 3 + c3 * u ^ 4 / 4 + c4 * u ^ 5 / 5 +
      c5 * u ^ 6 / 6 + c6 * u ^ 7 / 7 + c7 * u ^ 8 / 8 + c8 * u ^ 9 / 9)
  have hF : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F
        (let u := (x - a) / (b - a)
         c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 +
         c5 * u ^ 5 + c6 * u ^ 6 + c7 * u ^ 7 + c8 * u ^ 8) x := by
    intro x _
    have hu : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) x :=
      (((hasDerivAt_id x).sub_const a).div_const (b - a)).congr_deriv (by simp)
    have h0 := hu.const_mul c0
    have h1 := ((hu.pow 2).const_mul c1).div_const 2
    have h2 := ((hu.pow 3).const_mul c2).div_const 3
    have h3 := ((hu.pow 4).const_mul c3).div_const 4
    have h4 := ((hu.pow 5).const_mul c4).div_const 5
    have h5 := ((hu.pow 6).const_mul c5).div_const 6
    have h6 := ((hu.pow 7).const_mul c6).div_const 7
    have h7 := ((hu.pow 8).const_mul c7).div_const 8
    have h8 := ((hu.pow 9).const_mul c8).div_const 9
    have hall := ((((((((h0.add h1).add h2).add h3).add h4).add h5).add h6).add h7).add h8).const_mul (b - a)
    refine hall.congr_deriv ?_
    dsimp only
    set u := (x - a) / (b - a)
    have hfac :
        (b - a) *
          (c0 * (1 / (b - a)) +
            c1 * (↑2 * u ^ (2 - 1) * (1 / (b - a))) / 2 +
            c2 * (↑3 * u ^ (3 - 1) * (1 / (b - a))) / 3 +
            c3 * (↑4 * u ^ (4 - 1) * (1 / (b - a))) / 4 +
            c4 * (↑5 * u ^ (5 - 1) * (1 / (b - a))) / 5 +
            c5 * (↑6 * u ^ (6 - 1) * (1 / (b - a))) / 6 +
            c6 * (↑7 * u ^ (7 - 1) * (1 / (b - a))) / 7 +
            c7 * (↑8 * u ^ (8 - 1) * (1 / (b - a))) / 8 +
            c8 * (↑9 * u ^ (9 - 1) * (1 / (b - a))) / 9) =
        ((b - a) * (1 / (b - a))) *
          (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 +
           c5 * u ^ 5 + c6 * u ^ 6 + c7 * u ^ 7 + c8 * u ^ 8) := by
      norm_num; ring
    simp only [Nat.cast_ofNat]
    rw [hfac, mul_one_div_cancel hba, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) a b)]
  dsimp [F]
  rw [sub_self, zero_div, div_self hba]
  ring

/-- Shifted Legendre basis polynomials `P_0, P_1, P_2` on `[0, 1]`. -/
def shiftedLeg (i : Fin 3) (t : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2 * t - 1
  | ⟨2, _⟩ => 6 * t ^ 2 - 6 * t + 1

/-- Shifted-Legendre `Q_4` transverse moment-map basis polynomials
`G_0 = P_0 - P_4`, `G_1 = P_1 - P_3`, `G_2 = P_2 - P_4` on `[0, 1]`. -/
def q4MomentG (i : Fin 3) (t : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => 20 * t - 90 * t ^ 2 + 140 * t ^ 3 - 70 * t ^ 4
  | ⟨1, _⟩ => -10 * t + 30 * t ^ 2 - 20 * t ^ 3
  | ⟨2, _⟩ => 14 * t - 84 * t ^ 2 + 140 * t ^ 3 - 70 * t ^ 4

/-- Exact derivatives of `q4MomentG` on `[0, 1]`. -/
def q4MomentG' (i : Fin 3) (t : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => 20 - 180 * t + 420 * t ^ 2 - 280 * t ^ 3
  | ⟨1, _⟩ => -10 + 60 * t - 60 * t ^ 2
  | ⟨2, _⟩ => 14 - 168 * t + 420 * t ^ 2 - 280 * t ^ 3

/-- Exact `3 x 3` shifted-Legendre `Q_4` transverse moment-map Gram matrices `N`, `M`, `D`. -/
noncomputable def q4MomentN : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, 1 / 3, 0], ![0, 0, 1 / 5]]

noncomputable def q4MomentM : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![10 / 9, 0, 1 / 9], ![0, 10 / 21, 0], ![1 / 9, 0, 14 / 45]]

def q4MomentD : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![40, 0, 28], ![0, 20, 0], ![28, 0, 28]]

/-- **Exact `Q_4` Moment-Map Gram Integrals, Matrix Bounds, & Conditional Two-Stage Fortin Assembly**:
1. The three `Q_4` moment-map basis polynomials `G_0, G_1, G_2` vanish identically at `t = 0` and
   `t = 1` and have exact derivatives `HasDerivAt (q4MomentG i) (q4MomentG' i t) t`.
2. **Exact Gram Integral Identities** on `[0, 1]` for all `i, j : Fin 3`:
   - `∫_0^1 P_i(t) P_j(t) dt = N_{ij}` (Legendre orthogonality),
   - `∫_0^1 G_i(t) P_j(t) dt = N_{ij}` (exact degree-`<= 2` moment reproduction),
   - `∫_0^1 G_i(t) G_j(t) dt = M_{ij}` (mass Gram matrix),
   - `∫_0^1 G'_i(t) G'_j(t) dt = D_{ij}` (stiffness Gram matrix).
3. Their exact Gram matrices obey `(5 / 3) N - M ⪰ 0` and `171 N - D ⪰ 0`, yielding the transverse
   layer-lift energy bound `(5/3)^2 + (1/3) * 171 * (5/3) = 880 / 9 < 100` (`C_1 <= 10`).
4. **Conditional Two-Stage Fortin Assembly Lemma**: given any abstract pairing `(V, Q, b, normV, normQ)`
   and velocity decomposition `(v_0, v_1, v_tot)` with `0 < normQ q` and `0 < normV v_tot`
   satisfying the bubble energy bound (`normV v_0 <= (8/3) * normQ q`), the sharp `H_0^1`
   divergence bound (`div0 <= normV v_0`), the residual bound (`res <= normQ q + div0`), the
   layer-lift bound (`normV v_1 <= 10 * res`), the triangle inequality (`normV v_tot <= normV v_0 + normV v_1`),
   and exact pairing `b v_tot q = normQ q ^ 2`, we obtain `normV v_tot <= (118 / 3) * normQ q` and
   the normalized pairing bound `(3 / 118) <= b v_tot q / (normQ q * normV v_tot)` (strictly
   sharpening `1 / 40` and `1 / 66`; obtaining an inf-sup lower bound `beta_h >= 3 / 118` requires
   a lift satisfying these premises for every nonzero pressure `q`). -/
theorem q4_moment_map_and_two_stage_layer_fortin_bound :
    (∀ i : Fin 3, q4MomentG i 0 = 0 ∧ q4MomentG i 1 = 0 ∧
      ∀ t : ℝ, HasDerivAt (q4MomentG i) (q4MomentG' i t) t) ∧
    (∀ i j : Fin 3,
      (∫ t in (0 : ℝ)..1, shiftedLeg i t * shiftedLeg j t) = q4MomentN i j ∧
      (∫ t in (0 : ℝ)..1, q4MomentG i t * shiftedLeg j t) = q4MomentN i j ∧
      (∫ t in (0 : ℝ)..1, q4MomentG i t * q4MomentG j t) = q4MomentM i j ∧
      (∫ t in (0 : ℝ)..1, q4MomentG' i t * q4MomentG' j t) = q4MomentD i j) ∧
    (∀ v : Fin 3 → ℝ,
      0 ≤ dotProduct v (((5 / 3 : ℝ) • q4MomentN - q4MomentM).mulVec v)) ∧
    (∀ v : Fin 3 → ℝ,
      0 ≤ dotProduct v (((171 : ℝ) • q4MomentN - q4MomentD).mulVec v)) ∧
    ((5 / 3 : ℝ) ^ 2 + (1 / 3 : ℝ) * 171 * (5 / 3) = 880 / 9 ∧ (880 / 9 : ℝ) < 100) ∧
    (∀ {V Q : Type*} (b : V → Q → ℝ) (normV : V → ℝ) (normQ : Q → ℝ)
      (q : Q) (v0 v1 vtot : V) (div0 res : ℝ),
      0 < normQ q →
      0 < normV vtot →
      normV v0 ≤ (8 / 3 : ℝ) * normQ q →
      div0 ≤ normV v0 →
      res ≤ normQ q + div0 →
      normV v1 ≤ 10 * res →
      normV vtot ≤ normV v0 + normV v1 →
      b vtot q = normQ q ^ 2 →
      normV vtot ≤ (118 / 3 : ℝ) * normQ q ∧
      (3 / 118 : ℝ) ≤ b vtot q / (normQ q * normV vtot) ∧
      (1 / 40 : ℝ) < 3 / 118 ∧ (1 / 66 : ℝ) < 3 / 118) := by
  have hint01 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ,
      (∫ t in (0 : ℝ)..1,
        c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 +
        c5 * t ^ 5 + c6 * t ^ 6 + c7 * t ^ 7 + c8 * t ^ 8) =
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 + c8 / 9 := by
    intro c0 c1 c2 c3 c4 c5 c6 c7 c8
    have h := integral_poly8_affine 0 1 (by norm_num) c0 c1 c2 c3 c4 c5 c6 c7 c8
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨by norm_num [q4MomentG], by norm_num [q4MomentG], fun t => ?_⟩
      have h1 := (hasDerivAt_id t).const_mul (20 : ℝ)
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (90 : ℝ)
      have h3 := ((hasDerivAt_id t).pow 3).const_mul (140 : ℝ)
      have h4 := ((hasDerivAt_id t).pow 4).const_mul (70 : ℝ)
      exact (((h1.sub h2).add h3).sub h4).congr_deriv (by simp [q4MomentG']; ring)
    · refine ⟨by norm_num [q4MomentG], by norm_num [q4MomentG], fun t => ?_⟩
      have h1 := (hasDerivAt_id t).const_mul (-10 : ℝ)
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (30 : ℝ)
      have h3 := ((hasDerivAt_id t).pow 3).const_mul (20 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by simp [q4MomentG']; ring)
    · refine ⟨by norm_num [q4MomentG], by norm_num [q4MomentG], fun t => ?_⟩
      have h1 := (hasDerivAt_id t).const_mul (14 : ℝ)
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (84 : ℝ)
      have h3 := ((hasDerivAt_id t).pow 3).const_mul (140 : ℝ)
      have h4 := ((hasDerivAt_id t).pow 4).const_mul (70 : ℝ)
      exact (((h1.sub h2).add h3).sub h4).congr_deriv (by simp [q4MomentG']; ring)
  · intro i j
    have hfin : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩
    -- (0, 0):
    · have h : (fun t : ℝ => shiftedLeg 0 t * shiftedLeg 0 t) =
          fun t => 1 + 0*t + 0*t^2 + 0*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]
      rw [h, hint01]; simp [q4MomentN]
    · have h : (fun t : ℝ => q4MomentG 0 t * shiftedLeg 0 t) =
          fun t => 0 + 20*t + (-90)*t^2 + 140*t^3 + (-70)*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 0 t * q4MomentG 0 t) =
          fun t => 0 + 0*t + 400*t^2 + (-3600)*t^3 + 13700*t^4 + (-28000)*t^5 + 32200*t^6 + (-19600)*t^7 + 4900*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 0 t * q4MomentG' 0 t) =
          fun t => 400 + (-7200)*t + 49200*t^2 + (-162400)*t^3 + 277200*t^4 + (-235200)*t^5 + 78400*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (0, 1):
    · have h : (fun t : ℝ => shiftedLeg 0 t * shiftedLeg 1 t) =
          fun t => (-1) + 2*t + 0*t^2 + 0*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]
    · have h : (fun t : ℝ => q4MomentG 0 t * shiftedLeg 1 t) =
          fun t => 0 + (-20)*t + 130*t^2 + (-320)*t^3 + 350*t^4 + (-140)*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 0 t * q4MomentG 1 t) =
          fun t => 0 + 0*t + (-200)*t^2 + 1500*t^3 + (-4500)*t^4 + 6700*t^5 + (-4900)*t^6 + 1400*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 0 t * q4MomentG' 1 t) =
          fun t => (-200) + 3000*t + (-16200)*t^2 + 38800*t^3 + (-42000)*t^4 + 16800*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (0, 2):
    · have h : (fun t : ℝ => shiftedLeg 0 t * shiftedLeg 2 t) =
          fun t => 1 + (-6)*t + 6*t^2 + 0*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 0 t * shiftedLeg 2 t) =
          fun t => 0 + 20*t + (-210)*t^2 + 800*t^3 + (-1450)*t^4 + 1260*t^5 + (-420)*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 0 t * q4MomentG 2 t) =
          fun t => 0 + 0*t + 280*t^2 + (-2940)*t^3 + 12320*t^4 + (-26740)*t^5 + 31780*t^6 + (-19600)*t^7 + 4900*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 0 t * q4MomentG' 2 t) =
          fun t => 280 + (-5880)*t + 44520*t^2 + (-155680)*t^3 + 273840*t^4 + (-235200)*t^5 + 78400*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (1, 0):
    · have h : (fun t : ℝ => shiftedLeg 1 t * shiftedLeg 0 t) =
          fun t => (-1) + 2*t + 0*t^2 + 0*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]
    · have h : (fun t : ℝ => q4MomentG 1 t * shiftedLeg 0 t) =
          fun t => 0 + (-10)*t + 30*t^2 + (-20)*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 1 t * q4MomentG 0 t) =
          fun t => 0 + 0*t + (-200)*t^2 + 1500*t^3 + (-4500)*t^4 + 6700*t^5 + (-4900)*t^6 + 1400*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 1 t * q4MomentG' 0 t) =
          fun t => (-200) + 3000*t + (-16200)*t^2 + 38800*t^3 + (-42000)*t^4 + 16800*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (1, 1):
    · have h : (fun t : ℝ => shiftedLeg 1 t * shiftedLeg 1 t) =
          fun t => 1 + (-4)*t + 4*t^2 + 0*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 1 t * shiftedLeg 1 t) =
          fun t => 0 + 10*t + (-50)*t^2 + 80*t^3 + (-40)*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 1 t * q4MomentG 1 t) =
          fun t => 0 + 0*t + 100*t^2 + (-600)*t^3 + 1300*t^4 + (-1200)*t^5 + 400*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 1 t * q4MomentG' 1 t) =
          fun t => 100 + (-1200)*t + 4800*t^2 + (-7200)*t^3 + 3600*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (1, 2):
    · have h : (fun t : ℝ => shiftedLeg 1 t * shiftedLeg 2 t) =
          fun t => (-1) + 8*t + (-18)*t^2 + 12*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 1 t * shiftedLeg 2 t) =
          fun t => 0 + (-10)*t + 90*t^2 + (-260)*t^3 + 300*t^4 + (-120)*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 1 t * q4MomentG 2 t) =
          fun t => 0 + 0*t + (-140)*t^2 + 1260*t^3 + (-4200)*t^4 + 6580*t^5 + (-4900)*t^6 + 1400*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 1 t * q4MomentG' 2 t) =
          fun t => (-140) + 2520*t + (-15120)*t^2 + 38080*t^3 + (-42000)*t^4 + 16800*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (2, 0):
    · have h : (fun t : ℝ => shiftedLeg 2 t * shiftedLeg 0 t) =
          fun t => 1 + (-6)*t + 6*t^2 + 0*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 2 t * shiftedLeg 0 t) =
          fun t => 0 + 14*t + (-84)*t^2 + 140*t^3 + (-70)*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 2 t * q4MomentG 0 t) =
          fun t => 0 + 0*t + 280*t^2 + (-2940)*t^3 + 12320*t^4 + (-26740)*t^5 + 31780*t^6 + (-19600)*t^7 + 4900*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 2 t * q4MomentG' 0 t) =
          fun t => 280 + (-5880)*t + 44520*t^2 + (-155680)*t^3 + 273840*t^4 + (-235200)*t^5 + 78400*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (2, 1):
    · have h : (fun t : ℝ => shiftedLeg 2 t * shiftedLeg 1 t) =
          fun t => (-1) + 8*t + (-18)*t^2 + 12*t^3 + 0*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 2 t * shiftedLeg 1 t) =
          fun t => 0 + (-14)*t + 112*t^2 + (-308)*t^3 + 350*t^4 + (-140)*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 2 t * q4MomentG 1 t) =
          fun t => 0 + 0*t + (-140)*t^2 + 1260*t^3 + (-4200)*t^4 + 6580*t^5 + (-4900)*t^6 + 1400*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 2 t * q4MomentG' 1 t) =
          fun t => (-140) + 2520*t + (-15120)*t^2 + 38080*t^3 + (-42000)*t^4 + 16800*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
    -- (2, 2):
    · have h : (fun t : ℝ => shiftedLeg 2 t * shiftedLeg 2 t) =
          fun t => 1 + (-12)*t + 48*t^2 + (-72)*t^3 + 36*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 2 t * shiftedLeg 2 t) =
          fun t => 0 + 14*t + (-168)*t^2 + 728*t^3 + (-1414)*t^4 + 1260*t^5 + (-420)*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG, shiftedLeg]; ring
      rw [h, hint01]; simp [q4MomentN]; norm_num
    · have h : (fun t : ℝ => q4MomentG 2 t * q4MomentG 2 t) =
          fun t => 0 + 0*t + 196*t^2 + (-2352)*t^3 + 10976*t^4 + (-25480)*t^5 + 31360*t^6 + (-19600)*t^7 + 4900*t^8 := by
        funext t; simp [q4MomentG]; ring
      rw [h, hint01]; simp [q4MomentM]; norm_num
    · have h : (fun t : ℝ => q4MomentG' 2 t * q4MomentG' 2 t) =
          fun t => 196 + (-4704)*t + 39984*t^2 + (-148960)*t^3 + 270480*t^4 + (-235200)*t^5 + 78400*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [q4MomentG']; ring
      rw [h, hint01]; simp [q4MomentD]; norm_num
  · intro v
    have h : dotProduct v (((5 / 3 : ℝ) • q4MomentN - q4MomentM).mulVec v) =
        (5 / 9) * (v 0 - (1 / 5) * v 2) ^ 2 + (5 / 63) * v 1 ^ 2 := by
      simp [q4MomentN, q4MomentM, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [h]; positivity
  · intro v
    have h : dotProduct v (((171 : ℝ) • q4MomentN - q4MomentD).mulVec v) =
        131 * (v 0 - (28 / 131) * v 2) ^ 2 + 37 * v 1 ^ 2 + (141 / 655) * v 2 ^ 2 := by
      simp [q4MomentN, q4MomentD, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [h]; positivity
  · intro V Q b normV normQ q v0 v1 vtot div0 res hq hvtot_pos hv0 hdiv0 hres hv1 htri hpair
    have htot : normV vtot ≤ (118 / 3 : ℝ) * normQ q := by linarith
    refine ⟨htot, ?_, by norm_num, by norm_num⟩
    rw [hpair, le_div_iff₀ (mul_pos hq hvtot_pos)]
    nlinarith only [htot, hq, hvtot_pos]

/-- 1D cubic coarse-fine hanging-face basis polynomials `f_0, f_1` on `[0, 1]` vanishing at `{0, 1}`
with sub-interval Kronecker flux integrals `∫_0^{1/2} f_0 = 1, ∫_{1/2}^1 f_0 = 0` and
`∫_0^{1/2} f_1 = 0, ∫_{1/2}^1 f_1 = 1`. -/
def hangingFaceF (i : Fin 2) (t : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => 22 * t - 54 * t ^ 2 + 32 * t ^ 3
  | ⟨1, _⟩ => -10 * t + 42 * t ^ 2 - 32 * t ^ 3

/-- Exact derivatives of `hangingFaceF`. -/
def hangingFaceF' (i : Fin 2) (t : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => 22 - 108 * t + 96 * t ^ 2
  | ⟨1, _⟩ => -10 + 84 * t - 96 * t ^ 2

/-- Exact `2 x 2` 1D hanging-face mass and stiffness Gram matrices `M_f`, `D_f` on `[0, 1]`. -/
noncomputable def hangingFaceMf : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![254 / 105, -(2 / 105)], ![-(2 / 105), 254 / 105]]

noncomputable def hangingFaceDf : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![316 / 5, -(196 / 5)], ![-(196 / 5), 316 / 5]]

/-- Exact `4 x 4` local 5-cell coarse-fine `Q_4` hanging-face energy matrix
`E = 3 (M_f ⊗ M_f) + (1/2) (D_f ⊗ M_f + M_f ⊗ D_f)`. -/
noncomputable def hangingFaceFiveCellE : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![208788 / 1225, -58988 / 1225, -58988 / 1225, 916 / 1225],
    ![-58988 / 1225, 208788 / 1225, 916 / 1225, -58988 / 1225],
    ![-58988 / 1225, 916 / 1225, 208788 / 1225, -58988 / 1225],
    ![916 / 1225, -58988 / 1225, -58988 / 1225, 208788 / 1225]]

/-- **Local 5-Cell Hanging-Face Gram Integrals, Tensor Assembly, & Hadamard Eigenvalue Bound**:
1. The 1D basis functions `f_0, f_1` vanish at `{0, 1}`, have exact derivatives `hangingFaceF'`,
   and satisfy the Kronecker sub-interval flux integrals on `[0, 1/2]` and `[1/2, 1]`.
2. Their `[0, 1]` mass and stiffness integrals equal `hangingFaceMf` and `hangingFaceDf` identically.
3. The `4 x 4` matrix `hangingFaceFiveCellE` equals `3 (M_f ⊗ M_f) + (1/2) (D_f ⊗ M_f + M_f ⊗ D_f)`
   entry-by-entry (with tensor index `a = 2 i_1 + i_2`), representing the exact `H^1` gradient
   energy `∫ |∇ u|^2` of a tensor face lift with a linear normal hat profile of normal derivative
   `±2` on the fine sub-cells (width `1/2`) and `±1` on the coarse cell (width `1`), whose normal
   derivative integral is `∫ (hat')^2 = 2 + 1 = 3` and whose normal mass integral is
   `∫ (hat)^2 = 1/6 + 1/3 = 1/2`.
4. `hangingFaceFiveCellE` diagonalizes exactly in the Hadamard basis with eigenvalues
   `{1872/25, 29696/175, 29696/175, 65536/245}`, proving `E ⪯ 268 I_4`. -/
theorem hanging_face_five_cell_hadamard_bound :
    (∀ i : Fin 2, hangingFaceF i 0 = 0 ∧ hangingFaceF i 1 = 0 ∧
      ∀ t : ℝ, HasDerivAt (hangingFaceF i) (hangingFaceF' i t) t) ∧
    ((∫ t in (0 : ℝ)..(1 / 2), hangingFaceF 0 t) = 1 ∧
     (∫ t in (1 / 2 : ℝ)..1, hangingFaceF 0 t) = 0 ∧
     (∫ t in (0 : ℝ)..(1 / 2), hangingFaceF 1 t) = 0 ∧
     (∫ t in (1 / 2 : ℝ)..1, hangingFaceF 1 t) = 1) ∧
    (∀ i j : Fin 2,
      (∫ t in (0 : ℝ)..1, hangingFaceF i t * hangingFaceF j t) = hangingFaceMf i j ∧
      (∫ t in (0 : ℝ)..1, hangingFaceF' i t * hangingFaceF' j t) = hangingFaceDf i j) ∧
    (∀ i1 i2 j1 j2 : Fin 2,
      hangingFaceFiveCellE ⟨2 * i1.val + i2.val, by omega⟩ ⟨2 * j1.val + j2.val, by omega⟩ =
        3 * (hangingFaceMf i1 j1 * hangingFaceMf i2 j2) +
        (1 / 2 : ℝ) * (hangingFaceDf i1 j1 * hangingFaceMf i2 j2 +
          hangingFaceMf i1 j1 * hangingFaceDf i2 j2)) ∧
    (∀ v : Fin 4 → ℝ,
      dotProduct v (hangingFaceFiveCellE.mulVec v) =
        (1872 / 25) * ((v 0 + v 1 + v 2 + v 3) / 2) ^ 2 +
        (29696 / 175) * ((v 0 + v 1 - v 2 - v 3) / 2) ^ 2 +
        (29696 / 175) * ((v 0 - v 1 + v 2 - v 3) / 2) ^ 2 +
        (65536 / 245) * ((v 0 - v 1 - v 2 + v 3) / 2) ^ 2) ∧
    (∀ v : Fin 4 → ℝ, dotProduct v (hangingFaceFiveCellE.mulVec v) ≤ 268 * dotProduct v v) := by
  have hint01 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℝ,
      (∫ t in (0 : ℝ)..1,
        c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 +
        c5 * t ^ 5 + c6 * t ^ 6 + c7 * t ^ 7 + c8 * t ^ 8) =
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 + c5 / 6 + c6 / 7 + c7 / 8 + c8 / 9 := by
    intro c0 c1 c2 c3 c4 c5 c6 c7 c8
    simpa using integral_poly8_affine 0 1 (by norm_num) c0 c1 c2 c3 c4 c5 c6 c7 c8
  have hdiag : ∀ v : Fin 4 → ℝ,
      dotProduct v (hangingFaceFiveCellE.mulVec v) =
        (1872 / 25) * ((v 0 + v 1 + v 2 + v 3) / 2) ^ 2 +
        (29696 / 175) * ((v 0 + v 1 - v 2 - v 3) / 2) ^ 2 +
        (29696 / 175) * ((v 0 - v 1 + v 2 - v 3) / 2) ^ 2 +
        (65536 / 245) * ((v 0 - v 1 - v 2 + v 3) / 2) ^ 2 := by
    intro v
    simp [hangingFaceFiveCellE, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    ring
  refine ⟨?_, ?_, ?_, ?_, hdiag, fun v => ?_⟩
  · intro i
    fin_cases i
    · refine ⟨by norm_num [hangingFaceF], by norm_num [hangingFaceF], fun t => ?_⟩
      have h1 := (hasDerivAt_id t).const_mul (22 : ℝ)
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (54 : ℝ)
      have h3 := ((hasDerivAt_id t).pow 3).const_mul (32 : ℝ)
      exact ((h1.sub h2).add h3).congr_deriv (by simp [hangingFaceF']; ring)
    · refine ⟨by norm_num [hangingFaceF], by norm_num [hangingFaceF], fun t => ?_⟩
      have h1 := (hasDerivAt_id t).const_mul (-10 : ℝ)
      have h2 := ((hasDerivAt_id t).pow 2).const_mul (42 : ℝ)
      have h3 := ((hasDerivAt_id t).pow 3).const_mul (32 : ℝ)
      exact ((h1.add h2).sub h3).congr_deriv (by simp [hangingFaceF']; ring)
  · have hF0 : ∀ a b : ℝ,
        (∫ t in a..b, hangingFaceF 0 t) =
          (11 * b ^ 2 - 18 * b ^ 3 + 8 * b ^ 4) - (11 * a ^ 2 - 18 * a ^ 3 + 8 * a ^ 4) := by
      intro a b
      have hd : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun x : ℝ => 11 * x ^ 2 - 18 * x ^ 3 + 8 * x ^ 4) (hangingFaceF 0 t) t := by
        intro t _
        have h1 := ((hasDerivAt_id t).pow 2).const_mul (11 : ℝ)
        have h2 := ((hasDerivAt_id t).pow 3).const_mul (18 : ℝ)
        have h3 := ((hasDerivAt_id t).pow 4).const_mul (8 : ℝ)
        exact ((h1.sub h2).add h3).congr_deriv (by simp [hangingFaceF]; ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by unfold hangingFaceF; fun_prop) a b)
    have hF1 : ∀ a b : ℝ,
        (∫ t in a..b, hangingFaceF 1 t) =
          (-5 * b ^ 2 + 14 * b ^ 3 - 8 * b ^ 4) - (-5 * a ^ 2 + 14 * a ^ 3 - 8 * a ^ 4) := by
      intro a b
      have hd : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun x : ℝ => -5 * x ^ 2 + 14 * x ^ 3 - 8 * x ^ 4) (hangingFaceF 1 t) t := by
        intro t _
        have h1 := ((hasDerivAt_id t).pow 2).const_mul (-5 : ℝ)
        have h2 := ((hasDerivAt_id t).pow 3).const_mul (14 : ℝ)
        have h3 := ((hasDerivAt_id t).pow 4).const_mul (8 : ℝ)
        exact ((h1.add h2).sub h3).congr_deriv (by simp [hangingFaceF]; ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by unfold hangingFaceF; fun_prop) a b)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hF0]; norm_num
    · rw [hF0]; norm_num
    · rw [hF1]; norm_num
    · rw [hF1]; norm_num
  · intro i j
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl <;> constructor
    · have h : (fun t : ℝ => hangingFaceF 0 t * hangingFaceF 0 t) =
          fun t => 0 + 0*t + 484*t^2 + (-2376)*t^3 + 4324*t^4 + (-3456)*t^5 + 1024*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF]; ring
      rw [h, hint01]; simp [hangingFaceMf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF' 0 t * hangingFaceF' 0 t) =
          fun t => 484 + (-4752)*t + 15888*t^2 + (-20736)*t^3 + 9216*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF']; ring
      rw [h, hint01]; simp [hangingFaceDf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF 0 t * hangingFaceF 1 t) =
          fun t => 0 + 0*t + (-220)*t^2 + 1464*t^3 + (-3292)*t^4 + 3072*t^5 + (-1024)*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF]; ring
      rw [h, hint01]; simp [hangingFaceMf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF' 0 t * hangingFaceF' 1 t) =
          fun t => (-220) + 2928*t + (-12144)*t^2 + 18432*t^3 + (-9216)*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF']; ring
      rw [h, hint01]; simp [hangingFaceDf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF 1 t * hangingFaceF 0 t) =
          fun t => 0 + 0*t + (-220)*t^2 + 1464*t^3 + (-3292)*t^4 + 3072*t^5 + (-1024)*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF]; ring
      rw [h, hint01]; simp [hangingFaceMf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF' 1 t * hangingFaceF' 0 t) =
          fun t => (-220) + 2928*t + (-12144)*t^2 + 18432*t^3 + (-9216)*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF']; ring
      rw [h, hint01]; simp [hangingFaceDf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF 1 t * hangingFaceF 1 t) =
          fun t => 0 + 0*t + 100*t^2 + (-840)*t^3 + 2404*t^4 + (-2688)*t^5 + 1024*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF]; ring
      rw [h, hint01]; simp [hangingFaceMf]; norm_num
    · have h : (fun t : ℝ => hangingFaceF' 1 t * hangingFaceF' 1 t) =
          fun t => 100 + (-1680)*t + 8976*t^2 + (-16128)*t^3 + 9216*t^4 + 0*t^5 + 0*t^6 + 0*t^7 + 0*t^8 := by
        funext t; simp [hangingFaceF']; ring
      rw [h, hint01]; simp [hangingFaceDf]; norm_num
  · intro i1 i2 j1 j2
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hfin2 i1 with rfl | rfl <;> rcases hfin2 i2 with rfl | rfl <;>
    rcases hfin2 j1 with rfl | rfl <;> rcases hfin2 j2 with rfl | rfl <;>
    · simp [hangingFaceFiveCellE, hangingFaceMf, hangingFaceDf]; norm_num
  · rw [hdiag v]
    have hpar :
        ((v 0 + v 1 + v 2 + v 3) / 2) ^ 2 +
        ((v 0 + v 1 - v 2 - v 3) / 2) ^ 2 +
        ((v 0 - v 1 + v 2 - v 3) / 2) ^ 2 +
        ((v 0 - v 1 - v 2 + v 3) / 2) ^ 2 = dotProduct v v := by
      simp [dotProduct, Fin.sum_univ_four]; ring
    rw [← hpar]
    nlinarith [sq_nonneg ((v 0 + v 1 + v 2 + v 3) / 2),
      sq_nonneg ((v 0 + v 1 - v 2 - v 3) / 2),
      sq_nonneg ((v 0 - v 1 + v 2 - v 3) / 2),
      sq_nonneg ((v 0 - v 1 - v 2 + v 3) / 2)]

/-- Independent-width 2D 4-cell corner-pressure `Q_4` upper-bound expression
`U_4(eps_x, eps_y) = (25/3) * (eps_y^3 / (1 - eps_x) + eps_x^3 / (1 - eps_y)) / (eps_x * eps_y * (1 - eps_x * eps_y))`,
arising from testing the zero-mean corner-cell pressure `q` (`1 - eps_x eps_y` on `[0, eps_x] x [0, eps_y]`
and `-eps_x eps_y` on the complement of area `1 - eps_x eps_y`) against `Q_4` edge traces
(`sum_{j=0}^4 (2 j + 1) = 25`, 1D Poincare constant `1/3` on thin strips). -/
noncomputable def cornerUpper4 (ex ey : ℝ) : ℝ :=
  (25 / 3 : ℝ) * (ey ^ 3 / (1 - ex) + ex ^ 3 / (1 - ey)) / (ex * ey * (1 - ex * ey))

/-- **Christoffel Trace Inequality, Corner-Pressure Pairing Estimate (`beta_h^2 <= cornerUpper4`), & Parabolic Scaling**:
1. Exact Legendre Christoffel sum `∑_{j=0}^k (2 j + 1) = (k + 1)^2` for all `k : ℕ`.
2. **Exact 1D Degree-4 Christoffel Trace Inequality**: for EVERY interval `[a, b]` (`a < b`) and
   EVERY degree-`<= 4` polynomial `p(x) = ∑_{j=0}^4 d_j ((x - a) / (b - a))^j`,
   `p(a)^2 ≤ (25 / (b - a)) * ∫ x in a..b, p(x)^2` (proved via an exact 4-square `LDL^T` SOS).
3. **Exact 1D Zero-Boundary Poincare-Flux Inequality**: for EVERY `L > 0` and EVERY `C^1` function
   `g` with `HasDerivAt g (g' y) y`, `Continuous g'`, and `g 0 = 0`,
   `(∫ y in 0..L, g y)^2 ≤ (L^3 / 3) * ∫ y in 0..L, (g' y)^2`.
4. **Conditional 2D Corner-Pressure Pairing Estimate (`b_vq^2 / (||q||^2 E_tot) <= cornerUpper4 ex ey`)**:
   for any `ex, ey ∈ (0, 1/2]`:
   - The zero-mean corner test pressure `q` (`1 - ex ey` on `[0, ex] x [0, ey]`, `-ex ey` elsewhere)
     has exact zero mean and `L^2` norm squared `ex * ey * (1 - ex * ey)`.
   - Conditionally on wing-cell flux and energy premises `flux_x^2 ≤ (25/3) * (ey^3 / (1 - ex)) * E_x`,
     `flux_y^2 ≤ (25/3) * (ex^3 / (1 - ey)) * E_y`, and `E_x + E_y <= E_tot` (`0 < E_tot`), the
     squared pairing ratio satisfies `(flux_x + flux_y)^2 / ((ex * ey * (1 - ex * ey)) * E_tot) ≤ cornerUpper4 ex ey`.
   - The independent-width formula satisfies `cornerUpper4 ex ey ≤ (200 / 9) * (ey^2 / ex + ex^2 / ey)`.
5. **Isotropic vs. Parabolic Hartmann-Shercliff Scaling of `cornerUpper4`**:
   - Isotropic widths `ex = ey = eps` yield `cornerUpper4 eps eps = 50 * eps / (3 * (1 - eps) * (1 - eps^2)) <= (400 / 9) * eps`
     (giving an `O(sqrt eps)` upper bound whenever the wing-cell flux/energy premises hold, and
     `25 * eps / ((1 - eps) * (1 - eps^3)) <= (400 / 7) * eps` in 3D).
   - Along the parabolic curve `(ex, ey) = (eps^2, eps)` (`0 < eps <= 1/2`), `25 / 3 < cornerUpper4 (eps^2) eps`,
     showing that this upper-bound expression stays strictly bounded away from zero in the parabolic
     regime (without by itself proving a lower bound on `beta_h`). -/
theorem christoffel_corner_and_hartmann_shercliff_scaling :
    (∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (2 * j + 1) = (k + 1) ^ 2) ∧
    (∀ (a b d0 d1 d2 d3 d4 : ℝ), a < b →
      let p : ℝ → ℝ := fun x =>
        let u := (x - a) / (b - a)
        d0 + d1 * u + d2 * u ^ 2 + d3 * u ^ 3 + d4 * u ^ 4
      p a ^ 2 ≤ (25 / (b - a)) * ∫ x in a..b, p x ^ 2) ∧
    (∀ (L : ℝ) (g g' : ℝ → ℝ), 0 < L →
      (∀ y : ℝ, HasDerivAt g (g' y) y) → Continuous g' → g 0 = 0 →
      (∫ y in (0 : ℝ)..L, g y) ^ 2 ≤ (L ^ 3 / 3) * ∫ y in (0 : ℝ)..L, g' y ^ 2) ∧
    (∀ ex ey : ℝ, 0 < ex → ex ≤ 1 / 2 → 0 < ey → ey ≤ 1 / 2 →
      (ex * ey) * (1 - ex * ey) + (1 - ex * ey) * (-(ex * ey)) = 0 ∧
      (ex * ey) * (1 - ex * ey) ^ 2 + (1 - ex * ey) * (-(ex * ey)) ^ 2 = ex * ey * (1 - ex * ey) ∧
      (∀ flux_x flux_y E_x E_y E_tot : ℝ,
        0 ≤ E_x → 0 ≤ E_y → E_x + E_y ≤ E_tot → 0 < E_tot →
        flux_x ^ 2 ≤ (25 / 3 : ℝ) * (ey ^ 3 / (1 - ex)) * E_x →
        flux_y ^ 2 ≤ (25 / 3 : ℝ) * (ex ^ 3 / (1 - ey)) * E_y →
        (flux_x + flux_y) ^ 2 / ((ex * ey * (1 - ex * ey)) * E_tot) ≤ cornerUpper4 ex ey) ∧
      cornerUpper4 ex ey ≤ (200 / 9 : ℝ) * (ey ^ 2 / ex + ex ^ 2 / ey)) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
      cornerUpper4 eps eps = 50 * eps / (3 * (1 - eps) * (1 - eps ^ 2)) ∧
      50 * eps / (3 * (1 - eps) * (1 - eps ^ 2)) ≤ (400 / 9) * eps ∧
      25 * eps / ((1 - eps) * (1 - eps ^ 3)) ≤ (400 / 7) * eps) ∧
    (∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
      (25 / 3 : ℝ) < cornerUpper4 (eps ^ 2) eps) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; ring
  · intro a b d0 d1 d2 d3 d4 hab p
    have hL : 0 < b - a := sub_pos.mpr hab
    have hpa : p a = d0 := by dsimp [p]; rw [sub_self, zero_div]; ring
    have hsq_eq : (fun x : ℝ => p x ^ 2) = fun x =>
        let u := (x - a) / (b - a)
        (d0 ^ 2) + (2 * d0 * d1) * u + (d1 ^ 2 + 2 * d0 * d2) * u ^ 2 +
        (2 * d0 * d3 + 2 * d1 * d2) * u ^ 3 + (d2 ^ 2 + 2 * d0 * d4 + 2 * d1 * d3) * u ^ 4 +
        (2 * d1 * d4 + 2 * d2 * d3) * u ^ 5 + (d3 ^ 2 + 2 * d2 * d4) * u ^ 6 +
        (2 * d3 * d4) * u ^ 7 + (d4 ^ 2) * u ^ 8 := by
      funext x; dsimp [p]; ring
    rw [hpa, hsq_eq, integral_poly8_affine a b hab]
    have hcancel : (25 / (b - a)) * ((b - a) *
        (d0 ^ 2 + 2 * d0 * d1 / 2 + (d1 ^ 2 + 2 * d0 * d2) / 3 +
         (2 * d0 * d3 + 2 * d1 * d2) / 4 + (d2 ^ 2 + 2 * d0 * d4 + 2 * d1 * d3) / 5 +
         (2 * d1 * d4 + 2 * d2 * d3) / 6 + (d3 ^ 2 + 2 * d2 * d4) / 7 +
         2 * d3 * d4 / 8 + d4 ^ 2 / 9)) - d0 ^ 2 =
        24 * (d0 + 25 / 48 * d1 + 25 / 72 * d2 + 25 / 96 * d3 + 5 / 24 * d4) ^ 2 +
        (175 / 96) * (d1 + 22 / 21 * d2 + 67 / 70 * d3 + 6 / 7 * d4) ^ 2 +
        (20 / 189) * (d2 + 51 / 32 * d3 + 15 / 8 * d4) ^ 2 +
        (9 / 1792) * (d3 + 20 / 9 * d4) ^ 2 := by
      field_simp [ne_of_gt hL]; ring
    have hsos : 0 ≤ 24 * (d0 + 25 / 48 * d1 + 25 / 72 * d2 + 25 / 96 * d3 + 5 / 24 * d4) ^ 2 +
        (175 / 96) * (d1 + 22 / 21 * d2 + 67 / 70 * d3 + 6 / 7 * d4) ^ 2 +
        (20 / 189) * (d2 + 51 / 32 * d3 + 15 / 8 * d4) ^ 2 +
        (9 / 1792) * (d3 + 20 / 9 * d4) ^ 2 := by positivity
    linarith
  · intro L g g' hL hg hg'c hg0
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
    have hibp : (∫ y in (0 : ℝ)..L, g y) = ∫ y in (0 : ℝ)..L, (L - y) * g' y := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun t : ℝ => -(L - t) * g t) (g y - (L - y) * g' y) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ => -(L - t)) 1 y :=
          (((hasDerivAt_const y L).sub (hasDerivAt_id y)).neg).congr_deriv (by simp)
        exact (h1.mul (hg y)).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun y => g y - (L - y) * g' y) MeasureTheory.volume 0 L :=
        Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [intervalIntegral.integral_sub
        (hgc.intervalIntegrable (μ := MeasureTheory.volume) 0 L)
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L)] at hsub
      simp only [sub_self, neg_zero, zero_mul, sub_zero, hg0, mul_zero] at hsub
      linarith
    have hL3 : (∫ y in (0 : ℝ)..L, (L - y) ^ 2) = L ^ 3 / 3 := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) L, HasDerivAt (fun t : ℝ => -((L - t) ^ 3) / 3) ((L - y) ^ 2) y := by
        intro y _
        exact ((((hasDerivAt_const y L).sub (hasDerivAt_id y)).pow 3).neg.div_const 3).congr_deriv
          (by simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L)]
      ring
    set I1 : ℝ := ∫ y in (0 : ℝ)..L, (L - y) * g' y
    set I2 : ℝ := ∫ y in (0 : ℝ)..L, g' y ^ 2
    have hquad_nn : ∀ t : ℝ, 0 ≤ t ^ 2 * (L ^ 3 / 3) - 2 * t * I1 + I2 := by
      intro t
      have hnn : 0 ≤ ∫ y in (0 : ℝ)..L, (t * (L - y) - g' y) ^ 2 :=
        intervalIntegral.integral_nonneg (le_of_lt hL) fun y _ => sq_nonneg _
      have hexp : (fun y : ℝ => (t * (L - y) - g' y) ^ 2) =
          fun y => (t ^ 2 * (L - y) ^ 2 - (2 * t) * ((L - y) * g' y)) + g' y ^ 2 := by
        funext y; ring
      rw [hexp,
        intervalIntegral.integral_add
          (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L),
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 L),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hL3] at hnn
      exact hnn
    rw [hibp]
    have hL3_pos : 0 < L ^ 3 / 3 := by positivity
    have hval := hquad_nn (I1 / (L ^ 3 / 3))
    have hsimp : (I1 / (L ^ 3 / 3)) ^ 2 * (L ^ 3 / 3) - 2 * (I1 / (L ^ 3 / 3)) * I1 + I2 =
        I2 - I1 ^ 2 / (L ^ 3 / 3) := by
      field_simp [ne_of_gt hL3_pos]; ring
    rw [hsimp] at hval
    have hdiv : I1 ^ 2 / (L ^ 3 / 3) ≤ I2 := by linarith
    exact (div_le_iff₀ hL3_pos).mp hdiv |> fun h => by linarith
  · intro ex ey hex0 hex1 hey0 hey1
    refine ⟨by ring, by ring, ?_, ?_⟩
    · intro flux_x flux_y E_x E_y E_tot hEx hEy hEsum hEtot hfx hfy
      set A : ℝ := (25 / 3 : ℝ) * (ey ^ 3 / (1 - ex))
      set B : ℝ := (25 / 3 : ℝ) * (ex ^ 3 / (1 - ey))
      have hA_pos : 0 < A := by dsimp [A]; exact mul_pos (by norm_num) (div_pos (pow_pos hey0 3) (by linarith))
      have hB_pos : 0 < B := by dsimp [B]; exact mul_pos (by norm_num) (div_pos (pow_pos hex0 3) (by linarith))
      have hcross_sq : (2 * flux_x * flux_y) ^ 2 ≤ (A * E_y + B * E_x) ^ 2 := by
        have h1 : flux_x ^ 2 * flux_y ^ 2 ≤ (A * E_x) * (B * E_y) :=
          mul_le_mul hfx hfy (sq_nonneg _) (mul_nonneg (le_of_lt hA_pos) hEx)
        nlinarith only [h1, sq_nonneg (A * E_y - B * E_x)]
      have hcross : 2 * flux_x * flux_y ≤ A * E_y + B * E_x := by
        have hsum_nn : 0 ≤ A * E_y + B * E_x := by
          nlinarith only [hA_pos, hB_pos, hEx, hEy]
        by_contra hgt; push Not at hgt
        nlinarith only [hcross_sq, hgt, hsum_nn]
      have hnum : (flux_x + flux_y) ^ 2 ≤ (A + B) * E_tot := by
        have h1 : (flux_x + flux_y) ^ 2 ≤ (A + B) * (E_x + E_y) := by nlinarith only [hfx, hfy, hcross]
        have hAB_pos : 0 ≤ A + B := by linarith
        nlinarith only [h1, hEsum, hAB_pos]
      have hq_pos : 0 < ex * ey * (1 - ex * ey) := by
        have h1mxy : (3 / 4 : ℝ) ≤ 1 - ex * ey := by nlinarith
        positivity
      have hden_pos : 0 < ex * ey * (1 - ex * ey) * E_tot := mul_pos hq_pos hEtot
      unfold cornerUpper4
      rw [div_le_div_iff₀ hden_pos hq_pos]
      have hAB_eq : A + B = (25 / 3 : ℝ) * (ey ^ 3 / (1 - ex) + ex ^ 3 / (1 - ey)) := by
        dsimp [A, B]; ring
      rw [← hAB_eq]
      nlinarith only [hnum, hq_pos]
    · unfold cornerUpper4
      have h1mx : (1 / 2 : ℝ) ≤ 1 - ex := by linarith
      have h1my : (1 / 2 : ℝ) ≤ 1 - ey := by linarith
      have h1mxy : (3 / 4 : ℝ) ≤ 1 - ex * ey := by nlinarith
      have hden_pos : 0 < ex * ey * (1 - ex * ey) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hterm1 : ey ^ 3 / (1 - ex) ≤ 2 * ey ^ 3 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (le_of_lt hey0) 3]
      have hterm2 : ex ^ 3 / (1 - ey) ≤ 2 * ex ^ 3 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (le_of_lt hex0) 3]
      have hcomb : (ey ^ 2 / ex + ex ^ 2 / ey) * (ex * ey) = ey ^ 3 + ex ^ 3 := by
        field_simp [ne_of_gt hex0, ne_of_gt hey0]
      have hpos_sum : 0 < ey ^ 3 + ex ^ 3 := by positivity
      have hrhs : (200 / 9 : ℝ) * (ey ^ 2 / ex + ex ^ 2 / ey) * (ex * ey * (1 - ex * ey)) =
          (200 / 9 : ℝ) * (ey ^ 3 + ex ^ 3) * (1 - ex * ey) := by
        calc (200 / 9 : ℝ) * (ey ^ 2 / ex + ex ^ 2 / ey) * (ex * ey * (1 - ex * ey))
            = (200 / 9 : ℝ) * ((ey ^ 2 / ex + ex ^ 2 / ey) * (ex * ey)) * (1 - ex * ey) := by ring
          _ = (200 / 9 : ℝ) * (ey ^ 3 + ex ^ 3) * (1 - ex * ey) := by rw [hcomb]
      rw [hrhs]
      nlinarith only [hterm1, hterm2, h1mxy, hpos_sum]
  · intro eps h0 h1
    have h1me : (1 / 2 : ℝ) ≤ 1 - eps := by linarith
    have h1me2 : (3 / 4 : ℝ) ≤ 1 - eps ^ 2 := by nlinarith
    have h1me3 : (7 / 8 : ℝ) ≤ 1 - eps ^ 3 := by
      have he3 : eps ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg eps]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold cornerUpper4
      have hne_e : eps ≠ 0 := ne_of_gt h0
      have hne_1e : 1 - eps ≠ 0 := by linarith
      have hne_1e2 : 1 - eps ^ 2 ≠ 0 := by linarith
      field_simp [hne_e, hne_1e, hne_1e2]; ring
    · have hprod : (3 / 8 : ℝ) ≤ (1 - eps) * (1 - eps ^ 2) := by nlinarith only [h1me, h1me2]
      rw [div_le_iff₀ (by nlinarith only [hprod])]
      nlinarith only [hprod, h0]
    · have hprod : (7 / 16 : ℝ) ≤ (1 - eps) * (1 - eps ^ 3) := by nlinarith only [h1me, h1me3]
      rw [div_le_iff₀ (by nlinarith only [hprod])]
      nlinarith only [hprod, h0]
  · intro eps h0 h1
    unfold cornerUpper4
    have h1mex : (3 / 4 : ℝ) ≤ 1 - eps ^ 2 := by nlinarith
    have h1mey : (1 / 2 : ℝ) ≤ 1 - eps := by linarith
    have h1mxy : (7 / 8 : ℝ) ≤ 1 - eps ^ 2 * eps := by nlinarith [sq_nonneg eps]
    have h1mxy_lt1 : 1 - eps ^ 2 * eps < 1 := by nlinarith [sq_pos_of_pos h0]
    have hexey_pos : 0 < eps ^ 2 * eps := by positivity
    have hden_pos : 0 < eps ^ 2 * eps * (1 - eps ^ 2 * eps) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hterm1 : eps ^ 2 * eps < eps ^ 3 / (1 - eps ^ 2) := by
      rw [lt_div_iff₀ (by linarith)]
      have h1' : eps ^ 3 * (1 - eps ^ 2) < eps ^ 3 := by nlinarith [sq_pos_of_pos h0]
      linarith [show eps ^ 2 * eps = eps ^ 3 by ring]
    have hterm2 : 0 < (eps ^ 2) ^ 3 / (1 - eps) := by positivity
    nlinarith

/-! ## Section 6: Conducting-Box Observable, Finite Sampling Theorem, & Peano Law -/

/-- Conducting-box 1D normal basis `phi_0..3(x)` for a mask antiderivative `F` (`F' = w`). -/
noncomputable def boxPhi (F : ℝ → ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (F x - 2 * x + x ^ 2) / 4
  | ⟨1, _⟩ => (4 - x ^ 2 - 3 * F x) / 4
  | ⟨2, _⟩ => (2 * x - x ^ 2 + 3 * F x) / 4
  | ⟨3, _⟩ => (x ^ 2 - F x) / 4

/-- Conducting-box 1D normal basis derivative `phi'_0..3(x)` for a mask `w`. -/
noncomputable def boxDPhi (w : ℝ → ℝ) (i : Fin 4) (x : ℝ) : ℝ :=
  match i with
  | ⟨0, _⟩ => (w x - 2 + 2 * x) / 4
  | ⟨1, _⟩ => (-2 * x - 3 * w x) / 4
  | ⟨2, _⟩ => (2 - 2 * x + 3 * w x) / 4
  | ⟨3, _⟩ => (2 * x - w x) / 4

/-- Conducting-box 1D tangential basis `psi_0..2(y)` for a mask `w`. -/
noncomputable def boxPsi (w : ℝ → ℝ) (j : Fin 3) (y : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (1 - y) / 2 - w y / 4
  | ⟨1, _⟩ => (1 + w y) / 2
  | ⟨2, _⟩ => y / 2 - w y / 4

/-- Conducting-box 1D tangential basis derivative `psi'_0..2(y)` for a mask derivative `dw`. -/
noncomputable def boxDPsi (dw : ℝ → ℝ) (j : Fin 3) (y : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => -(1 / 2) - dw y / 4
  | ⟨1, _⟩ => dw y / 2
  | ⟨2, _⟩ => 1 / 2 - dw y / 4

/-- Signed 36-edge conducting-box Jacobian row sum at `(x, y, z)` for signs `(sy, sz) ∈ {±1}^2`. -/
noncomputable def conductingBoxSignedSum (w dw F : ℝ → ℝ) (sy sz x y z : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 3,
    |boxDPhi w i x * boxPsi w j y * boxPsi w k z +
      sy * boxPhi F i x * boxDPsi dw j y * boxPsi w k z +
      sz * boxPhi F i x * boxPsi w j y * boxDPsi dw k z|

/-- Exact relaxed single-cell 3D conducting-box Jacobian row-sum observable (max over all 4 sign
combinations `(±1, ±1)`, independently maximizing over all 36 unit-bounded cell-local face-flux
coefficients without imposing global divergence-free circulation or the `w'(0) = 2` seam condition). -/
noncomputable def conductingBoxRowSum (w dw F : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  max (max (conductingBoxSignedSum w dw F 1 1 x y z) (conductingBoxSignedSum w dw F 1 (-1) x y z))
      (max (conductingBoxSignedSum w dw F (-1) 1 x y z) (conductingBoxSignedSum w dw F (-1) (-1) x y z))

/-- **Conducting-Box Reflection Symmetry (`[0, 1]^3 -> [0, 1/2]^3`)**:
For ANY symmetric mask `(w, dw, F)` satisfying `w (1 - t) = w t`, `dw (1 - t) = -dw t`, and
`F (1 - t) = 1 - F t`, the 3D conducting-box row-sum observable is invariant under reflections in
each coordinate (`x ↦ 1 - x`, `y ↦ 1 - y`, `z ↦ 1 - z`). -/
theorem conductingBoxRowSum_reflection_symmetry (w dw F : ℝ → ℝ)
    (hw : ∀ t : ℝ, w (1 - t) = w t)
    (hdw : ∀ t : ℝ, dw (1 - t) = -dw t)
    (hF : ∀ t : ℝ, F (1 - t) = 1 - F t) (x y z : ℝ) :
    conductingBoxRowSum w dw F (1 - x) y z = conductingBoxRowSum w dw F x y z ∧
    conductingBoxRowSum w dw F x (1 - y) z = conductingBoxRowSum w dw F x y z ∧
    conductingBoxRowSum w dw F x y (1 - z) = conductingBoxRowSum w dw F x y z := by
  have hphi_ref : ∀ (i : Fin 4) (t : ℝ), boxPhi F i (1 - t) = boxPhi F ⟨3 - i.val, by omega⟩ t := by
    intro i t; fin_cases i <;> simp [boxPhi, hF t] <;> ring
  have hdphi_ref : ∀ (i : Fin 4) (t : ℝ), boxDPhi w i (1 - t) = -boxDPhi w ⟨3 - i.val, by omega⟩ t := by
    intro i t; fin_cases i <;> simp [boxDPhi, hw t] <;> ring
  have hpsi_ref : ∀ (j : Fin 3) (t : ℝ), boxPsi w j (1 - t) = boxPsi w ⟨2 - j.val, by omega⟩ t := by
    intro j t; fin_cases j <;> simp [boxPsi, hw t]
  have hdpsi_ref : ∀ (j : Fin 3) (t : ℝ), boxDPsi dw j (1 - t) = -boxDPsi dw ⟨2 - j.val, by omega⟩ t := by
    intro j t; fin_cases j <;> simp [boxDPsi, hdw t] <;> ring
  have hsx : ∀ sy sz : ℝ,
      conductingBoxSignedSum w dw F sy sz (1 - x) y z =
      conductingBoxSignedSum w dw F (-sy) (-sz) x y z := by
    intro sy sz
    unfold conductingBoxSignedSum
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [hphi_ref, hdphi_ref]
    have hterm : ∀ i : Fin 4,
        (∑ j : Fin 3, ∑ k : Fin 3,
          |-boxDPhi w i x * boxPsi w j y * boxPsi w k z +
            sy * boxPhi F i x * boxDPsi dw j y * boxPsi w k z +
            sz * boxPhi F i x * boxPsi w j y * boxDPsi dw k z|) =
        (∑ j : Fin 3, ∑ k : Fin 3,
          |boxDPhi w i x * boxPsi w j y * boxPsi w k z +
            (-sy) * boxPhi F i x * boxDPsi dw j y * boxPsi w k z +
            (-sz) * boxPhi F i x * boxPsi w j y * boxDPsi dw k z|) := by
      intro i
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← abs_neg]; congr 1; ring
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h3 : (⟨3 - (3 : Fin 4).val, by omega⟩ : Fin 4) = 0 := rfl
    have h2 : (⟨3 - 2, by omega⟩ : Fin 4) = 1 := rfl
    have h1 : (⟨3 - 1, by omega⟩ : Fin 4) = 2 := rfl
    have h0 : (⟨3 - 0, by omega⟩ : Fin 4) = 3 := rfl
    rw [h3, h2, h1, h0, hterm 3, hterm 2, hterm 1, hterm 0]; ring
  have hsy : ∀ sy sz : ℝ,
      conductingBoxSignedSum w dw F sy sz x (1 - y) z =
      conductingBoxSignedSum w dw F (-sy) sz x y z := by
    intro sy sz
    unfold conductingBoxSignedSum
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [Fin.sum_univ_three]
    conv_rhs => rw [Fin.sum_univ_three]
    simp only [hpsi_ref, hdpsi_ref]
    have hv2 : (2 : Fin 3).val = 2 := rfl
    have h2 : (⟨2 - 2, by omega⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨2 - 1, by omega⟩ : Fin 3) = 1 := rfl
    have h0 : (⟨2 - 0, by omega⟩ : Fin 3) = 2 := rfl
    simp only [Fin.val_zero, Fin.val_one, hv2]
    rw [h2, h1, h0]
    have hring : ∀ j : Fin 3,
        (∑ k : Fin 3,
          |boxDPhi w i x * boxPsi w j y * boxPsi w k z +
            sy * boxPhi F i x * -boxDPsi dw j y * boxPsi w k z +
            sz * boxPhi F i x * boxPsi w j y * boxDPsi dw k z|) =
        (∑ k : Fin 3,
          |boxDPhi w i x * boxPsi w j y * boxPsi w k z +
            (-sy) * boxPhi F i x * boxDPsi dw j y * boxPsi w k z +
            sz * boxPhi F i x * boxPsi w j y * boxDPsi dw k z|) := by
      intro j; refine Finset.sum_congr rfl fun k _ => ?_; congr 1; ring
    rw [hring 2, hring 1, hring 0]; ring
  have hsz : ∀ sy sz : ℝ,
      conductingBoxSignedSum w dw F sy sz x y (1 - z) =
      conductingBoxSignedSum w dw F sy (-sz) x y z := by
    intro sy sz
    unfold conductingBoxSignedSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hpsi_ref, hdpsi_ref]
    have hv2 : (2 : Fin 3).val = 2 := rfl
    have h2 : (⟨2 - 2, by omega⟩ : Fin 3) = 0 := rfl
    have h1 : (⟨2 - 1, by omega⟩ : Fin 3) = 1 := rfl
    have h0 : (⟨2 - 0, by omega⟩ : Fin 3) = 2 := rfl
    simp only [Fin.val_zero, Fin.val_one, hv2]
    rw [h2, h1, h0]
    have hring : ∀ k : Fin 3,
        |boxDPhi w i x * boxPsi w j y * boxPsi w k z +
          sy * boxPhi F i x * boxDPsi dw j y * boxPsi w k z +
          sz * boxPhi F i x * boxPsi w j y * -boxDPsi dw k z| =
        |boxDPhi w i x * boxPsi w j y * boxPsi w k z +
          sy * boxPhi F i x * boxDPsi dw j y * boxPsi w k z +
          (-sz) * boxPhi F i x * boxPsi w j y * boxDPsi dw k z| := by
      intro k; congr 1; ring
    rw [hring 2, hring 1, hring 0]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold conductingBoxRowSum
    rw [hsx 1 1, hsx 1 (-1), hsx (-1) 1, hsx (-1) (-1)]
    norm_num
    rw [max_comm (conductingBoxSignedSum w dw F (-1) (-1) x y z),
      max_comm (conductingBoxSignedSum w dw F 1 (-1) x y z), max_comm]
  · unfold conductingBoxRowSum
    rw [hsy 1 1, hsy 1 (-1), hsy (-1) 1, hsy (-1) (-1)]
    norm_num
    rw [max_comm]
  · unfold conductingBoxRowSum
    rw [hsz 1 1, hsz 1 (-1), hsz (-1) 1, hsz (-1) (-1)]
    norm_num
    rw [max_comm (conductingBoxSignedSum w dw F 1 (-1) x y z),
      max_comm (conductingBoxSignedSum w dw F (-1) (-1) x y z)]

/-- Exact beta-function integral `∫_a^b (t - a)^4 (b - t)^4 dt = (b - a)^9 / 630` for the
finite spatial sampling degree-8 `C^3` bump. -/
theorem c3_bump_exact_integral (a b : ℝ) (hab : a < b) :
    (∫ t in a..b, 630 * (b - a) ^ (-(9 : ℤ)) * (t - a) ^ 4 * (b - t) ^ 4) = 1 := by
  let F : ℝ → ℝ := fun t =>
    let u := (t - a) / (b - a)
    630 * (u ^ 5 / 5 - 4 * u ^ 6 / 6 + 6 * u ^ 7 / 7 - 4 * u ^ 8 / 8 + u ^ 9 / 9)
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (630 * (b - a) ^ (-(9 : ℤ)) * (t - a) ^ 4 * (b - t) ^ 4) t := by
    intro t _
    have hu : HasDerivAt (fun x => (x - a) / (b - a)) (1 / (b - a)) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
    have h5 : HasDerivAt (fun x => ((x - a) / (b - a)) ^ 5 / 5)
        (((t - a) / (b - a)) ^ 4 * (1 / (b - a))) t := by
      have h := (hu.pow 5).div_const (5 : ℝ)
      exact h.congr_deriv (by ring)
    have h6 : HasDerivAt (fun x => 4 * ((x - a) / (b - a)) ^ 6 / 6)
        (4 * ((t - a) / (b - a)) ^ 5 * (1 / (b - a))) t := by
      have h := ((hu.pow 6).const_mul (4 : ℝ)).div_const (6 : ℝ)
      exact h.congr_deriv (by ring)
    have h7 : HasDerivAt (fun x => 6 * ((x - a) / (b - a)) ^ 7 / 7)
        (6 * ((t - a) / (b - a)) ^ 6 * (1 / (b - a))) t := by
      have h := ((hu.pow 7).const_mul (6 : ℝ)).div_const (7 : ℝ)
      exact h.congr_deriv (by ring)
    have h8 : HasDerivAt (fun x => 4 * ((x - a) / (b - a)) ^ 8 / 8)
        (4 * ((t - a) / (b - a)) ^ 7 * (1 / (b - a))) t := by
      have h := ((hu.pow 8).const_mul (4 : ℝ)).div_const (8 : ℝ)
      exact h.congr_deriv (by ring)
    have h9 : HasDerivAt (fun x => ((x - a) / (b - a)) ^ 9 / 9)
        (((t - a) / (b - a)) ^ 8 * (1 / (b - a))) t := by
      have h := (hu.pow 9).div_const (9 : ℝ)
      exact h.congr_deriv (by ring)
    have hcomb := (((h5.sub h6).add h7).sub h8).add h9
    have hF := hcomb.const_mul (630 : ℝ)
    refine hF.congr_deriv ?_
    rw [zpow_neg, show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp [hba]
    ring
  have hint : IntervalIntegrable
      (fun t => 630 * (b - a) ^ (-(9 : ℤ)) * (t - a) ^ 4 * (b - t) ^ 4)
      MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [sub_self, zero_div, div_self hba]
  norm_num

/-- **Pointwise Off-Support Row-Sum Lemma (`<= 4`)**:
At any coordinate `(x, y, z) ∈ [0, 1]^3` where `w = dw = 0` at `x, y, z` and `F x ∈ [0, 1]`,
`||phi'(x)||_1 = 1`, `||psi(y)||_1 = 1`, `||psi'(y)||_1 = 1`, and `||phi(x)||_1 <= 3/2`, forcing
`conductingBoxRowSum w dw F x y z <= 4`. -/
theorem finite_spatial_sampling_ceiling_four
    (x F : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    (|(-2 + 2 * x) / 4| + |(-2 * x) / 4| + |(2 - 2 * x) / 4| + |(2 * x) / 4| = 1) ∧
    (|(1 - x) / 2| + |(1 : ℝ) / 2| + |x / 2| = 1) ∧
    (|(-(1 : ℝ) / 2)| + |(0 : ℝ)| + |(1 : ℝ) / 2| = 1) ∧
    (|(F - 2 * x + x ^ 2) / 4| + |(4 - x ^ 2 - 3 * F) / 4| +
      |(2 * x - x ^ 2 + 3 * F) / 4| + |(x ^ 2 - F) / 4| ≤ 3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
    ring
  · norm_num
  · have h2 : 0 ≤ (4 - x ^ 2 - 3 * F) / 4 := by nlinarith
    have h3 : 0 ≤ (2 * x - x ^ 2 + 3 * F) / 4 := by nlinarith
    rw [abs_of_nonneg h2, abs_of_nonneg h3]
    rcases le_or_gt 0 (F - 2 * x + x ^ 2) with ha | ha <;>
    rcases le_or_gt 0 (x ^ 2 - F) with hb | hb
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; nlinarith

/-- Helper piecewise degree-8 `C^3` bump on `[a, b]` with exact derivative and antiderivative. -/
noncomputable def c3Bump (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then 630 * (b - a) ^ (-(9 : ℤ)) * (t - a) ^ 4 * (b - t) ^ 4 else 0

noncomputable def c3BumpDeriv (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then
    630 * (b - a) ^ (-(9 : ℤ)) * 4 * (t - a) ^ 3 * (b - t) ^ 3 * (b + a - 2 * t)
  else 0

/-- **Full Finite Spatial Sampling Theorem (Relaxed Single-Cell Observable)**:
For EVERY finite set of sample points `S : Finset (ℝ × ℝ × ℝ)` inside `[0, 1]^3`, there exists a
symmetric admissible `C^1` mask `(w, dw)` (`IsAdmissibleBoxMask w dw`, constructed from a
piecewise degree-8 bump) and exact antiderivative `F` (`HasDerivAt F (w t) t`, `F 0 = 0`,
`F 1 = 1`), with `dw 0 = 0` (not imposing the `w'(0) = 2` seam condition) and `w` and `dw`
vanishing at every coordinate of every `p ∈ S`, such that the relaxed single-cell row-sum
observable satisfies `conductingBoxRowSum w dw F p.1 p.2.1 p.2.2 ≤ 4` for EVERY `p ∈ S`. -/
theorem finite_spatial_sampling_theorem (S : Finset (ℝ × ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (w dw F : ℝ → ℝ),
      Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask w dw ∧
      dw 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt F (w t) t) ∧ F 0 = 0 ∧ F 1 = 1 ∧
      (∀ p ∈ S,
        w p.1 = 0 ∧ dw p.1 = 0 ∧
        w p.2.1 = 0 ∧ dw p.2.1 = 0 ∧
        w p.2.2 = 0 ∧ dw p.2.2 = 0 ∧
        conductingBoxRowSum w dw F p.1 p.2.1 p.2.2 ≤ 4) := by
  let s1 := S.image fun p => p.1
  let s1' := S.image fun p => 1 - p.1
  let s2 := S.image fun p => p.2.1
  let s2' := S.image fun p => 1 - p.2.1
  let s3 := S.image fun p => p.2.2
  let s3' := S.image fun p => 1 - p.2.2
  let coords : Finset ℝ := insert (1 / 2 : ℝ) (s1 ∪ s1' ∪ s2 ∪ s2' ∪ s3 ∪ s3')
  let posCoords : Finset ℝ := coords.filter fun c => 0 < c
  have hhalf_mem : (1 / 2 : ℝ) ∈ posCoords :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by norm_num⟩
  let cmin : ℝ := posCoords.min' ⟨1 / 2, hhalf_mem⟩
  have hcmin_pos : 0 < cmin := (Finset.mem_filter.mp (Finset.min'_mem posCoords _)).2
  have hcmin_le_half : cmin ≤ 1 / 2 := Finset.min'_le posCoords (1 / 2) hhalf_mem
  have hcmin_le : ∀ c ∈ coords, 0 < c → cmin ≤ c := fun c hc hc0 =>
    Finset.min'_le posCoords c (Finset.mem_filter.mpr ⟨hc, hc0⟩)
  let a : ℝ := cmin / 3
  let b : ℝ := 2 * cmin / 3
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_lt_cmin : b < cmin := by dsimp [b]; linarith
  have hb_lt_half : b < 1 / 2 := lt_of_lt_of_le hb_lt_cmin hcmin_le_half
  have h1ba : 1 - b < 1 - a := by linarith
  -- Helper properties of a single c3Bump on [l, r] with l < r:
  have hbump_deriv : ∀ l r : ℝ, l < r → ∀ t : ℝ, HasDerivAt (c3Bump l r) (c3BumpDeriv l r t) t := by
    intro l r hlr t
    let p : ℝ → ℝ := fun x => 630 * (r - l) ^ (-(9 : ℤ)) * (x - l) ^ 4 * (r - x) ^ 4
    let dp : ℝ → ℝ := fun x => 630 * (r - l) ^ (-(9 : ℤ)) * 4 * (x - l) ^ 3 * (r - x) ^ 3 * (r + l - 2 * x)
    have hp : ∀ x : ℝ, HasDerivAt p (dp x) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => (x - l) ^ 4) (4 * (x - l) ^ 3) x :=
        (((hasDerivAt_id x).sub_const l).pow 4).congr_deriv (by simp)
      have h2 : HasDerivAt (fun x : ℝ => (r - x) ^ 4) (-4 * (r - x) ^ 3) x :=
        (((hasDerivAt_const x r).sub (hasDerivAt_id x)).pow 4).congr_deriv (by simp)
      have hmul := (h1.mul h2).const_mul (630 * (r - l) ^ (-(9 : ℤ)))
      have hmul' : HasDerivAt p
          (630 * (r - l) ^ (-(9 : ℤ)) * (4 * (x - l) ^ 3 * (r - x) ^ 4 + (x - l) ^ 4 * (-4 * (r - x) ^ 3))) x :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by dsimp [p]; ring)
      exact hmul'.congr_deriv (by dsimp [dp]; ring)
    by_cases ht1 : t < l
    · have hEq : c3Bump l r =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds ht1] with x hx
        dsimp [c3Bump]; rw [if_neg (by rintro ⟨h1, _⟩; linarith)]
      have hd0 : c3BumpDeriv l r t = 0 := by dsimp [c3BumpDeriv]; rw [if_neg (by rintro ⟨h1, _⟩; linarith)]
      rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
    · by_cases ht2 : r < t
      · have hEq : c3Bump l r =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
          filter_upwards [lt_mem_nhds ht2] with x hx
          dsimp [c3Bump]; rw [if_neg (by rintro ⟨_, h2⟩; linarith)]
        have hd0 : c3BumpDeriv l r t = 0 := by dsimp [c3BumpDeriv]; rw [if_neg (by rintro ⟨_, h2⟩; linarith)]
        rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq
      · by_cases ht_l : t = l
        · subst t
          have hd0 : c3BumpDeriv l r l = 0 := by simp [c3BumpDeriv]
          rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
          have hbound : ∀ x : ℝ, |x| ≤ 1 →
              |x⁻¹ * (c3Bump l r (l + x) - c3Bump l r l)| ≤
                630 * |(r - l) ^ (-(9 : ℤ))| * (|r - l| + 1) ^ 4 * |x| ^ 3 := by
            intro x hx1
            have h0 : c3Bump l r l = 0 := by simp [c3Bump]
            rw [h0, sub_zero]
            by_cases hin : l ≤ l + x ∧ l + x ≤ r
            · dsimp [c3Bump]; rw [if_pos hin]
              have hsimp : l + x - l = x := by ring
              rw [hsimp]
              by_cases hx0 : x = 0
              · subst hx0; simp
              · have hrx : |r - (l + x)| ≤ |r - l| + 1 := by
                  have : r - (l + x) = (r - l) - x := by ring
                  rw [this]
                  exact le_trans (abs_sub _ _) (by linarith)
                have hpow4 : |r - (l + x)| ^ 4 ≤ (|r - l| + 1) ^ 4 := by gcongr
                have hval : |x⁻¹ * (630 * (r - l) ^ (-(9 : ℤ)) * x ^ 4 * (r - (l + x)) ^ 4)| =
                    630 * |(r - l) ^ (-(9 : ℤ))| * |r - (l + x)| ^ 4 * |x| ^ 3 := by
                  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_pow, abs_pow,
                    abs_of_pos (by norm_num : (0 : ℝ) < 630)]
                  have hx_ne : |x| ≠ 0 := abs_ne_zero.mpr hx0
                  field_simp [hx_ne]
                rw [hval]
                have hnn : 0 ≤ 630 * |(r - l) ^ (-(9 : ℤ))| * |x| ^ 3 := by positivity
                nlinarith only [hpow4, hnn]
            · dsimp [c3Bump]; rw [if_neg hin, mul_zero, abs_zero]; positivity
          have htend : Filter.Tendsto (fun x : ℝ => 630 * |(r - l) ^ (-(9 : ℤ))| * (|r - l| + 1) ^ 4 * |x| ^ 3)
              (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
            have h := ((continuous_abs.pow 3).const_mul (630 * |(r - l) ^ (-(9 : ℤ))| * (|r - l| + 1) ^ 4)).tendsto 0
            simpa using h.mono_left nhdsWithin_le_nhds
          refine squeeze_zero_norm' ?_ htend
          filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
          have hx1 : |x| ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
          simpa [Real.norm_eq_abs, smul_eq_mul] using hbound x hx1
        · by_cases ht_r : t = r
          · subst t
            have hd0 : c3BumpDeriv l r r = 0 := by simp [c3BumpDeriv]
            rw [hd0, hasDerivAt_iff_tendsto_slope_zero]
            have hbound : ∀ x : ℝ, |x| ≤ 1 →
                |x⁻¹ * (c3Bump l r (r + x) - c3Bump l r r)| ≤
                  630 * |(r - l) ^ (-(9 : ℤ))| * (|r - l| + 1) ^ 4 * |x| ^ 3 := by
              intro x hx1
              have h0 : c3Bump l r r = 0 := by simp [c3Bump]
              rw [h0, sub_zero]
              by_cases hin : l ≤ r + x ∧ r + x ≤ r
              · dsimp [c3Bump]; rw [if_pos hin]
                have hsimp : r - (r + x) = -x := by ring
                rw [hsimp]
                by_cases hx0 : x = 0
                · subst hx0; simp
                · have hrx : |r + x - l| ≤ |r - l| + 1 := by
                    have : r + x - l = (r - l) + x := by ring
                    rw [this]
                    exact le_trans (abs_add_le _ _) (by linarith)
                  have hpow4 : |r + x - l| ^ 4 ≤ (|r - l| + 1) ^ 4 := by gcongr
                  have hval : |x⁻¹ * (630 * (r - l) ^ (-(9 : ℤ)) * (r + x - l) ^ 4 * (-x) ^ 4)| =
                      630 * |(r - l) ^ (-(9 : ℤ))| * |r + x - l| ^ 4 * |x| ^ 3 := by
                    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_pow, abs_pow, abs_neg,
                      abs_of_pos (by norm_num : (0 : ℝ) < 630)]
                    have hx_ne : |x| ≠ 0 := abs_ne_zero.mpr hx0
                    field_simp [hx_ne]
                  rw [hval]
                  have hnn : 0 ≤ 630 * |(r - l) ^ (-(9 : ℤ))| * |x| ^ 3 := by positivity
                  nlinarith only [hpow4, hnn]
              · dsimp [c3Bump]; rw [if_neg hin, mul_zero, abs_zero]; positivity
            have htend : Filter.Tendsto (fun x : ℝ => 630 * |(r - l) ^ (-(9 : ℤ))| * (|r - l| + 1) ^ 4 * |x| ^ 3)
                (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
              have h := ((continuous_abs.pow 3).const_mul (630 * |(r - l) ^ (-(9 : ℤ))| * (|r - l| + 1) ^ 4)).tendsto 0
              simpa using h.mono_left nhdsWithin_le_nhds
            refine squeeze_zero_norm' ?_ htend
            filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
            have hx1 : |x| ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
            simpa [Real.norm_eq_abs, smul_eq_mul] using hbound x hx1
          · have hlt_l : l < t := lt_of_le_of_ne (not_lt.mp ht1) (Ne.symm ht_l)
            have hlt_r : t < r := lt_of_le_of_ne (not_lt.mp ht2) ht_r
            have hEq : c3Bump l r =ᶠ[nhds t] p := by
              filter_upwards [Ioo_mem_nhds hlt_l hlt_r] with x hx
              dsimp [c3Bump, p]; rw [if_pos ⟨le_of_lt hx.1, le_of_lt hx.2⟩]
            have hdp : c3BumpDeriv l r t = dp t := by
              dsimp [c3BumpDeriv, dp]; rw [if_pos ⟨le_of_lt hlt_l, le_of_lt hlt_r⟩]
            rw [hdp]; exact (hp t).congr_of_eventuallyEq hEq
  have hbump_dcont : ∀ l r : ℝ, l < r → Continuous (c3BumpDeriv l r) := by
    intro l r hlr
    let dp : ℝ → ℝ := fun x => 630 * (r - l) ^ (-(9 : ℤ)) * 4 * (x - l) ^ 3 * (r - x) ^ 3 * (r + l - 2 * x)
    have hdp_cont : Continuous dp := by dsimp [dp]; fun_prop
    have hEq : c3BumpDeriv l r = fun t => if t ≤ l then 0 else if t ≤ r then dp t else 0 := by
      funext t
      by_cases h1 : t < l
      · simp [c3BumpDeriv, le_of_lt h1, not_le.mpr h1]
      · by_cases h2 : t = l
        · subst t; simp [c3BumpDeriv]
        · have hl : l < t := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
          by_cases h3 : t ≤ r
          · simp [c3BumpDeriv, dp, not_le.mpr hl, le_of_lt hl, h3]
          · simp [c3BumpDeriv, not_le.mpr hl, h3]
    rw [hEq]
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le hdp_cont continuous_const continuous_id continuous_const ?_
      intro x hx; rw [hx]; dsimp [dp]; ring
    · intro x hx; rw [hx, if_pos (le_of_lt hlr)]; dsimp [dp]; ring
  have hbump_int : ∀ l r : ℝ, 0 < l → l < r → r < 1 → (∫ t in (0 : ℝ)..1, c3Bump l r t) = 1 := by
    intro l r hl0 hlr hr1
    have hcont : Continuous (c3Bump l r) :=
      continuous_iff_continuousAt.mpr fun x => (hbump_deriv l r hlr x).continuousAt
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 l)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) l 1)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) l r)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) r 1)
    have hleft : (∫ t in (0 : ℝ)..l, c3Bump l r t) = 0 := by
      have hcon : Set.EqOn (c3Bump l r) (fun _ => (0 : ℝ)) (Set.uIcc 0 l) := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hl0)] at ht
        by_cases htl : t = l
        · subst htl; simp [c3Bump]
        · dsimp [c3Bump]; rw [if_neg (by rintro ⟨h1, _⟩; exact htl (le_antisymm ht.2 h1))]
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
    have hmid : (∫ t in l..r, c3Bump l r t) = 1 := by
      have hcon : Set.EqOn (c3Bump l r)
          (fun t => 630 * (r - l) ^ (-(9 : ℤ)) * (t - l) ^ 4 * (r - t) ^ 4) (Set.uIcc l r) := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hlr)] at ht
        dsimp [c3Bump]; rw [if_pos ⟨ht.1, ht.2⟩]
      rw [intervalIntegral.integral_congr hcon, c3_bump_exact_integral l r hlr]
    have hright : (∫ t in r..(1 : ℝ), c3Bump l r t) = 0 := by
      have hcon : Set.EqOn (c3Bump l r) (fun _ => (0 : ℝ)) (Set.uIcc r 1) := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hr1)] at ht
        by_cases htr : t = r
        · subst htr; simp [c3Bump]
        · dsimp [c3Bump]; rw [if_neg (by rintro ⟨_, h2⟩; exact htr (le_antisymm h2 ht.1))]
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
    linarith
  -- Now form the symmetric double-bump w = (1/2) (bump a b + bump (1-b) (1-a)) and F(t) = ∫_0^t w!
  let w : ℝ → ℝ := fun t => (c3Bump a b t + c3Bump (1 - b) (1 - a) t) / 2
  let dw : ℝ → ℝ := fun t => (c3BumpDeriv a b t + c3BumpDeriv (1 - b) (1 - a) t) / 2
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, w x
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (dw t) t := fun t =>
    ((hbump_deriv a b hab t).add (hbump_deriv (1 - b) (1 - a) h1ba t)).div_const 2
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun t => (hw_deriv t).continuousAt
  have hdw_cont : Continuous dw :=
    ((hbump_dcont a b hab).add (hbump_dcont (1 - b) (1 - a) h1ba)).div_const 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (w t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hw_cont.stronglyMeasurableAtFilter (μ := MeasureTheory.volume) _) hw_cont.continuousAt
  have hw0 : w 0 = 0 := by
    dsimp [w, c3Bump]; rw [if_neg (by rintro ⟨h1, _⟩; linarith), if_neg (by rintro ⟨h1, _⟩; linarith)]; norm_num
  have hw1 : w 1 = 0 := by
    dsimp [w, c3Bump]; rw [if_neg (by rintro ⟨_, h2⟩; linarith), if_neg (by rintro ⟨_, h2⟩; linarith)]; norm_num
  have hwsym : ∀ t : ℝ, w t = w (1 - t) := by
    intro t
    have h1 : c3Bump a b (1 - t) = c3Bump (1 - b) (1 - a) t := by
      dsimp [c3Bump]
      by_cases h : 1 - b ≤ t ∧ t ≤ 1 - a
      · rw [if_pos (by constructor <;> linarith), if_pos h]
        have hba' : (1 - a) - (1 - b) = b - a := by ring
        rw [hba']; ring
      · rw [if_neg (fun h' => h ⟨by linarith, by linarith⟩), if_neg h]
    have h2 : c3Bump (1 - b) (1 - a) (1 - t) = c3Bump a b t := by
      dsimp [c3Bump]
      by_cases h : a ≤ t ∧ t ≤ b
      · rw [if_pos (by constructor <;> linarith), if_pos h]
        have hba' : (1 - a) - (1 - b) = b - a := by ring
        rw [hba']; ring
      · rw [if_neg (fun h' => h ⟨by linarith, by linarith⟩), if_neg h]
    dsimp [w]; rw [h1, h2]; ring
  have hw_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t := by
    intro t _
    have hnn1 : 0 ≤ c3Bump a b t := by
      dsimp [c3Bump]; split_ifs
      · have hpos : 0 < b - a := sub_pos.mpr hab
        positivity
      · rfl
    have hnn2 : 0 ≤ c3Bump (1 - b) (1 - a) t := by
      dsimp [c3Bump]; split_ifs
      · have hpos : 0 < (1 - a) - (1 - b) := sub_pos.mpr h1ba
        positivity
      · rfl
    dsimp [w]; linarith
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = 1 := by
    dsimp [F, w]
    have hca : Continuous (c3Bump a b) :=
      continuous_iff_continuousAt.mpr fun x => (hbump_deriv a b hab x).continuousAt
    have hcb : Continuous (c3Bump (1 - b) (1 - a)) :=
      continuous_iff_continuousAt.mpr fun x => (hbump_deriv (1 - b) (1 - a) h1ba x).continuousAt
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add
        (hca.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hcb.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
      hbump_int a b ha0 hab (by linarith),
      hbump_int (1 - b) (1 - a) (by linarith) h1ba (by linarith)]
    norm_num
  -- Show w c = 0 and dw c = 0 at every coordinate c of every point p ∈ S!
  have hoff : ∀ c : ℝ, c ∈ coords → 1 - c ∈ coords → w c = 0 ∧ dw c = 0 := by
    intro c hc h1c
    have hnot1 : ¬ (a ≤ c ∧ c ≤ b) := by
      rintro ⟨hac, hcb⟩
      have hc0 : 0 < c := lt_of_lt_of_le ha0 hac
      have hge := hcmin_le c hc hc0
      linarith
    have hnot2 : ¬ (1 - b ≤ c ∧ c ≤ 1 - a) := by
      rintro ⟨h1, h2⟩
      have h1c0 : 0 < 1 - c := by linarith
      have hge := hcmin_le (1 - c) h1c h1c0
      linarith
    constructor
    · dsimp [w, c3Bump]; rw [if_neg hnot1, if_neg hnot2]; norm_num
    · dsimp [dw, c3BumpDeriv]; rw [if_neg hnot1, if_neg hnot2]; norm_num
  have hdw0 : dw 0 = 0 := by
    dsimp [dw, c3BumpDeriv]
    rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]
    norm_num
  refine ⟨w, dw, F, ⟨hw_deriv, hdw_cont, hw0, hw1, hwsym, hw_nn, ⟨F, hF_deriv, by rw [hF1, hF0]; norm_num⟩⟩,
    hdw0, hF_deriv, hF0, hF1, ?_⟩
  intro p hp
  rcases hS p hp with ⟨hx, hy, hz⟩
  have hmem_x : p.1 ∈ coords :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))))))
  have hmem_1x : 1 - p.1 ∈ coords :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))))))
  have hmem_y : p.2.1 ∈ coords :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))))
  have hmem_1y : 1 - p.2.1 ∈ coords :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))))
  have hmem_z : p.2.2 ∈ coords :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)))
  have hmem_1z : 1 - p.2.2 ∈ coords :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
  rcases hoff p.1 hmem_x hmem_1x with ⟨hwx, hdwx⟩
  rcases hoff p.2.1 hmem_y hmem_1y with ⟨hwy, hdwy⟩
  rcases hoff p.2.2 hmem_z hmem_1z with ⟨hwz, hdwz⟩
  refine ⟨hwx, hdwx, hwy, hdwy, hwz, hdwz, ?_⟩
  have hFx0 : 0 ≤ F p.1 :=
    intervalIntegral.integral_nonneg hx.1 fun t ht => hw_nn t ⟨ht.1, le_trans ht.2 hx.2⟩
  have hFx1 : F p.1 ≤ 1 := by
    have hrem : 0 ≤ ∫ t in p.1..(1 : ℝ), w t :=
      intervalIntegral.integral_nonneg hx.2 fun t ht => hw_nn t ⟨le_trans hx.1 ht.1, ht.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 p.1)
      (hw_cont.intervalIntegrable (μ := MeasureTheory.volume) p.1 1)
    dsimp [F] at hF1 ⊢
    linarith
  -- Bound conductingBoxSignedSum w dw F sy sz p.1 p.2.1 p.2.2 <= 4 for every sy, sz ∈ {±1}!
  have hsig : ∀ sy sz : ℝ, |sy| = 1 → |sz| = 1 →
      conductingBoxSignedSum w dw F sy sz p.1 p.2.1 p.2.2 ≤ 4 := by
    intro sy sz hsy hsz
    have htri : conductingBoxSignedSum w dw F sy sz p.1 p.2.1 p.2.2 ≤
        (∑ i : Fin 4, |boxDPhi w i p.1|) * (∑ j : Fin 3, |boxPsi w j p.2.1|) * (∑ k : Fin 3, |boxPsi w k p.2.2|) +
        (∑ i : Fin 4, |boxPhi F i p.1|) * (∑ j : Fin 3, |boxDPsi dw j p.2.1|) * (∑ k : Fin 3, |boxPsi w k p.2.2|) +
        (∑ i : Fin 4, |boxPhi F i p.1|) * (∑ j : Fin 3, |boxPsi w j p.2.1|) * (∑ k : Fin 3, |boxDPsi dw k p.2.2|) := by
      have hterm : ∀ (i : Fin 4) (j : Fin 3) (k : Fin 3),
          |boxDPhi w i p.1 * boxPsi w j p.2.1 * boxPsi w k p.2.2 +
            sy * boxPhi F i p.1 * boxDPsi dw j p.2.1 * boxPsi w k p.2.2 +
            sz * boxPhi F i p.1 * boxPsi w j p.2.1 * boxDPsi dw k p.2.2| ≤
          |boxDPhi w i p.1| * |boxPsi w j p.2.1| * |boxPsi w k p.2.2| +
          |boxPhi F i p.1| * |boxDPsi dw j p.2.1| * |boxPsi w k p.2.2| +
          |boxPhi F i p.1| * |boxPsi w j p.2.1| * |boxDPsi dw k p.2.2| := by
        intro i j k
        have h1 := abs_add_le
          (boxDPhi w i p.1 * boxPsi w j p.2.1 * boxPsi w k p.2.2 +
            sy * boxPhi F i p.1 * boxDPsi dw j p.2.1 * boxPsi w k p.2.2)
          (sz * boxPhi F i p.1 * boxPsi w j p.2.1 * boxDPsi dw k p.2.2)
        have h2 := abs_add_le
          (boxDPhi w i p.1 * boxPsi w j p.2.1 * boxPsi w k p.2.2)
          (sy * boxPhi F i p.1 * boxDPsi dw j p.2.1 * boxPsi w k p.2.2)
        simp only [abs_mul, hsy, hsz, one_mul] at h1 h2
        linarith
      have hprod : ∀ (a : Fin 4 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ),
          (∑ i : Fin 4, a i) * (∑ j : Fin 3, b j) * (∑ k : Fin 3, c k) =
          ∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 3, a i * b j * c k := by
        intro a b c
        rw [mul_assoc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hprod, hprod, hprod, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => hterm i j k
    have hcx := finite_spatial_sampling_ceiling_four p.1 (F p.1) hx.1 hx.2 hFx0 hFx1
    have hcy := finite_spatial_sampling_ceiling_four p.2.1 0 hy.1 hy.2 le_rfl (by norm_num)
    have hcz := finite_spatial_sampling_ceiling_four p.2.2 0 hz.1 hz.2 le_rfl (by norm_num)
    have hdphi_1 : ∑ i : Fin 4, |boxDPhi w i p.1| = 1 := by
      rw [Fin.sum_univ_four]; simp only [boxDPhi, hwx, zero_sub, sub_zero, mul_zero, add_zero]
      exact hcx.1
    have hphi_le : ∑ i : Fin 4, |boxPhi F i p.1| ≤ 3 / 2 := by
      rw [Fin.sum_univ_four]; simp only [boxPhi]; exact hcx.2.2.2
    have hpsiy_1 : ∑ j : Fin 3, |boxPsi w j p.2.1| = 1 := by
      rw [Fin.sum_univ_three]; simp only [boxPsi, hwy, zero_div, sub_zero, add_zero]
      exact hcy.2.1
    have hpsiz_1 : ∑ k : Fin 3, |boxPsi w k p.2.2| = 1 := by
      rw [Fin.sum_univ_three]; simp only [boxPsi, hwz, zero_div, sub_zero, add_zero]
      exact hcz.2.1
    have hdpsiy_1 : ∑ j : Fin 3, |boxDPsi dw j p.2.1| = 1 := by
      rw [Fin.sum_univ_three]; simp only [boxDPsi, hdwy]; norm_num
    have hdpsiz_1 : ∑ k : Fin 3, |boxDPsi dw k p.2.2| = 1 := by
      rw [Fin.sum_univ_three]; simp only [boxDPsi, hdwz]; norm_num
    rw [hdphi_1, hpsiy_1, hpsiz_1, hdpsiy_1, hdpsiz_1] at htri
    linarith
  unfold conductingBoxRowSum
  exact max_le (max_le (hsig 1 1 (by norm_num) (by norm_num)) (hsig 1 (-1) (by norm_num) (by norm_num)))
    (max_le (hsig (-1) 1 (by norm_num) (by norm_num)) (hsig (-1) (-1) (by norm_num) (by norm_num)))

/-- **Function-Space Peano-Kernel Identity, Curvature-Distance Law, & Pareto Separation**:
1. **Exact 3-Point Peano Kernel Identity**: for ANY `h > 0` and ANY `C^3` function `g` with
   derivatives `g1 = g'`, `g2 = g''`, `g3 = g'''` (`Continuous g3`),
   `g1 0 - (-3 g 0 + 4 g h - g (2 h)) / (2 h) = ∫_0^h (t - 3 t^2 / (4 h)) g3(t) dt + ∫_h^{2h} ((2h - t)^2 / (4h)) g3(t) dt`,
   where both kernel pieces are nonnegative on `[0, h]` and `[h, 2h]` and integrate to `h^2 / 3`.
2. **Function-Space Curvature-Distance Law**: for ANY `b > 0`, `N >= 4 b`, `e_max >= 0`, and ANY
   `C^3` error derivative `g = v' - w'` satisfying `b <= |g1 0|`, `|g t| <= e_max` and `|g3 t| <= N`
   on `[0, 1]`, choosing the valid step `h := sqrt(b / N) <= 1/2` (`2 h <= 1`) yields
   `b * sqrt b / (6 * sqrt N) <= e_max`.
3. **Activity-vs-Exponent Separation**: for `J_1(d) = rho + d` and `J_2(d) = rho + d^2`, the same
   distance lower bound `e_max >= b^{3/2} / (6 sqrt N)` gives excess `>= b^{3/2} / (6 sqrt N)`
   (exponent `1/2` in `1/N`) for `J_1` vs. `>= b^3 / (36 N)` (exponent `1` in `1/N`) for `J_2`. -/
theorem peano_curvature_distance_and_pareto_separation :
    (∀ (h : ℝ) (g g1 g2 g3 : ℝ → ℝ), 0 < h →
      (∀ t : ℝ, HasDerivAt g (g1 t) t) →
      (∀ t : ℝ, HasDerivAt g1 (g2 t) t) →
      (∀ t : ℝ, HasDerivAt g2 (g3 t) t) →
      Continuous g3 →
      g1 0 - (-3 * g 0 + 4 * g h - g (2 * h)) / (2 * h) =
        (∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t) +
        (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t)) ∧
    (∀ (b N e_max : ℝ) (g g1 g2 g3 : ℝ → ℝ),
      0 < b → 4 * b ≤ N → 0 ≤ e_max →
      (∀ t : ℝ, HasDerivAt g (g1 t) t) →
      (∀ t : ℝ, HasDerivAt g1 (g2 t) t) →
      (∀ t : ℝ, HasDerivAt g2 (g3 t) t) →
      Continuous g3 →
      b ≤ |g1 0| →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ e_max) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |g3 t| ≤ N) →
      b * Real.sqrt b / (6 * Real.sqrt N) ≤ e_max ∧
      (∀ rho : ℝ,
        b * Real.sqrt b / (6 * Real.sqrt N) ≤ (rho + e_max) - rho ∧
        b ^ 3 / (36 * N) ≤ (rho + e_max ^ 2) - rho)) := by
  have hpeano_id : ∀ (h : ℝ) (g g1 g2 g3 : ℝ → ℝ), 0 < h →
      (∀ t : ℝ, HasDerivAt g (g1 t) t) →
      (∀ t : ℝ, HasDerivAt g1 (g2 t) t) →
      (∀ t : ℝ, HasDerivAt g2 (g3 t) t) →
      Continuous g3 →
      g1 0 - (-3 * g 0 + 4 * g h - g (2 * h)) / (2 * h) =
        (∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t) +
        (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t) := by
    intro h g g1 g2 g3 hh hg hg1 hg2 hg3c
    have hh_ne : h ≠ 0 := ne_of_gt hh
    let FL : ℝ → ℝ := fun t =>
      (t - 3 * t ^ 2 / (4 * h)) * g2 t - (1 - 3 * t / (2 * h)) * g1 t + (-(3 / (2 * h))) * g t
    let FR : ℝ → ℝ := fun t =>
      ((2 * h - t) ^ 2 / (4 * h)) * g2 t - (-(2 * h - t) / (2 * h)) * g1 t + (1 / (2 * h)) * g t
    have hFL : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt FL ((t - 3 * t ^ 2 / (4 * h)) * g3 t) t := by
      intro t _
      have hp1 : HasDerivAt (fun x : ℝ => x - 3 * x ^ 2 / (4 * h)) (1 - 3 * t / (2 * h)) t := by
        have hq := (((hasDerivAt_id t).pow 2).const_mul (3 : ℝ)).div_const (4 * h)
        exact ((hasDerivAt_id t).sub hq).congr_deriv (by simp; field_simp [hh_ne]; ring)
      have hp2 : HasDerivAt (fun x : ℝ => 1 - 3 * x / (2 * h)) (-(3 / (2 * h))) t := by
        have hq := ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const (2 * h)
        exact ((hasDerivAt_const t (1 : ℝ)).sub hq).congr_deriv (by simp)
      have hterm1 := hp1.mul (hg2 t)
      have hterm2 := hp2.mul (hg1 t)
      have hterm3 := (hg t).const_mul (-(3 / (2 * h)))
      exact ((hterm1.sub hterm2).add hterm3).congr_deriv (by ring)
    have hFR : ∀ t ∈ Set.uIcc h (2 * h), HasDerivAt FR (((2 * h - t) ^ 2 / (4 * h)) * g3 t) t := by
      intro t _
      have hp1 : HasDerivAt (fun x : ℝ => (2 * h - x) ^ 2 / (4 * h)) (-(2 * h - t) / (2 * h)) t := by
        have hq := (((hasDerivAt_const t (2 * h)).sub (hasDerivAt_id t)).pow 2).div_const (4 * h)
        exact hq.congr_deriv (by simp; field_simp [hh_ne]; ring)
      have hp2 : HasDerivAt (fun x : ℝ => -(2 * h - x) / (2 * h)) (1 / (2 * h)) t := by
        have hq := (((hasDerivAt_const t (2 * h)).sub (hasDerivAt_id t)).neg).div_const (2 * h)
        exact hq.congr_deriv (by simp)
      have hterm1 := hp1.mul (hg2 t)
      have hterm2 := hp2.mul (hg1 t)
      have hterm3 := (hg t).const_mul (1 / (2 * h))
      exact ((hterm1.sub hterm2).add hterm3).congr_deriv (by ring)
    have hintL : IntervalIntegrable (fun t => (t - 3 * t ^ 2 / (4 * h)) * g3 t) MeasureTheory.volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) 0 h
    have hintR : IntervalIntegrable (fun t => ((2 * h - t) ^ 2 / (4 * h)) * g3 t) MeasureTheory.volume h (2 * h) :=
      Continuous.intervalIntegrable (by fun_prop) h (2 * h)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFL hintL,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFR hintR]
    dsimp [FL, FR]
    field_simp [hh_ne]; ring
  refine ⟨hpeano_id, ?_⟩
  intro b N e_max g g1 g2 g3 hb hN he_nn hg hg1 hg2 hg3c hb_le hg_bd hg3_bd
  have hN_pos : 0 < N := by linarith
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsqN2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (le_of_lt hN_pos)
  have hsqb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  set h : ℝ := Real.sqrt (b / N)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (div_pos hb hN_pos)
  have hh_sq : h ^ 2 = b / N := Real.sq_sqrt (le_of_lt (div_pos hb hN_pos))
  have hh_eq : h = Real.sqrt b / Real.sqrt N := Real.sqrt_div (le_of_lt hb) N
  have h2h_le1 : 2 * h ≤ 1 := by
    have hsq_le : (2 * h) ^ 2 ≤ 1 := by
      have h1 : (2 * h) ^ 2 = 4 * h ^ 2 := by ring
      rw [h1, hh_sq]
      rw [show 4 * (b / N) = (4 * b) / N by ring, div_le_one hN_pos]
      exact hN
    nlinarith [hh_pos]
  have hid := hpeano_id h g g1 g2 g3 hh_pos hg hg1 hg2 hg3c
  -- Bound the two Peano integrals by N * (h^2 / 3)!
  have hintL_le : |∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t| ≤
      N * (∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h))) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (le_of_lt hh_pos)
      (f := fun t => (t - 3 * t ^ 2 / (4 * h)) * g3 t)
    have hmono : (∫ t in (0 : ℝ)..h, |(t - 3 * t ^ 2 / (4 * h)) * g3 t|) ≤
        ∫ t in (0 : ℝ)..h, N * (t - 3 * t ^ 2 / (4 * h)) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hh_pos)
        (Continuous.intervalIntegrable (by fun_prop) 0 h)
        (Continuous.intervalIntegrable (by fun_prop) 0 h) fun t ht => ?_
      have hker_nn : 0 ≤ t - 3 * t ^ 2 / (4 * h) := by
        have : t - 3 * t ^ 2 / (4 * h) = t * (4 * h - 3 * t) / (4 * h) := by
          field_simp [ne_of_gt hh_pos]
        rw [this]
        exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (by linarith)
      rw [abs_mul, abs_of_nonneg hker_nn]
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, h2h_le1]⟩
      have hle := hg3_bd t ht01
      nlinarith
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans h1 hmono
  have hintR_le : |∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t| ≤
      N * (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h))) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (by linarith : h ≤ 2 * h)
      (f := fun t => ((2 * h - t) ^ 2 / (4 * h)) * g3 t)
    have hmono : (∫ t in h..(2 * h), |((2 * h - t) ^ 2 / (4 * h)) * g3 t|) ≤
        ∫ t in h..(2 * h), N * ((2 * h - t) ^ 2 / (4 * h)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) h (2 * h))
        (Continuous.intervalIntegrable (by fun_prop) h (2 * h)) fun t ht => ?_
      have hker_nn : 0 ≤ (2 * h - t) ^ 2 / (4 * h) := by positivity
      rw [abs_mul, abs_of_nonneg hker_nn]
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hh_pos], by linarith [ht.2, h2h_le1]⟩
      have hle := hg3_bd t ht01
      nlinarith
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans h1 hmono
  have hkerL_val : (∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h))) = h ^ 2 / 4 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / (4 * h))
        (t - 3 * t ^ 2 / (4 * h)) t := by
      intro t _
      have h1 := ((hasDerivAt_id t).pow 2).div_const (2 : ℝ)
      have h2 := ((hasDerivAt_id t).pow 3).div_const (4 * h)
      exact (h1.sub h2).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) 0 h)]
    field_simp [ne_of_gt hh_pos]; ring
  have hkerR_val : (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h))) = h ^ 2 / 12 := by
    have hd : ∀ t ∈ Set.uIcc h (2 * h), HasDerivAt (fun x : ℝ => -((2 * h - x) ^ 3) / (12 * h))
        ((2 * h - t) ^ 2 / (4 * h)) t := by
      intro t _
      have h1 := ((((hasDerivAt_const t (2 * h)).sub (hasDerivAt_id t)).pow 3).neg).div_const (12 * h)
      exact h1.congr_deriv (by simp; field_simp [ne_of_gt hh_pos]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) h (2 * h))]
    field_simp [ne_of_gt hh_pos]; ring
  have hfd_le : |(-3 * g 0 + 4 * g h - g (2 * h)) / (2 * h)| ≤ 4 * e_max / h := by
    have h0 := hg_bd 0 ⟨le_rfl, by norm_num⟩
    have hh_mem := hg_bd h ⟨le_of_lt hh_pos, by linarith⟩
    have h2h_mem := hg_bd (2 * h) ⟨by linarith, h2h_le1⟩
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * h)]
    have hnum : |-3 * g 0 + 4 * g h - g (2 * h)| ≤ 8 * e_max := by
      have h1 := abs_sub (-3 * g 0 + 4 * g h) (g (2 * h))
      have h2 := abs_add_le (-3 * g 0) (4 * g h)
      have h3 : |-3 * g 0| = 3 * |g 0| := by rw [abs_mul]; norm_num
      have h4 : |4 * g h| = 4 * |g h| := by rw [abs_mul]; norm_num
      linarith [h1, h2, h3, h4, h0, hh_mem, h2h_mem]
    rw [div_le_div_iff₀ (by linarith) hh_pos]
    nlinarith only [hnum, hh_pos]
  have h3pt : b ≤ 4 * e_max / h + N * h ^ 2 / 3 := by
    have htri : |g1 0| ≤ |(-3 * g 0 + 4 * g h - g (2 * h)) / (2 * h)| +
        |∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t| +
        |∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t| := by
      have hrew : g1 0 = (-3 * g 0 + 4 * g h - g (2 * h)) / (2 * h) +
          ((∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t) +
           (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t)) := by linarith [hid]
      rw [hrew]
      have h1 := abs_add_le ((-3 * g 0 + 4 * g h - g (2 * h)) / (2 * h))
        ((∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t) +
         (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t))
      have h2 := abs_add_le (∫ t in (0 : ℝ)..h, (t - 3 * t ^ 2 / (4 * h)) * g3 t)
        (∫ t in h..(2 * h), ((2 * h - t) ^ 2 / (4 * h)) * g3 t)
      linarith
    rw [hkerL_val] at hintL_le
    rw [hkerR_val] at hintR_le
    linarith
  have hlb : b * Real.sqrt b / (6 * Real.sqrt N) ≤ e_max :=
    Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.peano_curvature_lower_bound hb hN h3pt
  refine ⟨hlb, fun rho => ⟨by linarith, ?_⟩⟩
  have hsq : (b * Real.sqrt b / (6 * Real.sqrt N)) ^ 2 ≤ e_max ^ 2 := by
    have hpos : 0 ≤ b * Real.sqrt b / (6 * Real.sqrt N) := by positivity
    nlinarith
  have hsimp : (b * Real.sqrt b / (6 * Real.sqrt N)) ^ 2 = b ^ 3 / (36 * N) := by
    rw [div_pow, mul_pow, mul_pow, hsqb2, hsqN2]; ring
  linarith

/-- **Degree-10 Conducting-Box Mask**, exact derivative `degree10BoxMask'`, and exact
antiderivative `degree10BoxAntideriv` (`degree10BoxAntideriv 0 = 0`, `degree10BoxAntideriv 1 = 1`). -/
noncomputable def degree10BoxMask (t : ℝ) : ℝ :=
  let z := t * (1 - t)
  (98237 / 19250) * z + (363 / 100) * z ^ 2 + (249 / 10) * z ^ 3 - (699 / 5) * z ^ 4 + 201 * z ^ 5

noncomputable def degree10BoxMask' (t : ℝ) : ℝ :=
  let z := t * (1 - t)
  (1 - 2 * t) * ((98237 / 19250) + (363 / 50) * z + (747 / 10) * z ^ 2 - (2796 / 5) * z ^ 3 + 1005 * z ^ 4)

noncomputable def degree10BoxAntideriv (t : ℝ) : ℝ :=
  -(201 / 11 : ℝ) * t ^ 11 + (201 / 2) * t ^ 10 - (3583 / 15) * t ^ 9 + (6423 / 20) * t ^ 8 -
  (18687 / 70) * t ^ 7 + (2783 / 20) * t ^ 6 - (21087 / 500) * t ^ 5 + (441 / 100) * t ^ 4 -
  (56719 / 115500) * t ^ 3 + (98237 / 38500) * t ^ 2

/-- **Conditional Bernstein Convex-Hull Lemma**:
For ANY finite index set `ι` of nonnegative partition-of-unity weights `B : ι → ℝ` (`∀ k, 0 ≤ B k`,
`∑ k, B k = 1`) and any vector-valued control table `C : ι → E → ℝ`, if every control entry obeys
`∀ k, ∑ e, |C k e| ≤ U`, then the convex combination obeys `∑ e, |∑ k, B k * C k e| ≤ U`.
(This is a conditional algebraic convex-hull lemma; connecting a concrete subdivision certificate's
Bernstein coefficients to `conductingBoxSignedSum` and verifying leaf coverage of `[0, 1/2]^3`
remain outside Lean.) -/
theorem bernstein_convex_hull_enclosure_sound {ι E : Type*} [Fintype ι] [Fintype E]
    (B : ι → ℝ) (C : ι → E → ℝ) (U : ℝ)
    (hB_nn : ∀ k : ι, 0 ≤ B k)
    (hB_sum : ∑ k : ι, B k = 1)
    (hC_ub : ∀ k : ι, ∑ e : E, |C k e| ≤ U) :
    ∑ e : E, |∑ k : ι, B k * C k e| ≤ U := by
  have h1 : ∀ e : E, |∑ k : ι, B k * C k e| ≤ ∑ k : ι, B k * |C k e| := by
    intro e
    calc |∑ k : ι, B k * C k e|
        ≤ ∑ k : ι, |B k * C k e| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : ι, B k * |C k e| := Finset.sum_congr rfl fun k _ => by
          rw [abs_mul, abs_of_nonneg (hB_nn k)]
  calc ∑ e : E, |∑ k : ι, B k * C k e|
      ≤ ∑ e : E, ∑ k : ι, B k * |C k e| := Finset.sum_le_sum fun e _ => h1 e
    _ = ∑ k : ι, ∑ e : E, B k * |C k e| := Finset.sum_comm
    _ = ∑ k : ι, B k * (∑ e : E, |C k e|) := Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : ι, B k * U := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hC_ub k) (hB_nn k)
    _ = (∑ k : ι, B k) * U := (Finset.sum_mul _ _ _).symm
    _ = U := by rw [hB_sum, one_mul]

/-- **Degree-10 Conducting-Box Mask Admissibility, Reflection Symmetry, & Relaxed Point Witness**:
Proves directly in Lean 4:
1. Full `Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask degree10BoxMask degree10BoxMask'` (exact `HasDerivAt`
   for `degree10BoxMask` -> `degree10BoxMask'`, continuity of `degree10BoxMask'`, wall vanishing, symmetry, strict
   positivity on `(0, 1)`, and exact `HasDerivAt` antiderivative `degree10BoxAntideriv` with
   `degree10BoxAntideriv 0 = 0`, `degree10BoxAntideriv 1 = 1`, and `degree10BoxAntideriv (1 - t) = 1 - degree10BoxAntideriv t`).
   Note that `degree10BoxMask'(0) = 98237 / 19250 ≠ 2`, so this mask belongs to the relaxed
   `IsAdmissibleBoxMask` class without the `w'(0) = 2` seam condition.
2. Exact 3D reflection symmetry of the relaxed single-cell row-sum observable
   `conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv`, reducing all-cube
   certification on `[0, 1]^3` to `[0, 1/2]^3`.
3. Exact single-point relaxed-observable witness at `(1/4, 1/4, 1/4)`:
   `10 < conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv (1/4) (1/4) (1/4) < 1318 / 125`.
   (Note: this point value evaluates the relaxed 36-coefficient row-sum observable and supplies
   neither a globally divergence-free circulation nor an all-cube `[0, 1/2]^3` enclosure; applying
   any such mask to a conducting-box spline infimum additionally requires enforcing divergence-free
   circulation, the seam condition `w'(0) = 2`, and an external all-cube Bernstein enclosure.) -/
theorem degree10_conducting_box_mask_admissible_and_witness :
    Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask degree10BoxMask degree10BoxMask' ∧
    (∀ t : ℝ, 0 < t → t < 1 → 0 < degree10BoxMask t) ∧
    (∀ t : ℝ, HasDerivAt degree10BoxAntideriv (degree10BoxMask t) t) ∧
    degree10BoxAntideriv 0 = 0 ∧ degree10BoxAntideriv 1 = 1 ∧
    (∀ x y z : ℝ,
      conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv (1 - x) y z =
        conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv x y z ∧
      conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv x (1 - y) z =
        conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv x y z ∧
      conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv x y (1 - z) =
        conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv x y z) ∧
    ((10 : ℝ) < conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv (1 / 4) (1 / 4) (1 / 4) ∧
      conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv (1 / 4) (1 / 4) (1 / 4) < 1318 / 125) := by
  have hw_deriv : ∀ t : ℝ, HasDerivAt degree10BoxMask (degree10BoxMask' t) t := by
    intro t
    have hz : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
      have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      exact h.congr_deriv (by simp; ring)
    have h1 := hz.const_mul (98237 / 19250 : ℝ)
    have h2 := (hz.pow 2).const_mul (363 / 100 : ℝ)
    have h3 := (hz.pow 3).const_mul (249 / 10 : ℝ)
    have h4 := (hz.pow 4).const_mul (699 / 5 : ℝ)
    have h5 := (hz.pow 5).const_mul (201 : ℝ)
    exact ((((h1.add h2).add h3).sub h4).add h5).congr_deriv (by dsimp [degree10BoxMask']; ring)
  have hdw_cont : Continuous degree10BoxMask' := by unfold degree10BoxMask'; fun_prop
  have hF_deriv : ∀ t : ℝ, HasDerivAt degree10BoxAntideriv (degree10BoxMask t) t := by
    intro t
    have hp11 := ((hasDerivAt_id t).pow 11).const_mul (-(201 / 11 : ℝ))
    have hp10 := ((hasDerivAt_id t).pow 10).const_mul (201 / 2 : ℝ)
    have hp9 := ((hasDerivAt_id t).pow 9).const_mul (3583 / 15 : ℝ)
    have hp8 := ((hasDerivAt_id t).pow 8).const_mul (6423 / 20 : ℝ)
    have hp7 := ((hasDerivAt_id t).pow 7).const_mul (18687 / 70 : ℝ)
    have hp6 := ((hasDerivAt_id t).pow 6).const_mul (2783 / 20 : ℝ)
    have hp5 := ((hasDerivAt_id t).pow 5).const_mul (21087 / 500 : ℝ)
    have hp4 := ((hasDerivAt_id t).pow 4).const_mul (441 / 100 : ℝ)
    have hp3 := ((hasDerivAt_id t).pow 3).const_mul (56719 / 115500 : ℝ)
    have hp2 := ((hasDerivAt_id t).pow 2).const_mul (98237 / 38500 : ℝ)
    exact (((((((((hp11.add hp10).sub hp9).add hp8).sub hp7).add hp6).sub hp5).add hp4).sub hp3).add hp2).congr_deriv
      (by dsimp [degree10BoxMask]; ring)
  have hF0 : degree10BoxAntideriv 0 = 0 := by norm_num [degree10BoxAntideriv]
  have hF1 : degree10BoxAntideriv 1 = 1 := by norm_num [degree10BoxAntideriv]
  have hw_sym : ∀ t : ℝ, degree10BoxMask (1 - t) = degree10BoxMask t := by intro t; dsimp [degree10BoxMask]; ring
  have hdw_asym : ∀ t : ℝ, degree10BoxMask' (1 - t) = -degree10BoxMask' t := by intro t; dsimp [degree10BoxMask']; ring
  have hF_sym : ∀ t : ℝ, degree10BoxAntideriv (1 - t) = 1 - degree10BoxAntideriv t := by
    intro t; dsimp [degree10BoxAntideriv]; ring
  have hw_pos : ∀ t : ℝ, 0 < t → t < 1 → 0 < degree10BoxMask t := by
    intro t ht0 ht1
    dsimp only [degree10BoxMask]
    set z := t * (1 - t)
    have hz0 : 0 < z := mul_pos ht0 (sub_pos.mpr ht1)
    have hz_le : z ≤ 1 / 4 := by dsimp [z]; nlinarith [sq_nonneg (t - 1 / 2)]
    have hz3 : z ^ 3 ≤ 1 / 64 := by nlinarith [sq_nonneg z]
    have hq : 0 < 98237 / 19250 + (363 / 100) * z + (249 / 10) * z ^ 2 - (699 / 5) * z ^ 3 + 201 * z ^ 4 := by
      nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)]
    have hfac :
        (98237 / 19250) * z + (363 / 100) * z ^ 2 + (249 / 10) * z ^ 3 - (699 / 5) * z ^ 4 + 201 * z ^ 5 =
        z * (98237 / 19250 + (363 / 100) * z + (249 / 10) * z ^ 2 - (699 / 5) * z ^ 3 + 201 * z ^ 4) := by ring
    rw [hfac]
    exact mul_pos hz0 hq
  have hw_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ degree10BoxMask t := by
    intro t ⟨ht0, ht1⟩
    by_cases h0 : t = 0
    · subst h0; simp [degree10BoxMask]
    · by_cases h1 : t = 1
      · subst h1; simp [degree10BoxMask]
      · exact le_of_lt (hw_pos t (lt_of_le_of_ne ht0 (Ne.symm h0)) (lt_of_le_of_ne ht1 h1))
  have hadm : Mhd.PeriodicSteinKypTw2AndBoxSplineFrontiers.IsAdmissibleBoxMask degree10BoxMask degree10BoxMask' :=
    ⟨hw_deriv, hdw_cont, by simp [degree10BoxMask], by simp [degree10BoxMask],
     fun t => (hw_sym t).symm, hw_nn, ⟨degree10BoxAntideriv, hF_deriv, by rw [hF1, hF0]; norm_num⟩⟩
  refine ⟨hadm, hw_pos, hF_deriv, hF0, hF1,
    fun x y z => conductingBoxRowSum_reflection_symmetry degree10BoxMask degree10BoxMask' degree10BoxAntideriv
      hw_sym hdw_asym hF_sym x y z, ?_⟩
  -- Exact rational evaluation at (1/4, 1/4, 1/4) via precomputed scalar values:
  have hw_q : degree10BoxMask (1 / 4) = 11327868003 / 10092544000 := by norm_num [degree10BoxMask]
  have hdw_q : degree10BoxMask' (1 / 4) = 4192601461 / 1261568000 := by norm_num [degree10BoxMask']
  have hF_q : degree10BoxAntideriv (1 / 4) = 6039486559 / 40370176000 := by norm_num [degree10BoxAntideriv]
  have hval : conductingBoxRowSum degree10BoxMask degree10BoxMask' degree10BoxAntideriv (1 / 4) (1 / 4) (1 / 4) =
      86672079605984581333879596464751 / 8224167394729338601472000000000 := by
    unfold conductingBoxRowSum conductingBoxSignedSum
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, boxPhi, boxDPhi, boxPsi, boxDPsi,
      hw_q, hdw_q, hF_q]
    norm_num
  rw [hval]
  constructor <;> norm_num

end Mhd.FiniteBandKypCornerStokesBoxFrontiers
