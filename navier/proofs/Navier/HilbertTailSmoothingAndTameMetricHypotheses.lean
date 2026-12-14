import Mathlib

/-!
# Algebraic, Abstract-Banach, and ODE Companion Theorems for Hilbert-Tail Gates, Mixed-Norm Resolvents, and Tame Metric Basins

Formalizes algebraic identities, abstract Banach-space operator and fixed-point lemmas, scalar ODE
trapping theorems, and sharp counterexamples supporting five analytical hypotheses (without claiming
concrete 3D Navier-Stokes PDE operator instantiation inside this module):

- **H1 (Exact `H^2` Traceless-Symmetric Tensor Strain Bound & `K = 7` Reserve vs. `K = 6` Negativity)**:
  Proves the exact polynomial identities `2 ||S||_F^2 - (lam_i - lam_b)^2 = 3 (lam_i + lam_b)^2 >= 0`
  and `c_0^2 - c_0 c_1 + c_1^2 = D^2` (`(2/3) D^2 ||S||_F^2 >= (y^2 l_0 + z^2 l_1 + (y+z)^2 l_2)^2`)
  for traceless diagonal `3x3` strain `S = diag(l_0, l_1, -(l_0 + l_1))` and traceless diagonal
  slices `(y, z, -(y + z))`, certifying the sharp universal constant `sqrt(2)` (attained at
  `l = (1, 0, -1)`), equal-ABC leading constant `sqrt(6) < 49/20`, and exact rational `H^2`
  coercivity transition `eta_2(K=6) = -442404/5989375 < 0 < 13988327/61250000 = eta_2(K=7)` at
  `R = 3261/250` computed directly from their rational formulas.
- **H2 (Abstract Banach-Space Coercive Resolvent & Neumann Invertibility, Finite & Countable `l^1`
  Block-Column Majorants, vs. Scalar 3D Dyadic-Box Shell Refutation of `H^3 -> A_2`)**:
  Proves coercive Banach-space operator lower bounds and explicit Neumann-series two-sided
  invertibility `||(L - P)^{-1}|| <= 1 / (nu * eta - beta_T - 2 * C_B * r)` for an abstract
  continuous linear equivalence `L : E ≃L[ℝ] F` with `||L^{-1}|| <= 1 / (nu * eta)` and
  `||P|| <= beta_T + 2 * C_B * r < nu * eta`, proves both the finite absolute-value induced `l^1`
  column-norm bound `sum_m |sum_n b_{mn} x_n| <= z * sum_n |x_n|` and the countable `Z`-indexed
  `l^1(Z; H)` operator block-column bound `sum'_m ||sum'_n B m n (x n)|| <= z * sum'_n ||x n||`,
  and proves the scalar dyadic-box shell-sum obstruction (`B_j = {2^j, ..., 2^{j+1}-1}^3`, amplitude
  `2^{-19j/4}`) whose `H^3` squared shell sums converge while its `A_2` shell sums diverge geometrically.
- **H3 (Cubic Shell Count, Scalar Gevrey Fourth-Power Gates + Abstract Banach Picard Fixed Point,
  Scalar Exponential Multiplier Maxima, & Multi-Slab Continuous Gluing)**:
  Proves the cubic shell count `(2n + 1)^3 - (2n - 1)^3 = 24 n^2 + 2 <= 26 n^2`, rational fourth-power
  Gevrey Picard gates (`512 T A_U^2 <= nu` and `32768 T C_A^4 rho^4 <= nu^3` implying
  `L = sqrt(32 T / nu) A_U <= 1/4`, `Q rho = (8 T / nu^3)^(1/4) C_A rho <= 1/8`, self-map `<= 2 rho`,
  and contraction `<= 3/4 < 1`) together with a Banach closed-ball unique fixed-point theorem for any
  abstract map obeying `||Phi 0|| <= rho` and `||Phi u - Phi v|| <= (L + Q*(||u|| + ||v||))*||u - v||`,
  scalar exponential multiplier maxima `r^k exp(-tau r) <= (k/(e tau))^k`, and the `A_2` step-size
  identity paired with multi-slab continuous gluing of matching local trajectories on `[0, N * T_A]`.
- **H4 (Scalar Tame-Metric Lyapunov Basin Ellipsoids, `e_p >= 0` Schur Soundness vs.
  Negative-`e_p` Refutation, Diagonal-Metric Ceiling `J = [[1, 2], [-2, -3]]`, & Periodic Hopf Orbit)**:
  Proves that `z0 < r_theta = theta * nu * delta / (sqrt(M) * C_V)` with `V(0) <= M * z0^2` implies
  `V(0) < (theta * nu * delta / C_V)^2` without assuming the energy threshold upfront, and proves that
  `V(0) < (theta * nu * delta / C_V)^2` implies forward ellipsoid trapping and exponential decay
  `V(t) <= V(0) * exp(-2 * gamma * t)` for all `t >= 0` (via a first-exit-time bootstrap), Schur-complement
  nonnegativity requiring `e_p >= 0` (refuted when `e_p < 0`), the Hurwitz `2x2` matrix
  `J = [[1, 2], [-2, -3]]` admitting no positive diagonal Lyapunov weight `P = diag(p, 1)`, and an
  exact nonconstant `(2*pi/omega)`-periodic circular orbit of radius `sqrt(eps / (a * b))` for the
  3D quadratic Hopf ODE (`omega > 0`).
- **H5 (`O_24` Affine Generator Refutation, Corrected `K = 5` Irrep Multiplicities & Sums, Trace Sum Bound,
  and Sylvester Hadamard Schur-vs-Spectral Looseness)**:
  Refutes the unshifted `d_supplied = (1/4 + y, 3/4 + x, 1/2 - z)` on equal-ABC at `0`, verifies the
  corrected `K = 5` multiplicity sum `(39, 45, 88, 131, 125) -> 1028` (vs stale `1018`) together with
  `sum m_i^2 = 44076` and `sum m_i^3 = 5033132`, proves the discrete temporal trace bound
  `sum_m (a^2 + (2*pi*m*omega)^2)^{-1} <= a^{-2} + (2 * omega * a)^{-1}`, and proves the scalar
  `64x` Schur-vs-spectral ratio formula for normalized `2^k x 2^k` Hadamard matrices at `k = 12`.
-/

namespace Navier
namespace HilbertTailSmoothingAndTameMetric

open scoped Real

/-! ## H1: Exact 27-Entry `H^2` Traceless-Symmetric Tensor Strain Bound & `K = 7` Reserve -/

/-- **Positive Identity H1a (Exact `H^2` Traceless-Symmetric Tensor Strain SOS & Sharpness):**
For any traceless diagonal `3x3` matrix `S = diag(l0, l1, -(l0 + l1))` with `||S||_F^2 = 2 (l0^2 + l0 l1 + l1^2)`:
1. For every distinct pair of indices `(i, b)`, `2 ||S||_F^2 - (l_i - l_b)^2 = 3 (l_i + l_b)^2 >= 0`.
2. On a traceless diagonal slice `(y, z, -(y + z))` with `D = y^2 + y*z + z^2` (squared Frobenius norm `2 D`),
   setting `c0 = y^2 - (y+z)^2` and `c1 = z^2 - (y+z)^2`, the exact algebraic identity
   `c0^2 - c0 * c1 + c1^2 = D^2` holds, yielding the sharp Cauchy-Schwarz bound
   `(2/3) * D^2 * ||S||_F^2 >= (y^2 * l0 + z^2 * l1 + (y + z)^2 * l2)^2`
   (which is 12x tighter than `2 * (2 D)^2 * ||S||_F^2`).
3. Sharpness of the universal off-diagonal factor `sqrt(2)` is attained at `l = (1, 0, -1)`
   (`||S||_F^2 = 2`, `(l0 - l2)^2 = 4 = 2 * ||S||_F^2`). -/
theorem h2_traceless_tensor_strain_sos_and_sharpness (l0 l1 y z : ℝ) :
    let l2 : ℝ := -(l0 + l1)
    let sFrobSq : ℝ := l0 ^ 2 + l1 ^ 2 + l2 ^ 2
    -- Off-diagonal spectral-gap SOS: `(l_i - l_b)^2 <= 2 * sFrobSq` with exact square defect `3*(l_i + l_b)^2`.
    (2 * sFrobSq - (l0 - l1) ^ 2 = 3 * (l0 + l1) ^ 2) ∧
    (2 * sFrobSq - (l0 - l2) ^ 2 = 3 * (l0 + l2) ^ 2) ∧
    (2 * sFrobSq - (l1 - l2) ^ 2 = 3 * (l1 + l2) ^ 2) ∧
    -- Diagonal traceless slice identity `c0^2 - c0*c1 + c1^2 = D^2` and sharp `(2/3) D^2 ||S||_F^2` bound:
    (let D : ℝ := y ^ 2 + y * z + z ^ 2
     let c0 : ℝ := y ^ 2 - (y + z) ^ 2
     let c1 : ℝ := z ^ 2 - (y + z) ^ 2
     c0 ^ 2 - c0 * c1 + c1 ^ 2 = D ^ 2 ∧
     (2 / 3 : ℝ) * D ^ 2 * sFrobSq -
       (y ^ 2 * l0 + z ^ 2 * l1 + (y + z) ^ 2 * l2) ^ 2 ≥ 0) ∧
    -- Exact sharpness witness at `l = (1, 0, -1)`: `(l0 - l2)^2 = 4 = 2 * ||S||_F^2`.
    (let s0 : ℝ := (1 : ℝ) ^ 2 + 0 ^ 2 + (-1 : ℝ) ^ 2
     (1 - (-1 : ℝ)) ^ 2 = 2 * s0) := by
  dsimp only
  refine ⟨by ring, by ring, by ring, ⟨by ring, ?_⟩, by norm_num⟩
  set c0 : ℝ := y ^ 2 - (y + z) ^ 2
  set c1 : ℝ := z ^ 2 - (y + z) ^ 2
  have hlin : y ^ 2 * l0 + z ^ 2 * l1 + (y + z) ^ 2 * -(l0 + l1) = c0 * l0 + c1 * l1 := by
    dsimp [c0, c1]; ring
  have hcs : (c0 * l0 + c1 * l1) ^ 2 ≤
      (4 / 3 : ℝ) * (c0 ^ 2 - c0 * c1 + c1 ^ 2) * (l0 ^ 2 + l0 * l1 + l1 ^ 2) := by
    have hsq : 0 ≤ ((2 * c0 - c1) * l1 - (2 * c1 - c0) * l0) ^ 2 := sq_nonneg _
    nlinarith
  have hcid : c0 ^ 2 - c0 * c1 + c1 ^ 2 = (y ^ 2 + y * z + z ^ 2) ^ 2 := by
    dsimp [c0, c1]; ring
  have hs_eq : l0 ^ 2 + l1 ^ 2 + (-(l0 + l1)) ^ 2 = 2 * (l0 ^ 2 + l0 * l1 + l1 ^ 2) := by ring
  rw [hlin, hs_eq]
  rw [hcid] at hcs
  linarith

/-- **Positive Exact Check H1b (`K = 6` Negativity vs. `K = 7` Positivity at `R = 3261/250`):**
With equal-ABC `H^2` leading constant `sqrt(6) < 49/20`, the rational `H^2` coercivity formula
`eta_2(R, j, kappa) = 1 - (R / j) * (49/20 + (2 + 99/70) / kappa + 1 / j)` evaluates strictly
negative at `K = 6` (`j = 37, kappa = 6`: `-442404 / 5989375 < 0`) and strictly positive at
`K = 7` (`j = 50, kappa = 7`: `13988327 / 61250000 > 0`) at `R = 3261/250`, while the `K = 5`
`H^1` coercivity formula `eta_1(R) = 1 - (R / 26) * (99/70 + 1/5)` remains strictly positive
across `R ∈ {12, 13, 3261/250, 27/2}`. -/
theorem equal_abc_h2_k7_and_h1_k5_rational_margins :
    let eta2 (R j kappa : ℚ) : ℚ := 1 - (R / j) * (49 / 20 + (2 + 99 / 70) / kappa + 1 / j)
    let eta1 (R : ℚ) : ℚ := 1 - (R / 26) * (99 / 70 + 1 / 5)
    ((6 : ℚ) < (49 / 20 : ℚ) ^ 2) ∧
    (eta2 (3261 / 250) 37 6 = -442404 / 5989375 ∧ eta2 (3261 / 250) 37 6 < 0) ∧
    (eta2 (3261 / 250) 50 7 = 13988327 / 61250000 ∧ 0 < eta2 (3261 / 250) 50 7) ∧
    (eta1 12 = 116 / 455 ∧ 0 < eta1 12 ∧
     eta1 13 = 27 / 140 ∧ 0 < eta1 13 ∧
     eta1 (3261 / 250) = 86507 / 455000 ∧ 0 < eta1 (3261 / 250) ∧
     eta1 (27 / 2) = 589 / 3640 ∧ 0 < eta1 (27 / 2)) := by
  norm_num

/-! ## H2: Mixed `l^1_t H^2_x` Coercive Resolvent, Small-Gain, & 3D `H^3 ⊄ A_2` Refutation -/

/-- **Positive Theorem H2a (Abstract Banach-Space Coercive Resolvent, Neumann-Series Small-Gain Inverse,
& Finite/Countable `l^1` Block-Column Majorants):**
1. **Operator coercivity and perturbed lower bound:** For any real normed spaces `E, F`,
   bounded linear operators `L, P : E →L[ℝ] F` with `∀ x, (nu * eta) * ‖x‖ ≤ ‖L x‖` and
   `‖P‖ ≤ beta_T + 2 * C_B * r < nu * eta`, every `x : E` satisfies
   `‖x‖ ≤ ‖L x‖ / (nu * eta)` and `‖x‖ ≤ ‖(L - P) x‖ / (nu * eta - beta_T - 2 * C_B * r)`.
2. **Neumann-series two-sided operator inverse:** If moreover `E` is complete (`CompleteSpace E`)
   and `L : E ≃L[ℝ] F` is an abstract continuous linear equivalence with
   `‖(L.symm : F →L[ℝ] E)‖ ≤ 1 / (nu * eta)` and `‖P‖ ≤ beta_T + 2 * C_B * r < nu * eta`
   (`0 ≤ beta_T + 2 * C_B * r`), then `L - P` admits a bounded two-sided inverse `Inv : F →L[ℝ] E`
   with `‖Inv‖ ≤ 1 / (nu * eta - beta_T - 2 * C_B * r)`.
3. **Finite absolute-value induced `l^1` column-norm bound:** For any real matrix
   `b : Fin M → Fin N → ℝ` and arbitrary vector `x : Fin N → ℝ` with column `l^1` norms
   `∀ n, ∑ m, |b m n| ≤ z`, `∑ m, |∑ n, b m n * x n| ≤ z * ∑ n, |x n|`.
4. **Countable `ℤ`-indexed `l^1(ℤ; H)` operator block-column bound:** For any complete real normed
   space `H` (`CompleteSpace H`), block operator family `B : ℤ → ℤ → (H →L[ℝ] H)` with uniform
   column `l^1`-norm bound `∀ n, Summable (fun m => ‖B m n‖) ∧ (∑' m : ℤ, ‖B m n‖) ≤ z` (`0 ≤ z`),
   and sequence `x : ℤ → H` with `Summable (fun n => ‖x n‖)`, every row converges in `H`
   (`∀ m, Summable (fun n => B m n (x n))`), and the mixed `l^1_t`-valued row sums satisfy
   `Summable (fun m => ‖∑' n : ℤ, B m n (x n)‖)` and
   `∑' m : ℤ, ‖∑' n : ℤ, B m n (x n)‖ ≤ z * ∑' n : ℤ, ‖x n‖`. -/
theorem mixed_l1_h2_coercive_resolvent_and_column_majorant :
    (∀ {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
        [SeminormedAddCommGroup F] [NormedSpace ℝ F]
        {nu eta betaT CB r : ℝ} (L P : E →L[ℝ] F),
        0 < nu → 0 < eta →
        (∀ x : E, nu * eta * ‖x‖ ≤ ‖L x‖) →
        ‖P‖ ≤ betaT + 2 * CB * r →
        betaT + 2 * CB * r < nu * eta →
        ∀ x : E,
          ‖x‖ ≤ ‖L x‖ / (nu * eta) ∧
          ‖x‖ ≤ ‖(L - P) x‖ / (nu * eta - betaT - 2 * CB * r)) ∧
    (∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F]
        {nu eta betaT CB r : ℝ} (L : E ≃L[ℝ] F) (P : E →L[ℝ] F),
        0 < nu → 0 < eta →
        ‖(L.symm : F →L[ℝ] E)‖ ≤ 1 / (nu * eta) →
        0 ≤ betaT + 2 * CB * r →
        ‖P‖ ≤ betaT + 2 * CB * r →
        betaT + 2 * CB * r < nu * eta →
        ∃ Inv : F →L[ℝ] E,
          (L.toContinuousLinearMap - P).comp Inv = ContinuousLinearMap.id ℝ F ∧
          Inv.comp (L.toContinuousLinearMap - P) = ContinuousLinearMap.id ℝ E ∧
          ‖Inv‖ ≤ 1 / (nu * eta - betaT - 2 * CB * r)) ∧
    (∀ {M N : ℕ} (b : Fin M → Fin N → ℝ) (x : Fin N → ℝ) (z : ℝ),
        (∀ n, (∑ m : Fin M, |b m n|) ≤ z) →
        (∑ m : Fin M, |∑ n : Fin N, b m n * x n|) ≤ z * ∑ n : Fin N, |x n|) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
        (B : ℤ → ℤ → (H →L[ℝ] H)) (x : ℤ → H) (z : ℝ),
        0 ≤ z →
        Summable (fun n : ℤ => ‖x n‖) →
        (∀ n : ℤ, Summable (fun m : ℤ => ‖B m n‖) ∧ (∑' m : ℤ, ‖B m n‖) ≤ z) →
        (∀ m : ℤ, Summable (fun n : ℤ => B m n (x n))) ∧
        Summable (fun m : ℤ => ‖∑' n : ℤ, B m n (x n)‖) ∧
        (∑' m : ℤ, ‖∑' n : ℤ, B m n (x n)‖) ≤ z * ∑' n : ℤ, ‖x n‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E F _ _ _ _ nu eta betaT CB r L P hnu heta hcoerc hP hsg x
    have hne : 0 < nu * eta := mul_pos hnu heta
    have hgap : 0 < nu * eta - betaT - 2 * CB * r := by linarith
    refine ⟨(le_div_iff₀ hne).mpr (by linarith [hcoerc x]), ?_⟩
    have htri : ‖L x‖ - ‖P x‖ ≤ ‖(L - P) x‖ := by
      have h1 : ‖L x‖ = ‖(L - P) x + P x‖ := by
        congr 1
        simp
      have h2 := norm_add_le ((L - P) x) (P x)
      linarith
    have hPx : ‖P x‖ ≤ (betaT + 2 * CB * r) * ‖x‖ :=
      le_trans (P.le_opNorm x) (mul_le_mul_of_nonneg_right hP (norm_nonneg x))
    have hlow : (nu * eta - betaT - 2 * CB * r) * ‖x‖ ≤ ‖(L - P) x‖ := by
      have hcx := hcoerc x
      linarith
    exact (le_div_iff₀ hgap).mpr (by linarith)
  · intro E F _ _ _ _ _ nu eta betaT CB r L P hnu heta hLinv hpert_nn hP hsg
    have hne : 0 < nu * eta := mul_pos hnu heta
    have hgap : 0 < nu * eta - betaT - 2 * CB * r := by linarith
    let Eop : E →L[ℝ] E := (L.symm : F →L[ℝ] E).comp P
    let q : ℝ := (betaT + 2 * CB * r) / (nu * eta)
    have hq_nn : 0 ≤ q := div_nonneg hpert_nn hne.le
    have hq_lt1 : q < 1 := (div_lt_one hne).mpr hsg
    have hEop_le_q : ‖Eop‖ ≤ q := by
      calc ‖Eop‖ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 / (nu * eta)) * (betaT + 2 * CB * r) :=
            mul_le_mul hLinv hP (norm_nonneg P) (by positivity)
        _ = q := by dsimp [q]; ring
    have hEop_lt1 : ‖Eop‖ < 1 := lt_of_le_of_lt hEop_le_q hq_lt1
    let u : (E →L[ℝ] E)ˣ := Units.oneSub Eop hEop_lt1
    have hu : (u : E →L[ℝ] E) = (1 : E →L[ℝ] E) - Eop := rfl
    let S : E →L[ℝ] E := ↑u⁻¹
    have hleft : S * ((1 : E →L[ℝ] E) - Eop) = 1 := by
      rw [← hu]; exact u.inv_mul
    have hright : ((1 : E →L[ℝ] E) - Eop) * S = 1 := by
      rw [← hu]; exact u.mul_inv
    -- Norm bound on `S`: `S = 1 + Eop * S`, so `‖S‖ <= 1 + ‖Eop‖ * ‖S‖`, hence `(1 - q) * ‖S‖ <= 1`.
    have hS_eq : S = (1 : E →L[ℝ] E) + Eop * S := by
      have h1 : S - Eop * S = 1 := by
        calc S - Eop * S = ((1 : E →L[ℝ] E) - Eop) * S := by rw [sub_mul, one_mul]
          _ = 1 := hright
      exact eq_add_of_sub_eq h1
    have hS_norm_step : ‖S‖ ≤ 1 + ‖Eop‖ * ‖S‖ := by
      calc ‖S‖ = ‖(1 : E →L[ℝ] E) + Eop * S‖ := by rw [← hS_eq]
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖Eop * S‖ := norm_add_le _ _
        _ ≤ 1 + ‖Eop‖ * ‖S‖ := by
            have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
            have h2 : ‖Eop * S‖ ≤ ‖Eop‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le Eop S
            linarith
    have hS_le : ‖S‖ ≤ (1 - q)⁻¹ := by
      have h1q : 0 < 1 - q := by linarith
      have hmul : (1 - q) * ‖S‖ ≤ 1 := by
        have h2 : ‖Eop‖ * ‖S‖ ≤ q * ‖S‖ := mul_le_mul_of_nonneg_right hEop_le_q (norm_nonneg S)
        linarith
      have hdiv : ‖S‖ ≤ 1 / (1 - q) := (le_div_iff₀ h1q).mpr (by linarith)
      simpa [one_div] using hdiv
    let Inv : F →L[ℝ] E := S.comp (L.symm : F →L[ℝ] E)
    refine ⟨Inv, ?_, ?_, ?_⟩
    · ext y
      have hfactor : (L.toContinuousLinearMap - P) = L.toContinuousLinearMap.comp ((1 : E →L[ℝ] E) - Eop) := by
        ext x
        simp [Eop, ContinuousLinearMap.comp_apply]
      rw [hfactor]
      have hmul_comp : ((1 : E →L[ℝ] E) - Eop).comp S = ContinuousLinearMap.id ℝ E := hright
      calc (L.toContinuousLinearMap.comp ((1 : E →L[ℝ] E) - Eop)).comp Inv y
          = L (((((1 : E →L[ℝ] E) - Eop).comp S) (L.symm y))) := by
              simp [Inv, ContinuousLinearMap.comp_apply]
        _ = L (L.symm y) := by rw [hmul_comp]; simp
        _ = y := L.apply_symm_apply y
    · ext x
      have hfactor : (L.toContinuousLinearMap - P) = L.toContinuousLinearMap.comp ((1 : E →L[ℝ] E) - Eop) := by
        ext z
        simp [Eop, ContinuousLinearMap.comp_apply]
      rw [hfactor]
      have hmul_comp : S.comp ((1 : E →L[ℝ] E) - Eop) = ContinuousLinearMap.id ℝ E := hleft
      calc Inv.comp (L.toContinuousLinearMap.comp ((1 : E →L[ℝ] E) - Eop)) x
          = S (L.symm (L (((1 : E →L[ℝ] E) - Eop) x))) := by
              simp [Inv, ContinuousLinearMap.comp_apply]
        _ = (S.comp ((1 : E →L[ℝ] E) - Eop)) x := by rw [L.symm_apply_apply]; rfl
        _ = x := by rw [hmul_comp]; simp
    · calc ‖Inv‖ ≤ ‖S‖ * ‖(L.symm : F →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 - q)⁻¹ * (1 / (nu * eta)) :=
            mul_le_mul hS_le hLinv (norm_nonneg _) (by positivity)
        _ = 1 / (nu * eta - betaT - 2 * CB * r) := by
            have h1q : 1 - q = (nu * eta - betaT - 2 * CB * r) / (nu * eta) := by
              dsimp [q]; field_simp [hne.ne']; ring
            rw [h1q]
            field_simp [hne.ne', hgap.ne']
  · intro M N b x z hcol
    calc (∑ m : Fin M, |∑ n : Fin N, b m n * x n|)
        ≤ ∑ m : Fin M, ∑ n : Fin N, |b m n * x n| :=
            Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin M, ∑ n : Fin N, |b m n| * |x n| := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => abs_mul _ _
      _ = ∑ n : Fin N, (∑ m : Fin M, |b m n|) * |x n| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ n : Fin N, z * |x n| :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hcol n) (abs_nonneg _)
      _ = z * ∑ n : Fin N, |x n| := (Finset.mul_sum _ _ _).symm
  · intro H _ _ _ B x z hz hx hcol
    -- Establish joint summability of `(m, n) ↦ ‖B m n‖ * ‖x n‖` on `ℤ × ℤ` via finite-box uniform cap.
    have hprod_sum : Summable (fun p : ℤ × ℤ => ‖B p.1 p.2‖ * ‖x p.2‖) := by
      refine summable_of_sum_le (c := z * ∑' n : ℤ, ‖x n‖)
        (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s => ?_
      classical
      let sm : Finset ℤ := s.image Prod.fst
      let sn : Finset ℤ := s.image Prod.snd
      have hsub : s ⊆ sm ×ˢ sn := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc ∑ p ∈ s, ‖B p.1 p.2‖ * ‖x p.2‖
          ≤ ∑ p ∈ sm ×ˢ sn, ‖B p.1 p.2‖ * ‖x p.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ = ∑ n ∈ sn, (∑ m ∈ sm, ‖B m n‖) * ‖x n‖ := by
            rw [Finset.sum_product_right]
            refine Finset.sum_congr rfl fun n _ => by dsimp only; exact (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ n ∈ sn, z * ‖x n‖ := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hm_le : ∑ m ∈ sm, ‖B m n‖ ≤ z :=
              le_trans ((hcol n).1.sum_le_tsum sm fun m _ => norm_nonneg _) (hcol n).2
            exact mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)
        _ = z * ∑ n ∈ sn, ‖x n‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ z * ∑' n : ℤ, ‖x n‖ :=
            mul_le_mul_of_nonneg_left (hx.sum_le_tsum sn fun n _ => norm_nonneg _) hz
    have hrow_maj : ∀ m : ℤ, Summable (fun n : ℤ => ‖B m n‖ * ‖x n‖) :=
      fun m => hprod_sum.comp_injective (i := fun n : ℤ => (m, n)) (fun _ _ h => congrArg Prod.snd h)
    have hrow_norm : ∀ m : ℤ, Summable (fun n : ℤ => ‖B m n (x n)‖) := fun m =>
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (B m n).le_opNorm (x n)) (hrow_maj m)
    have hcol_maj : ∀ n : ℤ, Summable (fun m : ℤ => ‖B m n‖ * ‖x n‖) :=
      fun n => (hcol n).1.mul_right ‖x n‖
    have hiter_sum : Summable (fun m : ℤ => ∑' n : ℤ, ‖B m n‖ * ‖x n‖) := by
      refine summable_of_sum_le (c := z * ∑' n : ℤ, ‖x n‖)
        (fun m => tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun sm => ?_
      have htsum_eq : ∑ m ∈ sm, (∑' n : ℤ, ‖B m n‖ * ‖x n‖) =
          ∑' n : ℤ, (∑ m ∈ sm, ‖B m n‖) * ‖x n‖ := by
        rw [← Summable.tsum_finsetSum (fun m _ => hrow_maj m)]
        refine tsum_congr fun n => (Finset.sum_mul _ _ _).symm
      rw [htsum_eq]
      have hterm_le : ∀ n : ℤ, (∑ m ∈ sm, ‖B m n‖) * ‖x n‖ ≤ z * ‖x n‖ := fun n =>
        mul_le_mul_of_nonneg_right
          (le_trans ((hcol n).1.sum_le_tsum sm fun _ _ => norm_nonneg _) (hcol n).2)
          (norm_nonneg _)
      have hsum_lhs : Summable (fun n : ℤ => (∑ m ∈ sm, ‖B m n‖) * ‖x n‖) :=
        Summable.of_nonneg_of_le
          (fun n => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
          hterm_le (hx.mul_left z)
      calc ∑' n : ℤ, (∑ m ∈ sm, ‖B m n‖) * ‖x n‖
          ≤ ∑' n : ℤ, z * ‖x n‖ := hsum_lhs.tsum_le_tsum hterm_le (hx.mul_left z)
        _ = z * ∑' n : ℤ, ‖x n‖ := tsum_mul_left
    have hpoint_le : ∀ m : ℤ, ‖∑' n : ℤ, B m n (x n)‖ ≤ ∑' n : ℤ, ‖B m n‖ * ‖x n‖ := fun m =>
      le_trans (norm_tsum_le_tsum_norm (hrow_norm m))
        ((hrow_norm m).tsum_le_tsum (fun n => (B m n).le_opNorm (x n)) (hrow_maj m))
    have hout_sum : Summable (fun m : ℤ => ‖∑' n : ℤ, B m n (x n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint_le hiter_sum
    refine ⟨fun m => (hrow_norm m).of_norm, hout_sum, ?_⟩
    have hcomm : ∑' m : ℤ, ∑' n : ℤ, ‖B m n‖ * ‖x n‖ = ∑' n : ℤ, ∑' m : ℤ, ‖B m n‖ * ‖x n‖ :=
      Summable.tsum_comm' (f := fun n m => ‖B m n‖ * ‖x n‖)
        (hprod_sum.comp_injective (i := fun p : ℤ × ℤ => (p.2, p.1))
          (fun a b h => by cases a; cases b; cases h; rfl))
        hcol_maj hrow_maj
    calc ∑' m : ℤ, ‖∑' n : ℤ, B m n (x n)‖
        ≤ ∑' m : ℤ, ∑' n : ℤ, ‖B m n‖ * ‖x n‖ := hout_sum.tsum_le_tsum hpoint_le hiter_sum
      _ = ∑' n : ℤ, ∑' m : ℤ, ‖B m n‖ * ‖x n‖ := hcomm
      _ = ∑' n : ℤ, (∑' m : ℤ, ‖B m n‖) * ‖x n‖ := tsum_congr fun n => tsum_mul_right
      _ ≤ ∑' n : ℤ, z * ‖x n‖ := by
          have hsum_col : Summable (fun n : ℤ => (∑' m : ℤ, ‖B m n‖) * ‖x n‖) :=
            Summable.of_nonneg_of_le
              (fun n => mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
              (fun n => mul_le_mul_of_nonneg_right (hcol n).2 (norm_nonneg _))
              (hx.mul_left z)
          exact hsum_col.tsum_le_tsum
            (fun n => mul_le_mul_of_nonneg_right (hcol n).2 (norm_nonneg _))
            (hx.mul_left z)
      _ = z * ∑' n : ℤ, ‖x n‖ := tsum_mul_left

/-- **Counterexample H2-CE (Scalar 3D Dyadic-Box Shell-Sum Obstruction to `H^3 -> A_2`):**
Modeling the dyadic 3D lattice boxes `B_j = {2^j, ..., 2^{j+1}-1}^3` (`|B_j| = 8^j`) with mode
amplitude `a_j = 2^{-19j/4}`, where every mode in `B_j` has `3 * 4^j <= |k|^2 <= 12 * 4^j`:
- The `H^3` squared shell upper bound `8^j * (12 * 4^j)^3 * (2^{-19j/4})^2 = 1728 * 2^{-j/2}`
  is a summable geometric series,
- Yet the `A_2` shell lower bound `8^j * (3 * 4^j) * 2^{-19j/4} = 3 * 2^{j/4}` diverges
  geometrically to `+infty`, witnessing the scalar shell-norm obstruction `H^3 ⊄ A_2` in 3D. -/
theorem h3_does_not_embed_into_a2_3d_dyadic_box_refutation :
    let h3Shell (j : ℕ) : ℝ := (8 : ℝ) ^ j * (12 * (4 : ℝ) ^ j) ^ 3 * ((2 : ℝ) ^ (-(19 : ℝ) * (j : ℝ) / 4)) ^ 2
    let a2Shell (j : ℕ) : ℝ := (8 : ℝ) ^ j * (3 * (4 : ℝ) ^ j) * (2 : ℝ) ^ (-(19 : ℝ) * (j : ℝ) / 4)
    Summable h3Shell ∧
    (∀ M : ℝ, ∃ N : ℕ, M < ∑ j ∈ Finset.range N, a2Shell j) := by
  intro h3Shell a2Shell
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h3_eq : ∀ j : ℕ, h3Shell j = 1728 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
    intro j
    dsimp only [h3Shell]
    have h8 : (8 : ℝ) ^ j = (2 : ℝ) ^ ((3 : ℝ) * j) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
    have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ ((2 : ℝ) * j) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
    have hsq : ((2 : ℝ) ^ (-(19 : ℝ) * (j : ℝ) / 4)) ^ 2 = (2 : ℝ) ^ (-(19 : ℝ) * (j : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2pos.le]; congr 1; push_cast; ring
    have h4cube : (12 * (4 : ℝ) ^ j) ^ 3 = 1728 * (2 : ℝ) ^ ((6 : ℝ) * j) := by
      have h12 : (12 : ℝ) ^ 3 = 1728 := by norm_num
      rw [mul_pow, h12, h4, ← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) * j)) 3, ← Real.rpow_mul h2pos.le]
      congr 2; push_cast; ring
    rw [h8, h4cube, hsq]
    have hpow : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j = (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
      rw [← Real.rpow_natCast _ j, ← Real.rpow_mul h2pos.le]
    rw [hpow]
    calc (2 : ℝ) ^ ((3 : ℝ) * j) * (1728 * (2 : ℝ) ^ ((6 : ℝ) * j)) * (2 : ℝ) ^ (-(19 : ℝ) * j / 2)
        = 1728 * ((2 : ℝ) ^ ((3 : ℝ) * j) * (2 : ℝ) ^ ((6 : ℝ) * j) * (2 : ℝ) ^ (-(19 : ℝ) * j / 2)) := by ring
      _ = 1728 * (2 : ℝ) ^ ((3 : ℝ) * j + (6 : ℝ) * j + -(19 : ℝ) * j / 2) := by
          rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      _ = 1728 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by congr 2; ring
  have ha2_eq : ∀ j : ℕ, a2Shell j = 3 * ((2 : ℝ) ^ ((1 / 4 : ℝ))) ^ j := by
    intro j
    dsimp only [a2Shell]
    have h8 : (8 : ℝ) ^ j = (2 : ℝ) ^ ((3 : ℝ) * j) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
    have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ ((2 : ℝ) * j) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
    have hpow : ((2 : ℝ) ^ ((1 / 4 : ℝ))) ^ j = (2 : ℝ) ^ ((1 / 4 : ℝ) * j) := by
      rw [← Real.rpow_natCast _ j, ← Real.rpow_mul h2pos.le]
    rw [h8, h4, hpow]
    calc (2 : ℝ) ^ ((3 : ℝ) * j) * (3 * (2 : ℝ) ^ ((2 : ℝ) * j)) * (2 : ℝ) ^ (-(19 : ℝ) * j / 4)
        = 3 * ((2 : ℝ) ^ ((3 : ℝ) * j) * (2 : ℝ) ^ ((2 : ℝ) * j) * (2 : ℝ) ^ (-(19 : ℝ) * j / 4)) := by ring
      _ = 3 * (2 : ℝ) ^ ((3 : ℝ) * j + (2 : ℝ) * j + -(19 : ℝ) * j / 4) := by
          rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      _ = 3 * (2 : ℝ) ^ ((1 / 4 : ℝ) * j) := by congr 2; ring
  refine ⟨?_, ?_⟩
  · have hfun : h3Shell = fun j => 1728 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := funext h3_eq
    rw [hfun]
    have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg h2pos.le _) hlt1).mul_left 1728
  · intro M
    have hge1 : ∀ j : ℕ, (3 : ℝ) ≤ a2Shell j := by
      intro j
      rw [ha2_eq j]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 4 : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hpow1 : (1 : ℝ) ≤ ((2 : ℝ) ^ ((1 / 4 : ℝ))) ^ j := one_le_pow₀ h1
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (M / 3)
    refine ⟨N, ?_⟩
    have hsum_ge : (3 : ℝ) * N ≤ ∑ j ∈ Finset.range N, a2Shell j := by
      calc (3 : ℝ) * N = ∑ _j ∈ Finset.range N, (3 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.range N, a2Shell j := Finset.sum_le_sum fun j _ => hge1 j
    linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hN]

/-! ## H3: Fourier Agmon `C_A = sqrt(13)/q`, Gevrey Lifespan Gates, & `A_2` Gluing -/

/-- **Positive Theorem H3a (Cubic Shell Count, Scalar Gevrey Fourth-Power Gates + Abstract Banach
Picard Fixed Point, & Scalar Exponential Multiplier Maxima):**
1. Exact cubic shell identity `(2n + 1)^3 - (2n - 1)^3 = 24 n^2 + 2 <= 26 n^2` for all `n >= 1`,
   and unit-cube constant identity `26 * pi / (2 * pi)^3 = 13 / (2 * pi)^2`.
2. Rational fourth-power lifespan gates + abstract Banach Picard fixed point: if `nu, rho, T > 0`,
   `A_U, C_A >= 0` satisfy `512 * T * A_U^2 <= nu` and `32768 * T * C_A^4 * rho^4 <= nu^3`
   (`32768 = 8 * 8^4`), then `L = sqrt(32 * T / nu) * A_U <= 1/4` and
   `Q * rho = (8 * T / nu^3)^(1/4) * C_A * rho <= 1/8`, yielding self-map cap
   `rho + 2 L rho + 4 Q rho^2 <= 2 rho`, contraction factor `L + 4 Q rho <= 3/4 < 1`, AND for ANY
   complete normed space `X` and map `Φ : X → X` with `‖Φ 0‖ ≤ rho` and
   `∀ u v ∈ closedBall 0 (2 * rho), ‖Φ u - Φ v‖ ≤ (L + Q * (‖u‖ + ‖v‖)) * ‖u - v‖`, `Φ` maps
   `closedBall 0 (2 * rho)` into itself and admits a unique fixed point `uStar ∈ closedBall 0 (2 * rho)`.
3. Scalar exponential multiplier maxima: for every `r >= 0`, `tau > 0`, and `k >= 1`,
   `r^k * exp(-tau * r) <= (k / (Real.exp 1 * tau))^k`. -/
theorem fourier_agmon_gevrey_gates_and_decay_maxima :
    (∀ n : ℕ, 1 ≤ n → (2 * n + 1) ^ 3 - (2 * n - 1) ^ 3 = 24 * n ^ 2 + 2 ∧ 24 * n ^ 2 + 2 ≤ 26 * n ^ 2) ∧
    (26 * Real.pi / (2 * Real.pi) ^ 3 = 13 / (2 * Real.pi) ^ 2) ∧
    (∀ nu AU CA rho T : ℝ, 0 < nu → 0 ≤ AU → 0 ≤ CA → 0 < rho → 0 < T →
      512 * T * AU ^ 2 ≤ nu → 32768 * T * CA ^ 4 * rho ^ 4 ≤ nu ^ 3 →
      let L : ℝ := Real.sqrt (32 * T / nu) * AU
      let Q : ℝ := (8 * T / nu ^ 3) ^ ((1 / 4 : ℝ)) * CA
      L ≤ 1 / 4 ∧ Q * rho ≤ 1 / 8 ∧
      rho + 2 * L * rho + 4 * Q * rho ^ 2 ≤ 2 * rho ∧ L + 4 * Q * rho ≤ 3 / 4 ∧
      (∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (Φ : X → X),
        ‖Φ 0‖ ≤ rho →
        (∀ u ∈ Metric.closedBall (0 : X) (2 * rho), ∀ v ∈ Metric.closedBall (0 : X) (2 * rho),
          ‖Φ u - Φ v‖ ≤ (L + Q * (‖u‖ + ‖v‖)) * ‖u - v‖) →
        Set.MapsTo Φ (Metric.closedBall (0 : X) (2 * rho)) (Metric.closedBall (0 : X) (2 * rho)) ∧
        ∃! uStar : X, uStar ∈ Metric.closedBall (0 : X) (2 * rho) ∧ Φ uStar = uStar)) ∧
    (∀ (k : ℕ) (r tau : ℝ), 1 ≤ k → 0 ≤ r → 0 < tau →
      r ^ k * Real.exp (-(tau * r)) ≤ ((k : ℝ) / (Real.exp 1 * tau)) ^ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    have h1 : (2 * n - 1 : ℕ) + 1 = 2 * n := by omega
    have h2 : (2 * n + 1 : ℕ) = (2 * n - 1) + 2 := by omega
    constructor
    · zify [hn]
      have hge : 1 ≤ (2 * n : ℤ) := by omega
      have hsub : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
      have hle_cube : (2 * n - 1) ^ 3 ≤ (2 * n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      rw [Nat.cast_sub hle_cube]
      push_cast [hsub]
      ring
    · nlinarith
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  · intro nu AU CA rho T hnu hAU hCA hrho hT hLgate hQgate
    dsimp only
    set L : ℝ := Real.sqrt (32 * T / nu) * AU
    set Q : ℝ := (8 * T / nu ^ 3) ^ ((1 / 4 : ℝ)) * CA
    have hL_nn : 0 ≤ L := by dsimp [L]; positivity
    have hL_sq : L ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      dsimp [L]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hnu]
      linarith
    have hL : L ≤ 1 / 4 := by
      have := Real.sqrt_le_sqrt hL_sq
      rwa [Real.sqrt_sq hL_nn, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)] at this
    have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
    have hQr_nn : 0 ≤ Q * rho := mul_nonneg hQ_nn hrho.le
    have hQr_pow4 : (Q * rho) ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := by
      dsimp [Q]
      have hbase_nn : 0 ≤ 8 * T / nu ^ 3 := by positivity
      have hr4 : ((8 * T / nu ^ 3) ^ ((1 / 4 : ℝ))) ^ 4 = 8 * T / nu ^ 3 := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hbase_nn]
        norm_num
      have hexp : ((8 * T / nu ^ 3) ^ ((1 / 4 : ℝ)) * CA * rho) ^ 4 =
          ((8 * T / nu ^ 3) ^ ((1 / 4 : ℝ))) ^ 4 * CA ^ 4 * rho ^ 4 := by ring
      rw [hexp, hr4]
      have hnu3 : 0 < nu ^ 3 := by positivity
      have hdiv : 8 * T / nu ^ 3 * CA ^ 4 * rho ^ 4 = (8 * T * CA ^ 4 * rho ^ 4) / nu ^ 3 := by ring
      rw [hdiv, div_le_iff₀ hnu3]
      linarith
    have hQr : Q * rho ≤ 1 / 8 := by
      by_contra hgt
      push Not at hgt
      have h4 : (1 / 8 : ℝ) ^ 4 < (Q * rho) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hself_num : rho + 2 * L * rho + 4 * Q * rho ^ 2 ≤ 2 * rho := by
      have h1 : 4 * Q * rho ^ 2 = 4 * (Q * rho) * rho := by ring
      rw [h1]; nlinarith
    have hcontr_num : L + 4 * Q * rho ≤ 3 / 4 := by linarith
    refine ⟨hL, hQr, hself_num, hcontr_num, ?_⟩
    intro X _ _ _ Φ hΦ0 hLip
    set s : Set X := Metric.closedBall (0 : X) (2 * rho)
    have h0_mem : (0 : X) ∈ s := by simp [s, hrho.le]
    have hmaps : Set.MapsTo Φ s s := by
      intro u hu
      have hu_norm : ‖u‖ ≤ 2 * rho := by simpa [s, dist_zero_right] using hu
      have hdiff : ‖Φ u - Φ 0‖ ≤ (L + Q * (‖u‖ + ‖(0 : X)‖)) * ‖u - 0‖ := hLip u hu 0 h0_mem
      simp only [norm_zero, add_zero, sub_zero] at hdiff
      have hnorm_u : ‖Φ u‖ ≤ 2 * rho := by
        calc ‖Φ u‖ = ‖(Φ u - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖Φ u - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
          _ ≤ (L + Q * ‖u‖) * ‖u‖ + rho := add_le_add hdiff hΦ0
          _ ≤ (L + Q * (2 * rho)) * (2 * rho) + rho := by
              have h1 : L + Q * ‖u‖ ≤ L + Q * (2 * rho) := by nlinarith
              have h2 : (L + Q * ‖u‖) * ‖u‖ ≤ (L + Q * (2 * rho)) * (2 * rho) :=
                mul_le_mul h1 hu_norm (norm_nonneg u) (by positivity)
              linarith
          _ = rho + 2 * L * rho + 4 * Q * rho ^ 2 := by ring
          _ ≤ 2 * rho := hself_num
      simpa [s, dist_zero_right] using hnorm_u
    refine ⟨hmaps, ?_⟩
    let K : NNReal := ⟨3 / 4, by norm_num⟩
    have hK_lt : K < 1 := by change (3 / 4 : ℝ) < 1; norm_num
    have hlip_s : LipschitzWith K (hmaps.restrict Φ s s) := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      change dist (Φ u.1) (Φ v.1) ≤ (3 / 4 : ℝ) * dist u.1 v.1
      rw [dist_eq_norm, dist_eq_norm]
      have hu_norm : ‖u.1‖ ≤ 2 * rho := by
        have h := u.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hv_norm : ‖v.1‖ ≤ 2 * rho := by
        have h := v.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
      calc ‖Φ u.1 - Φ v.1‖
          ≤ (L + Q * (‖u.1‖ + ‖v.1‖)) * ‖u.1 - v.1‖ := hLip u.1 u.2 v.1 v.2
        _ ≤ (L + 4 * Q * rho) * ‖u.1 - v.1‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            nlinarith
        _ ≤ (3 / 4 : ℝ) * ‖u.1 - v.1‖ :=
            mul_le_mul_of_nonneg_right hcontr_num (norm_nonneg _)
    have hcontr : ContractingWith K (hmaps.restrict Φ s s) := ⟨hK_lt, hlip_s⟩
    obtain ⟨uStar, huStar_mem, huStar_fix, _, _⟩ :=
      hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps h0_mem (edist_ne_top 0 (Φ 0))
    refine ⟨uStar, ⟨huStar_mem, huStar_fix⟩, ?_⟩
    rintro v ⟨hv_mem, hv_fix⟩
    have hv_norm : ‖v‖ ≤ 2 * rho := by simpa [s, dist_zero_right] using hv_mem
    have hu_norm : ‖uStar‖ ≤ 2 * rho := by simpa [s, dist_zero_right] using huStar_mem
    have hle : ‖v - uStar‖ ≤ (3 / 4 : ℝ) * ‖v - uStar‖ := by
      calc ‖v - uStar‖ = ‖Φ v - Φ uStar‖ := by rw [hv_fix, huStar_fix]
        _ ≤ (L + Q * (‖v‖ + ‖uStar‖)) * ‖v - uStar‖ := hLip v hv_mem uStar huStar_mem
        _ ≤ (L + 4 * Q * rho) * ‖v - uStar‖ :=
            mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        _ ≤ (3 / 4 : ℝ) * ‖v - uStar‖ :=
            mul_le_mul_of_nonneg_right hcontr_num (norm_nonneg _)
    have h0 : ‖v - uStar‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro k r tau hk hr htau
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    -- Use `exp(x) >= x + 1` at `x = tau * r / k - 1`, i.e., `tau * r / k <= exp(tau * r / k - 1)`!
    have hexp_ge : tau * r / (k : ℝ) ≤ Real.exp (tau * r / (k : ℝ) - 1) := by
      have h := Real.add_one_le_exp (tau * r / (k : ℝ) - 1)
      linarith
    have hmul_le : r * Real.exp (-(tau * r / (k : ℝ))) ≤ (k : ℝ) / (Real.exp 1 * tau) := by
      have h1 : tau * r / (k : ℝ) * Real.exp (-(tau * r / (k : ℝ))) ≤ (Real.exp 1)⁻¹ := by
        calc tau * r / (k : ℝ) * Real.exp (-(tau * r / (k : ℝ)))
            ≤ Real.exp (tau * r / (k : ℝ) - 1) * Real.exp (-(tau * r / (k : ℝ))) :=
              mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h2 : r * Real.exp (-(tau * r / (k : ℝ))) =
          ((k : ℝ) / tau) * (tau * r / (k : ℝ) * Real.exp (-(tau * r / (k : ℝ)))) := by
        field_simp [hk_pos.ne', htau.ne']
      rw [h2]
      calc ((k : ℝ) / tau) * (tau * r / (k : ℝ) * Real.exp (-(tau * r / (k : ℝ))))
          ≤ ((k : ℝ) / tau) * (Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hk_pos.le htau.le)
        _ = (k : ℝ) / (Real.exp 1 * tau) := by field_simp [(Real.exp_pos 1).ne', htau.ne']
    have hpow := pow_le_pow_left₀ (mul_nonneg hr (Real.exp_pos _).le) hmul_le k
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have harg : (k : ℝ) * -(tau * r / (k : ℝ)) = -(tau * r) := by
      field_simp [hk_pos.ne']
    rwa [harg] at hpow

/-- **Positive Theorem H3b (Scalar Step-Size Identity & Conditional Multi-Slab Trajectory Gluing):**
1. For `nu > 0, q > 0, A_U >= 0, a0 > 0` and uniform slab step `T_A = nu / (8 * A_U + 16 * a0 / q^2)^2`,
   proves `0 < T_A` and the scalar identity `sqrt(T_A / nu) * (4 * A_U + 8 * a0 / q^2) = 1/2`.
   (Deducing a `2 * a0` self-map and `1/2` contraction factor additionally requires supplying a
   local evolution-map Lipschitz estimate that produces the slab solutions below.)
2. **Conditional multi-slab gluing:** Given any `N : ℕ` (`1 ≤ N`), real normed space `X`, and
   supplied local slab trajectories `u : Fin N → ℝ → X` that are each continuous on
   `[k * T_A, (k + 1) * T_A]`, uniformly bounded `‖u k t‖ ≤ 2 * a0` there, and match at every
   interior knot `u k ((k + 1) * T_A) = u (k + 1) ((k + 1) * T_A)`, constructs a glued trajectory
   `U : ℝ → X` continuous on `[0, N * T_A]` that agrees with `u k` on every slab
   `[k * T_A, (k + 1) * T_A]` and satisfies `‖U t‖ ≤ 2 * a0` for all `t ∈ [0, N * T_A]`. -/
theorem a2_local_contraction_gate {nu q AU a0 : ℝ}
    (hnu : 0 < nu) (hq : 0 < q) (hAU : 0 ≤ AU) (ha0 : 0 < a0) :
    let den : ℝ := 8 * AU + 16 * a0 / q ^ 2
    let TA : ℝ := nu / den ^ 2
    0 < TA ∧
    Real.sqrt (TA / nu) * (4 * AU + 8 * a0 / q ^ 2) = 1 / 2 ∧
    (∀ {X : Type*} [SeminormedAddCommGroup X] (N : ℕ), 1 ≤ N →
      ∀ (u : Fin N → ℝ → X),
      (∀ k : Fin N, ContinuousOn (u k) (Set.Icc ((k : ℝ) * TA) (((k : ℕ) + 1 : ℝ) * TA))) →
      (∀ k : Fin N, ∀ t ∈ Set.Icc ((k : ℝ) * TA) (((k : ℕ) + 1 : ℝ) * TA), ‖u k t‖ ≤ 2 * a0) →
      (∀ (k : ℕ) (hk : k + 1 < N),
        u ⟨k, Nat.lt_of_succ_lt hk⟩ (((k : ℝ) + 1) * TA) =
          u ⟨k + 1, hk⟩ (((k : ℝ) + 1) * TA)) →
      ∃ U : ℝ → X,
        ContinuousOn U (Set.Icc 0 ((N : ℝ) * TA)) ∧
        (∀ k : Fin N, ∀ t ∈ Set.Icc ((k : ℝ) * TA) (((k : ℕ) + 1 : ℝ) * TA), U t = u k t) ∧
        (∀ t ∈ Set.Icc 0 ((N : ℝ) * TA), ‖U t‖ ≤ 2 * a0)) := by
  intro den TA
  have hden : 0 < den := by dsimp [den]; positivity
  have hTA : 0 < TA := by dsimp [TA]; positivity
  refine ⟨hTA, ?_, ?_⟩
  · have hdiv : TA / nu = (1 / den) ^ 2 := by
      dsimp [TA]; field_simp [hnu.ne', hden.ne']
    rw [hdiv, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / den)]
    dsimp [den]
    field_simp [hden.ne']
    ring
  · intro X _ N hN u hcont hbd hmatch
    -- Induct on the number of glued slabs `m` (`1 ≤ m ≤ N`).
    have hglue : ∀ m : ℕ, 1 ≤ m → (hmN : m ≤ N) →
        ∃ U : ℝ → X,
          ContinuousOn U (Set.Icc 0 ((m : ℝ) * TA)) ∧
          (∀ (k : ℕ) (hk : k < m),
            ∀ t ∈ Set.Icc ((k : ℝ) * TA) (((k : ℝ) + 1) * TA),
              U t = u ⟨k, Nat.lt_of_lt_of_le hk hmN⟩ t) ∧
          (∀ t ∈ Set.Icc 0 ((m : ℝ) * TA), ‖U t‖ ≤ 2 * a0) := by
      intro m hm hmN
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          refine ⟨u ⟨0, hmN⟩, ?_, ?_, ?_⟩
          · simpa using hcont ⟨0, hmN⟩
          · intro k hk t ht
            have hk0 : k = 0 := by omega
            subst hk0; rfl
          · intro t ht
            exact hbd ⟨0, hmN⟩ t (by simpa using ht)
        · have hm1 : 1 ≤ m := by omega
          have hm_le : m ≤ N := Nat.le_of_succ_le hmN
          obtain ⟨Uprev, hUprev_cont, hUprev_eq, hUprev_bd⟩ := ih hm1 hm_le
          classical
          let U : ℝ → X := fun t => if t ≤ (m : ℝ) * TA then Uprev t else u ⟨m, hmN⟩ t
          have hknot : Uprev ((m : ℝ) * TA) = u ⟨m, hmN⟩ ((m : ℝ) * TA) := by
            have hm1_lt : m - 1 < m := by omega
            have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              have : m - 1 + 1 = m := by omega
              exact_mod_cast this
            have ht_in : (m : ℝ) * TA ∈ Set.Icc (((m - 1 : ℕ) : ℝ) * TA) ((((m - 1 : ℕ) : ℝ) + 1) * TA) := by
              rw [hm_cast]
              exact ⟨by nlinarith [hTA], le_refl _⟩
            have h1 := hUprev_eq (m - 1) hm1_lt ((m : ℝ) * TA) ht_in
            have h2 := hmatch (m - 1) (by omega)
            rw [hm_cast] at h2
            have hfin1 : (⟨m - 1, Nat.lt_of_lt_of_le hm1_lt hm_le⟩ : Fin N) =
                ⟨m - 1, Nat.lt_of_succ_lt (by omega : m - 1 + 1 < N)⟩ := rfl
            have hfin2 : (⟨m - 1 + 1, by omega⟩ : Fin N) = ⟨m, hmN⟩ := by
              ext; dsimp; omega
            rw [h1, hfin1, h2, hfin2]
          have hU_on_left : Set.EqOn U Uprev (Set.Icc 0 ((m : ℝ) * TA)) := by
            intro t ht
            simp [U, ht.2]
          have hU_on_right : Set.EqOn U (u ⟨m, hmN⟩) (Set.Icc ((m : ℝ) * TA) (((m : ℝ) + 1) * TA)) := by
            intro t ht
            by_cases hle : t ≤ (m : ℝ) * TA
            · have heq : t = (m : ℝ) * TA := le_antisymm hle ht.1
              simp [U, heq, hknot]
            · simp [U, hle]
          have hcm : ContinuousOn (u ⟨m, hmN⟩) (Set.Icc ((m : ℝ) * TA) (((m : ℝ) + 1) * TA)) := by
            simpa using hcont ⟨m, hmN⟩
          have hunion : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) * TA) =
              Set.Icc (0 : ℝ) ((m : ℝ) * TA) ∪ Set.Icc ((m : ℝ) * TA) (((m : ℝ) + 1) * TA) := by
            ext t
            push_cast
            constructor
            · intro ht
              by_cases hle : t ≤ (m : ℝ) * TA
              · exact Or.inl ⟨ht.1, hle⟩
              · exact Or.inr ⟨le_of_not_ge hle, ht.2⟩
            · rintro (ht | ht)
              · exact ⟨ht.1, le_trans ht.2 (by nlinarith [hTA])⟩
              · exact ⟨le_trans (by positivity) ht.1, ht.2⟩
          refine ⟨U, ?_, ?_, ?_⟩
          · rw [hunion]
            exact ContinuousOn.union_of_isClosed
              (hUprev_cont.congr hU_on_left)
              (hcm.congr hU_on_right)
              isClosed_Icc isClosed_Icc
          · intro k hk t ht
            by_cases hkm : k < m
            · have ht_le : t ≤ (m : ℝ) * TA := by
                have hk1 : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkm
                exact le_trans ht.2 (mul_le_mul_of_nonneg_right hk1 hTA.le)
              simp only [U, ht_le, ↓reduceIte]
              exact hUprev_eq k hkm t ht
            · have hkeq : k = m := by omega
              subst hkeq
              exact hU_on_right ht
          · intro t ht
            rw [hunion] at ht
            rcases ht with ht | ht
            · rw [hU_on_left ht]; exact hUprev_bd t ht
            · rw [hU_on_right ht]; exact hbd ⟨m, hmN⟩ t (by simpa using ht)
    obtain ⟨U, hUc, hUeq, hUbd⟩ := hglue N hN le_rfl
    exact ⟨U, hUc, fun k t ht => hUeq k.1 k.2 t (by simpa using ht), hUbd⟩

/-! ## H4: Tame Finite-Support Metric Basin Bounds, `e_p >= 0` Schur, & Counterexamples -/

/-- **Positive Theorem H4a (Tame Finite-Support Metric Forward Basin Invariance & Exponential Decay):**
Given `1 <= M`, `nu > 0, delta > 0, q > 0, C_V > 0`, `theta ∈ (0, 1)`, and a differentiable
Lyapunov energy `V : ℝ → ℝ` satisfying `V t >= 0`, `V' t <= -2 * nu * delta * y t ^ 2 + 2 * C_V * sqrt(V t) * y t ^ 2`,
and Poincare coercivity `q^2 * V t <= M * y t ^ 2`:
1. Without assuming any upfront energy threshold on `V 0`, any initial `H^1` perturbation of norm
   `z0 < r_theta := theta * nu * delta / (sqrt(M) * C_V)` with `V 0 <= M * z0^2` implies
   `Real.sqrt (V 0) < theta * nu * delta / C_V` and `V 0 < (theta * nu * delta / C_V)^2`.
2. Whenever `V 0 < (theta * nu * delta / C_V)^2` (in particular via clause 1), forward basin invariance
   `Real.sqrt (V t) < theta * nu * delta / C_V` holds automatically for ALL `t >= 0` (proved via a
   first-exit-time bootstrap, with no assumed global trapping hypothesis), together with exact
   exponential decay `V t <= V 0 * exp(-2 * gamma * t)` (`gamma = nu * delta * (1 - theta) * q^2 / M`). -/
theorem tame_metric_basin_radius_and_decay
    {M nu delta q CV theta : ℝ}
    (h1M : 1 ≤ M)
    (hnu : 0 < nu) (hdelta : 0 < delta) (hq : 0 < q) (hCV : 0 < CV)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    {V y : ℝ → ℝ}
    (hV_nn : ∀ t, 0 ≤ V t)
    (hV_deriv : ∀ t, HasDerivAt V (deriv V t) t)
    (hdiss : ∀ t, deriv V t ≤ -2 * nu * delta * y t ^ 2 + 2 * CV * Real.sqrt (V t) * y t ^ 2)
    (hpoinc : ∀ t, q ^ 2 * V t ≤ M * y t ^ 2) :
    let gamma : ℝ := nu * delta * (1 - theta) * q ^ 2 / M
    let rTheta : ℝ := theta * nu * delta / (Real.sqrt M * CV)
    0 < gamma ∧ 0 < rTheta ∧
    (∀ z0 : ℝ, 0 ≤ z0 → z0 < rTheta → V 0 ≤ M * z0 ^ 2 →
      Real.sqrt (V 0) < theta * nu * delta / CV ∧ V 0 < (theta * nu * delta / CV) ^ 2) ∧
    (V 0 < (theta * nu * delta / CV) ^ 2 →
      ∀ t : ℝ, 0 ≤ t →
        Real.sqrt (V t) < theta * nu * delta / CV ∧ V t ≤ V 0 * Real.exp (-2 * gamma * t)) := by
  intro gamma rTheta
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) h1M
  have hR_pos : 0 < theta * nu * delta / CV := by positivity
  have hgamma_pos : 0 < gamma := by
    have h1t : 0 < 1 - theta := by linarith
    dsimp [gamma]
    exact div_pos (mul_pos (mul_pos (mul_pos hnu hdelta) h1t) (sq_pos_of_pos hq)) hM_pos
  have hrTheta_pos : 0 < rTheta := by dsimp [rTheta]; positivity
  -- Helper: on any `[0, T]` where `Real.sqrt (V s) <= R`, `V s <= V 0 * exp(-2 * gamma * s)`.
  have hdecay_on : ∀ T : ℝ, 0 ≤ T →
      (∀ s ∈ Set.Icc 0 T, Real.sqrt (V s) ≤ theta * nu * delta / CV) →
      ∀ s ∈ Set.Icc 0 T, V s ≤ V 0 * Real.exp (-2 * gamma * s) := by
    intro T _ htrap_T s hs
    let g : ℝ → ℝ := fun u => Real.exp (2 * gamma * u) * V u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g
        (Real.exp (2 * gamma * u) * (2 * gamma * V u + deriv V u)) u := by
      intro u
      have he : HasDerivAt (fun r => Real.exp (2 * gamma * r)) (2 * gamma * Real.exp (2 * gamma * u)) u := by
        have hlin : HasDerivAt (fun r => 2 * gamma * r) (2 * gamma) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * gamma)
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2 * gamma * u)).comp u hlin
      have hp := he.mul (hV_deriv u)
      have harg : 2 * gamma * Real.exp (2 * gamma * u) * V u + Real.exp (2 * gamma * u) * deriv V u =
          Real.exp (2 * gamma * u) * (2 * gamma * V u + deriv V u) := by ring
      rwa [harg] at hp
    have hg_anti : ∀ u ∈ Set.Icc 0 T, deriv g u ≤ 0 := by
      intro u hu
      rw [(hg_deriv u).deriv]
      have hsq_le : CV * Real.sqrt (V u) ≤ theta * nu * delta :=
        (le_div_iff₀' hCV).mp (htrap_T u hu)
      have hy2_nn : 0 ≤ y u ^ 2 := sq_nonneg _
      have hd1 : deriv V u ≤ -2 * nu * delta * (1 - theta) * y u ^ 2 := by
        have h2 := hdiss u
        have h3 : CV * Real.sqrt (V u) * y u ^ 2 ≤ theta * nu * delta * y u ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le hy2_nn
        linarith
      have hpoinc_div : (q ^ 2 / M) * V u ≤ y u ^ 2 := by
        rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hM_pos]
        linarith [hpoinc u]
      have hd2 : 2 * gamma * V u + deriv V u ≤ 0 := by
        have h1t : 0 < 1 - theta := by linarith
        have hpos_coeff : 0 < 2 * nu * delta * (1 - theta) :=
          mul_pos (mul_pos (mul_pos (by norm_num) hnu) hdelta) h1t
        have h4 : 2 * nu * delta * (1 - theta) * ((q ^ 2 / M) * V u) ≤
            2 * nu * delta * (1 - theta) * y u ^ 2 :=
          mul_le_mul_of_nonneg_left hpoinc_div hpos_coeff.le
        have h5 : 2 * gamma * V u = 2 * nu * delta * (1 - theta) * ((q ^ 2 / M) * V u) := by
          dsimp [gamma]; ring
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hd2
    have hgs_le : g s ≤ g 0 := by
      have hdiff : DifferentiableOn ℝ g (Set.Icc 0 s) :=
        fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
      have hcont : ContinuousOn g (Set.Icc 0 s) := hdiff.continuousOn
      by_cases hs0 : s = 0
      · subst hs0; exact le_rfl
      · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        obtain ⟨c, hc, hmvt⟩ := exists_deriv_eq_slope g hspos hcont
          (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
        have hle0 := hg_anti c ⟨hc.1.le, le_trans hc.2.le hs.2⟩
        have hslope : (g s - g 0) / (s - 0) ≤ 0 := hmvt ▸ hle0
        have hsub : g s - g 0 ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hslope (by linarith : 0 ≤ s - 0)
          rwa [div_mul_cancel₀ _ (by linarith : s - 0 ≠ 0)] at this
        linarith
    have hg0 : g 0 = V 0 := by simp [g]
    rw [hg0] at hgs_le
    dsimp only [g] at hgs_le
    have hmul := mul_le_mul_of_nonneg_left hgs_le (Real.exp_pos (-2 * gamma * s)).le
    have hcancel : Real.exp (-2 * gamma * s) * (Real.exp (2 * gamma * s) * V s) = V s := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hcancel, mul_comm] at hmul
    exact hmul
  refine ⟨hgamma_pos, hrTheta_pos, ?_, ?_⟩
  · intro z0 hz0 hlt hV0
    have hsqrt : Real.sqrt (V 0) ≤ Real.sqrt M * z0 := by
      calc Real.sqrt (V 0) ≤ Real.sqrt (M * z0 ^ 2) := Real.sqrt_le_sqrt hV0
        _ = Real.sqrt M * Real.sqrt (z0 ^ 2) := Real.sqrt_mul hM_pos.le _
        _ = Real.sqrt M * z0 := by rw [Real.sqrt_sq hz0]
    have hmul : Real.sqrt M * rTheta = theta * nu * delta / CV := by
      dsimp [rTheta]
      have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hsM, hCV.ne']
    have hlt_mul : Real.sqrt M * z0 < Real.sqrt M * rTheta :=
      mul_lt_mul_of_pos_left hlt (Real.sqrt_pos.mpr hM_pos)
    have hsqrt_lt : Real.sqrt (V 0) < theta * nu * delta / CV := by linarith
    refine ⟨hsqrt_lt, ?_⟩
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (V 0)]) hsqrt_lt
    rwa [Real.sq_sqrt (hV_nn 0)] at hsq
  · intro hV0_lt
    -- First-exit-time bootstrap: `V t < (theta * nu * delta / CV)^2` for all `t >= 0`.
    have htrap_all : ∀ t : ℝ, 0 ≤ t → V t < (theta * nu * delta / CV) ^ 2 := by
      intro t ht
      by_contra hge
      push Not at hge
      set R2 : ℝ := (theta * nu * delta / CV) ^ 2
      set S : Set ℝ := {s ∈ Set.Icc 0 t | R2 ≤ V s}
      have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun u => (hV_deriv u).continuousAt
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le continuous_const hV_cont)
      have hS_nonempty : S.Nonempty := ⟨t, ⟨⟨ht, le_refl t⟩, hge⟩⟩
      have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
      set tStar : ℝ := sInf S
      have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
      have htStar_nn : 0 ≤ tStar := htStar_mem.1.1
      have htrap_star : ∀ s ∈ Set.Icc 0 tStar, Real.sqrt (V s) ≤ theta * nu * delta / CV := by
        intro s hs
        have hVs_le : V s ≤ R2 := by
          by_cases hlt : s < tStar
          · by_contra hgt
            push Not at hgt
            have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2 htStar_mem.1.2⟩, hgt.le⟩
            exact not_lt.mpr (csInf_le hS_bdd hsS) hlt
          · have heq : s = tStar := le_antisymm hs.2 (not_lt.mp hlt)
            by_cases ht0' : tStar = 0
            · rw [heq, ht0']; exact hV0_lt.le
            · have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_nn (Ne.symm ht0')
              have hlt_left : ∀ u ∈ Set.Ico 0 tStar, V u ≤ R2 := by
                intro u hu
                by_contra hgt
                push Not at hgt
                have huS : u ∈ S := ⟨⟨hu.1, le_trans hu.2.le htStar_mem.1.2⟩, hgt.le⟩
                exact not_lt.mpr (csInf_le hS_bdd huS) hu.2
              have hseq_tendsto : Filter.Tendsto (fun n : ℕ => tStar - tStar / ((n : ℝ) + 2))
                  Filter.atTop (nhds tStar) := by
                have hdiv : Filter.Tendsto (fun n : ℕ => tStar / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
                  simpa [Function.comp_def, Nat.cast_add] using
                    (tendsto_const_div_atTop_nhds_zero_nat tStar).comp (Filter.tendsto_add_atTop_nat 2)
                simpa using tendsto_const_nhds.sub hdiv
              have hV_tendsto : Filter.Tendsto (fun n : ℕ => V (tStar - tStar / ((n : ℝ) + 2)))
                  Filter.atTop (nhds (V tStar)) := (hV_cont.tendsto tStar).comp hseq_tendsto
              have hle_seq : ∀ n : ℕ, V (tStar - tStar / ((n : ℝ) + 2)) ≤ R2 := by
                intro n
                have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                have hdiv_pos : 0 < tStar / ((n : ℝ) + 2) := div_pos htStar_pos (by linarith)
                have hdiv_le : tStar / ((n : ℝ) + 2) ≤ tStar := by
                  rw [div_le_iff₀ (by linarith)]; nlinarith
                exact hlt_left _ ⟨by linarith, by linarith⟩
              rw [heq]
              exact le_of_tendsto hV_tendsto (Filter.Eventually.of_forall hle_seq)
        calc Real.sqrt (V s) ≤ Real.sqrt R2 := Real.sqrt_le_sqrt hVs_le
          _ = theta * nu * delta / CV := Real.sqrt_sq hR_pos.le
      have hV_star_le : V tStar ≤ V 0 * Real.exp (-2 * gamma * tStar) :=
        hdecay_on tStar htStar_nn htrap_star tStar ⟨htStar_nn, le_refl tStar⟩
      have hexp_le1 : Real.exp (-2 * gamma * tStar) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hV_star_le0 : V tStar ≤ V 0 := by
        calc V tStar ≤ V 0 * Real.exp (-2 * gamma * tStar) := hV_star_le
          _ ≤ V 0 * 1 := mul_le_mul_of_nonneg_left hexp_le1 (hV_nn 0)
          _ = V 0 := mul_one _
      have hV_star_ge : R2 ≤ V tStar := htStar_mem.2
      linarith
    intro t ht
    have hlt : V t < (theta * nu * delta / CV) ^ 2 := htrap_all t ht
    have hsqrt_lt : Real.sqrt (V t) < theta * nu * delta / CV := by
      rw [← Real.sqrt_sq hR_pos.le]
      exact Real.sqrt_lt_sqrt (hV_nn t) hlt
    have htrap_t : ∀ s ∈ Set.Icc 0 t, Real.sqrt (V s) ≤ theta * nu * delta / CV := by
      intro s hs
      have hs_lt := htrap_all s hs.1
      calc Real.sqrt (V s) ≤ Real.sqrt ((theta * nu * delta / CV) ^ 2) := Real.sqrt_le_sqrt hs_lt.le
        _ = theta * nu * delta / CV := Real.sqrt_sq hR_pos.le
    exact ⟨hsqrt_lt, hdecay_on t ht htrap_t t ⟨ht, le_refl t⟩⟩

/-- **Positive & Refutation H4b (Metric-Aware Schur Block Soundness Requires `e_p >= 0`):**
1. For scalar `e_p >= 0`, `h > 0`, and off-diagonal `b`, the Schur PSD condition `b^2 <= e_p^2 * h`
   certifies `|b| / sqrt(h) <= e_p`.
2. Without the side condition `e_p >= 0`, `e_p = -1, h = 1, b = 1` satisfies `b^2 <= e_p^2 * h`
   (`1 <= 1`) while `|b| / sqrt(h) = 1 > -1 = e_p`, falsely shrinking the metric constant `C_V`. -/
theorem metric_schur_requires_nonneg_ep :
    (∀ ep h b : ℝ, 0 ≤ ep → 0 < h → b ^ 2 ≤ ep ^ 2 * h → |b| / Real.sqrt h ≤ ep) ∧
    ((1 : ℝ) ^ 2 ≤ (-1 : ℝ) ^ 2 * 1 ∧ (-1 : ℝ) < |(1 : ℝ)| / Real.sqrt 1) := by
  refine ⟨?_, by norm_num⟩
  intro ep h b hep hh hschur
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hh)]
  have h1 : |b| ^ 2 ≤ (ep * Real.sqrt h) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hh.le]; exact hschur
  nlinarith [abs_nonneg b, mul_nonneg hep (Real.sqrt_nonneg h)]

/-- **Counterexample H4-CE1 (Tail Positivity Alone Does Not Imply Diagonal-Metric Feasibility):**
The `2x2` Hurwitz matrix `J = [[1, 2], [-2, -3]]` has characteristic polynomial `(λ + 1)^2`
(all eigenvalues `-1 < 0`) and diagonal tail entry `-3 < 0`, yet for EVERY diagonal weight
`P = diag(p, 1)` with `p > 0`, the `(1, 1)` entry of `-(P J + J^T P) / 2` is `-p < 0`! -/
theorem hurwitz_tail_positive_diagonal_metric_refutation :
    (∀ lam : ℝ, (lam - 1) * (lam + 3) + 4 = (lam + 1) ^ 2) ∧
    (∀ p : ℝ, 0 < p → -((p * 1 + 1 * p) / 2) < 0) := by
  refine ⟨fun lam => by ring, fun p hp => by linarith⟩

/-- **Counterexample H4-CE2 (Exact Nonconstant Periodic Circular Orbit of the 3D Quadratic Hopf ODE):**
For `eps, omega, a, b > 0`, the quadratic system `x' = -eps*x - omega*y + a*x*z`,
`y' = omega*x - eps*y + a*y*z`, `z' = -z + b*(x^2 + y^2)` admits the exact constant-radius
nonconstant periodic orbit `x(t) = r cos(omega t), y(t) = r sin(omega t), z(t) = eps / a` with
radius `r = sqrt(eps / (a * b)) > 0` and positive period `T_per = 2 * pi / omega > 0`
(`x(0) ≠ x(pi / omega)` and `x(t + T_per) = x(t), y(t + T_per) = y(t)` for all `t`). -/
theorem exact_quadratic_hopf_periodic_orbit
    {eps omega a b : ℝ} (heps : 0 < eps) (homega : 0 < omega) (ha : 0 < a) (hb : 0 < b) :
    let r : ℝ := Real.sqrt (eps / (a * b))
    let Tper : ℝ := 2 * Real.pi / omega
    let x (t : ℝ) : ℝ := r * Real.cos (omega * t)
    let y (t : ℝ) : ℝ := r * Real.sin (omega * t)
    let z : ℝ := eps / a
    0 < r ∧ 0 < Tper ∧ x 0 ≠ x (Real.pi / omega) ∧
    (∀ t : ℝ,
      x (t + Tper) = x t ∧ y (t + Tper) = y t ∧
      x t ^ 2 + y t ^ 2 = eps / (a * b) ∧
      HasDerivAt x (-eps * x t - omega * y t + a * x t * z) t ∧
      HasDerivAt y (omega * x t - eps * y t + a * y t * z) t ∧
      (-z + b * (x t ^ 2 + y t ^ 2) = 0)) := by
  intro r Tper x y z
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hT_pos : 0 < Tper := by dsimp [Tper]; positivity
  refine ⟨hr_pos, hT_pos, ?_, ?_⟩
  · dsimp only [x]
    have hmul : omega * (Real.pi / omega) = Real.pi := mul_div_cancel₀ Real.pi homega.ne'
    rw [mul_zero, Real.cos_zero, hmul, Real.cos_pi]
    linarith
  · intro t
    have hshift : omega * (t + Tper) = omega * t + 2 * Real.pi := by
      dsimp [Tper]; field_simp [homega.ne']
    have hx_per : x (t + Tper) = x t := by
      dsimp only [x]; rw [hshift, Real.cos_add_two_pi]
    have hy_per : y (t + Tper) = y t := by
      dsimp only [y]; rw [hshift, Real.sin_add_two_pi]
    have hlin : HasDerivAt (fun s => omega * s) omega t := by
      simpa using (hasDerivAt_id t).const_mul omega
    have hx : HasDerivAt x (r * (-Real.sin (omega * t) * omega)) t := by
      simpa [x, Function.comp_def] using ((Real.hasDerivAt_cos (omega * t)).comp t hlin).const_mul r
    have hy : HasDerivAt y (r * (Real.cos (omega * t) * omega)) t := by
      simpa [y, Function.comp_def] using ((Real.hasDerivAt_sin (omega * t)).comp t hlin).const_mul r
    have hax : a * x t * z = eps * x t := by dsimp [z]; field_simp [ha.ne']
    have hay : a * y t * z = eps * y t := by dsimp [z]; field_simp [ha.ne']
    have htrig : x t ^ 2 + y t ^ 2 = eps / (a * b) := by
      dsimp only [x, y, r]
      have hsc := Real.cos_sq_add_sin_sq (omega * t)
      have hsq : (Real.sqrt (eps / (a * b))) ^ 2 = eps / (a * b) := Real.sq_sqrt (by positivity)
      calc (Real.sqrt (eps / (a * b)) * Real.cos (omega * t)) ^ 2 +
            (Real.sqrt (eps / (a * b)) * Real.sin (omega * t)) ^ 2
          = (Real.sqrt (eps / (a * b))) ^ 2 * (Real.cos (omega * t) ^ 2 + Real.sin (omega * t) ^ 2) := by ring
        _ = eps / (a * b) := by rw [hsq, hsc, mul_one]
    refine ⟨hx_per, hy_per, htrig, ?_, ?_, ?_⟩
    · convert hx using 1; rw [hax]; dsimp [x, y]; ring
    · convert hy using 1; rw [hay]; dsimp [x, y]; ring
    · rw [htrig]; dsimp [z]; field_simp [ha.ne', hb.ne']; ring

/-! ## H5: `O_24` Generator Refutation, Corrected `K = 5` Multiplicities, & Hadamard Schur Gap -/

/-- **Exact Audit H5a (`O_24` `d_supplied` Refutation, Corrected `K = 5` Multiplicities & Sums, & Temporal Trace Bound):**
1. The unshifted supplied reflection `d_supplied(x, y, z) = (1/4 + y, 3/4 + x, 1/2 - z)` does NOT
   preserve the equal-ABC field `(sin(2πz)+cos(2πy), sin(2πx)+cos(2πz), sin(2πy)+cos(2πx))` at `(0, 0, 0)`:
   `F(d_supplied(0)) = (0, 0, -1)` whereas `(F_1(0), F_0(0), -F_2(0)) = (1, 1, -1)`.
2. Corrected `K = 5` `O_24` irrep multiplicities `(39, 45, 88, 131, 125)` satisfy
   `1*39 + 1*45 + 2*88 + 3*131 + 3*125 = 1028` (refuting the stale sum `1018`),
   `∑ m_i^2 = 44076`, and `∑ m_i^3 = 5033132`.
3. Discrete temporal trace comparison: for every `a > 0, omega > 0`, every finite symmetric
   partial sum `∑_{|m| ≤ N} (a^2 + (2π m ω)^2)^{-1}` is bounded above by `a^{-2} + (2 ω a)^{-1}`,
   yielding summability over `ℤ` and the infinite trace bound
   `∑' m : ℤ, (a^2 + (2π m ω)^2)^{-1} ≤ a^{-2} + (2 ω a)^{-1}`. -/
theorem o24_d_supplied_refutation_k5_counts_and_trace_bound :
    (let fABC (x y z : ℝ) : ℝ × ℝ × ℝ :=
      (Real.sin (2 * Real.pi * z) + Real.cos (2 * Real.pi * y),
       Real.sin (2 * Real.pi * x) + Real.cos (2 * Real.pi * z),
       Real.sin (2 * Real.pi * y) + Real.cos (2 * Real.pi * x))
     fABC (1 / 4) (3 / 4) (1 / 2) ≠ ((fABC 0 0 0).2.1, (fABC 0 0 0).1, -(fABC 0 0 0).2.2)) ∧
    (1 * 39 + 1 * 45 + 2 * 88 + 3 * 131 + 3 * 125 = 1028 ∧
     1 * 36 + 1 * 46 + 2 * 84 + 3 * 131 + 3 * 125 = 1018 ∧
     (1028 : ℕ) ≠ 1018 ∧
     39 ^ 2 + 45 ^ 2 + 88 ^ 2 + 131 ^ 2 + 125 ^ 2 = 44076 ∧
     39 ^ 3 + 45 ^ 3 + 88 ^ 3 + 131 ^ 3 + 125 ^ 3 = 5033132) ∧
    (∀ a omega : ℝ, 0 < a → 0 < omega →
      (∀ N : ℕ,
        (1 / a ^ 2) + 2 * ∑ m ∈ Finset.Icc 1 N, (1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2)) ≤
        1 / a ^ 2 + 1 / (2 * omega * a)) ∧
      Summable (fun m : ℤ => 1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2)) ∧
      (∑' m : ℤ, 1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2)) ≤
        1 / a ^ 2 + 1 / (2 * omega * a)) := by
  refine ⟨?_, by norm_num, ?_⟩
  · dsimp only
    intro h
    have h1 := congrArg Prod.fst h
    have hsin : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
      have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      rw [this, Real.sin_pi]
    have hcos : Real.cos (2 * Real.pi * (3 / 4 : ℝ)) = 0 := by
      have : 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [hsin, hcos] at h1
    simp at h1
  · intro a omega ha homega
    have hc : 0 < 2 * Real.pi * omega := by positivity
    -- Bound each term `m >= 1` by the arctan telescoping difference `(1 / (2*pi*omega*a)) * (arctan(c*m/a) - arctan(c*(m-1)/a))`!
    have hterm : ∀ m : ℕ, 1 ≤ m →
        1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2) ≤
        (1 / (2 * Real.pi * omega * a)) *
          (Real.arctan (2 * Real.pi * omega * (m : ℝ) / a) -
           Real.arctan (2 * Real.pi * omega * ((m - 1 : ℕ) : ℝ) / a)) := by
      intro m hm
      set g : ℝ → ℝ := fun t => (1 / (2 * Real.pi * omega * a)) * Real.arctan (2 * Real.pi * omega * t / a)
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 / (a ^ 2 + (2 * Real.pi * omega * t) ^ 2)) t := by
        intro t
        have hlin : HasDerivAt (fun s => 2 * Real.pi * omega * s / a) (2 * Real.pi * omega / a) t := by
          simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul (2 * Real.pi * omega)).div_const a
        have hat := (Real.hasDerivAt_arctan (2 * Real.pi * omega * t / a)).comp t hlin
        have hmul := hat.const_mul (1 / (2 * Real.pi * omega * a))
        have hden : a ^ 2 + (2 * Real.pi * omega * t) ^ 2 ≠ 0 := by positivity
        have harg : 1 / (2 * Real.pi * omega * a) * (1 / (1 + (2 * Real.pi * omega * t / a) ^ 2) * (2 * Real.pi * omega / a)) =
            1 / (a ^ 2 + (2 * Real.pi * omega * t) ^ 2) := by
          field_simp [ha.ne', hc.ne', hden]
        have hmul' : HasDerivAt g (1 / (2 * Real.pi * omega * a) * (1 / (1 + (2 * Real.pi * omega * t / a) ^ 2) * (2 * Real.pi * omega / a))) t :=
          hmul
        rwa [harg] at hmul'
      have hlt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.sub_lt (by omega) Nat.zero_lt_one
      have hcont : ContinuousOn g (Set.Icc ((m - 1 : ℕ) : ℝ) (m : ℝ)) :=
        fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope g hlt hcont
        (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      have hdiff1 : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
        linarith
      rw [hdiff1, div_one, (hg_deriv ξ).deriv] at hmvt
      have hξ_nn : 0 ≤ ξ := le_trans (Nat.cast_nonneg _) hξ.1.le
      have hξ_le : ξ ≤ (m : ℝ) := hξ.2.le
      have hsq_le : (2 * Real.pi * omega * ξ) ^ 2 ≤ (2 * Real.pi * (m : ℝ) * omega) ^ 2 := by
        have : 2 * Real.pi * omega * ξ ≤ 2 * Real.pi * omega * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hξ_le hc.le
        have h1 : (2 * Real.pi * omega * ξ) ^ 2 ≤ (2 * Real.pi * omega * (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) this 2
        linarith [show (2 * Real.pi * (m : ℝ) * omega) ^ 2 = (2 * Real.pi * omega * (m : ℝ)) ^ 2 by ring]
      have hle_slope : 1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2) ≤
          1 / (a ^ 2 + (2 * Real.pi * omega * ξ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [hmvt] at hle_slope
      dsimp only [g] at hle_slope
      linarith
    have hfinite : ∀ N : ℕ,
        (1 / a ^ 2) + 2 * ∑ m ∈ Finset.Icc 1 N, (1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2)) ≤
        1 / a ^ 2 + 1 / (2 * omega * a) := by
      intro N
      have hsum_le : ∑ m ∈ Finset.Icc 1 N, (1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2)) ≤
          (1 / (2 * Real.pi * omega * a)) * Real.arctan (2 * Real.pi * omega * (N : ℝ) / a) := by
        calc ∑ m ∈ Finset.Icc 1 N, (1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2))
            ≤ ∑ m ∈ Finset.Icc 1 N, (1 / (2 * Real.pi * omega * a)) *
                (Real.arctan (2 * Real.pi * omega * (m : ℝ) / a) -
                 Real.arctan (2 * Real.pi * omega * ((m - 1 : ℕ) : ℝ) / a)) :=
              Finset.sum_le_sum fun m hm => hterm m (Finset.mem_Icc.mp hm).1
          _ = (1 / (2 * Real.pi * omega * a)) *
                ∑ m ∈ Finset.Icc 1 N,
                  (Real.arctan (2 * Real.pi * omega * (m : ℝ) / a) -
                   Real.arctan (2 * Real.pi * omega * ((m - 1 : ℕ) : ℝ) / a)) := by
              rw [← Finset.mul_sum]
          _ = (1 / (2 * Real.pi * omega * a)) * Real.arctan (2 * Real.pi * omega * (N : ℝ) / a) := by
              congr 1
              induction N with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
                simp
      have harctan : Real.arctan (2 * Real.pi * omega * (N : ℝ) / a) ≤ Real.pi / 2 :=
        (Real.arctan_lt_pi_div_two _).le
      have h2 : 2 * ((1 / (2 * Real.pi * omega * a)) * (Real.pi / 2)) = 1 / (2 * omega * a) := by
        field_simp [Real.pi_ne_zero, homega.ne', ha.ne']
      have h3 : (1 / (2 * Real.pi * omega * a)) * Real.arctan (2 * Real.pi * omega * (N : ℝ) / a) ≤
          (1 / (2 * Real.pi * omega * a)) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harctan (by positivity)
      linarith
    set f : ℤ → ℝ := fun m => 1 / (a ^ 2 + (2 * Real.pi * (m : ℝ) * omega) ^ 2)
    have hf_nn : ∀ m : ℤ, 0 ≤ f m := fun m => by dsimp [f]; positivity
    have hf_even : ∀ m : ℤ, f (-m) = f m := fun m => by
      dsimp [f]; push_cast; ring_nf
    have hsym_sum : ∀ N : ℕ,
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m =
          (1 / a ^ 2) + 2 * ∑ k ∈ Finset.Icc 1 N, f (k : ℤ) := by
      intro N
      induction N with
      | zero =>
        simp [f]
      | succ k ih =>
        have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
            insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot1 : -((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        have hnot2 : ((k + 1 : ℕ) : ℤ) ∉ insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih, hf_even,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        ring
    have hfin_le : ∀ s : Finset ℤ, ∑ m ∈ s, f m ≤ 1 / a ^ 2 + 1 / (2 * omega * a) := by
      intro s
      let N : ℕ := s.sup Int.natAbs
      have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        intro m hm
        have hle : m.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hm
        rw [Finset.mem_Icc]
        omega
      calc ∑ m ∈ s, f m
          ≤ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hf_nn m
        _ = (1 / a ^ 2) + 2 * ∑ k ∈ Finset.Icc 1 N, f (k : ℤ) := hsym_sum N
        _ ≤ 1 / a ^ 2 + 1 / (2 * omega * a) := by simpa [f] using hfinite N
    have hf_sum : Summable f := summable_of_sum_le (c := 1 / a ^ 2 + 1 / (2 * omega * a)) hf_nn hfin_le
    refine ⟨hfinite, hf_sum, le_of_tendsto hf_sum.hasSum (Filter.Eventually.of_forall hfin_le)⟩

/-- **Counterexample H5-CE (Scalar Sylvester Hadamard Schur-vs-Spectral Looseness Formula):**
For a `2^k × 2^k` normalized Sylvester Hadamard matrix `E_k = H_{2^k} / 2^k` (entries `±2^{-k}`
with orthogonal columns `E_k^T E_k = 2^{-k} I`), verifies the scalar norm formulas:
Schur row/column sum `2^k * 2^{-k} = 1`, spectral norm `sqrt(2^k * (2^{-k})^2) = 2^{-k/2}`,
and `64x` Schur-vs-spectral ratio at `k = 12` (`n = 4096`). -/
theorem sylvester_hadamard_schur_vs_spectral_looseness (k : ℕ) :
    ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1) ∧
    (Real.sqrt ((2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ ^ 2) = ((2 : ℝ) ^ (-(k : ℝ) / 2))) ∧
    ((1 : ℝ) / Real.sqrt (((2 : ℝ) ^ (12 : ℕ))⁻¹) = 64) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine ⟨mul_inv_cancel₀ h2k.ne', ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
      field_simp [h2k.ne']
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  · have h4096 : ((2 : ℝ) ^ (12 : ℕ))⁻¹ = (1 / 64 : ℝ) ^ 2 := by norm_num
    rw [h4096, Real.sqrt_sq (by norm_num)]
    norm_num

end HilbertTailSmoothingAndTameMetric
end Navier
