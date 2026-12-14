import Mathlib

/-!
# Algebraic, Trajectory-Average, and Scalar Frontier Companion Theorems for Shifted-Energy Tails, 3D Continuation Gates, and Self-Similar Prerequisites

Formalizes algebraic identities, pointwise/trajectory-average scalar inequalities, `HasDerivAt`
field calculations, and sharp counterexamples supporting four frontier hypotheses (explicitly
scoping PDE operator and measure-theoretic instantiations outside this module):

- **H1 (Finite-Vector Square Completion & Conditional Equal-ABC Normalization vs. Mixed-Shell
  Non-Beltrami Positive Control)**:
  Proves the finite-vector square-completion identity `2 nu <u_S, u> - nu ||u||^2 = nu ||u_S||^2 - nu ||u - u_S||^2`
  (attained at `u = u_S`) together with the conditional equal-ABC normalization calculation
  `nu * (q^2 * (3 * (R * nu * q)^2)) = 3 R^2 nu^3 q^4`, and differentiates the trigonometric
  mixed-shell fields `F_1(X) = (sin(q z) + cos(q y), ...)` and `F_2(X) = F_1(2 X)` at `0` via
  `HasDerivAt` to prove `a b ((F_1 . nabla) F_2 - (F_2 . nabla) F_1)(0) = a b q (1, 1, 1) != 0`.
- **H2 (Pointwise Scalar Absorption & Finite-Horizon Trajectory Time-Average Step for Shifted-Energy
  Tail Closure vs. Direct-Dissipation Origin Blowup and Lower-Order Supercritical Unclosability)**:
  Proves the global pointwise scalar absorption step for shifted `g(E) = (gamma / d) ((1 + E)^d - 1)`
  (`2 gamma >= 1`) under high-mode `(2 gamma - 1) nu kappa^2 >= C (1 + eps)` and low-mode
  `(2 gamma - 1) nu q^2 >= C / eps + C_low` coercivity, paired with the `intervalIntegral` finite-horizon
  trajectory time-average reduction `(1/T) int_0^T diss <= B + V(0)/T` from `V' + diss <= B`.
  Simultaneously proves two sharp scalar refutations:
  1. Pure `c_d E^d` (`d >= 2`) fails globally for direct dissipation at small `E > 0` and large mode `N`;
  2. Along a ray `s * w_L` with `Q_U(w_L) < 0`, any correction whose contribution along the ray is
     bounded in magnitude by a lower-order term `M * s^(2d - 1)` cannot close globally for `d >= 1`.
- **H3 (Vertical-Damping Young Absorption, Parametric Continuation + Transversality Gate vs.
  Negative-Radius Refutation, `log 2 > 2/3`, & Exact 3D Forcing `g_N` + Stokes Stretching)**:
  Proves the periodic Young absorption for both the `nu/2`-split (`pi^2 G^2 / nu < 10 G^2 / nu`)
  and sharpened full-`nu` (`(pi^2 / 2) G^2 / nu < 5 G^2 / nu`, halving the quadratic term so the
  continuous frequency reduction approaches `sqrt(2)` when the quadratic term dominates `G`);
  proves soundness of the parametric radii-polynomial + transversality gate with `r > 0` and refutes
  omitting `r > 0` via a witness satisfying all nonnegativity guards (`r = -1, Y0 = 0, Z0 = 3, Z2 = 3/2, beta0 = 1`);
  proves `2/3 < Real.log 2`; and proves pointwise solenoidality `div g_N = 0`, single-shell Laplacian
  `-Delta g_1 = (N^2 + 4) g_1` via `HasDerivAt`, `z`-reflection symmetry, and the exact rational
  Stokes stretching coefficient `-1 / (8 * nu^2 * (N^2 + 4)) = -31250 / 10469` at `N = 5, nu = 19/500`.
- **H4 (Scalar Self-Similar Algebraic/Exponent & Zero-Product Prerequisites, Two-Interface Mode `m = 2`
  Eigenvalue `(1 - i)/4`, & Continuous Determinant-Sign Homotopy)**:
  Proves the scalar algebraic prerequisites `-(-d/4 + 1/2) = (d - 2)/4` (`+1/4` at `d = 3`),
  `(3/4) p < 1 <-> p < 4/3`, and `I < 0 -> c_im * I = 0 -> c_im = 0`, the exact `m = 2, xi = 1/2`
  two-interface characteristic quadratic root `lambda = (1 - i)/4` (`Re lambda = 1/4`), and the
  intermediate-value real-root lemma for continuous functions satisfying `f(0) < 0` and `f(c) > 0`.
-/

namespace Navier
namespace GlobalOccupationTailAnd3DChaosFrontier

open scoped Real

/-! ## H1: Laminar Square-Completion Saturation vs. Mixed-Shell Non-Beltrami Control -/

/-- **Positive Identity H1a (Finite-Vector Square Completion & Conditional Equal-ABC Normalization):**
For any viscosity `nu > 0` and arbitrary vectors `u, uS` in `ℝ^n`,
`2 * (nu * ⟨uS, u⟩) - nu * ‖u‖^2 = nu * ‖uS‖^2 - nu * ‖u - uS‖^2 <= nu * ‖uS‖^2`,
with equality identically attained at `u = uS`. Under the conditional equal-ABC normalization
`‖F‖^2 = 3`, `U_S = R nu q F`, and wavenumber scaling `‖nabla U_S‖^2 = q^2 ‖U_S‖^2` (assuming
`U_S` is an admissible steady solution), `nu * (q^2 * (3 * (R * nu * q)^2)) = 3 R^2 nu^3 q^4`. -/
theorem laminar_square_completion_and_abc_saturation
    {n : ℕ} {nu : ℝ} (hnu : 0 < nu) (u uS : Fin n → ℝ) :
    2 * (nu * ∑ i : Fin n, uS i * u i) - nu * (∑ i : Fin n, (u i) ^ 2) =
      nu * (∑ i : Fin n, (uS i) ^ 2) - nu * (∑ i : Fin n, (u i - uS i) ^ 2) ∧
    2 * (nu * ∑ i : Fin n, uS i * u i) - nu * (∑ i : Fin n, (u i) ^ 2) ≤
      nu * (∑ i : Fin n, (uS i) ^ 2) ∧
    (∀ R q : ℝ, nu * (q ^ 2 * (3 * (R * nu * q) ^ 2)) = 3 * R ^ 2 * nu ^ 3 * q ^ 4) := by
  have hid : 2 * (nu * ∑ i : Fin n, uS i * u i) - nu * (∑ i : Fin n, (u i) ^ 2) =
      nu * (∑ i : Fin n, (uS i) ^ 2) - nu * (∑ i : Fin n, (u i - uS i) ^ 2) := by
    have hsum : ∑ i : Fin n, (u i - uS i) ^ 2 =
        (∑ i : Fin n, (u i) ^ 2) - 2 * (∑ i : Fin n, uS i * u i) + (∑ i : Fin n, (uS i) ^ 2) := by
      have hpt : ∀ i : Fin n, (u i - uS i) ^ 2 = (u i) ^ 2 - 2 * (uS i * u i) + (uS i) ^ 2 :=
        fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]; ring
  have hsq : 0 ≤ ∑ i : Fin n, (u i - uS i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hid, by nlinarith, fun R q => by ring⟩

/-- **Positive Control H1b (Mixed-Shell Non-Beltrami Forcing `U_S = a F_1 + b F_2`):**
For equal-ABC shell-1 `F_1(x, y, z) = (sin(q z) + cos(q y), sin(q x) + cos(q z), sin(q y) + cos(q x))`
and shell-2 `F_2(x, y, z) = F_1(2x, 2y, 2z)`, differentiates `F_1` and `F_2` directly at `(0, 0, 0)`
via `HasDerivAt` to verify `F_1(0) = F_2(0) = (1, 1, 1)`, `nabla F_1(0) = q * [[0,0,1],[1,0,0],[0,1,0]]`,
`nabla F_2(0) = 2 * nabla F_1(0)`, and hence the cross-advection commutator
`a * b * ((F_1 . nabla) F_2 - (F_2 . nabla) F_1)(0) = a * b * q * (1, 1, 1) != 0` for `a, b, q != 0`. -/
theorem mixed_shell_non_beltrami_positive_control {a b q : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) :
    let F1 (x y z : ℝ) : Fin 3 → ℝ :=
      ![Real.sin (q * z) + Real.cos (q * y),
        Real.sin (q * x) + Real.cos (q * z),
        Real.sin (q * y) + Real.cos (q * x)]
    let F2 (x y z : ℝ) : Fin 3 → ℝ := F1 (2 * x) (2 * y) (2 * z)
    let df1At0 : Fin 3 → Fin 3 → ℝ := ![![0, 0, q], ![q, 0, 0], ![0, q, 0]]
    let df2At0 : Fin 3 → Fin 3 → ℝ := fun i j => 2 * df1At0 i j
    (F1 0 0 0 = ![1, 1, 1] ∧ F2 0 0 0 = ![1, 1, 1]) ∧
    (∀ i : Fin 3,
      HasDerivAt (fun s => F1 s 0 0 i) (df1At0 i 0) 0 ∧
      HasDerivAt (fun s => F1 0 s 0 i) (df1At0 i 1) 0 ∧
      HasDerivAt (fun s => F1 0 0 s i) (df1At0 i 2) 0 ∧
      HasDerivAt (fun s => F2 s 0 0 i) (df2At0 i 0) 0 ∧
      HasDerivAt (fun s => F2 0 s 0 i) (df2At0 i 1) 0 ∧
      HasDerivAt (fun s => F2 0 0 s i) (df2At0 i 2) 0) ∧
    (∀ i : Fin 3,
      a * b * ((∑ j : Fin 3, F1 0 0 0 j * df2At0 i j) -
        (∑ j : Fin 3, F2 0 0 0 j * df1At0 i j)) = a * b * q) ∧
    (a * b * q ≠ 0) := by
  intro F1 F2 df1At0 df2At0
  have hq_d : HasDerivAt (fun s => q * s) q 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul q
  have h2q_d : HasDerivAt (fun s => q * (2 * s)) (2 * q) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul (2 * q)
    have hfun : (fun s : ℝ => q * (2 * s)) = (fun s : ℝ => 2 * q * s) := funext fun s => by ring
    rw [hfun]; simpa using h
  have hsin_q : HasDerivAt (fun s => Real.sin (q * s)) q 0 := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.hasDerivAt_sin (q * 0)).comp 0 hq_d
  have hcos_q : HasDerivAt (fun s => Real.cos (q * s)) 0 0 := by
    simpa [Function.comp_def, Real.sin_zero] using (Real.hasDerivAt_cos (q * 0)).comp 0 hq_d
  have hsin_2q : HasDerivAt (fun s => Real.sin (q * (2 * s))) (2 * q) 0 := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.hasDerivAt_sin (q * (2 * 0))).comp 0 h2q_d
  have hcos_2q : HasDerivAt (fun s => Real.cos (q * (2 * s))) 0 0 := by
    simpa [Function.comp_def, Real.sin_zero] using (Real.hasDerivAt_cos (q * (2 * 0))).comp 0 h2q_d
  have hF10 : F1 0 0 0 = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [F1]
  have hF20 : F2 0 0 0 = ![1, 1, 1] := by
    ext i; fin_cases i <;> simp [F2, F1]
  refine ⟨⟨hF10, hF20⟩, ?_, ?_, mul_ne_zero (mul_ne_zero ha hb) hq⟩
  · intro i
    fin_cases i
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [F1, df1At0] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [F1, df1At0] using hcos_q
      · simpa [F1, df1At0] using hsin_q.add_const (1 : ℝ)
      · simpa [F2, F1, df2At0, df1At0] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [F2, F1, df2At0, df1At0] using hcos_2q
      · simpa [F2, F1, df2At0, df1At0] using hsin_2q.add_const (1 : ℝ)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [F1, df1At0] using hsin_q.add_const (1 : ℝ)
      · simpa [F1, df1At0] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [F1, df1At0] using hcos_q
      · simpa [F2, F1, df2At0, df1At0] using hsin_2q.add_const (1 : ℝ)
      · simpa [F2, F1, df2At0, df1At0] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [F2, F1, df2At0, df1At0] using hcos_2q
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [F1, df1At0] using hcos_q
      · simpa [F1, df1At0] using hsin_q.add_const (1 : ℝ)
      · simpa [F1, df1At0] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [F2, F1, df2At0, df1At0] using hcos_2q
      · simpa [F2, F1, df2At0, df1At0] using hsin_2q.add_const (1 : ℝ)
      · simpa [F2, F1, df2At0, df1At0] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · intro i
    rw [hF10, hF20]
    fin_cases i <;> simp [Fin.sum_univ_three, df2At0, df1At0] <;> exact Or.inl (by ring)

/-! ## H2: Global Shifted-Energy Tail Closure vs. Direct-Dissipation & Supercritical Perturbation Refutations -/

/-- **Positive Theorem H2a (Pointwise Scalar Absorption & Finite-Horizon Time-Average Step for
Shifted-Energy Tail Closure):**
1. **Pointwise scalar absorption step:** For `d >= 1`, `nu, q, kappa, C, eps > 0`, `gamma >= 1/2`,
   `r, t >= 0`, `E = r^2 + t^2`, `D_L >= q^2 * r^2`, `D_H >= kappa^2 * t^2`, under
   `(2 * gamma - 1) * nu * kappa^2 >= C * (1 + eps)` and `(2 * gamma - 1) * nu * q^2 >= C / eps + C_low`,
   `nu * (D_L + D_H) - 2 * gamma * (1 + E)^{d-1} * nu * (D_L + D_H) + C * (1 + r^2)^{d-1} * (t^2 + 2 * r * t) + C_low * (1 + r^2)^{d-1} * r^2 <= 0`
   globally for all `(r, t) in R_{>= 0}^2`.
2. **Finite-horizon trajectory time-average step:** Given any `T > 0`, nonnegative storage
   function `V : ℝ → ℝ` with continuous derivative `V'` on `[0, T]` (`0 ≤ V T`), and continuous
   observable `diss : ℝ → ℝ` satisfying `V' s + diss s ≤ B` for all `s ∈ [0, T]`, the time average
   satisfies `(1 / T) * ∫ s in (0 : ℝ)..T, diss s ≤ B + V 0 / T`. -/
theorem global_shifted_energy_tail_closure
    {d : ℕ} (_hd : 1 ≤ d) {nu q kappa gamma C C_low eps r t DL DH : ℝ}
    (hnu : 0 < nu) (_hq : 0 < q) (_hkappa : 0 < kappa) (hC : 0 < C) (_hClow : 0 ≤ C_low)
    (heps : 0 < eps) (hgamma : 1 / 2 ≤ gamma)
    (_hr : 0 ≤ r) (_ht : 0 ≤ t)
    (hDL : q ^ 2 * r ^ 2 ≤ DL) (hDH : kappa ^ 2 * t ^ 2 ≤ DH)
    (hhigh : C * (1 + eps) ≤ (2 * gamma - 1) * nu * kappa ^ 2)
    (hlow : C / eps + C_low ≤ (2 * gamma - 1) * nu * q ^ 2) :
    let E : ℝ := r ^ 2 + t ^ 2
    (nu * (DL + DH) - 2 * gamma * (1 + E) ^ (d - 1) * nu * (DL + DH) +
      C * (1 + r ^ 2) ^ (d - 1) * (t ^ 2 + 2 * r * t) +
      C_low * (1 + r ^ 2) ^ (d - 1) * r ^ 2 ≤ 0) ∧
    (∀ {T B : ℝ} {V V' diss : ℝ → ℝ}, 0 < T → 0 ≤ V T →
      (∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt V (V' s) s) →
      ContinuousOn V' (Set.Icc (0 : ℝ) T) →
      ContinuousOn diss (Set.Icc (0 : ℝ) T) →
      (∀ s ∈ Set.Icc (0 : ℝ) T, V' s + diss s ≤ B) →
      (1 / T) * ∫ s in (0 : ℝ)..T, diss s ≤ B + V 0 / T) := by
  intro E
  refine ⟨?_, ?_⟩
  · have h1r : 1 ≤ 1 + r ^ 2 := by nlinarith
    have hrE : 1 + r ^ 2 ≤ 1 + E := by dsimp [E]; nlinarith [sq_nonneg t]
    have hpow1 : (1 : ℝ) ≤ (1 + r ^ 2) ^ (d - 1) := one_le_pow₀ h1r
    have hpowE : (1 + r ^ 2) ^ (d - 1) ≤ (1 + E) ^ (d - 1) := pow_le_pow_left₀ (by linarith) hrE (d - 1)
    have hpowE1 : (1 : ℝ) ≤ (1 + E) ^ (d - 1) := le_trans hpow1 hpowE
    have hDL_nn : 0 ≤ DL := le_trans (by positivity) hDL
    have hDH_nn : 0 ≤ DH := le_trans (by positivity) hDH
    have hyoung : 2 * r * t ≤ eps * t ^ 2 + r ^ 2 / eps := by
      have hsq : 0 ≤ (Real.sqrt eps * t - r / Real.sqrt eps) ^ 2 := sq_nonneg _
      have hse : Real.sqrt eps ≠ 0 := (Real.sqrt_pos.mpr heps).ne'
      have hse2 : (Real.sqrt eps) ^ 2 = eps := Real.sq_sqrt heps.le
      have hexp : (Real.sqrt eps * t - r / Real.sqrt eps) ^ 2 =
          eps * t ^ 2 - 2 * r * t + r ^ 2 / eps := by
        have h1 : (Real.sqrt eps * t) ^ 2 = eps * t ^ 2 := by rw [mul_pow, hse2]
        have h2 : (r / Real.sqrt eps) ^ 2 = r ^ 2 / eps := by rw [div_pow, hse2]
        have h3 : 2 * (Real.sqrt eps * t) * (r / Real.sqrt eps) = 2 * r * t := by
          field_simp [hse]
        linarith [show (Real.sqrt eps * t - r / Real.sqrt eps) ^ 2 =
          (Real.sqrt eps * t) ^ 2 - 2 * (Real.sqrt eps * t) * (r / Real.sqrt eps) +
          (r / Real.sqrt eps) ^ 2 by ring]
      linarith
    have hnonlin : C * (t ^ 2 + 2 * r * t) + C_low * r ^ 2 ≤
        C * (1 + eps) * t ^ 2 + (C / eps + C_low) * r ^ 2 := by
      have h1 : C * (t ^ 2 + 2 * r * t) ≤ C * (t ^ 2 + (eps * t ^ 2 + r ^ 2 / eps)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
      have h2 : C * (t ^ 2 + (eps * t ^ 2 + r ^ 2 / eps)) = C * (1 + eps) * t ^ 2 + (C / eps) * r ^ 2 := by
        field_simp [heps.ne']; ring
      linarith
    have hhigh_t : C * (1 + eps) * t ^ 2 ≤ (2 * gamma - 1) * nu * DH := by
      calc C * (1 + eps) * t ^ 2
          ≤ ((2 * gamma - 1) * nu * kappa ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_right hhigh (sq_nonneg t)
        _ = (2 * gamma - 1) * nu * (kappa ^ 2 * t ^ 2) := by ring
        _ ≤ (2 * gamma - 1) * nu * DH := mul_le_mul_of_nonneg_left hDH (by nlinarith)
    have hlow_r : (C / eps + C_low) * r ^ 2 ≤ (2 * gamma - 1) * nu * DL := by
      calc (C / eps + C_low) * r ^ 2
          ≤ ((2 * gamma - 1) * nu * q ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right hlow (sq_nonneg r)
        _ = (2 * gamma - 1) * nu * (q ^ 2 * r ^ 2) := by ring
        _ ≤ (2 * gamma - 1) * nu * DL := mul_le_mul_of_nonneg_left hDL (by nlinarith)
    have hcomb1 : C * (1 + r ^ 2) ^ (d - 1) * (t ^ 2 + 2 * r * t) +
        C_low * (1 + r ^ 2) ^ (d - 1) * r ^ 2 ≤
        (1 + r ^ 2) ^ (d - 1) * ((2 * gamma - 1) * nu * (DL + DH)) := by
      have hfac : C * (1 + r ^ 2) ^ (d - 1) * (t ^ 2 + 2 * r * t) +
          C_low * (1 + r ^ 2) ^ (d - 1) * r ^ 2 =
          (1 + r ^ 2) ^ (d - 1) * (C * (t ^ 2 + 2 * r * t) + C_low * r ^ 2) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hcomb2 : (1 + r ^ 2) ^ (d - 1) * ((2 * gamma - 1) * nu * (DL + DH)) ≤
        (1 + E) ^ (d - 1) * ((2 * gamma - 1) * nu * (DL + DH)) :=
      mul_le_mul_of_nonneg_right hpowE (mul_nonneg (mul_nonneg (by linarith) hnu.le) (add_nonneg hDL_nn hDH_nn))
    have hdiss_le : nu * (DL + DH) ≤ (1 + E) ^ (d - 1) * nu * (DL + DH) := by
      have : 0 ≤ nu * (DL + DH) := by nlinarith
      nlinarith
    linarith
  · intro T B V V' diss hT hVT hderiv hV'c hdissc hpt
    have hIcc : Set.uIcc (0 : ℝ) T = Set.Icc (0 : ℝ) T := Set.uIcc_of_le hT.le
    have hV'_int : IntervalIntegrable V' MeasureTheory.volume 0 T :=
      (hIcc ▸ hV'c).intervalIntegrable
    have hdiss_int : IntervalIntegrable diss MeasureTheory.volume 0 T :=
      (hIcc ▸ hdissc).intervalIntegrable
    have hftc : ∫ s in (0 : ℝ)..T, V' s = V T - V 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (hIcc ▸ hs)) hV'_int
    have hle_int : ∫ s in (0 : ℝ)..T, (V' s + diss s) ≤ ∫ _s in (0 : ℝ)..T, B :=
      intervalIntegral.integral_mono_on hT.le (hV'_int.add hdiss_int)
        intervalIntegrable_const hpt
    rw [intervalIntegral.integral_add hV'_int hdiss_int, hftc, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at hle_int
    have hdiss_le : ∫ s in (0 : ℝ)..T, diss s ≤ B * T + V 0 := by linarith
    calc (1 / T) * ∫ s in (0 : ℝ)..T, diss s
        ≤ (1 / T) * (B * T + V 0) := mul_le_mul_of_nonneg_left hdiss_le (by positivity)
      _ = B + V 0 / T := by field_simp [hT.ne']

/-- **Counterexample H2-CE1 (Pure `c_d E^d` Direct-Dissipation Origin Blowup):**
For any `d >= 2`, `nu > 0`, `c_d > 0`, and any target bound `B : ℝ`, there exist small energy
`E > 0` (with `2 * d * c_d * E^{d-1} <= 1/2`) and high Fourier wavenumber `N : ℕ` such that
`nu * (1 - 2 * d * c_d * E^{d-1}) * N^2 * E > B`, refuting global direct-dissipation closure
of pure `c_d E^d` without a linear energy term. -/
theorem pure_energy_power_direct_dissipation_origin_blowup
    {d : ℕ} (hd : 2 ≤ d) {nu cd : ℝ} (hnu : 0 < nu) (hcd : 0 < cd) (B : ℝ) :
    ∃ (E : ℝ) (N : ℕ), 0 < E ∧
      2 * (d : ℝ) * cd * E ^ (d - 1) ≤ 1 / 2 ∧
      B < nu * (1 - 2 * (d : ℝ) * cd * E ^ (d - 1)) * (N : ℝ) ^ 2 * E := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hd)
  let E : ℝ := min 1 (1 / (4 * (d : ℝ) * cd))
  have hE_pos : 0 < E := lt_min zero_lt_one (by positivity)
  have hE_le1 : E ≤ 1 := min_le_left _ _
  have hE_pow : E ^ (d - 1) ≤ E := by
    have hd1 : 1 ≤ d - 1 := by omega
    calc E ^ (d - 1) ≤ E ^ 1 := pow_le_pow_of_le_one hE_pos.le hE_le1 hd1
      _ = E := pow_one E
  have hE_small : 2 * (d : ℝ) * cd * E ^ (d - 1) ≤ 1 / 2 := by
    have hE_le : E ≤ 1 / (4 * (d : ℝ) * cd) := min_le_right _ _
    have h1 : 2 * (d : ℝ) * cd * E ≤ 1 / 2 := by
      calc 2 * (d : ℝ) * cd * E
          ≤ 2 * (d : ℝ) * cd * (1 / (4 * (d : ℝ) * cd)) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
        _ = 1 / 2 := by field_simp [hd_pos.ne', hcd.ne']; ring
    exact le_trans (mul_le_mul_of_nonneg_left hE_pow (by positivity)) h1
  have hcoeff : (1 / 2 : ℝ) * nu * E ≤ nu * (1 - 2 * (d : ℝ) * cd * E ^ (d - 1)) * E := by
    have hnuE : 0 ≤ nu * E := mul_nonneg hnu.le hE_pos.le
    have h1 : 1 / 2 ≤ 1 - 2 * (d : ℝ) * cd * E ^ (d - 1) := by linarith
    calc (1 / 2 : ℝ) * nu * E = (1 / 2 : ℝ) * (nu * E) := by ring
      _ ≤ (1 - 2 * (d : ℝ) * cd * E ^ (d - 1)) * (nu * E) := mul_le_mul_of_nonneg_right h1 hnuE
      _ = nu * (1 - 2 * (d : ℝ) * cd * E ^ (d - 1)) * E := by ring
  have hbase_pos : 0 < (1 / 2 : ℝ) * nu * E := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (B / ((1 / 2 : ℝ) * nu * E)))
  have hN_ge1 : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) hN.le
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hN_gt : B / ((1 / 2 : ℝ) * nu * E) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  refine ⟨E, N, hE_pos, hE_small, ?_⟩
  have hB_lt : B < (1 / 2 : ℝ) * nu * E * (N : ℝ) ^ 2 := by
    have h1 : B < (1 / 2 : ℝ) * nu * E * (N : ℝ) := by
      have := (div_lt_iff₀ hbase_pos).mp hN_gt; linarith
    nlinarith
  calc B < (1 / 2 : ℝ) * nu * E * (N : ℝ) ^ 2 := hB_lt
    _ ≤ nu * (1 - 2 * (d : ℝ) * cd * E ^ (d - 1)) * E * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = nu * (1 - 2 * (d : ℝ) * cd * E ^ (d - 1)) * (N : ℝ) ^ 2 * E := by ring

/-- **Counterexample H2-CE2 (Supercritical Perturbation Ray Unclosability under Lower-Order `O(s^(2d-1))` Corrections):**
If a nonzero low-mode perturbation `w_L` (`normSq > 0`) satisfies `B(w_L, w_L) = 0` and has
strictly negative quadratic energy form `Q_U(w_L) = -qNeg < 0` (`R > R_E`), then along the ray
`s • w_L` (`s > 0`), for EVERY `d >= 1`, `c_d > 0`, and ANY correction `P` whose contribution
along the ray is bounded in magnitude by `M * s^{2d-1}` (strictly lower order than `s^{2d}`),
`2 d c_d (s^2 * normSq)^{d-1} * (qNeg * s^2) - M * s^{2d-1} > B` for large `s`, proving that
`c_d E_w^d + P(Pi_L w)` cannot close globally under any `O(s^{2d-1})` correction bound along the ray. -/
theorem supercritical_perturbation_energy_power_unclosable
    {d : ℕ} (hd : 1 ≤ d) {cd normSq qNeg M : ℝ}
    (hcd : 0 < cd) (hnorm : 0 < normSq) (hq : 0 < qNeg) (_hM : 0 ≤ M) (B : ℝ) :
    ∃ s : ℝ, 0 < s ∧
      B < 2 * (d : ℝ) * cd * (s ^ 2 * normSq) ^ (d - 1) * (qNeg * s ^ 2) - M * s ^ (2 * d - 1) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  set lead : ℝ := 2 * (d : ℝ) * cd * normSq ^ (d - 1) * qNeg
  have hlead_pos : 0 < lead := by dsimp [lead]; positivity
  set s : ℝ := max 1 ((M + max B 0 + 1) / lead)
  have hs_ge1 : 1 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hpow_ge1 : (1 : ℝ) ≤ s ^ (2 * d - 1) := one_le_pow₀ hs_ge1
  have hlead_eq : 2 * (d : ℝ) * cd * (s ^ 2 * normSq) ^ (d - 1) * (qNeg * s ^ 2) =
      lead * s ^ (2 * d) := by
    dsimp [lead]
    rw [mul_pow, ← pow_mul]
    have hexp : 2 * (d - 1) + 2 = 2 * d := by omega
    calc 2 * (d : ℝ) * cd * (s ^ (2 * (d - 1)) * normSq ^ (d - 1)) * (qNeg * s ^ 2)
        = (2 * (d : ℝ) * cd * normSq ^ (d - 1) * qNeg) * (s ^ (2 * (d - 1)) * s ^ 2) := by ring
      _ = (2 * (d : ℝ) * cd * normSq ^ (d - 1) * qNeg) * s ^ (2 * (d - 1) + 2) := by rw [← pow_add]
      _ = (2 * (d : ℝ) * cd * normSq ^ (d - 1) * qNeg) * s ^ (2 * d) := by rw [hexp]
  have hs_split : s ^ (2 * d) = s * s ^ (2 * d - 1) := by
    have hexp : 2 * d = (2 * d - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
    ring
  have hs_big : M + max B 0 + 1 ≤ lead * s := by
    have hle : (M + max B 0 + 1) / lead ≤ s := le_max_right _ _
    have := (div_le_iff₀ hlead_pos).mp hle
    linarith
  refine ⟨s, hs_pos, ?_⟩
  rw [hlead_eq, hs_split]
  have hfactor : lead * (s * s ^ (2 * d - 1)) - M * s ^ (2 * d - 1) =
      (lead * s - M) * s ^ (2 * d - 1) := by ring
  rw [hfactor]
  have hdiff : max B 0 + 1 ≤ lead * s - M := by linarith
  have h1 : max B 0 + 1 ≤ (lead * s - M) * s ^ (2 * d - 1) := by
    nlinarith [le_max_right B 0]
  linarith [le_max_left B 0]

/-! ## H3: Vertical-Damping Gates, Continuation Gate & Negative-Radius Refutation, `log 2 > 2/3`, & 3D Stretching -/

/-- **Positive Theorem H3a (Both `nu/2`-Split and Sharpened Full-`nu` Vertical-Damping Gates):**
From the horizontal Ladyzhenskaya inequality `‖v_z‖_4^2 <= E + pi * sqrt(2) * sqrt(E) * D_h`
(`E = ‖v_z‖_2^2 >= 0`, `D_h = ‖nabla_h v_z‖_2 >= 0`, `G >= 0`, `nu > 0`):
1. Retaining `(nu / 2) * D_h^2` gives `G * (E + pi * sqrt(2) * sqrt(E) * D_h) <= (G + pi^2 * G^2 / nu) * E + (nu / 2) * D_h^2`
   (with `pi^2 < 10`, matching the report's `nu * N^2 > G + 10 * G^2 / nu + delta`).
2. Using the full horizontal dissipation `nu * D_h^2` halves the quadratic term to
   `(pi^2 / 2) * G^2 / nu < 5 * G^2 / nu`, so the continuous frequency threshold reduction
   approaches a factor of `sqrt(2)` when the quadratic `G^2 / nu` term dominates the linear `G` term. -/
theorem vertical_damping_split_and_sharpened_gates
    {nu G E Dh : ℝ} (hnu : 0 < nu) (_hG : 0 ≤ G) (hE : 0 ≤ E) (_hDh : 0 ≤ Dh) :
    (G * (E + Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) ≤
      (G + Real.pi ^ 2 * G ^ 2 / nu) * E + (nu / 2) * Dh ^ 2) ∧
    (G * (E + Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) ≤
      (G + (Real.pi ^ 2 / 2) * G ^ 2 / nu) * E + nu * Dh ^ 2) ∧
    (Real.pi ^ 2 < 10 ∧ Real.pi ^ 2 / 2 < 5) := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqE : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt hE
  refine ⟨?_, ?_, ⟨hpi_sq, by linarith⟩⟩
  · have hsq : 0 ≤ (Real.pi * G * Real.sqrt E / Real.sqrt nu - Real.sqrt (nu / 2) * Dh) ^ 2 := sq_nonneg _
    have hsn : Real.sqrt nu ≠ 0 := (Real.sqrt_pos.mpr hnu).ne'
    have hsn2 : (Real.sqrt nu) ^ 2 = nu := Real.sq_sqrt hnu.le
    have hsn_half : (Real.sqrt (nu / 2)) ^ 2 = nu / 2 := Real.sq_sqrt (by positivity)
    have hcross : Real.sqrt (nu / 2) / Real.sqrt nu = 1 / Real.sqrt 2 := by
      have h1 : Real.sqrt (nu / 2) = Real.sqrt nu / Real.sqrt 2 := Real.sqrt_div hnu.le 2
      rw [h1]; field_simp [hsn, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have hexp : (Real.pi * G * Real.sqrt E / Real.sqrt nu - Real.sqrt (nu / 2) * Dh) ^ 2 =
        Real.pi ^ 2 * G ^ 2 / nu * E - G * (Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) + (nu / 2) * Dh ^ 2 := by
      have ha : (Real.pi * G * Real.sqrt E / Real.sqrt nu) ^ 2 = Real.pi ^ 2 * G ^ 2 / nu * E := by
        rw [div_pow, mul_pow, mul_pow, hsqE, hsn2]; ring
      have hb : (Real.sqrt (nu / 2) * Dh) ^ 2 = (nu / 2) * Dh ^ 2 := by rw [mul_pow, hsn_half]
      have hab : 2 * (Real.pi * G * Real.sqrt E / Real.sqrt nu) * (Real.sqrt (nu / 2) * Dh) =
          G * (Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) := by
        have h2eq : 2 / Real.sqrt 2 = Real.sqrt 2 := by
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
          field_simp [hs2]; linarith [hsq2]
        calc 2 * (Real.pi * G * Real.sqrt E / Real.sqrt nu) * (Real.sqrt (nu / 2) * Dh)
            = 2 * (Real.sqrt (nu / 2) / Real.sqrt nu) * (Real.pi * G * Real.sqrt E * Dh) := by ring
          _ = (2 / Real.sqrt 2) * (Real.pi * G * Real.sqrt E * Dh) := by rw [hcross]; ring
          _ = Real.sqrt 2 * (Real.pi * G * Real.sqrt E * Dh) := by rw [h2eq]
          _ = G * (Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) := by ring
      linarith [show (Real.pi * G * Real.sqrt E / Real.sqrt nu - Real.sqrt (nu / 2) * Dh) ^ 2 =
        (Real.pi * G * Real.sqrt E / Real.sqrt nu) ^ 2 -
        2 * (Real.pi * G * Real.sqrt E / Real.sqrt nu) * (Real.sqrt (nu / 2) * Dh) +
        (Real.sqrt (nu / 2) * Dh) ^ 2 by ring]
    linarith
  · have hsq : 0 ≤ (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu) - Real.sqrt nu * Dh) ^ 2 := sq_nonneg _
    have hs2n : Real.sqrt (2 * nu) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2n2 : (Real.sqrt (2 * nu)) ^ 2 = 2 * nu := Real.sq_sqrt (by positivity)
    have hsn2 : (Real.sqrt nu) ^ 2 = nu := Real.sq_sqrt hnu.le
    have hcross : Real.sqrt nu / Real.sqrt (2 * nu) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) nu]
      field_simp [(Real.sqrt_pos.mpr hnu).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    have hexp : (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu) - Real.sqrt nu * Dh) ^ 2 =
        (Real.pi ^ 2 / 2) * G ^ 2 / nu * E - G * (Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) + nu * Dh ^ 2 := by
      have ha : (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu)) ^ 2 = (Real.pi ^ 2 / 2) * G ^ 2 / nu * E := by
        rw [div_pow, mul_pow, mul_pow, hsqE, hs2n2]; ring
      have hb : (Real.sqrt nu * Dh) ^ 2 = nu * Dh ^ 2 := by rw [mul_pow, hsn2]
      have hab : 2 * (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu)) * (Real.sqrt nu * Dh) =
          G * (Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) := by
        have h2eq : 2 / Real.sqrt 2 = Real.sqrt 2 := by
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
          field_simp [hs2]; linarith [hsq2]
        calc 2 * (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu)) * (Real.sqrt nu * Dh)
            = 2 * (Real.sqrt nu / Real.sqrt (2 * nu)) * (Real.pi * G * Real.sqrt E * Dh) := by ring
          _ = (2 / Real.sqrt 2) * (Real.pi * G * Real.sqrt E * Dh) := by rw [hcross]; ring
          _ = Real.sqrt 2 * (Real.pi * G * Real.sqrt E * Dh) := by rw [h2eq]
          _ = G * (Real.pi * Real.sqrt 2 * Real.sqrt E * Dh) := by ring
      linarith [show (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu) - Real.sqrt nu * Dh) ^ 2 =
        (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu)) ^ 2 -
        2 * (Real.pi * G * Real.sqrt E / Real.sqrt (2 * nu)) * (Real.sqrt nu * Dh) +
        (Real.sqrt nu * Dh) ^ 2 by ring]
    linarith

/-- **Positive & Refutation H3b (Parametric Continuation Gate, `log 2 > 2/3`, & Negative-Radius Refutation):**
1. With `r > 0`, `Y0, Yeps, Z0, Zeps, Z2, beta_r, beta_eps >= 0`, `eps >= 0`, positive margins
   `rad_gap > 0, lip_gap > 0, transverse > 0` imply the quadratic contraction inequalities AND
   strict positivity of `beta0 - beta_r * r - beta_eps * eps` across all `eps' in [0, eps]`.
2. Without the side condition `r > 0`, `(r = -1, Y0 = 0, Yeps = 0, Z0 = 3, Zeps = 0, Z2 = 3/2,
   eps = 0, beta0 = 1, betaR = 0, betaEps = 0)` satisfies EVERY nonnegativity guard and ALL THREE
   strict gap inequalities (`rad_gap = 1/2 > 0`, `lip_gap = 1 > 0`, `transverse = 1 > 0`) despite
   having a negative radius `r = -1 < 0`.
3. Exact rational entropy bound `2 / 3 < Real.log 2` (from `e^2 < 8`). -/
theorem parametric_continuation_gate_log2_and_negative_radius_refutation :
    (∀ r eps Y0 Yeps Z0 Zeps Z2 beta0 betaR betaEps : ℝ,
      0 < r → 0 ≤ eps → 0 ≤ Y0 → 0 ≤ Yeps → 0 ≤ Z0 → 0 ≤ Zeps → 0 ≤ Z2 →
      0 ≤ betaR → 0 ≤ betaEps →
      0 < r - ((Y0 + Yeps * eps) + (Z0 + Zeps * eps) * r + Z2 * r ^ 2) →
      0 < 1 - ((Z0 + Zeps * eps) + 2 * Z2 * r) →
      0 < beta0 - betaR * r - betaEps * eps →
      ∀ eps' : ℝ, 0 ≤ eps' → eps' ≤ eps →
        (Y0 + Yeps * eps') + (Z0 + Zeps * eps') * r + Z2 * r ^ 2 < r ∧
        (Z0 + Zeps * eps') + 2 * Z2 * r < 1 ∧
        0 < beta0 - betaR * r - betaEps * eps') ∧
    -- Sharp negative-radius refutation where ALL nonnegativity guards hold and ONLY `0 < r` fails:
    (let r : ℝ := -1; let eps : ℝ := 0; let Y0 : ℝ := 0; let Yeps : ℝ := 0
     let Z0 : ℝ := 3; let Zeps : ℝ := 0; let Z2 : ℝ := 3 / 2
     let beta0 : ℝ := 1; let betaR : ℝ := 0; let betaEps : ℝ := 0
     (0 ≤ eps ∧ 0 ≤ Y0 ∧ 0 ≤ Yeps ∧ 0 ≤ Z0 ∧ 0 ≤ Zeps ∧ 0 ≤ Z2 ∧ 0 ≤ betaR ∧ 0 ≤ betaEps) ∧
     0 < r - ((Y0 + Yeps * eps) + (Z0 + Zeps * eps) * r + Z2 * r ^ 2) ∧
     0 < 1 - ((Z0 + Zeps * eps) + 2 * Z2 * r) ∧
     0 < beta0 - betaR * r - betaEps * eps ∧
     r < 0) ∧
    ((2 / 3 : ℝ) < Real.log 2) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro r eps Y0 Yeps Z0 Zeps Z2 beta0 betaR betaEps hr _ _ hYeps _ hZeps _ _ hbeps
      hrad hlip htr eps' _ hle
    refine ⟨?_, ?_, ?_⟩
    · have h1 : Yeps * eps' ≤ Yeps * eps := mul_le_mul_of_nonneg_left hle hYeps
      have h2 : Zeps * eps' ≤ Zeps * eps := mul_le_mul_of_nonneg_left hle hZeps
      have h3 : (Z0 + Zeps * eps') * r ≤ (Z0 + Zeps * eps) * r :=
        mul_le_mul_of_nonneg_right (by linarith) hr.le
      linarith
    · have h2 : Zeps * eps' ≤ Zeps * eps := mul_le_mul_of_nonneg_left hle hZeps
      linarith
    · have h4 : betaEps * eps' ≤ betaEps * eps := mul_le_mul_of_nonneg_left hle hbeps
      linarith
  · -- `2/3 < log 2` iff `exp(2/3) < 2` iff `(exp(2/3))^3 = exp(2) < 8`!
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have hlt : Real.exp (2 / 3 : ℝ) < 2 := by
      by_contra hge
      push Not at hge
      have hcube : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      rw [← Real.exp_nat_mul] at hcube
      have h32 : (3 : ℕ) * (2 / 3 : ℝ) = 2 := by norm_num
      rw [h32] at hcube
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rwa [Real.log_exp] at hlog

/-- **Positive Identity H3c (3D Forcing `g_N` Solenoidality, Single-Shell Laplacian on `g_1`, `z`-Symmetry, & Stokes Stretching Coefficient):**
For `g_N(x, y, z) = (-2 sin(2x) cos(Nz), -2 sin(2y) cos(Nz), (4/N) (cos(2x) + cos(2y)) sin(Nz))`
(`N != 0`), proves pointwise `div g_N = 0` via `HasDerivAt`, full first- and second-order `HasDerivAt`
for `-Delta g_1 = (N^2 + 4) g_1`, exact invariance under the `z`-reflection symmetry
`(x, y, z) ↦ (x, y, -z)` with `(u_1, u_2, u_3) ↦ (u_1, u_2, -u_3)`, and exact rational Stokes
stretching coefficient `-1 / (8 * nu^2 * (N^2 + 4)) = -31250 / 10469` at `N = 5, nu = 19/500`. -/
theorem forcing_gN_solenoidal_laplacian_and_stokes_stretching {N : ℝ} (hN : N ≠ 0) (x y z : ℝ) :
    let g1 (x _y z : ℝ) : ℝ := -2 * Real.sin (2 * x) * Real.cos (N * z)
    let g2 (_x y z : ℝ) : ℝ := -2 * Real.sin (2 * y) * Real.cos (N * z)
    let g3 (x y z : ℝ) : ℝ := (4 / N) * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.sin (N * z)
    -- Pointwise divergence-free via `HasDerivAt`:
    (HasDerivAt (fun s => g1 s y z) (-4 * Real.cos (2 * x) * Real.cos (N * z)) x ∧
     HasDerivAt (fun s => g2 x s z) (-4 * Real.cos (2 * y) * Real.cos (N * z)) y ∧
     HasDerivAt (fun s => g3 x y s) (4 * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.cos (N * z)) z ∧
     (-4 * Real.cos (2 * x) * Real.cos (N * z) +
      -4 * Real.cos (2 * y) * Real.cos (N * z) +
      4 * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.cos (N * z) = 0)) ∧
    -- Pointwise single-shell eigenvalue `-Delta g_1 = (N^2 + 4) g_1` (all first & second partials):
    (HasDerivAt (fun s => g1 x s z) 0 y ∧
     HasDerivAt (fun s => g1 x y s) (2 * N * Real.sin (2 * x) * Real.sin (N * z)) z ∧
     HasDerivAt (fun s => -4 * Real.cos (2 * s) * Real.cos (N * z)) (-4 * g1 x y z) x ∧
     HasDerivAt (fun s => 2 * N * Real.sin (2 * x) * Real.sin (N * s)) (-(N ^ 2) * g1 x y z) z ∧
     -(-4 * g1 x y z + 0 + -(N ^ 2) * g1 x y z) = (N ^ 2 + 4) * g1 x y z) ∧
    -- Symmetry `z ↦ -z`:
    (g1 x y (-z) = g1 x y z ∧ g2 x y (-z) = g2 x y z ∧ g3 x y (-z) = -g3 x y z) ∧
    -- Exact rational Stokes stretching Fourier coefficient at `N = 5, nu = 19/500`:
    (-(1 : ℚ) / (8 * (19 / 500 : ℚ) ^ 2 * (5 ^ 2 + 4)) = -31250 / 10469) := by
  intro g1 g2 g3
  have h2x : HasDerivAt (fun s => 2 * s) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have h2y : HasDerivAt (fun s => 2 * s) 2 y := by simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
  have hNz : HasDerivAt (fun s => N * s) N z := by simpa using (hasDerivAt_id z).const_mul N
  refine ⟨⟨?_, ?_, ?_, by ring⟩, ⟨hasDerivAt_const y _, ?_, ?_, ?_, by ring⟩, ⟨?_, ?_, ?_⟩, by norm_num⟩
  · have h := (((Real.hasDerivAt_sin (2 * x)).comp x h2x).const_mul (-2 : ℝ)).mul_const (Real.cos (N * z))
    have harg : -2 * (Real.cos (2 * x) * 2) * Real.cos (N * z) = -4 * Real.cos (2 * x) * Real.cos (N * z) := by ring
    exact harg ▸ h
  · have h := (((Real.hasDerivAt_sin (2 * y)).comp y h2y).const_mul (-2 : ℝ)).mul_const (Real.cos (N * z))
    have harg : -2 * (Real.cos (2 * y) * 2) * Real.cos (N * z) = -4 * Real.cos (2 * y) * Real.cos (N * z) := by ring
    exact harg ▸ h
  · have h := ((Real.hasDerivAt_sin (N * z)).comp z hNz).const_mul ((4 / N) * (Real.cos (2 * x) + Real.cos (2 * y)))
    have harg : 4 / N * (Real.cos (2 * x) + Real.cos (2 * y)) * (Real.cos (N * z) * N) =
        4 * (Real.cos (2 * x) + Real.cos (2 * y)) * Real.cos (N * z) := by field_simp [hN]
    exact harg ▸ h
  · have h := ((Real.hasDerivAt_cos (N * z)).comp z hNz).const_mul (-2 * Real.sin (2 * x))
    have harg : -2 * Real.sin (2 * x) * (-Real.sin (N * z) * N) =
        2 * N * Real.sin (2 * x) * Real.sin (N * z) := by ring
    exact harg ▸ h
  · have h := (((Real.hasDerivAt_cos (2 * x)).comp x h2x).const_mul (-4 : ℝ)).mul_const (Real.cos (N * z))
    have harg : -4 * (-Real.sin (2 * x) * 2) * Real.cos (N * z) = -4 * g1 x y z := by dsimp [g1]; ring
    exact harg ▸ h
  · have h := ((Real.hasDerivAt_sin (N * z)).comp z hNz).const_mul (2 * N * Real.sin (2 * x))
    have harg : 2 * N * Real.sin (2 * x) * (Real.cos (N * z) * N) = -(N ^ 2) * g1 x y z := by dsimp [g1]; ring
    exact harg ▸ h
  · dsimp [g1]; rw [mul_neg, Real.cos_neg]
  · dsimp [g2]; rw [mul_neg, Real.cos_neg]
  · dsimp [g3]; rw [mul_neg, Real.sin_neg]; ring

/-! ## H4: Self-Similar 3D Coercivity, Rayleigh Monotone-Vortex Refutation, CFMS Mode `m = 2`, & Determinant Homotopy -/

/-- **Positive & Refutation H4a (Scalar Self-Similar Algebraic/Exponent & Zero-Product Prerequisites,
CFMS Mode `m = 2` Eigenvalue, & Real-Eigenvalue Homotopy):**
1. Scalar prerequisites for `d`-dimensional self-similar coercivity and forcing scaling: proves
   `-(-d/4 + 1/2) = (d - 2)/4` (`+1/4` at `d = 3`) and `(3/4) * p < 1 ↔ p < 4/3`. (Applying these
   to 3D Navier-Stokes additionally requires the drift integration-by-parts identity and `L^p(0,1)`
   power-integrability theorem.)
2. Scalar zero-product prerequisite for Rayleigh's monotone-vortex argument: if `I < 0` and
   `c_im * I = 0`, then `c_im = 0`. (Applying this to a monotone vortex additionally requires
   proving strict negativity of the Rayleigh integral `I` for the given mode.)
3. Exact `CFMS25` Eq. (42) two-interface Green's matrix at `m = 2, xi = 1/2`:
   `tr(M) = 1/4`, `det(M) = 1/32`, characteristic quadratic `z^2 - (1/4) z + 1/32 = 0` has exact
   roots `z = (1 ± i) / 8`, hence `lambda = -2 i z = (1 - i) / 4` with `Re(lambda) = 1/4 > 0`.
4. Continuous determinant-sign homotopy core: any continuous real function
   `f : ℝ → ℝ` with `f(0) < 0` and `f(c) > 0` (`c > 0`) vanishes at some `mu ∈ (0, c)`. -/
theorem self_similar_coercivity_rayleigh_cfms_and_homotopy :
    -- 1. General `d`-dimensional self-similar coercivity `-( -d/4 + 1/2 ) = (d - 2)/4` (`+1/4` at `d = 3`)
    --    and `p < 4/3` forcing integrability threshold:
    ((∀ d : ℝ, -(-d / 4 + 1 / 2) = (d - 2) / 4) ∧ (((3 : ℚ) - 2) / 4 = 1 / 4) ∧
      ∀ p : ℝ, (3 / 4 : ℝ) * p < 1 ↔ p < 4 / 3) ∧
    -- 2. Rayleigh monotone-vortex refutation:
    (∀ cIm I : ℝ, I < 0 → cIm * I = 0 → cIm = 0) ∧
    -- 3. Exact CFMS25 Eq. (42) at `m = 2, xi = 1/2`: `z = (1 + i)/8`, `lambda = -2*i*z = (1 - i)/4`:
    (let trM : ℚ := ((2 - 1 : ℚ) / 2) * ((1 - 1 / 2) / (2 * (1 / 2)))
     let detM : ℚ := (1 - 1 / 2) / (4 * 2 * (1 / 2)) - (1 - (1 / 2) ^ 2) / (4 * 2 ^ 2 * (1 / 2))
     let z : ℂ := ((1 : ℂ) + Complex.I) / 8
     let lam : ℂ := (-2 * Complex.I) * z
     trM = 1 / 4 ∧ detM = 1 / 32 ∧
       z ^ 2 - (1 / 4 : ℂ) * z + (1 / 32 : ℂ) = 0 ∧
       lam = ((1 : ℂ) - Complex.I) / 4 ∧ lam.re = 1 / 4) ∧
    -- 4. Continuous determinant-sign homotopy (`f(0) < 0 < f(c) => exists mu in (0, c), f(mu) = 0`):
    (∀ (f : ℝ → ℝ) (c : ℝ), 0 < c → ContinuousOn f (Set.Icc 0 c) → f 0 < 0 → 0 < f c →
      ∃ mu ∈ Set.Ioo 0 c, f mu = 0) := by
  refine ⟨⟨fun d => by ring, by norm_num, fun p => by constructor <;> intro h <;> linarith⟩, ?_, ?_, ?_⟩
  · intro cIm I hI hmul
    exact (mul_eq_zero.mp hmul).resolve_right hI.ne
  · dsimp only
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · linear_combination (1 / 64 : ℂ) * hI2
    · linear_combination -(1 / 4 : ℂ) * hI2
    · have hlam : (-2 * Complex.I) * (((1 : ℂ) + Complex.I) / 8) = ((1 : ℂ) - Complex.I) / 4 := by
        linear_combination -(1 / 4 : ℂ) * hI2
      rw [hlam]
      norm_num
  · intro f c hc hcont hf0 hfc
    have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f c) := ⟨hf0.le, hfc.le⟩
    obtain ⟨mu, hmu_icc, hmu_eq⟩ := intermediate_value_Icc hc.le hcont hmem
    have hne0 : mu ≠ 0 := fun h => by rw [h] at hmu_eq; linarith
    have hnec : mu ≠ c := fun h => by rw [h] at hmu_eq; linarith
    exact ⟨mu, ⟨lt_of_le_of_ne hmu_icc.1 (Ne.symm hne0), lt_of_le_of_ne hmu_icc.2 hnec⟩, hmu_eq⟩

end GlobalOccupationTailAnd3DChaosFrontier
end Navier
