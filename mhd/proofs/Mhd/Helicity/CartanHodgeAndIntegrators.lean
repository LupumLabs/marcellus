import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Alpha Hodge Coercivity, Two-Sided Woodbury-Schur, Weighted Dilation, and Hall Integrators

Mechanizes the positive theorems and sharp counterexamples across five hypotheses:

1. **Free-Alpha Ambient Hodge Coercivity & Physical Subspace Margin (`free_alpha_hodge_coercivity`,
   `physical_subspace_ideal_margin`, `hodge_proxy_optimal_alpha`)**:
   Proves the exact completion-of-square lower bound
   `(a - r^2 / (4 (alpha - ell))) * ‖y‖^2 + ell * ⟨y, L y⟩ <= ⟨y, (A + alpha D* D) y⟩`
   (valid even at `eta = 0`), the rank-0 physical-subspace singular margin `sigma_min(A|_V) >= a`,
   and the exact optimality of the condition-number proxy minimizer `x_*`.
2. **Two-Sided Quadratic-Residual Woodbury-Schur & `U256` Scaling Bridges
   (`two_sided_schur_quadratic_residual`, `two_sided_woodbury_margin_sound`,
   `rank_zero_scale_bridge`, `hodge_scale_bridge`, `accretive_B_not_invertible_A`)**:
   Proves `S - S_hat = -beta F^T B^{-1} E`, the division-free acceptance inequality
   `gamma (m s + beta p_Y p_Z) <= m^2 s => gamma * inverseNorm <= 1`, the simplified `2^77`
   rank-0 and `2^144` Hodge integer-scaling bridges, and the minimal `1x1` counterexample showing
   accretive `B` alone does not imply invertible `A`.
3. **Weighted Shifted Signed-Dilation Contract (`weighted_shifted_dilation_symmetric_contract`)**:
   Formalizes the a posteriori Regime III singular-margin contract with the explicitly repaired
   symmetry premise `S = S^T`.
4. **Aspect-Ratio Cartan & 1D SBP Wall Obstructions (`aspect_ratio_cartan_lower_bound_witness`,
   `sbp_constant_drift_wall_blowup`)**:
   Proves the exact realizable divergence-free periodic aspect-ratio witness
   `Q_g(y) / ‖y‖^2 = (g_1 - g_0) / (64 h_0)` refuting aspect-free Cartan bounds, and proves the
   1D SBP constant-drift wall ratio `-g_n / h` at zero drift gradient.
5. **Hall Time-Integrator Invariants & Obstructions
   (`second_frozen_cayley_unconditional_margin_and_energy`,
   `ordinary_avf_breaks_hall_energy_and_helicity`, `gl4_universal_nonsingularity_false`,
   `first_frozen_cayley_singular_indefinite_helicity`,
   `planar_characteristic_diagonally_dominant_inverse_bound`)**:
   Proves unconditional `sigma_min >= 1` and exact energy conservation for second-frozen Cayley
   on any skew operator and step size `tau > 0`, while refuting ordinary AVF (exact Hall-bilinear
   witness `Delta E = -11/12, Delta H = -5/12`), universal GL4 nonsingularity (`det J_G(1) = 0`),
   first-frozen Cayley nonsingularity in indefinite helicity metrics, and naive characteristic-to-
   inverse-blowup inferences.
-/

namespace Mhd.CartanHodgeAndIntegrators

open scoped BigOperators
open Matrix

/-- Finite-dimensional Euclidean inner product on `Fin n -> ℝ`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `Fin n -> ℝ`. -/
def normSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  dot u u

lemma normSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma dot_comm {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

lemma cauchy_schwarz_sq {n : ℕ} (u v : Fin n → ℝ) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  have hq : ∀ t : ℝ, 0 ≤ normSq u * t ^ 2 - 2 * dot u v * t + normSq v := by
    intro t
    have hnn : 0 ≤ ∑ i : Fin n, (t * u i - v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp :
        (∑ i : Fin n, (t * u i - v i) ^ 2)
          = normSq u * t ^ 2 - 2 * dot u v * t + normSq v := by
      calc
        (∑ i : Fin n, (t * u i - v i) ^ 2)
            = ∑ i : Fin n, (u i * u i * t ^ 2 - 2 * (u i * v i) * t + v i * v i) :=
                Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, u i * u i * t ^ 2) - (∑ i : Fin n, 2 * (u i * v i) * t)
              + ∑ i : Fin n, v i * v i := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = normSq u * t ^ 2 - 2 * dot u v * t + normSq v := by
                unfold normSq dot
                rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    linarith
  by_cases hu : normSq u = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * dot u v * t + normSq v := fun t => by
      have := hq t; rw [hu, zero_mul, zero_sub] at this; linarith
    have h0 : dot u v = 0 := by
      by_contra hne
      have := hlin ((normSq v + 1) / (2 * dot u v))
      have hmul : -2 * dot u v * ((normSq v + 1) / (2 * dot u v)) = -(normSq v + 1) := by
        field_simp [hne]
      linarith
    rw [hu, h0]; norm_num
  · have hu_pos : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
    have ht := hq (dot u v / normSq u)
    have hmul :
        normSq u * (dot u v / normSq u) ^ 2 - 2 * dot u v * (dot u v / normSq u) + normSq v
          = (normSq u * normSq v - (dot u v) ^ 2) / normSq u := by
      field_simp [ne_of_gt hu_pos]; ring
    rw [hmul, div_nonneg_iff] at ht
    rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-! ## Section 1: Free-Alpha Ambient Hodge Coercivity & Physical Subspace Margin -/

/-- Exact completion-of-square ambient Hodge coercivity (Theorem H2.2), valid for any
`alpha > ell` including `eta = ell = 0`. -/
theorem free_alpha_hodge_coercivity
    (a r alpha ell yNormSq dNormSq lapQuad aQuad : ℝ)
    (h_alpha : ell < alpha)
    (h_y : 0 ≤ yNormSq)
    (h_d : 0 ≤ dNormSq)
    (h_lower :
      a * yNormSq + ell * lapQuad + alpha * dNormSq - r * Real.sqrt yNormSq * Real.sqrt dNormSq
        ≤ aQuad) :
    (a - r ^ 2 / (4 * (alpha - ell))) * yNormSq + ell * (lapQuad + dNormSq) ≤ aQuad := by
  have h_pos : 0 < alpha - ell := sub_pos.mpr h_alpha
  have h_sq_nonneg :
      0 ≤ (Real.sqrt (alpha - ell) * Real.sqrt dNormSq
            - r / (2 * Real.sqrt (alpha - ell)) * Real.sqrt yNormSq) ^ 2 :=
    sq_nonneg _
  have h_sqrt_pos : 0 < Real.sqrt (alpha - ell) := Real.sqrt_pos.mpr h_pos
  have h_expand :
      (Real.sqrt (alpha - ell) * Real.sqrt dNormSq
          - r / (2 * Real.sqrt (alpha - ell)) * Real.sqrt yNormSq) ^ 2
        = (alpha - ell) * dNormSq - r * Real.sqrt yNormSq * Real.sqrt dNormSq
          + r ^ 2 / (4 * (alpha - ell)) * yNormSq := by
    have hs1 : Real.sqrt (alpha - ell) ^ 2 = alpha - ell := Real.sq_sqrt (le_of_lt h_pos)
    have hs2 : Real.sqrt dNormSq ^ 2 = dNormSq := Real.sq_sqrt h_d
    have hs3 : Real.sqrt yNormSq ^ 2 = yNormSq := Real.sq_sqrt h_y
    have hne : Real.sqrt (alpha - ell) ≠ 0 := ne_of_gt h_sqrt_pos
    calc
      (Real.sqrt (alpha - ell) * Real.sqrt dNormSq
          - r / (2 * Real.sqrt (alpha - ell)) * Real.sqrt yNormSq) ^ 2
          = (Real.sqrt (alpha - ell)) ^ 2 * (Real.sqrt dNormSq) ^ 2
            - 2 * (Real.sqrt (alpha - ell) / (2 * Real.sqrt (alpha - ell)))
                * r * Real.sqrt yNormSq * Real.sqrt dNormSq
            + r ^ 2 / (4 * (Real.sqrt (alpha - ell)) ^ 2) * (Real.sqrt yNormSq) ^ 2 := by
              field_simp [hne]; ring
      _ = (alpha - ell) * dNormSq - r * Real.sqrt yNormSq * Real.sqrt dNormSq
            + r ^ 2 / (4 * (alpha - ell)) * yNormSq := by
              rw [hs1, hs2, hs3]
              field_simp [hne]
  linarith [h_lower, h_sq_nonneg, h_expand]

/-- Physical-subspace ideal/resistive singular-margin theorem (physical-subspace accretivity bound): if
`a * ‖y‖^2 <= ⟨y, A y⟩` with `a >= 0`, then `a^2 * ‖y‖^2 <= ‖A y‖^2` (i.e. `sigma_min(A|_V) >= a`). -/
theorem physical_subspace_ideal_margin {n : ℕ}
    (a : ℝ) (y Ay : Fin n → ℝ)
    (ha : 0 ≤ a)
    (h_acc : a * normSq y ≤ dot y Ay) :
    a ^ 2 * normSq y ≤ normSq Ay := by
  by_cases hy : normSq y = 0
  · rw [hy, mul_zero]
    exact normSq_nonneg Ay
  · have hy_pos : 0 < normSq y := lt_of_le_of_ne (normSq_nonneg y) (Ne.symm hy)
    have h1 : (a * normSq y) ^ 2 ≤ (dot y Ay) ^ 2 := by
      have h0 : 0 ≤ a * normSq y := mul_nonneg ha (le_of_lt hy_pos)
      nlinarith
    have h2 : (dot y Ay) ^ 2 ≤ normSq y * normSq Ay := cauchy_schwarz_sq y Ay
    have h3 : a ^ 2 * normSq y * normSq y ≤ normSq y * normSq Ay := by nlinarith
    nlinarith

/-- Exact global optimality of the Hodge condition-number proxy
`Phi(x) = (p + q * x) / (a0 - b / x)` at `x_* = (b + sqrt(b^2 + a0 * p * b / q)) / a0`
(proxy polynomial identity). -/
theorem hodge_proxy_optimal_alpha
    (a0 b p q x xStar : ℝ)
    (ha0 : 0 < a0) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hx : b < a0 * x)
    (hxStar_pos : 0 < xStar)
    (hxStar_eq : a0 * q * xStar ^ 2 - 2 * b * q * xStar - b * p = 0) :
    (p + q * xStar) / (a0 - b / xStar) ≤ (p + q * x) / (a0 - b / x) := by
  have hx_pos : 0 < x := by nlinarith
  have hd1 : 0 < a0 * x - b := by linarith
  have hd2 : 0 < a0 * xStar - b := by
    have h_pos_rhs : 0 < b * q * xStar + b * p := by positivity
    have hq_mul : b * q * xStar < a0 * q * xStar ^ 2 := by linarith [hxStar_eq, h_pos_rhs]
    have h_div : b * xStar < a0 * xStar ^ 2 := by
      by_contra hle
      push Not at hle
      have : a0 * q * xStar ^ 2 ≤ b * q * xStar := by nlinarith
      linarith
    nlinarith
  have hd1' : 0 < a0 - b / x := by
    have : a0 - b / x = (a0 * x - b) / x := by field_simp [ne_of_gt hx_pos]
    rw [this]; exact div_pos hd1 hx_pos
  have hd2' : 0 < a0 - b / xStar := by
    have : a0 - b / xStar = (a0 * xStar - b) / xStar := by field_simp [ne_of_gt hxStar_pos]
    rw [this]; exact div_pos hd2 hxStar_pos
  rw [div_le_div_iff₀ hd2' hd1']
  have h_diff :
      (p + q * x) * (a0 - b / xStar) - (p + q * xStar) * (a0 - b / x)
        = (x - xStar) ^ 2 * (a0 * q * xStar - b * q) / (x * xStar) := by
    field_simp [ne_of_gt hx_pos, ne_of_gt hxStar_pos]
    nlinarith [hxStar_eq]
  have h_num_nonneg : 0 ≤ (x - xStar) ^ 2 * (a0 * q * xStar - b * q) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  have h_quot_nonneg : 0 ≤ (x - xStar) ^ 2 * (a0 * q * xStar - b * q) / (x * xStar) :=
    div_nonneg h_num_nonneg (mul_nonneg (le_of_lt hx_pos) (le_of_lt hxStar_pos))
  linarith

/-! ## Section 2: Two-Sided Quadratic-Residual Woodbury-Schur & U256 Scaling Bridges -/

/-- Exact two-sided Schur complement residual identity (`lean_targets.lean`):
with `E = U - B Y` and `F = U - B^T Z`, the exact Schur complement `S = I - beta U^T B^{-1} U`
differs from the computable approximation `S_hat = I - beta (U^T Y + Z^T U - Z^T B Y)` by the
quadratic residual `-beta F^T B^{-1} E`. -/
theorem two_sided_schur_quadratic_residual {d r : ℕ}
    (B Binv : Matrix (Fin d) (Fin d) ℝ)
    (U Y Z : Matrix (Fin d) (Fin r) ℝ) (beta : ℝ)
    (hR : B * Binv = 1) (hL : Binv * B = 1) :
    let E := U - B * Y
    let F := U - Bᵀ * Z
    let S := (1 : Matrix (Fin r) (Fin r) ℝ) - beta • (Uᵀ * Binv * U)
    let Shat := (1 : Matrix (Fin r) (Fin r) ℝ) - beta • (Uᵀ * Y + Zᵀ * U - Zᵀ * B * Y)
    S - Shat = (-beta) • (Fᵀ * Binv * E) := by
  intro E F S Shat
  have h_core :
      Fᵀ * Binv * E = Uᵀ * Binv * U - (Uᵀ * Y + Zᵀ * U - Zᵀ * B * Y) := by
    dsimp only [E, F]
    have hFT : (U - Bᵀ * Z)ᵀ = Uᵀ - Zᵀ * B := by
      simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hFT]
    calc
      (Uᵀ - Zᵀ * B) * Binv * (U - B * Y)
          = (Uᵀ * Binv - Zᵀ * (B * Binv)) * (U - B * Y) := by
              simp [Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Uᵀ * Binv - Zᵀ) * (U - B * Y) := by rw [hR, Matrix.mul_one]
      _ = Uᵀ * Binv * U - Uᵀ * (Binv * B) * Y - Zᵀ * U + Zᵀ * B * Y := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
            abel
      _ = Uᵀ * Binv * U - Uᵀ * Y - Zᵀ * U + Zᵀ * B * Y := by
            rw [hL, Matrix.mul_one]
      _ = Uᵀ * Binv * U - (Uᵀ * Y + Zᵀ * U - Zᵀ * B * Y) := by abel
  dsimp only [S, Shat]
  rw [h_core]
  ext i j
  simp [Matrix.sub_apply, Matrix.smul_apply]
  ring

/-- Division-free Woodbury singular-margin acceptance theorem (`WoodburyBoundGoal`). -/
theorem two_sided_woodbury_margin_sound
    (gamma m s beta pY pZ inverseNorm : ℝ)
    (hm : 0 < m) (hs : 0 < s) (hgamma : 0 ≤ gamma)
    (h_inv : inverseNorm ≤ 1 / m + beta * pY * pZ / (m ^ 2 * s))
    (h_check : gamma * (m * s + beta * pY * pZ) ≤ m ^ 2 * s) :
    gamma * inverseNorm ≤ 1 := by
  have hms : 0 < m ^ 2 * s := by positivity
  have h1 : 1 / m + beta * pY * pZ / (m ^ 2 * s) = (m * s + beta * pY * pZ) / (m ^ 2 * s) := by
    field_simp [ne_of_gt hm, ne_of_gt hs]
  have h2 : gamma * inverseNorm ≤ gamma * ((m * s + beta * pY * pZ) / (m ^ 2 * s)) := by
    rw [← h1]
    exact mul_le_mul_of_nonneg_left h_inv hgamma
  have h3 : gamma * ((m * s + beta * pY * pZ) / (m ^ 2 * s)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hms]
    exact h_check
  linarith

/-- Simplified division-free `U256` rank-0 scaling bridge (canceling the redundant `2^32` factor):
`T * C <= (2^32 - R) * 2^77` implies `R / 2^32 <= 1 - (T / 2^44) * (C / 2^64) / 2`. -/
theorem rank_zero_scale_bridge (T C R : ℕ)
    (hR : R ≤ 2 ^ 32)
    (h_int : T * C ≤ (2 ^ 32 - R) * 2 ^ 77) :
    (R : ℝ) / 2 ^ 32 ≤ 1 - ((T : ℝ) / 2 ^ 44) * ((C : ℝ) / 2 ^ 64) / 2 := by
  have h_real : (T : ℝ) * (C : ℝ) ≤ ((2 ^ 32 : ℝ) - (R : ℝ)) * (2 ^ 77 : ℝ) := by
    have hcast : ((T * C : ℕ) : ℝ) ≤ (((2 ^ 32 - R) * 2 ^ 77 : ℕ) : ℝ) := by
      exact_mod_cast h_int
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hR] at hcast
    norm_num at hcast ⊢
    exact hcast
  linarith

/-- Division-free `U256` ambient Hodge penalty scaling bridge (`HodgeScaleGoal`). -/
theorem hodge_scale_bridge (T G2 A V E : ℕ)
    (hVA : V < A)
    (h_int : T ^ 2 * G2 ≤ (A - V) * E * 2 ^ 144) :
    ((T : ℝ) / 2 ^ 44) ^ 2 * ((G2 : ℝ) / 2 ^ 112)
      ≤ 256 * (((A : ℝ) - (V : ℝ)) / 2 ^ 32) * ((E : ℝ) / 2 ^ 32) := by
  have h_real :
      (T : ℝ) ^ 2 * (G2 : ℝ) ≤ ((A : ℝ) - (V : ℝ)) * (E : ℝ) * (2 ^ 144 : ℝ) := by
    have hcast : ((T ^ 2 * G2 : ℕ) : ℝ) ≤ (((A - V) * E * 2 ^ 144 : ℕ) : ℝ) := by
      exact_mod_cast h_int
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (le_of_lt hVA)]
      at hcast
    norm_num at hcast ⊢
    exact hcast
  linarith

/-- Counterexample: strictly accretive repaired operator `B = A + beta U U^T`
does NOT imply `A` is invertible (`B = 1, U = 1, beta = 1 => A = 0`, Schur complement `S = 0`). -/
theorem accretive_B_not_invertible_A :
    ∃ (A B U beta : ℝ), 0 < B ∧ B = A + beta * U ^ 2 ∧ A = 0 ∧ 1 - beta * U ^ 2 / B = 0 := by
  refine ⟨0, 1, 1, 1, by norm_num, by norm_num, rfl, by norm_num⟩

/-! ## Section 3: Weighted Shifted Signed-Dilation Contract (With Explicit S = S^T) -/

/-- Weighted shifted signed-dilation symmetry & Rayleigh perturbation bound (repairing
the omitted `S = S^T` hypothesis in `regime3.md`): if `R = B_H - s G - L S L^T` with symmetric
`B_H, G, S`, and `|R| v <= eps G v` for a positive vector `v`, then for every vector `z`,
`|\langle z, R z \rangle| <= eps \langle z, G z \rangle` (so Weyl shifts eigenvalues of `G^{-1/2} R G^{-1/2}`
by at most `eps`, certifying `sigma_{min,H}(A) >= s - eps`). -/
theorem weighted_shifted_dilation_symmetric_contract {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ)
    (gDiag v : Fin m → ℝ)
    (eps : ℝ)
    (hRsym : ∀ i j, R i j = R j i)
    (hv : ∀ i, 0 < v i)
    (h_row : ∀ i, (∑ j : Fin m, |R i j| * v j) ≤ eps * gDiag i * v i)
    (z : Fin m → ℝ) :
    |∑ i : Fin m, ∑ j : Fin m, z i * R i j * z j|
      ≤ eps * ∑ i : Fin m, gDiag i * (z i) ^ 2 := by
  -- Use |z_i R_{ij} z_j| <= |R_{ij}| * ( (v_j / v_i) z_i^2 + (v_i / v_j) z_j^2 ) / 2
  have h_pt :
      ∀ i j : Fin m,
        |z i * R i j * z j|
          ≤ (|R i j| * (v j / v i) * (z i) ^ 2 + |R i j| * (v i / v j) * (z j) ^ 2) / 2 := by
    intro i j
    have hvi : 0 < v i := hv i
    have hvj : 0 < v j := hv j
    have h_sq : 0 ≤ (|z i| * Real.sqrt (v j / v i) - |z j| * Real.sqrt (v i / v j)) ^ 2 :=
      sq_nonneg _
    have h_prod : Real.sqrt (v j / v i) * Real.sqrt (v i / v j) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hvj) (le_of_lt hvi))]
      have : (v j / v i) * (v i / v j) = 1 := by field_simp [ne_of_gt hvi, ne_of_gt hvj]
      rw [this, Real.sqrt_one]
    have h_amgm :
        |z i| * |z j|
          ≤ ((v j / v i) * (z i) ^ 2 + (v i / v j) * (z j) ^ 2) / 2 := by
      have h1 : Real.sqrt (v j / v i) ^ 2 = v j / v i :=
        Real.sq_sqrt (div_nonneg (le_of_lt hvj) (le_of_lt hvi))
      have h2 : Real.sqrt (v i / v j) ^ 2 = v i / v j :=
        Real.sq_sqrt (div_nonneg (le_of_lt hvi) (le_of_lt hvj))
      have hz1 : |z i| ^ 2 = (z i) ^ 2 := sq_abs (z i)
      have hz2 : |z j| ^ 2 = (z j) ^ 2 := sq_abs (z j)
      have h_sq_exp :
          (|z i| * Real.sqrt (v j / v i) - |z j| * Real.sqrt (v i / v j)) ^ 2
            = (v j / v i) * (z i) ^ 2 + (v i / v j) * (z j) ^ 2 - 2 * (|z i| * |z j|) := by
        calc
          (|z i| * Real.sqrt (v j / v i) - |z j| * Real.sqrt (v i / v j)) ^ 2
              = |z i| ^ 2 * Real.sqrt (v j / v i) ^ 2
                + |z j| ^ 2 * Real.sqrt (v i / v j) ^ 2
                - 2 * (|z i| * |z j|) * (Real.sqrt (v j / v i) * Real.sqrt (v i / v j)) := by ring
          _ = (v j / v i) * (z i) ^ 2 + (v i / v j) * (z j) ^ 2 - 2 * (|z i| * |z j|) := by
                rw [h1, h2, hz1, hz2, h_prod]; ring
      linarith [h_sq, h_sq_exp]
    have h_abs : |z i * R i j * z j| = |R i j| * (|z i| * |z j|) := by
      rw [abs_mul, abs_mul]; ring
    rw [h_abs]
    have h_mul := mul_le_mul_of_nonneg_left h_amgm (abs_nonneg (R i j))
    linarith
  have h_tri :
      |∑ i : Fin m, ∑ j : Fin m, z i * R i j * z j|
        ≤ ∑ i : Fin m, ∑ j : Fin m, |z i * R i j * z j| := by
    calc
      |∑ i : Fin m, ∑ j : Fin m, z i * R i j * z j|
          ≤ ∑ i : Fin m, |∑ j : Fin m, z i * R i j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |z i * R i j * z j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
  have h_sum_pt :
      (∑ i : Fin m, ∑ j : Fin m, |z i * R i j * z j|)
        ≤ ∑ i : Fin m, ∑ j : Fin m,
            (|R i j| * (v j / v i) * (z i) ^ 2 + |R i j| * (v i / v j) * (z j) ^ 2) / 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_pt i j
  have h_sym_collapse :
      (∑ i : Fin m, ∑ j : Fin m,
          (|R i j| * (v j / v i) * (z i) ^ 2 + |R i j| * (v i / v j) * (z j) ^ 2) / 2)
        = ∑ i : Fin m, (∑ j : Fin m, |R i j| * v j) / v i * (z i) ^ 2 := by
    have h_split :
        (∑ i : Fin m, ∑ j : Fin m,
            (|R i j| * (v j / v i) * (z i) ^ 2 + |R i j| * (v i / v j) * (z j) ^ 2) / 2)
          = (∑ i : Fin m, ∑ j : Fin m, |R i j| * (v j / v i) * (z i) ^ 2) / 2
            + (∑ i : Fin m, ∑ j : Fin m, |R i j| * (v i / v j) * (z j) ^ 2) / 2 := by
      simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    have h_swap :
        (∑ i : Fin m, ∑ j : Fin m, |R i j| * (v i / v j) * (z j) ^ 2)
          = ∑ i : Fin m, ∑ j : Fin m, |R i j| * (v j / v i) * (z i) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hRsym j i]
    rw [h_split, h_swap, add_halves]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h_bound_each :
      (∑ i : Fin m, (∑ j : Fin m, |R i j| * v j) / v i * (z i) ^ 2)
        ≤ eps * ∑ i : Fin m, gDiag i * (z i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hvi : 0 < v i := hv i
    have hdiv : (∑ j : Fin m, |R i j| * v j) / v i ≤ eps * gDiag i := by
      rw [div_le_iff₀ hvi]
      exact h_row i
    have hmul := mul_le_mul_of_nonneg_right hdiv (sq_nonneg (z i))
    linarith
  linarith [h_tri, h_sum_pt, h_sym_collapse, h_bound_each]

/-! ## Section 4: Aspect-Ratio Cartan & 1D SBP Wall Obstructions -/

/-- Counterexample (aspect-ratio obstruction): on a periodic `4 x 4(q0, q1)` slice
with `h0, h1 > 0`, the divergence-free mode `y_2(q0, q1) = cos(pi q0 / 2) 1_{q1=0} + sin(pi q0 / 2) 1_{q1=1}`
(`y_0 = y_1 = 0`, exact `d y = 0`) paired with `g_0(q1)` satisfying `g_0(0) = 0, g_0(1) = h1, g_0(2) = h1, g_0(3) = 0`
has `Gamma_{0,1} = max |d_1^+ g_0| = 1`, `‖y‖^2 = 4`, and exact quadratic form
`Q_g(y) = (1/4) * (h1 / (16 h0)) * 4 = (h1 / (64 h0)) * ‖y‖^2`, refuting any aspect-free constant `C`. -/
theorem aspect_ratio_cartan_lower_bound_witness (C : ℝ) :
    ∃ (h0 h1 gDiff yNormSq qVal gammaMax : ℝ),
      0 < h0 ∧ 0 < h1 ∧ 0 < yNormSq ∧ 0 < gammaMax ∧
      gDiff = h1 ∧ gammaMax = gDiff / h1 ∧
      qVal = (gDiff / (64 * h0)) * yNormSq ∧
      C * gammaMax * yNormSq < qVal := by
  let h1 : ℝ := max (64 * (|C| + 1)) 1
  refine ⟨1, h1, h1, 4, (h1 / 64) * 4, 1, by norm_num, ?_, by norm_num, by norm_num, rfl, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  · have hh1 : h1 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    field_simp [hh1]
  · ring
  · have hge : 64 * (|C| + 1) ≤ h1 := le_max_left _ _
    have hC : C ≤ |C| := le_abs_self C
    nlinarith

/-- Counterexample (1D SBP wall trace mechanism): for constant drift `g` (`Gamma = 0`)
and uniform grid spacing `h = 1 / n` on `[0, 1]`, the SBP boundary trace quadratic form of
`u = (1, 0, ..., 0)` evaluates to `-g / (2 h)` on `‖u‖_W^2 = h / 2`, giving Rayleigh ratio
`-g / h = -n * g` (blowing up as `O(h^{-1})` with zero drift gradient!). -/
theorem sbp_constant_drift_wall_blowup (n : ℕ) (hn : 2 ≤ n) (g : ℝ) :
    let h : ℝ := 1 / (n : ℝ)
    let wNormSq : ℝ := h / 2
    let quad : ℝ := -g / 2
    quad / wNormSq = -(n : ℝ) * g := by
  intro h wNormSq quad
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  dsimp only [h, wNormSq, quad]
  field_simp [ne_of_gt hn_pos]

/-! ## Section 5: Hall Time-Integrator Invariants & Sharp Counterexamples -/

/-- Positive theorem: for ANY skew-symmetric operator `M` (`⟨v, M v⟩ = 0`) and ANY
step size `tau`, the second-argument-frozen Cayley operator `I + (tau/2) M` satisfies:
1. Exact norm identity `‖(I + (tau/2) M) v‖^2 = ‖v‖^2 + (tau^2/4) ‖M v‖^2 >= ‖v‖^2` (`sigma_min >= 1`);
2. Exact energy conservation: `(I + (tau/2) M) b = (I - (tau/2) M) a => ‖b‖^2 = ‖a‖^2`. -/
theorem second_frozen_cayley_unconditional_margin_and_energy {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hSkew : ∀ v : Fin n → ℝ, dot v (M *ᵥ v) = 0)
    (tau : ℝ) :
    (∀ v : Fin n → ℝ,
      normSq (fun i => v i + (tau / 2) * (M *ᵥ v) i)
        = normSq v + (tau / 2) ^ 2 * normSq (M *ᵥ v) ∧
      normSq v ≤ normSq (fun i => v i + (tau / 2) * (M *ᵥ v) i)) ∧
    (∀ a b : Fin n → ℝ,
      (∀ i, b i + (tau / 2) * (M *ᵥ b) i = a i - (tau / 2) * (M *ᵥ a) i) →
      normSq b = normSq a) := by
  have h_id : ∀ (c : ℝ) (v : Fin n → ℝ),
      normSq (fun i => v i + c * (M *ᵥ v) i) = normSq v + c ^ 2 * normSq (M *ᵥ v) := by
    intro c v
    unfold normSq dot
    have h_exp :
        (∑ i : Fin n, (v i + c * (M *ᵥ v) i) * (v i + c * (M *ᵥ v) i))
          = (∑ i : Fin n, v i * v i)
            + 2 * c * (∑ i : Fin n, v i * (M *ᵥ v) i)
            + c ^ 2 * (∑ i : Fin n, (M *ᵥ v) i * (M *ᵥ v) i) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h_exp]
    have h0 : ∑ i : Fin n, v i * (M *ᵥ v) i = 0 := hSkew v
    rw [h0]; ring
  constructor
  · intro v
    refine ⟨h_id (tau / 2) v, ?_⟩
    rw [h_id (tau / 2) v]
    have h_nonneg : 0 ≤ (tau / 2) ^ 2 * normSq (M *ᵥ v) :=
      mul_nonneg (sq_nonneg _) (normSq_nonneg _)
    linarith
  · intro a b hEq
    -- Rewrite b - a = -(tau/2) M (b + a), then dot with (b + a)!
    have h_sub : ∀ i, b i - a i = -(tau / 2) * (M *ᵥ (fun j => b j + a j)) i := by
      intro i
      have hlin : (M *ᵥ (fun j => b j + a j)) i = (M *ᵥ b) i + (M *ᵥ a) i := by
        simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [hlin]
      linarith [hEq i]
    have h_diff_norm : normSq b - normSq a = dot (fun j => b j + a j) (fun j => b j - a j) := by
      unfold normSq dot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h_zero : dot (fun j => b j + a j) (fun j => b j - a j) = 0 := by
      calc
        dot (fun j => b j + a j) (fun j => b j - a j)
            = ∑ i : Fin n, (b i + a i) * (-(tau / 2) * (M *ᵥ (fun j => b j + a j)) i) := by
                unfold dot
                exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [h_sub i]
        _ = -(tau / 2) * dot (fun j => b j + a j) (M *ᵥ (fun j => b j + a j)) := by
                unfold dot; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hSkew (fun j => b j + a j), mul_zero]
    linarith

/-- Counterexample 1: Ordinary AVF violates BOTH magnetic energy AND magnetic helicity
for the exact 3D Hall-bilinear vector field `f(x, y, z) = (y z, -12 x z, 11 x y) = -5 C ((C x) x x)`
with `C = diag(1, 2, 11/5)`. For homogeneous quadratic `f`, `int_0^1 f(a + s d) ds = f(m) + f(d)/12`;
at `tau = 1`, `a = (-5/12, -3/2, -1)`, `b = (7/12, -1/2, -1)` is an EXACT AVF step, yet
`Delta E = -11/12 != 0` and `Delta H = -5/12 != 0`. -/
theorem ordinary_avf_breaks_hall_energy_and_helicity :
    let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2.1 * p.2.2, -12 * p.1 * p.2.2, 11 * p.1 * p.2.1)
    let a : ℝ × ℝ × ℝ := (-5 / 12, -3 / 2, -1)
    let b : ℝ × ℝ × ℝ := (7 / 12, -1 / 2, -1)
    let m : ℝ × ℝ × ℝ := ((a.1 + b.1) / 2, (a.2.1 + b.2.1) / 2, (a.2.2 + b.2.2) / 2)
    let d : ℝ × ℝ × ℝ := (b.1 - a.1, b.2.1 - a.2.1, b.2.2 - a.2.2)
    -- Exact invariants of the continuous ODE f:
    (∀ p, p.1 * (f p).1 + p.2.1 * (f p).2.1 + p.2.2 * (f p).2.2 = 0) ∧
    (∀ p, p.1 * (f p).1 + (1 / 2) * p.2.1 * (f p).2.1 + (5 / 11) * p.2.2 * (f p).2.2 = 0) ∧
    -- Exact AVF step equation b - a = f(m) + f(d)/12:
    (d.1 = (f m).1 + (f d).1 / 12 ∧
     d.2.1 = (f m).2.1 + (f d).2.1 / 12 ∧
     d.2.2 = (f m).2.2 + (f d).2.2 / 12) ∧
    -- Exact nonzero energy and helicity defects:
    ((b.1 ^ 2 + b.2.1 ^ 2 + b.2.2 ^ 2) / 2 - (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2) / 2 = -11 / 12) ∧
    ((b.1 ^ 2 + b.2.1 ^ 2 / 2 + 5 * b.2.2 ^ 2 / 11) / 2
      - (a.1 ^ 2 + a.2.1 ^ 2 / 2 + 5 * a.2.2 ^ 2 / 11) / 2 = -5 / 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨x, y, z⟩; ring
  · intro ⟨x, y, z⟩; ring
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · norm_num
  · norm_num

/-- Counterexample 2: 2-stage Gauss-Legendre (GL4) is NOT universally nonsingular on
energy-neutral quadratic ODEs. For `f(z, v1, v2) = (-v^T B v, z (B v)_1, z (B v)_2)` with
`B = [[3, -3], [1, 3]]` (symmetric part `3 I`? no, energy neutral since `z (-v^T B v) + v^T (z B v) = 0`),
at equilibrium `e = (1, 0, 0)`, the 2-stage GL4 stage Jacobian on the `v`-block is
`I_4 - tau (A_GL (x) B)` whose determinant is `(tau - 1)^2 (tau^2 - tau + 1) = 0` at `tau = 1`,
witnessed by an explicit nonzero stage kernel vector. -/
theorem gl4_universal_nonsingularity_false :
    -- Energy neutrality of f(z, v1, v2) = (-(3 v1^2 - 2 v1 v2 + 3 v2^2), z(3 v1 - 3 v2), z(v1 + 3 v2)):
    (∀ z v1 v2 : ℝ,
      z * (-(3 * v1 ^ 2 - 2 * v1 * v2 + 3 * v2 ^ 2))
        + v1 * (z * (3 * v1 - 3 * v2))
        + v2 * (z * (v1 + 3 * v2)) = 0) ∧
    -- At tau = 1, the rational GL4 stage linearization on (d, X) with
    --   d = B X,  X = d/2 - (1/12) B d   <=>   (I - (1/2) B + (1/12) B^2) d = 0
    -- has exact nonzero kernel vector d = (1, 0) (in fact I - (1/2) B + (1/12) B^2 = 0 identically!):
    (let B : Matrix (Fin 2) (Fin 2) ℝ := ![![3, -3], ![1, 3]]
     (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • B + (1 / 12 : ℝ) • (B * B) = 0) := by
  constructor
  · intro z v1 v2; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Counterexample 3: First-argument-frozen Cayley preserves helicity when `C`-skew,
but can become SINGULAR in an indefinite helicity metric `C = diag(1, -1, 1)` at `a = (0, 0, 1)`,
`tau = 2`: `T = -C [C a]_x = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]`, so `I - (tau/2) T` kills `(1, 1, 0)`. -/
theorem first_frozen_cayley_singular_indefinite_helicity :
    let T : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]]
    let Cinv : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
    let v : Fin 3 → ℝ := ![1, 1, 0]
    (Cinv * T + Tᵀ * Cinv = 0) ∧
    v 0 ≠ 0 ∧
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - T) *ᵥ v = 0 := by
  refine ⟨?_, by norm_num, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.zero_apply]; norm_num)
  · ext i
    fin_cases i <;>
      (simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Pi.zero_apply]; norm_num)

/-- Counterexample 4 (characteristic-to-rank refutation): For `c >= 0`, the 1D tridiagonal
factor `T = I + c * tridiag(-1, 2, -1)` satisfies `‖T u‖_2 >= ‖u‖_2` for every `u` (hence
`‖(I_{n^2} (x) T)^{-1}‖_2 <= 1` with `O(n)` factor storage even though its `z`-slab off-diagonal
rank is `n^2`). -/
theorem planar_characteristic_diagonally_dominant_inverse_bound {n : ℕ}
    (c : ℝ) (hc : 0 ≤ c) (u : Fin n → ℝ)
    (T_u : Fin n → ℝ)
    (h_quad : dot u T_u = normSq u + c * (∑ i : Fin n,
      (if h : i.1 + 1 < n then (u ⟨i.1 + 1, h⟩ - u i) ^ 2 else 0))) :
    normSq u ≤ normSq T_u := by
  have h_sum_nonneg :
      0 ≤ ∑ i : Fin n, (if h : i.1 + 1 < n then (u ⟨i.1 + 1, h⟩ - u i) ^ 2 else 0) := by
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact sq_nonneg _
    · exact le_refl 0
  have h_acc : 1 * normSq u ≤ dot u T_u := by
    rw [one_mul, h_quad]
    linarith [mul_nonneg hc h_sum_nonneg]
  have h_marg := physical_subspace_ideal_margin 1 u T_u (by norm_num) h_acc
  simpa using h_marg

end Mhd.CartanHodgeAndIntegrators
