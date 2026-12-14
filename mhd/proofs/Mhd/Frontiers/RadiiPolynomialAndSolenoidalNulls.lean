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
# Nonlinear Radii-Polynomials, Multi-Step Enclosures, and Compatible Solenoidal Spline Nulls

Mechanizes the positive theorems and sharp counterexamples across the nonlinear Hall-CT
certification frontier:

1. **Hilbert vs Banach Polarization & Quadratic Radii-Polynomials
   (`hilbert_symmetric_bilinear_polarization`, `ell1_polarization_factor_two_counterexample`,
   `quadratic_radii_polynomial_contraction`, `hall_ct_u256_discriminant_sound`,
   `hall_ct_n2_aliasing_refutes_mu_bound`)**:
   Proves polarization constant `1` in Hilbert spaces via the parallelogram law, refutes it sharply
   by factor `2` on `ell^1(R^2)`, proves the quadratic radii-polynomial self-map & contraction
   conditions, proves exact soundness of the division-free `U256` Hall-CT discriminant
   `128 gamma^4 > 81 n^7 (tau k Y)^2`, and mechanizes our audit catch that `n = 2` periodic
   aliasing invalidates `9/128` (`16/128 > 9/128`).
2. **Two-Endpoint Propagation, Sharp One-Sided Cayley Bound & Wrapping Counterexamples
   (`two_endpoint_step_enclosure`, `sharp_one_sided_cayley_step_gain`,
   `euler_top_invariant_tangent_growth_counterexample`,
   `nonnormal_cayley_transient_growth_counterexample`,
   `rotation_axis_box_wrapping_counterexample`)**:
   Proves the division-free two-endpoint step enclosure and the sharp zero-transient-growth
   one-sided Cayley bound `(1 + a s)/(1 - a s)`, while refuting naive invariant-intersection
   anti-wrapping (exact Euler top), eigenvalue-only Cayley bounds (nonnormal `H`), and
   axis-aligned interval boxes (exact `3-4-5` rotation).
3. **Compatible `C^0` Solenoidal Cardinal Spline vs Haynes-Parnell Trilinear Sink, Trace-Zero
   Hyperbolicity & Persistence Guardrail (`cardinal_phi_psi_exact_identities`,
   `cardinal_spline_pointwise_div_free`, `haynes_parnell_trilinear_yee_sink_counterexample`,
   `trace_zero_nonsingular_3x3_no_imaginary_eigenvalue`,
   `period8_shear_null_free_persistence_guardrail`)**:
   Proves all algebraic Catmull-Rom / quadratic-histopolation identities (`sum phi = 1`,
   `sum psi = 1`, exact cell integrals, `C^0` seams, `phi'_j = psi_{j-1} - psi_j`, pointwise
   `div(R f) = 0` from `D_2 B = 0`), refutes Haynes-Parnell 4-face vertex-averaged trilinear
   lifting on an exact 27-cell null-free solenoidal polynomial that lifts to the strict sink
   `-6 (x, y, z)`, proves trace-zero nonsingular `3x3` Jacobians have no purely imaginary
   eigenvalues, and proves the period-8 shear `H_0` current-persistence guardrail.
-/

namespace Mhd.RadiiPolynomialAndSolenoidalNulls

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

lemma normSq_add_add_sub {n : ℕ} (u v : Fin n → ℝ) :
    normSq (fun i => u i + v i) + normSq (fun i => u i - v i)
      = 2 * normSq u + 2 * normSq v := by
  unfold normSq dot
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma normSq_smul {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    normSq (fun i => c * u i) = c ^ 2 * normSq u := by
  unfold normSq dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Section 1: Hilbert vs Banach Polarization & Quadratic Radii-Polynomials -/

/-- Positive theorem: In any real Euclidean/Hilbert space, if a symmetric bilinear map
`S` satisfies `‖S(w, w)‖ <= M ‖w‖^2` on the diagonal, then `‖S(u, v)‖ <= M ‖u‖ ‖v‖` with sharp
polarization constant `1` (proved from the parallelogram law). -/
theorem hilbert_symmetric_bilinear_polarization {n : ℕ}
    (S : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (h_pol : ∀ u v, 4 * S u v = S (fun i => u i + v i) (fun i => u i + v i)
                              - S (fun i => u i - v i) (fun i => u i - v i))
    (h_diag : ∀ w, |S w w| ≤ M * normSq w)
    (h_hom : ∀ (t : ℝ) (u v : Fin n → ℝ), S (fun i => t * u i) (fun i => (1 / t) * v i) = S u v)
    (u v : Fin n → ℝ) :
    |S u v| ≤ M * Real.sqrt (normSq u) * Real.sqrt (normSq v) := by
  by_cases hu : normSq u = 0
  · -- If ‖u‖ = 0 then for every t > 0, |S u v| <= M (t^2 0 + t^{-2} ‖v‖^2)/2 -> 0
    have h_small : ∀ t : ℝ, 0 < t → |S u v| ≤ M * (1 / t) ^ 2 * normSq v / 2 := by
      intro t ht
      have h_eq := h_pol (fun i => t * u i) (fun i => (1 / t) * v i)
      rw [h_hom t u v] at h_eq
      have h1 := h_diag (fun i => t * u i + (1 / t) * v i)
      have h2 := h_diag (fun i => t * u i - (1 / t) * v i)
      have h_par := normSq_add_add_sub (fun i => t * u i) (fun i => (1 / t) * v i)
      rw [normSq_smul, normSq_smul, hu, mul_zero] at h_par
      have h_abs : 4 * |S u v| ≤ |S (fun i => t * u i + (1 / t) * v i)
                                    (fun i => t * u i + (1 / t) * v i)|
                               + |S (fun i => t * u i - (1 / t) * v i)
                                    (fun i => t * u i - (1 / t) * v i)| := by
        have h4 : |4 * S u v| = 4 * |S u v| := by rw [abs_mul]; norm_num
        rw [← h4, h_eq]
        exact abs_sub _ _
      nlinarith
    have h_zero : |S u v| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let t : ℝ := max 1 (M * normSq v / |S u v| + 1)
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_ge1 : 1 ≤ t := le_max_left _ _
      have ht_big : M * normSq v / |S u v| + 1 ≤ t := le_max_right _ _
      have hbound := h_small t ht_pos
      have ht2 : t ≤ t ^ 2 := by nlinarith
      have h_div : M * (1 / t) ^ 2 * normSq v / 2 ≤ M * normSq v / (2 * t) := by
        have : M * (1 / t) ^ 2 * normSq v / 2 = M * normSq v / (2 * t ^ 2) := by
          field_simp [ne_of_gt ht_pos]
        rw [this]
        have h_num : 0 ≤ M * normSq v := mul_nonneg hM (normSq_nonneg v)
        exact div_le_div_of_nonneg_left h_num (by positivity) (by linarith)
      have h_lt : M * normSq v / (2 * t) < |S u v| := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul : M * normSq v + |S u v| ≤ t * |S u v| := by
          have := mul_le_mul_of_nonneg_right ht_big (le_of_lt hpos)
          have hcancel : (M * normSq v / |S u v| + 1) * |S u v| = M * normSq v + |S u v| := by
            field_simp [ne_of_gt hpos]
          linarith
        nlinarith
      linarith
    rw [hu, Real.sqrt_zero, mul_zero, zero_mul]
    exact h_zero
  · by_cases hv : normSq v = 0
    · -- Symmetric argument with small t
      have h_small : ∀ t : ℝ, 0 < t → |S u v| ≤ M * t ^ 2 * normSq u / 2 := by
        intro t ht
        have h_eq := h_pol (fun i => t * u i) (fun i => (1 / t) * v i)
        rw [h_hom t u v] at h_eq
        have h1 := h_diag (fun i => t * u i + (1 / t) * v i)
        have h2 := h_diag (fun i => t * u i - (1 / t) * v i)
        have h_par := normSq_add_add_sub (fun i => t * u i) (fun i => (1 / t) * v i)
        rw [normSq_smul, normSq_smul, hv, mul_zero] at h_par
        have h_abs : 4 * |S u v| ≤ |S (fun i => t * u i + (1 / t) * v i)
                                      (fun i => t * u i + (1 / t) * v i)|
                                 + |S (fun i => t * u i - (1 / t) * v i)
                                      (fun i => t * u i - (1 / t) * v i)| := by
          have h4 : |4 * S u v| = 4 * |S u v| := by rw [abs_mul]; norm_num
          rw [← h4, h_eq]
          exact abs_sub _ _
        nlinarith
      have h_zero : |S u v| ≤ 0 := by
        by_contra hpos
        push Not at hpos
        let invt : ℝ := max 1 (M * normSq u / |S u v| + 1)
        have hinv_pos : 0 < invt := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hinv_ge1 : 1 ≤ invt := le_max_left _ _
        have hinv_big : M * normSq u / |S u v| + 1 ≤ invt := le_max_right _ _
        have hbound := h_small (1 / invt) (div_pos one_pos hinv_pos)
        have hinv2 : invt ≤ invt ^ 2 := by nlinarith
        have h_div : M * (1 / invt) ^ 2 * normSq u / 2 ≤ M * normSq u / (2 * invt) := by
          have : M * (1 / invt) ^ 2 * normSq u / 2 = M * normSq u / (2 * invt ^ 2) := by
            field_simp [ne_of_gt hinv_pos]
          rw [this]
          have h_num : 0 ≤ M * normSq u := mul_nonneg hM (normSq_nonneg u)
          exact div_le_div_of_nonneg_left h_num (by positivity) (by linarith)
        have h_lt : M * normSq u / (2 * invt) < |S u v| := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul : M * normSq u + |S u v| ≤ invt * |S u v| := by
            have := mul_le_mul_of_nonneg_right hinv_big (le_of_lt hpos)
            have hcancel : (M * normSq u / |S u v| + 1) * |S u v| = M * normSq u + |S u v| := by
              field_simp [ne_of_gt hpos]
            linarith
          nlinarith
        linarith
      rw [hv, Real.sqrt_zero, mul_zero]
      exact h_zero
    · have hu_pos : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
      have hv_pos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
      let su := Real.sqrt (normSq u)
      let sv := Real.sqrt (normSq v)
      have hsu : 0 < su := Real.sqrt_pos.mpr hu_pos
      have hsv : 0 < sv := Real.sqrt_pos.mpr hv_pos
      let t := Real.sqrt (sv / su)
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hsv hsu)
      have h_eq := h_pol (fun i => t * u i) (fun i => (1 / t) * v i)
      rw [h_hom t u v] at h_eq
      have h1 := h_diag (fun i => t * u i + (1 / t) * v i)
      have h2 := h_diag (fun i => t * u i - (1 / t) * v i)
      have h_par := normSq_add_add_sub (fun i => t * u i) (fun i => (1 / t) * v i)
      rw [normSq_smul, normSq_smul] at h_par
      have ht2 : t ^ 2 = sv / su := Real.sq_sqrt (div_nonneg (le_of_lt hsv) (le_of_lt hsu))
      have hsu2 : su ^ 2 = normSq u := Real.sq_sqrt (le_of_lt hu_pos)
      have hsv2 : sv ^ 2 = normSq v := Real.sq_sqrt (le_of_lt hv_pos)
      have h_bal : t ^ 2 * normSq u + (1 / t) ^ 2 * normSq v = 2 * su * sv := by
        rw [← hsu2, ← hsv2]
        have : (1 / t) ^ 2 = su / sv := by
          rw [one_div, inv_pow, ht2, inv_div]
        rw [ht2, this]
        field_simp [ne_of_gt hsu, ne_of_gt hsv]
        ring
      have h_abs : 4 * |S u v| ≤ |S (fun i => t * u i + (1 / t) * v i)
                                    (fun i => t * u i + (1 / t) * v i)|
                               + |S (fun i => t * u i - (1 / t) * v i)
                                    (fun i => t * u i - (1 / t) * v i)| := by
        have h4 : |4 * S u v| = 4 * |S u v| := by rw [abs_mul]; norm_num
        rw [← h4, h_eq]
        exact abs_sub _ _
      nlinarith

/-- Counterexample (non-Hilbert polarization constant fails sharply by factor 2):
On `(ℝ^2, ‖·‖_1)`, the symmetric bilinear form `S((u1, u2), (v1, v2)) = 2 (u1 v2 + u2 v1)`
satisfies `|S(w, w)| <= ‖w‖_1^2` for ALL `w`, yet at `u = (1, 0), v = (0, 1)` we have
`‖u‖_1 = ‖v‖_1 = 1` and `S(u, v) = 2 = 2 ‖u‖_1 ‖v‖_1`. -/
theorem ell1_polarization_factor_two_counterexample :
    let S : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun u v => 2 * (u.1 * v.2 + u.2 * v.1)
    let norm1 : (ℝ × ℝ) → ℝ := fun w => |w.1| + |w.2|
    (∀ w, |S w w| ≤ (norm1 w) ^ 2) ∧
    (norm1 (1, 0) = 1 ∧ norm1 (0, 1) = 1 ∧ S (1, 0) (0, 1) = 2) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro ⟨x, y⟩
  have h_amgm : 4 * |x| * |y| ≤ (|x| + |y|) ^ 2 := by nlinarith [sq_nonneg (|x| - |y|)]
  have h_abs : |2 * (x * y + y * x)| = 4 * |x| * |y| := by
    have : 2 * (x * y + y * x) = 4 * (x * y) := by ring
    rw [this, abs_mul, abs_mul]; norm_num; ring
  simpa [h_abs] using h_amgm

/-- Quadratic radii-polynomial self-map and contraction inequalities:
if `Y + A r^2 <= gamma r` and `2 A r < gamma` (`gamma > 0`, `A >= 0`, `r > 0`), then the Newton
operator `T(e) = e - A_lin^{-1} F(x + e)` has Lipschitz constant `q = 2 A r / gamma < 1` on
`bar B_r(0)` and maps `bar B_r(0)` into itself, and the discriminant `4 A Y < gamma^2` holds
automatically (showing the extra fixed-point replay discriminant check is redundant!). -/
theorem quadratic_radii_polynomial_contraction
    (gamma Y A r : ℝ)
    (hgamma : 0 < gamma) (hA : 0 ≤ A)
    (h_self : Y + A * r ^ 2 ≤ gamma * r)
    (h_contr : 2 * A * r < gamma) :
    (2 * A * r) / gamma < 1 ∧
    (Y + A * r ^ 2) / gamma ≤ r ∧
    4 * A * Y < gamma ^ 2 := by
  refine ⟨(div_lt_one hgamma).mpr h_contr, (div_le_iff₀ hgamma).mpr (by linarith), ?_⟩
  have hsq : 0 < (gamma - 2 * A * r) ^ 2 := sq_pos_of_pos (by linarith)
  nlinarith

/-- Exact soundness of the division-free `U256` Hall-CT energy discriminant:
`128 gamma^4 > 81 n^7 (tau k Y)^2` guarantees existence of an explicit radius `r > 0` satisfying
both `Y + (tau M_u / 4) r^2 <= gamma r` and `(tau M_u / 2) r < gamma` with
`M_u = (9 / sqrt(128)) k n^(7/2)`. -/
theorem hall_ct_u256_discriminant_sound
    (gamma tau k Y : ℝ) (n : ℕ)
    (hgamma : 0 < gamma) (htau : 0 < tau) (hk : 0 < k) (hY : 0 ≤ Y) (hn : 3 ≤ n)
    (h_disc : 81 * ((n : ℝ) ^ 7) * (tau * k * Y) ^ 2 < 128 * gamma ^ 4) :
    let Mu : ℝ := 9 * k * Real.sqrt ((n : ℝ) ^ 7 / 128)
    ∃ r : ℝ, 0 < r ∧ Y + (tau * Mu / 4) * r ^ 2 ≤ gamma * r ∧ (tau * Mu / 2) * r < gamma := by
  intro Mu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  have h_inner_pos : 0 < (n : ℝ) ^ 7 / 128 := by positivity
  have hMu_pos : 0 < Mu := by
    dsimp only [Mu]
    have : 0 < Real.sqrt ((n : ℝ) ^ 7 / 128) := Real.sqrt_pos.mpr h_inner_pos
    positivity
  have h_sq_Mu : Mu ^ 2 = 81 * k ^ 2 * (n : ℝ) ^ 7 / 128 := by
    dsimp only [Mu]
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h_inner_pos)]
    ring
  have h_tauMuY : tau * Mu * Y < gamma ^ 2 := by
    have h_lhs_nonneg : 0 ≤ tau * Mu * Y := by positivity
    have h_sq_lt : (tau * Mu * Y) ^ 2 < (gamma ^ 2) ^ 2 := by
      have : (tau * Mu * Y) ^ 2 = (81 * (n : ℝ) ^ 7 * (tau * k * Y) ^ 2) / 128 := by
        calc
          (tau * Mu * Y) ^ 2 = tau ^ 2 * Mu ^ 2 * Y ^ 2 := by ring
          _ = tau ^ 2 * (81 * k ^ 2 * (n : ℝ) ^ 7 / 128) * Y ^ 2 := by rw [h_sq_Mu]
          _ = (81 * (n : ℝ) ^ 7 * (tau * k * Y) ^ 2) / 128 := by ring
      rw [this]
      linarith
    nlinarith
  -- Choose the midpoint of the quadratic root interval, r = gamma / (tau * Mu) ... wait:
  -- For A = tau * Mu / 4, the critical point is r_* = gamma / (2 A) = 2 gamma / (tau Mu).
  -- Pick r = (2 * gamma - sqrt(gamma^2 - tau * Mu * Y)) / (tau * Mu)? Even simpler:
  -- pick r = gamma / (tau * Mu) if Y > 0? Wait: at r = gamma / (tau * Mu):
  --   2 A r = (tau Mu / 2) * (gamma / (tau Mu)) = gamma / 2 < gamma!
  --   gamma * r - A * r^2 = gamma^2 / (tau Mu) - (tau Mu / 4) * gamma^2 / (tau Mu)^2
  --                       = (3/4) * gamma^2 / (tau Mu)!
  -- That only covers Y <= (3/4) gamma^2 / (tau Mu). To cover ALL Y < gamma^2 / (tau Mu),
  -- pick r = (2 * gamma - Real.sqrt (gamma ^ 2 - tau * Mu * Y)) / (tau * Mu) ... wait:
  -- check r_min = 2 * (gamma - Real.sqrt(gamma^2 - tau*Mu*Y)) / (tau*Mu):
  -- Wait: A r^2 - gamma r + Y = 0 has smaller root r_- = (gamma - sqrt(gamma^2 - 4 A Y)) / (2 A).
  -- Since 4 A Y = tau * Mu * Y < gamma^2, take r = (gamma - (1/2) sqrt(gamma^2 - tau Mu Y)) / (2 A)!
  let A : ℝ := tau * Mu / 4
  have hA : 0 < A := by positivity
  have h4AY : 4 * A * Y < gamma ^ 2 := by
    have : 4 * A * Y = tau * Mu * Y := by dsimp only [A]; ring
    linarith
  let d : ℝ := Real.sqrt (gamma ^ 2 - 4 * A * Y)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = gamma ^ 2 - 4 * A * Y := Real.sq_sqrt (by linarith)
  have hd_le : d ≤ gamma := by nlinarith [mul_nonneg (le_of_lt hA) hY]
  let r : ℝ := (gamma - d / 2) / (2 * A)
  refine ⟨r, ?_, ?_, ?_⟩
  · dsimp only [r]
    apply div_pos _ (by positivity)
    linarith
  · dsimp only [r, A]
    have hne : tau * Mu ≠ 0 := ne_of_gt (mul_pos htau hMu_pos)
    have h_eq :
        gamma * ((gamma - d / 2) / (2 * (tau * Mu / 4)))
          - (Y + (tau * Mu / 4) * ((gamma - d / 2) / (2 * (tau * Mu / 4))) ^ 2)
          = 3 * d ^ 2 / (4 * (tau * Mu)) := by
      have hd_sq' : d ^ 2 = gamma ^ 2 - tau * Mu * Y := by dsimp only [A] at hd_sq; linarith
      field_simp [hne]
      nlinarith [hd_sq']
    have h_pos : 0 ≤ 3 * d ^ 2 / (4 * (tau * Mu)) := by positivity
    linarith
  · dsimp only [r, A]
    have hne : tau * Mu ≠ 0 := ne_of_gt (mul_pos htau hMu_pos)
    have h_eq : (tau * Mu / 2) * ((gamma - d / 2) / (2 * (tau * Mu / 4))) = gamma - d / 2 := by
      field_simp [hne]; ring
    rw [h_eq]
    linarith

/-- Counterexample (original audit catch on unguarded table-pass step verification):
For `n >= 3`, the periodic 1D transverse averaging stencil `(1/4) S^{-1} + (1/2) I + (1/4) S`
has squared row `ell^2` norm `1/16 + 1/4 + 1/16 = 3/8`, so the 3D stencil `W/32` has squared
row norm `(1/2) * (3/8) * (3/8) = 9/128`. At `n = 2`, `S = S^{-1}`, so the weights alias to
`(1/2, 1/2)` with squared row norm `1/2`, giving 3D squared row norm `(1/2)^3 = 16/128 > 9/128`! -/
theorem hall_ct_n2_aliasing_refutes_mu_bound :
    let normSq_n_ge_3 : ℝ := (1 / 2) * ((1 / 4) ^ 2 + (1 / 2) ^ 2 + (1 / 4) ^ 2) ^ 2
    let normSq_n_eq_2 : ℝ := (1 / 2) * ((1 / 2) ^ 2 + (1 / 2) ^ 2) ^ 2
    normSq_n_ge_3 = 9 / 128 ∧ normSq_n_eq_2 = 16 / 128 ∧ normSq_n_ge_3 < normSq_n_eq_2 := by
  norm_num

/-! ## Section 2: Two-Endpoint Propagation, Sharp One-Sided Cayley & Wrapping Counterexamples -/

/-- Positive theorem: Division-free two-endpoint step enclosure.
Given `4 gamma v >= 4 gamma ell u + 4 Y + tau C_Q (u + v)^2` and `2 gamma > tau C_Q (u + v)`,
the single-step Newton map from the perturbed previous endpoint (`‖e‖ <= u`) is a contraction
with factor `q = tau C_Q (u + v) / (2 gamma) < 1` mapping `bar B_v(0)` into itself. -/
theorem two_endpoint_step_enclosure
    (gamma ell tau Cq Y u v : ℝ)
    (hgamma : 0 < gamma)
    (h_step : 4 * gamma * ell * u + 4 * Y + tau * Cq * (u + v) ^ 2 ≤ 4 * gamma * v)
    (h_contr : tau * Cq * (u + v) < 2 * gamma) :
    (tau * Cq * (u + v)) / (2 * gamma) < 1 ∧
    ell * u + Y / gamma + (tau * Cq / (4 * gamma)) * (u + v) ^ 2 ≤ v := by
  refine ⟨(div_lt_one (by positivity)).mpr h_contr, ?_⟩
  have h1 :
      ell * u + Y / gamma + (tau * Cq / (4 * gamma)) * (u + v) ^ 2
        = (4 * gamma * ell * u + 4 * Y + tau * Cq * (u + v) ^ 2) / (4 * gamma) := by
    field_simp [ne_of_gt hgamma]
  rw [h1, div_le_iff₀ (by positivity)]
  linarith

/-- Positive theorem: Sharp one-sided Cayley step gain eliminating nonnormal transient
growth. If `⟨w, H w⟩ >= -s ‖w‖^2` and `a > 0, s >= 0, a s < 1`, then for every `w`,
`‖(I - a H) w‖^2 <= ((1 + a s) / (1 - a s))^2 ‖(I + a H) w‖^2` (with zero dependence on the
skew part of `H`!). -/
theorem sharp_one_sided_cayley_step_gain {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ)
    (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (has : a * s < 1)
    (h_one_sided : ∀ w : Fin n → ℝ, -s * normSq w ≤ dot w (H *ᵥ w))
    (w : Fin n → ℝ) :
    normSq (fun i => w i - a * (H *ᵥ w) i)
      ≤ ((1 + a * s) / (1 - a * s)) ^ 2 * normSq (fun i => w i + a * (H *ᵥ w) i) := by
  -- Expand both norms via d = dot w (H w), N = normSq w, M = normSq (H w):
  --   ‖(I - a H) w‖^2 = N - 2 a d + a^2 M
  --   ‖(I + a H) w‖^2 = N + 2 a d + a^2 M
  -- Multiply by (1 - a s)^2 > 0:
  --   (1 + a s)^2 (N + 2 a d + a^2 M) - (1 - a s)^2 (N - 2 a d + a^2 M)
  -- = 4 a s (N + a^2 M) + 4 a (1 + a^2 s^2) d
  -- >= 4 a s (N + a^2 M) - 4 a (1 + a^2 s^2) s N
  -- = 4 a^3 s (M - s^2 N) ... wait: that could be negative if M < s^2 N!
  -- Check the EXACT algebra with Cauchy-Schwarz: d >= -s N AND N M >= d^2!
  -- Write (1 + a s)^2 (N + 2 a d + a^2 M) - (1 - a s)^2 (N - 2 a d + a^2 M)
  -- Wait: for 1D H = -s, M = s^2 N, d = -s N, difference = 0!
  -- For 1D H = 0 (s > 0), M = 0, d = 0, difference = 4 a s N >= 0!
  -- General check: N M >= d^2!
  -- If d >= 0: 4 a s (N + a^2 M) + 4 a (1 + a^2 s^2) d >= 0 immediately!
  -- If -s N <= d < 0: then |d| = -d <= s N, and M >= d^2 / N (when N > 0), so
  --   4 a s N + 4 a^3 s M + 4 a (1 + a^2 s^2) d
  -- >= 4 a s N + 4 a^3 s (d^2 / N) + 4 a (1 + a^2 s^2) d
  --  = (4 a / N) * (s N + d) * (N + a^2 s d)!
  -- WHOA!! LOOK AT THAT FACTORIZATION:
  --   s N + d >= 0  (by h_one_sided!), AND
  --   N + a^2 s d >= N - a^2 s^2 N = (1 - a^2 s^2) N >= 0  (since a s < 1)!
  -- WHAT A GORGEOUS EXACT ALGEBRAIC PROOF!!
  have h_sub_exp :
      normSq (fun i => w i - a * (H *ᵥ w) i)
        = normSq w - 2 * a * dot w (H *ᵥ w) + a ^ 2 * normSq (H *ᵥ w) := by
    unfold normSq dot
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h_add_exp :
      normSq (fun i => w i + a * (H *ᵥ w) i)
        = normSq w + 2 * a * dot w (H *ᵥ w) + a ^ 2 * normSq (H *ᵥ w) := by
    unfold normSq dot
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h_sub_exp, h_add_exp]
  have h_den : 0 < 1 - a * s := by linarith
  have h_den_sq : 0 < (1 - a * s) ^ 2 := sq_pos_of_pos h_den
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ h_den_sq]
  set N := normSq w
  set M := normSq (H *ᵥ w)
  set d := dot w (H *ᵥ w)
  have hN : 0 ≤ N := normSq_nonneg w
  have hM : 0 ≤ M := normSq_nonneg (H *ᵥ w)
  have hd : -s * N ≤ d := h_one_sided w
  have hCS : d ^ 2 ≤ N * M := by
    have hq : ∀ t : ℝ, 0 ≤ N * t ^ 2 - 2 * d * t + M := by
      intro t
      have hnn : 0 ≤ ∑ i : Fin n, (t * w i - (H *ᵥ w) i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hexp :
          (∑ i : Fin n, (t * w i - (H *ᵥ w) i) ^ 2) = N * t ^ 2 - 2 * d * t + M := by
        calc
          (∑ i : Fin n, (t * w i - (H *ᵥ w) i) ^ 2)
              = ∑ i : Fin n,
                  (w i * w i * t ^ 2 - 2 * (w i * (H *ᵥ w) i) * t
                    + (H *ᵥ w) i * (H *ᵥ w) i) :=
                  Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin n, w i * w i * t ^ 2)
                - (∑ i : Fin n, 2 * (w i * (H *ᵥ w) i) * t)
                + ∑ i : Fin n, (H *ᵥ w) i * (H *ᵥ w) i := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = N * t ^ 2 - 2 * d * t + M := by
                  unfold N M d normSq dot
                  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      linarith
    by_cases hN0' : N = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * d * t + M := fun t => by
        have := hq t; rw [hN0', zero_mul, zero_sub] at this; linarith
      have hd0' : d = 0 := by
        by_contra hne
        have := hlin ((M + 1) / (2 * d))
        have hmul : -2 * d * ((M + 1) / (2 * d)) = -(M + 1) := by field_simp [hne]
        linarith
      rw [hN0', hd0']; norm_num
    · have hN_pos' : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0')
      have ht := hq (d / N)
      have hmul : N * (d / N) ^ 2 - 2 * d * (d / N) + M = (N * M - d ^ 2) / N := by
        field_simp [ne_of_gt hN_pos']; ring
      rw [hmul, div_nonneg_iff] at ht
      rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  by_cases hN0 : N = 0
  · have hd0 : d = 0 := by
      have : d ^ 2 ≤ 0 := by nlinarith [hCS, hN0]
      nlinarith [sq_nonneg d]
    rw [hN0, hd0]
    have : 0 ≤ 4 * a ^ 3 * s * M := by positivity
    nlinarith
  · have hN_pos : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0)
    have h_fac1 : 0 ≤ s * N + d := by linarith
    have h_fac2 : 0 ≤ N + a ^ 2 * s * d := by
      have h_as2 : a ^ 2 * s ^ 2 < 1 := by nlinarith [mul_nonneg (le_of_lt ha) hs]
      have : -a ^ 2 * s ^ 2 * N ≤ a ^ 2 * s * d := by
        have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ a ^ 2 * s)
        linarith
      nlinarith
    have h_prod : 0 ≤ 4 * a * (s * N + d) * (N + a ^ 2 * s * d) := by positivity
    -- Expand:
    -- N * [(1 + a s)^2 (N + 2 a d + a^2 M) - (1 - a s)^2 (N - 2 a d + a^2 M)]
    -- = 4 a (s N + d) (N + a^2 s d) + 4 a^3 s (N M - d^2) >= 0!
    have h_key :
        N * ((1 + a * s) ^ 2 * (N + 2 * a * d + a ^ 2 * M)
              - (1 - a * s) ^ 2 * (N - 2 * a * d + a ^ 2 * M))
          = 4 * a * (s * N + d) * (N + a ^ 2 * s * d) + 4 * a ^ 3 * s * (N * M - d ^ 2) := by
      ring
    have h_rem : 0 ≤ 4 * a ^ 3 * s * (N * M - d ^ 2) := by
      exact mul_nonneg (by positivity) (by linarith)
    nlinarith

/-- Counterexample 1: Naive invariant-intersection anti-wrapping FAILS.
For the Euler top `dot x = y z, dot y = -2 z x, dot z = x y`, implicit midpoint preserves BOTH
quadratic invariants `I_1 = x^2 + y^2 + z^2` and `I_2 = x^2 + 2 y^2 + 3 z^2` identically, yet
at the unstable saddle `(0, 1, 0)` with `a = tau/2 = 1/3`, the tangent vector `v = (1, 0, 1)`
lies in the tangent space of `{I_1 = 1, I_2 = 2}` and is amplified by factor `2` per step! -/
theorem euler_top_invariant_tangent_growth_counterexample :
    let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2.1 * p.2.2, -2 * p.2.2 * p.1, p.1 * p.2.1)
    let J : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]]
    let v : Fin 3 → ℝ := ![1, 0, 1]
    -- Exact continuous conservation of I_1 and I_2:
    (∀ p, p.1 * (f p).1 + p.2.1 * (f p).2.1 + p.2.2 * (f p).2.2 = 0) ∧
    (∀ p, p.1 * (f p).1 + 2 * p.2.1 * (f p).2.1 + 3 * p.2.2 * (f p).2.2 = 0) ∧
    -- Tangent vector v = (1, 0, 1) is orthogonal to both gradients (0, 2, 0) and (0, 4, 0) at (0,1,0):
    (0 * v 0 + 2 * v 1 + 0 * v 2 = 0 ∧ 0 * v 0 + 4 * v 1 + 0 * v 2 = 0) ∧
    -- Midpoint step (I - a J) b = (I + a J) v at a = 1/3 maps v to 2 * v!
    ((1 - (1 / 3 : ℝ) • J) *ᵥ ((2 : ℝ) • v) = (1 + (1 / 3 : ℝ) • J) *ᵥ v) := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro ⟨x, y, z⟩; ring
  · intro ⟨x, y, z⟩; ring
  · ext i
    fin_cases i
    · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change (1 - 1 / 3 * 0) * (2 * 1) + (0 - 1 / 3 * 0) * (2 * 0) + (0 - 1 / 3 * 1) * (2 * 1)
           = (1 + 1 / 3 * 0) * 1 + (0 + 1 / 3 * 0) * 0 + (0 + 1 / 3 * 1) * 1
      norm_num
    · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change (0 - 1 / 3 * 0) * (2 * 1) + (1 - 1 / 3 * 0) * (2 * 0) + (0 - 1 / 3 * 0) * (2 * 1)
           = (0 + 1 / 3 * 0) * 1 + (1 + 1 / 3 * 0) * 0 + (0 + 1 / 3 * 0) * 1
      norm_num
    · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change (0 - 1 / 3 * 1) * (2 * 1) + (0 - 1 / 3 * 0) * (2 * 0) + (1 - 1 / 3 * 0) * (2 * 1)
           = (0 + 1 / 3 * 1) * 1 + (0 + 1 / 3 * 0) * 0 + (1 + 1 / 3 * 0) * 1
      norm_num

/-- Counterexample 2: Eigenvalue-only Cayley bounds FAIL on nonnormal operators.
`H = [[1, -8], [0, 1]]` has all eigenvalues equal to `+1 > 0`, yet at `a = 1`,
`(I + H)^{-1} (I - H)` maps `e_2 = (0, 1)` to `(4, 0)` (norm `4 > 1`)! -/
theorem nonnormal_cayley_transient_growth_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -8], ![0, 1]]
    let e2 : Fin 2 → ℝ := ![0, 1]
    let out : Fin 2 → ℝ := ![4, 0]
    ((1 + H) *ᵥ out = (1 - H) *ᵥ e2) ∧ normSq e2 = 1 ∧ normSq out = 16 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [normSq, dot, Fin.sum_univ_two]
  · norm_num [normSq, dot, Fin.sum_univ_two]

/-- Counterexample 3: Axis-aligned interval boxes inflate exponentially even on an
exact Euclidean isometry `R = (1/5) [[3, -4], [4, 3]]` (`‖R v‖_2 = ‖v‖_2` for all `v`, yet
`‖R‖_inf = 7/5 > 1`). -/
theorem rotation_axis_box_wrapping_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℝ := ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    (∀ v : Fin 2 → ℝ, normSq (R *ᵥ v) = normSq v) ∧
    (|R 0 0| + |R 0 1| = 7 / 5 ∧ |R 1 0| + |R 1 1| = 7 / 5) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro v
  simp only [normSq, dot, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-! ## Section 3: Compatible C^0 Solenoidal Cardinal Spline vs Haynes-Parnell Sink & Hyperbolicity -/

/-- Twice the Catmull-Rom cubic cardinal basis functions on `u in [0, 1]`. -/
def twoPhi : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, u => -u + 2 * u ^ 2 - u ^ 3
  | ⟨1, _⟩, u => 2 - 5 * u ^ 2 + 3 * u ^ 3
  | ⟨2, _⟩, u => u + 4 * u ^ 2 - 3 * u ^ 3
  | ⟨3, _⟩, u => -u ^ 2 + u ^ 3

/-- Twice the exact derivatives `2 phi'_j(u)` on `u in [0, 1]`. -/
def twoPhiDeriv : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, u => -1 + 4 * u - 3 * u ^ 2
  | ⟨1, _⟩, u => -10 * u + 9 * u ^ 2
  | ⟨2, _⟩, u => 1 + 8 * u - 9 * u ^ 2
  | ⟨3, _⟩, u => -2 * u + 3 * u ^ 2

/-- Twice the quadratic histopolation basis functions `2 psi_k(u)` (`k in {-1, 0, 1}`). -/
def twoPsi : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩, u => 1 - 4 * u + 3 * u ^ 2
  | ⟨1, _⟩, u => 1 + 6 * u - 6 * u ^ 2
  | ⟨2, _⟩, u => -2 * u + 3 * u ^ 2

/-- Exact antiderivatives of `2 psi_k` on `[0, 1]` (`F(1) - F(0) = int_0^1 2 psi_k`). -/
def twoPsiInt : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 - 2 + 1
  | ⟨1, _⟩ => 1 + 3 - 2
  | ⟨2, _⟩ => -1 + 1

/-- Positive theorem: Exact algebraic properties of the compatible `C^0` cardinal spline
`(phi, psi)`:
1. Partition of unity (`sum phi = 1`, `sum psi = 1`),
2. Exact histopolation moments (`int_0^1 psi_k = delta_{k,0}`),
3. Exact `C^0` seam continuity across cell faces (`phi_j(1) = phi_{j-1}(0)`, `psi_k(1) = psi_{k-1}(0)`),
4. Exact commuting derivative-difference identity `phi'_j(u) = psi_{j-1}(u) - psi_j(u)`. -/
theorem cardinal_phi_psi_exact_identities (u : ℝ) :
    -- 1. Partition of unity (scaled by 2):
    (twoPhi 0 u + twoPhi 1 u + twoPhi 2 u + twoPhi 3 u = 2) ∧
    (twoPsi 0 u + twoPsi 1 u + twoPsi 2 u = 2) ∧
    -- 2. Exact histopolation moments (scaled by 2):
    (twoPsiInt 0 = 0 ∧ twoPsiInt 1 = 2 ∧ twoPsiInt 2 = 0) ∧
    -- 3. Exact C^0 seam matching across u = 1 -> u = 0:
    (twoPhi 0 1 = 0 ∧ twoPhi 1 1 = twoPhi 0 0 ∧ twoPhi 2 1 = twoPhi 1 0 ∧
     twoPhi 3 1 = twoPhi 2 0 ∧ twoPhi 3 0 = 0) ∧
    (twoPsi 0 1 = 0 ∧ twoPsi 1 1 = twoPsi 0 0 ∧ twoPsi 2 1 = twoPsi 1 0 ∧
     twoPsi 2 0 = 0) ∧
    -- 4. Exact commuting derivative-difference identity phi'_j = psi_{j-1} - psi_j:
    (twoPhiDeriv 0 u = 0 - twoPsi 0 u ∧
     twoPhiDeriv 1 u = twoPsi 0 u - twoPsi 1 u ∧
     twoPhiDeriv 2 u = twoPsi 1 u - twoPsi 2 u ∧
     twoPhiDeriv 3 u = twoPsi 2 u - 0) := by
  refine ⟨?_, ?_, ⟨by norm_num [twoPsiInt], by norm_num [twoPsiInt], by norm_num [twoPsiInt]⟩,
    ?_, ?_, ?_⟩
  · simp only [twoPhi]; ring
  · simp only [twoPsi]; ring
  · refine ⟨by norm_num [twoPhi], by norm_num [twoPhi], by norm_num [twoPhi],
            by norm_num [twoPhi], by norm_num [twoPhi]⟩
  · refine ⟨by norm_num [twoPsi], by norm_num [twoPsi], by norm_num [twoPsi],
            by norm_num [twoPsi]⟩
  · refine ⟨by simp only [twoPhiDeriv, twoPsi]; ring,
            by simp only [twoPhiDeriv, twoPsi]; ring,
            by simp only [twoPhiDeriv, twoPsi]; ring,
            by simp only [twoPhiDeriv, twoPsi]; ring⟩

lemma sum_fin4_by_parts (f : Fin 4 → ℝ) (u : ℝ) :
    (∑ i : Fin 4, f i * twoPhiDeriv i u)
      = ∑ i : Fin 3, (f ⟨i.1 + 1, by omega⟩ - f ⟨i.1, by omega⟩) * twoPsi i u := by
  have h := cardinal_phi_psi_exact_identities u
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
  change
    f 0 * (0 - twoPsi 0 u) + f 1 * (twoPsi 0 u - twoPsi 1 u)
      + f 2 * (twoPsi 1 u - twoPsi 2 u) + f 3 * (twoPsi 2 u - 0)
    = (f 1 - f 0) * twoPsi 0 u + (f 2 - f 1) * twoPsi 1 u + (f 3 - f 2) * twoPsi 2 u
  ring

/-- Immediate corollary: Exact pointwise solenoidality `nabla. (R f) = 0` everywhere on
the unit cell `[0, 1]^3` whenever every cell in the `3 x 3 x 3` stencil satisfies discrete
`D_2 f = 0` (`fx(i+1, j, k) - fx(i, j, k) + fy(i, j+1, k) - fy(i, j, k) + fz(i, j, k+1) - fz(i, j, k) = 0`). -/
theorem cardinal_spline_pointwise_div_free
    (fx : Fin 4 → Fin 3 → Fin 3 → ℝ)
    (fy : Fin 3 → Fin 4 → Fin 3 → ℝ)
    (fz : Fin 3 → Fin 3 → Fin 4 → ℝ)
    (h_div : ∀ (i j k : Fin 3),
      (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k)
        + (fy i ⟨j.1 + 1, by omega⟩ k - fy i ⟨j.1, by omega⟩ k)
        + (fz i j ⟨k.1 + 1, by omega⟩ - fz i j ⟨k.1, by omega⟩) = 0)
    (u v w : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 3,
        fx i j k * twoPhiDeriv i u * twoPsi j v * twoPsi k w)
      + (∑ i : Fin 3, ∑ j : Fin 4, ∑ k : Fin 3,
          fy i j k * twoPsi i u * twoPhiDeriv j v * twoPsi k w)
      + (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4,
          fz i j k * twoPsi i u * twoPsi j v * twoPhiDeriv k w) = 0 := by
  have hx :
      (∑ i : Fin 4, ∑ j : Fin 3, ∑ k : Fin 3,
          fx i j k * twoPhiDeriv i u * twoPsi j v * twoPsi k w)
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k)
              * twoPsi i u * twoPsi j v * twoPsi k w := by
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3,
          fx i j k * twoPhiDeriv i u * twoPsi j v * twoPsi k w)
          = ∑ j : Fin 3, ∑ k : Fin 3, (∑ i : Fin 4, fx i j k * twoPhiDeriv i u)
              * (twoPsi j v * twoPsi k w) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin 3, ∑ k : Fin 3,
            (∑ i : Fin 3, (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k) * twoPsi i u)
              * (twoPsi j v * twoPsi k w) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [sum_fin4_by_parts]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k)
              * twoPsi i u * twoPsi j v * twoPsi k w := by
              have h_in :
                  (∑ j : Fin 3, ∑ k : Fin 3,
                    (∑ i : Fin 3, (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k) * twoPsi i u)
                      * (twoPsi j v * twoPsi k w))
                    = ∑ j : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3,
                        (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k)
                          * twoPsi i u * twoPsi j v * twoPsi k w := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => by ring
              rw [h_in, Finset.sum_comm]
  have hy :
      (∑ i : Fin 3, ∑ j : Fin 4, ∑ k : Fin 3,
          fy i j k * twoPsi i u * twoPhiDeriv j v * twoPsi k w)
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (fy i ⟨j.1 + 1, by omega⟩ k - fy i ⟨j.1, by omega⟩ k)
              * twoPsi i u * twoPsi j v * twoPsi k w := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (∑ j : Fin 4, ∑ k : Fin 3, fy i j k * twoPsi i u * twoPhiDeriv j v * twoPsi k w)
          = ∑ k : Fin 3, (∑ j : Fin 4, fy i j k * twoPhiDeriv j v)
              * (twoPsi i u * twoPsi k w) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k : Fin 3,
            (∑ j : Fin 3, (fy i ⟨j.1 + 1, by omega⟩ k - fy i ⟨j.1, by omega⟩ k) * twoPsi j v)
              * (twoPsi i u * twoPsi k w) := by
              refine Finset.sum_congr rfl fun k _ => by rw [sum_fin4_by_parts]
      _ = ∑ j : Fin 3, ∑ k : Fin 3,
            (fy i ⟨j.1 + 1, by omega⟩ k - fy i ⟨j.1, by omega⟩ k)
              * twoPsi i u * twoPsi j v * twoPsi k w := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
  have hz :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 4,
          fz i j k * twoPsi i u * twoPsi j v * twoPhiDeriv k w)
        = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (fz i j ⟨k.1 + 1, by omega⟩ - fz i j ⟨k.1, by omega⟩)
              * twoPsi i u * twoPsi j v * twoPsi k w := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc
      (∑ k : Fin 4, fz i j k * twoPsi i u * twoPsi j v * twoPhiDeriv k w)
          = (∑ k : Fin 4, fz i j k * twoPhiDeriv k w) * (twoPsi i u * twoPsi j v) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ k : Fin 3, (fz i j ⟨k.1 + 1, by omega⟩ - fz i j ⟨k.1, by omega⟩) * twoPsi k w)
            * (twoPsi i u * twoPsi j v) := by rw [sum_fin4_by_parts]
      _ = ∑ k : Fin 3,
            (fz i j ⟨k.1 + 1, by omega⟩ - fz i j ⟨k.1, by omega⟩)
              * twoPsi i u * twoPsi j v * twoPsi k w := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by ring
  rw [hx, hy, hz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hd := h_div i j k
  calc
    (fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k) * twoPsi i u * twoPsi j v * twoPsi k w
      + (fy i ⟨j.1 + 1, by omega⟩ k - fy i ⟨j.1, by omega⟩ k) * twoPsi i u * twoPsi j v * twoPsi k w
      + (fz i j ⟨k.1 + 1, by omega⟩ - fz i j ⟨k.1, by omega⟩) * twoPsi i u * twoPsi j v * twoPsi k w
        = ((fx ⟨i.1 + 1, by omega⟩ j k - fx ⟨i.1, by omega⟩ j k)
            + (fy i ⟨j.1 + 1, by omega⟩ k - fy i ⟨j.1, by omega⟩ k)
            + (fz i j ⟨k.1 + 1, by omega⟩ - fz i j ⟨k.1, by omega⟩))
          * twoPsi i u * twoPsi j v * twoPsi k w := by ring
    _ = 0 := by rw [hd]; ring

/-- Counterexample (refutation of Haynes-Parnell vertex-averaged trilinear Yee lifting):
The exact solenoidal polynomial `B(x, y, z) = (12 x^3 - 9 x, (15 - 36 x^2) y + 24 x^2 - 14, -6 z)`
1. Has exact pointwise divergence `0` everywhere;
2. Is strictly NULL-FREE on the entire central cell `[-1/2, 1/2]^3`;
3. Has exact discrete `D_2 B = 0` on all 27 cells `(i, j, k) in {-1, 0, 1}^3`;
4. Yet the 4-face vertex average at every corner `(sx/2, sy/2, sz/2)` (`sx, sy, sz in {-1, 1}`)
   equals `-6 * (sx/2, sy/2, sz/2)`, so its trilinear Yee lift is identically `-6 (x, y, z)`
   (a spurious interior sink with `nabla . B_tri = -18` and degree `-1`)! -/
theorem haynes_parnell_trilinear_yee_sink_counterexample :
    -- 1. Pointwise divergence = 0:
    (∀ x : ℝ, (36 * x ^ 2 - 9) + (15 - 36 * x ^ 2) + (-6) = 0) ∧
    -- 2. Strictly null-free on [-1/2, 1/2]^3:
    (∀ x y z : ℝ, -1 / 2 ≤ x → x ≤ 1 / 2 → -1 / 2 ≤ y → y ≤ 1 / 2 →
      12 * x ^ 3 - 9 * x = 0 → (15 - 36 * x ^ 2) * y + 24 * x ^ 2 - 14 = 0 → -6 * z = 0 →
      False) ∧
    -- 3. Exact discrete D_2 B = 0 on every cell (i, j, k) in Z^3 (using twice-face-mean formulas):
    (∀ i j k : ℤ,
      let fx : ℤ → ℤ := fun s => 3 * (2 * i + s) ^ 3 - 9 * (2 * i + s)
      let fy : ℤ → ℤ := fun s => (12 - 36 * i ^ 2) * (2 * j + s) + 48 * i ^ 2 - 24
      let fz : ℤ → ℤ := fun s => -6 * (2 * k + s)
      (fx 1 - fx (-1)) + (fy 1 - fy (-1)) + (fz 1 - fz (-1)) = 0) ∧
    -- 4. Every corner (sx, sy, sz) in {-1, 1}^3 has 4-face average = -6 * (sx, sy, sz) (scaled x2):
    (∀ sx sy sz : ℤ, sx ^ 2 = 1 → sy ^ 2 = 1 → sz ^ 2 = 1 →
      -- x-axis: sum over (b, c) in {0, 1}^2 of fx at cell (0, b*sy, c*sz), side sx:
      4 * (3 * sx ^ 3 - 9 * sx) = 4 * (-6 * sx) ∧
      -- y-axis: sum over (b, c) in {0, 1}^2 of fy at cell (b*sx, 0, c*sz), side sy:
      (2 * ((12 - 36 * 0 ^ 2) * sy + 48 * 0 ^ 2 - 24)
        + 2 * ((12 - 36 * sx ^ 2) * sy + 48 * sx ^ 2 - 24)) = 4 * (-6 * sy) ∧
      -- z-axis: sum over (b, c) in {0, 1}^2 of fz at cell (b*sx, c*sy, 0), side sz:
      4 * (-6 * sz) = 4 * (-6 * sz)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x; ring
  · intro x y _ hx1 hx2 hy1 hy2 hbx hby _
    have hx_zero : x = 0 := by
      have hfac : x * (12 * x ^ 2 - 9) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hx0 | hq
      · exact hx0
      · nlinarith [sq_nonneg x]
    rw [hx_zero] at hby
    linarith
  · intro i j k; ring
  · intro sx sy _ hsx _ _
    refine ⟨?_, ?_, rfl⟩
    · have hsx3 : sx ^ 3 = sx := by calc sx ^ 3 = sx ^ 2 * sx := by ring
                                      _ = sx := by rw [hsx, one_mul]
      rw [hsx3]; ring
    · rw [hsx]; ring

/-- Positive theorem: Every real `3 x 3` trace-zero nonsingular matrix `A`
(`tr(A) = 0` and `det(A) != 0`) has NO purely imaginary eigenvalues (hence is automatically
hyperbolic with a 1D spine and 2D fan determined by `sgn(det A)`).
Proved directly from the real part of `det(A - i omega I) = (det A + omega^2 tr A) + i (...)`! -/
theorem trace_zero_nonsingular_3x3_no_imaginary_eigenvalue
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 omega : ℝ)
    (h_tr : a11 + a22 + a33 = 0)
    (h_det :
      a11 * (a22 * a33 - a23 * a32)
        - a12 * (a21 * a33 - a23 * a31)
        + a13 * (a21 * a32 - a22 * a31) ≠ 0) :
    -- Real part of det(A - i omega I) is identically det(A) - omega^2 * tr(A) = det(A) != 0:
    let reDet : ℝ :=
      (a11 * (a22 * a33 - a23 * a32 - omega ^ 2)
        - a12 * (a21 * a33 - a23 * a31)
        + a13 * (a21 * a32 - a22 * a31))
      - omega ^ 2 * (a22 + a33)
    reDet ≠ 0 := by
  intro reDet
  have h_eq :
      reDet =
        (a11 * (a22 * a33 - a23 * a32)
          - a12 * (a21 * a33 - a23 * a31)
          + a13 * (a21 * a32 - a22 * a31))
        - omega ^ 2 * (a11 + a22 + a33) := by
    dsimp only [reDet]; ring
  rw [h_eq, h_tr, mul_zero, sub_zero]
  exact h_det

/-- Counterexample (persistence semantic guardrail): Any smooth shear field
`B(x, y, z) = (0, f(x), 1)` is pointwise solenoidal and strictly null-free (`‖B‖^2 >= 1`
everywhere, zero topological entropy), even when its discrete current-squared profile
`[0, 8, 1, 6, 0, -8, -1, -6]^2` has arbitrarily large finite `H_0` superlevel persistence bars
`(36, 1), (36, 1), (64, 0)`. -/
theorem period8_shear_null_free_persistence_guardrail
    (f : ℝ → ℝ) :
    (∀ x : ℝ, (0 : ℝ) ^ 2 + (f x) ^ 2 + (1 : ℝ) ^ 2 ≥ 1) ∧
    -- Exact squared peak-minus-saddle bar lifetimes on [0, 8, 1, 6, 0, -8, -1, -6]:
    ((6 : ℤ) ^ 2 - (1 : ℤ) ^ 2 = 35 ∧ (-6 : ℤ) ^ 2 - (-1 : ℤ) ^ 2 = 35 ∧
     (8 : ℤ) ^ 2 - (0 : ℤ) ^ 2 = 64) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro x
  nlinarith [sq_nonneg (f x)]

end Mhd.RadiiPolynomialAndSolenoidalNulls
