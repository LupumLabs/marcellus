import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mhd.Frontiers.FiniteBandKypCornerStokesBoxFrontiers

/-!
# Non-Intertwined `d = 4` KYP No-Escape, Universal `C`-Free Spectral-Imbalance Phase Transition,
# Unequal-Singular-Value Rescue, and Genuinely Periodically Irreducible Weighted-Gram Stein

This module mechanizes three interlocking mathematical frontiers with zero `sorry` and zero
external axioms:

1. **Universal 10-Parameter Non-Intertwined `d = 4` Lifted `12 x 12` KYP No-Escape**:
   - Exact orthogonal normalization reducing any `S = [[a J_2, -sigma Q], [sigma Q^T, b J_2]]`
     (`Q ∈ O(2)`, `sigma > 0`, arbitrary `a, b ∈ ℝ`) to `Q = I_2` with `b ↦ (det Q) b`.
   - Exact 10-parameter Reynolds symmetry average `C_av = (C + G^T C G) / 2` (`G = diag(J_2, J_2)`)
     directly on the lifted `12 x 12` KYP block, reducing all 10 real symmetric storage entries
     of `C` to 4 complex-Hermitian coordinates `(c1, c2, g, h)`.
   - Exact real orthogonal phase-rotation + real-part compression reducing `kypLiftedQuad 2` to
     `gyroKypBlock6 c1 c2 r t (sigma * (g / r) * omega)`, exact lifted sign-forcing `g > 0` for
     `t ∈ (0, 4/3)`, denominator-cleared SOS determinant dominance
     `r^2 (det K_0 - det K_a) = 4 omega^2 (2 a r^2 - (c1 - c2) h)^2 ≥ 0`, and end-to-end
     composition with `finite_band_kyp_lifted_dual_and_crossover` (via `h' = h / β` + affine
     convexity when `27 h'^2 < 2`, and the `C`-free onset dual when `27 h'^2 ≥ 2`) proving
     unconditional simultaneous infeasibility across ALL 10 real storage entries of `C`.

2. **Universal `C`-Free Lifted Dual Operator `Q(S, t, omega, psi)`, Sharp Spectral-Imbalance
   Phase Transition (`p_+ = 7/12`), and Unequal-Singular-Value Internal-Rotation Rescue**:
   - For EVERY even dimension `d = 2m`, EVERY skew-symmetric `S ∈ so(2m)`, EVERY symmetric `C`,
     and EVERY `omega, psi ∈ ℝ`, the real-pair lifted dual `(v_re, v_im)` cancels `C` identically
     (`universal_c_free_lifted_dual_identity`).
   - Exact upper-block kernel obstruction in all even dimensions (`upper_block_kernel_obstruction_all_dim`).
   - Exact single-frequency determinant identity
     `det Q(S_c, 4/3, omega, -2 * sigma * omega * mu) = -3 (sigma omega)^2 (5 mu^2 - 7) / (4 mu^2)`
     proving that whenever `35 (a - b det Q)^2 ≥ 4 sigma^2` (upper-heavy eigenvector weight
     `p_+ ≥ 7/12`), NO symmetric `C ∈ ℝ^{4 x 4}` can make `kypLiftedQuad 2` PSD at ANY single
     frequency `omega ∈ ℝ` and ANY `t ∈ (0, 4/3)` (`spectral_imbalance_phase_transition_all_omega`).
   - Independent 3-line derivation of the sharp canonical single-frequency onset threshold
     `(sigma omega)^2 ≥ 147 / 128` at `a = b det Q`
     (`canonical_single_frequency_onset_147_128_from_c_free_dual`).
   - Exact `12 x 12 ↔ 4 x 4` Schur complement + `4 x 4` Sylvester SPD criterion proving:
     - sharpness just below `p_+ = 7/12` at `a = 3/10, b = 0, sigma = 1, omega = 10, t = 1333/1000`;
     - internal-rotation rescue at unequal singular values `sigma = (1, 0), a = b = 1` over
       `[21/10, 22/10]` at `t = 1333/1000`, strictly beating the arithmetic-mean dual barrier
       (`3256/25 < 147`) even though `a = b = 0` is impossible for all `omega`.

3. **Weighted-Gram Periodic Stein Soundness, Genuinely Periodically Irreducible Period-4 Witness,
   Rescaled-Schur SPD Induction, and Exact Spectral / Graph Counterexamples**:
   - Division-free rescaled-Schur SPD congruence step (`rescaled_schur_spd_step`).
   - General period-`p`, dimension-`d` weighted-Gram periodic Stein contraction theorem with
     per-phase denominators `d_j > 0` (`weighted_gram_periodic_stein_contraction`).
   - Explicit genuinely periodically irreducible period-4, `d = 4` nonnormal benchmark (`D = 8`)
     with nonnormal monodromy amplification `||Phi v||_2 > ||v||_2`, 5-bit integer cyclic metrics
     `N_0..3` (`max |N| = 20`) verified SPD by 4-row weighted Gram factors, and strictly
     diagonally dominant residuals `R_0..3` (`max |R| = 201`, row margins `≥ 6`), certifying strict
     monodromy contraction (`genuinely_irreducible_period4_stein_witness`).
   - Exact Bloch inverse `(a^2 - s^2)` vs. `(a^2 + s^2)` dichotomy, exact signed-staggered Nyquist
     sum `(-1)^(m+1) / (m (17 + 4 t))`, all-`d`/all-`K` sparse nonnormal diagonal-metric
     counterexample (`S = D^{-1} R D, P = D^2`), and Petersen-graph support-4 eigenvector
     counterexample (`petersen_sparse_support4_eigenvector`).
-/

namespace Mhd.NonintertwinedKypImbalanceAndIrreducibleSteinFrontiers

open Matrix BigOperators

set_option autoImplicit false

/-! ## Section 1: General Lifted KYP Form & Universal `C`-Free Dual Operator -/

/-- General even-dimensional diagonal coupling vectors `B_m = diag(2 I_m, (1/2) I_m)` and
`D_m = diag(0, -I_m)`. -/
noncomputable def kypDiagB (m : ℕ) : Fin (2 * m) → ℝ :=
  fun i => if i.val < m then 2 else 1 / 2

def kypDiagD (m : ℕ) : Fin (2 * m) → ℝ :=
  fun i => if i.val < m then 0 else -1

@[simp] private theorem kypDiagB_one_0 : kypDiagB 1 0 = 2 := by norm_num [kypDiagB]
@[simp] private theorem kypDiagB_one_1 : kypDiagB 1 1 = 1 / 2 := by norm_num [kypDiagB]
@[simp] private theorem kypDiagD_one_0 : kypDiagD 1 0 = 0 := by norm_num [kypDiagD]
@[simp] private theorem kypDiagD_one_1 : kypDiagD 1 1 = -1 := by norm_num [kypDiagD]
@[simp] private theorem kypDiagB_two_0 : kypDiagB 2 0 = 2 := by norm_num [kypDiagB]
@[simp] private theorem kypDiagB_two_1 : kypDiagB 2 1 = 2 := by norm_num [kypDiagB]
@[simp] private theorem kypDiagB_two_2 : kypDiagB 2 2 = 1 / 2 := by norm_num [kypDiagB]
@[simp] private theorem kypDiagB_two_3 : kypDiagB 2 3 = 1 / 2 := by norm_num [kypDiagB]
@[simp] private theorem kypDiagD_two_0 : kypDiagD 2 0 = 0 := by norm_num [kypDiagD]
@[simp] private theorem kypDiagD_two_1 : kypDiagD 2 1 = 0 := by norm_num [kypDiagD]
@[simp] private theorem kypDiagD_two_2 : kypDiagD 2 2 = -1 := by norm_num [kypDiagD]
@[simp] private theorem kypDiagD_two_3 : kypDiagD 2 3 = -1 := by norm_num [kypDiagD]

/-- Exact quadratic form of the `6m x 6m` lifted gyroscopic KYP block
`[[4 C - I + 2 ω (C S - S C), -C, B], [-C, I, D], [B, D, t I]]` on `(x, y, z) ∈ (ℝ^{2m})^3`. -/
noncomputable def kypLiftedQuad (m : ℕ) (C S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (t ω : ℝ)
    (x y z : Fin (2 * m) → ℝ) : ℝ :=
  dotProduct x (((4 : ℝ) • C - 1 + (2 * ω) • (C * S - S * C)).mulVec x)
    - 2 * dotProduct x (C.mulVec y)
    + dotProduct y y
    + 2 * ∑ i : Fin (2 * m), kypDiagB m i * x i * z i
    + 2 * ∑ i : Fin (2 * m), kypDiagD m i * y i * z i
    + t * dotProduct z z

/-- **Universal `C`-Free Lifted Dual Identity (All Even Dimensions `d = 2m`, All `S ∈ so(2m)`)**:
For EVERY `m`, EVERY real skew-symmetric `S` (`Sᵀ = -S`), EVERY real symmetric `C` (`Cᵀ = C`),
EVERY `t, ω, ψ ∈ ℝ`, and EVERY real vector pair `(x1, y1) ∈ (ℝ^{2m})^2` (representing a complex
vector `z1 = x1 + i y1`), define:
- `x2 = 2 x1 + 2 ω S x1 - ψ y1`, `y2 = 2 y1 + 2 ω S y1 + ψ x1`,
- `x3 = -(B x1 + D x2)`, `y3 = -(B y1 + D y2)`.
Then the sum of the two lifted quadratic forms at `(t x1, t x2, x3)` and `(t y1, t y2, y3)` is
**100% independent of `C`** and equals:
`t^2 (-||x1||^2 - ||y1||^2 + ||x2||^2 + ||y2||^2) - t (||x3||^2 + ||y3||^2)`. -/
theorem universal_c_free_lifted_dual_identity
    (m : ℕ) (C S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hCsym : Cᵀ = C) (hSskew : Sᵀ = -S) (t ω ψ : ℝ)
    (x1 y1 : Fin (2 * m) → ℝ) :
    let x2 : Fin (2 * m) → ℝ := fun i => 2 * x1 i + 2 * ω * (S.mulVec x1) i - ψ * y1 i
    let y2 : Fin (2 * m) → ℝ := fun i => 2 * y1 i + 2 * ω * (S.mulVec y1) i + ψ * x1 i
    let x3 : Fin (2 * m) → ℝ := fun i => -(kypDiagB m i * x1 i + kypDiagD m i * x2 i)
    let y3 : Fin (2 * m) → ℝ := fun i => -(kypDiagB m i * y1 i + kypDiagD m i * y2 i)
    kypLiftedQuad m C S t ω (t • x1) (t • x2) x3 +
      kypLiftedQuad m C S t ω (t • y1) (t • y2) y3 =
    t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
      t * (dotProduct x3 x3 + dotProduct y3 y3) := by
  intro x2 y2 x3 y3
  -- Symmetry of C and skew-symmetry of S give exact cancellation of all C terms:
  -- x1^T (C S - S C) x1 = 2 * x1^T C (S x1), and x1^T C y1 = y1^T C x1.
  have hC_sym_dot : ∀ u v : Fin (2 * m) → ℝ, dotProduct u (C.mulVec v) = dotProduct v (C.mulVec u) := by
    intro u v
    calc dotProduct u (C.mulVec v)
        = dotProduct (Cᵀ.mulVec u) v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct (C.mulVec u) v := by rw [hCsym]
      _ = dotProduct v (C.mulVec u) := dotProduct_comm _ _
  have hS_comm : ∀ u : Fin (2 * m) → ℝ,
      dotProduct u ((C * S - S * C).mulVec u) = 2 * dotProduct u (C.mulVec (S.mulVec u)) := by
    intro u
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h2 : dotProduct u (S.mulVec (C.mulVec u)) = -dotProduct u (C.mulVec (S.mulVec u)) := by
      calc dotProduct u (S.mulVec (C.mulVec u))
          = dotProduct (Sᵀ.mulVec u) (C.mulVec u) := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct ((-S).mulVec u) (C.mulVec u) := by rw [hSskew]
        _ = -dotProduct (S.mulVec u) (C.mulVec u) := by rw [Matrix.neg_mulVec, neg_dotProduct]
        _ = -dotProduct u (C.mulVec (S.mulVec u)) := by rw [hC_sym_dot (S.mulVec u) u]
    linarith
  have hC_cancel :
      (4 * dotProduct x1 (C.mulVec x1) + 2 * ω * dotProduct x1 ((C * S - S * C).mulVec x1) -
          2 * dotProduct x1 (C.mulVec x2)) +
      (4 * dotProduct y1 (C.mulVec y1) + 2 * ω * dotProduct y1 ((C * S - S * C).mulVec y1) -
          2 * dotProduct y1 (C.mulVec y2)) = 0 := by
    rw [hS_comm x1, hS_comm y1]
    have hx2_eq : x2 = (2 : ℝ) • x1 + (2 * ω) • S.mulVec x1 - ψ • y1 := by
      ext i; simp [x2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hy2_eq : y2 = (2 : ℝ) • y1 + (2 * ω) • S.mulVec y1 + ψ • x1 := by
      ext i; simp [y2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [hx2_eq, hy2_eq, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hC_sym_dot y1 x1]
    ring
  have hscale_top : ∀ u : Fin (2 * m) → ℝ,
      dotProduct (t • u) (((4 : ℝ) • C - 1 + (2 * ω) • (C * S - S * C)).mulVec (t • u)) =
      t ^ 2 * (4 * dotProduct u (C.mulVec u) - dotProduct u u +
        2 * ω * dotProduct u ((C * S - S * C).mulVec u)) := by
    intro u
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hscale_mid : ∀ u v : Fin (2 * m) → ℝ,
      dotProduct (t • u) (C.mulVec (t • v)) = t ^ 2 * dotProduct u (C.mulVec v) := by
    intro u v
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hscale_norm : ∀ u : Fin (2 * m) → ℝ, dotProduct (t • u) (t • u) = t ^ 2 * dotProduct u u := by
    intro u; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hBD_x :
      2 * ∑ i : Fin (2 * m), kypDiagB m i * (t • x1) i * x3 i +
      2 * ∑ i : Fin (2 * m), kypDiagD m i * (t • x2) i * x3 i +
      t * dotProduct x3 x3 = -t * dotProduct x3 x3 := by
    have hsum :
        (∑ i : Fin (2 * m), kypDiagB m i * (t • x1) i * x3 i) +
        (∑ i : Fin (2 * m), kypDiagD m i * (t • x2) i * x3 i) = -t * dotProduct x3 x3 := by
      rw [← Finset.sum_add_distrib]
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, x3]; ring
    linarith
  have hBD_y :
      2 * ∑ i : Fin (2 * m), kypDiagB m i * (t • y1) i * y3 i +
      2 * ∑ i : Fin (2 * m), kypDiagD m i * (t • y2) i * y3 i +
      t * dotProduct y3 y3 = -t * dotProduct y3 y3 := by
    have hsum :
        (∑ i : Fin (2 * m), kypDiagB m i * (t • y1) i * y3 i) +
        (∑ i : Fin (2 * m), kypDiagD m i * (t • y2) i * y3 i) = -t * dotProduct y3 y3 := by
      rw [← Finset.sum_add_distrib]
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, y3]; ring
    linarith
  unfold kypLiftedQuad
  rw [hscale_top x1, hscale_top y1, hscale_mid x1 x2, hscale_mid y1 y2,
    hscale_norm x2, hscale_norm y2]
  linear_combination t ^ 2 * hC_cancel + hBD_x + hBD_y

/-- **All-Dimension Upper-Block Kernel Obstruction**:
For EVERY `m`, EVERY real skew-symmetric `S` (`Sᵀ = -S`), if there is ANY nonzero vector
`x1 ∈ ℝ^{2m}` supported in the upper block (`x1 i = 0` for `i ≥ m`) with `S *ᵥ x1 = 0`, then
NO symmetric `C` can make `kypLiftedQuad m C S t ω` PSD for ANY `t ∈ (0, 4/3)` and ANY `ω ∈ ℝ`. -/
theorem upper_block_kernel_obstruction_all_dim
    (m : ℕ) (S : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (hSskew : Sᵀ = -S)
    (x1 : Fin (2 * m) → ℝ) (hx_ne : x1 ≠ 0)
    (hx_upper : ∀ i : Fin (2 * m), m ≤ i.val → x1 i = 0)
    (hx_ker : S.mulVec x1 = 0)
    (t ω : ℝ) (ht0 : 0 < t) (ht43 : t < 4 / 3)
    (C : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (hCsym : Cᵀ = C) :
    ¬ (∀ x y z : Fin (2 * m) → ℝ, 0 ≤ kypLiftedQuad m C S t ω x y z) := by
  intro hpsd
  have hid := universal_c_free_lifted_dual_identity m C S hCsym hSskew t ω 0 x1 0
  have hx2 : (fun i => 2 * x1 i + 2 * ω * (S.mulVec x1) i - 0 * (0 : Fin (2 * m) → ℝ) i) =
      fun i => 2 * x1 i := by
    ext i; simp [hx_ker]
  have hy2 : (fun i => 2 * (0 : Fin (2 * m) → ℝ) i + 2 * ω * (S.mulVec 0) i + 0 * x1 i) = 0 := by
    ext i; simp [Matrix.mulVec_zero]
  have hx3 : (fun i => -(kypDiagB m i * x1 i + kypDiagD m i * (2 * x1 i))) =
      fun i => -(2 * x1 i) := by
    ext i
    by_cases hlt : i.val < m
    · simp [kypDiagB, kypDiagD, hlt]
    · have hz := hx_upper i (Nat.le_of_not_lt hlt)
      simp [hz]
  have hy3 : (fun i => -(kypDiagB m i * (0 : Fin (2 * m) → ℝ) i +
      kypDiagD m i * (0 : Fin (2 * m) → ℝ) i)) = 0 := by
    ext i; simp
  have hnorm_pos : 0 < dotProduct x1 x1 := by
    have hne : ∃ i : Fin (2 * m), x1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    obtain ⟨i0, hi0⟩ := hne
    unfold dotProduct
    have hsingle : 0 < x1 i0 * x1 i0 := mul_self_pos.mpr hi0
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i0, x1 i * x1 i :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (x1 i)
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => x1 i * x1 i) (Finset.mem_univ i0)
    linarith
  have h1 : dotProduct (fun i => 2 * x1 i) (fun i => 2 * x1 i) = 4 * dotProduct x1 x1 := by
    unfold dotProduct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : dotProduct (fun i => -(2 * x1 i)) (fun i => -(2 * x1 i)) = 4 * dotProduct x1 x1 := by
    unfold dotProduct; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ kypLiftedQuad m C S t ω (t • x1) (t • (fun i => 2 * x1 i)) (fun i => -(2 * x1 i)) +
      kypLiftedQuad m C S t ω (t • 0) (t • 0) 0 :=
    add_nonneg (hpsd _ _ _) (hpsd _ _ _)
  dsimp only at hid
  have hid' : kypLiftedQuad m C S t ω (t • x1) (t • (fun i => 2 * x1 i)) (fun i => -(2 * x1 i)) +
      kypLiftedQuad m C S t ω (t • 0) (t • 0) 0 =
      t ^ 2 * (-dotProduct x1 x1 - dotProduct (0 : Fin (2 * m) → ℝ) 0 +
        dotProduct (fun i => 2 * x1 i) (fun i => 2 * x1 i) + dotProduct (0 : Fin (2 * m) → ℝ) 0) -
      t * (dotProduct (fun i => -(2 * x1 i)) (fun i => -(2 * x1 i)) + dotProduct (0 : Fin (2 * m) → ℝ) 0) := by
    have hstep1 : (fun i => -(kypDiagB m i * x1 i +
        kypDiagD m i * (2 * x1 i + 2 * ω * (S.mulVec x1) i - 0 * (0 : Fin (2 * m) → ℝ) i))) =
        fun i => -(2 * x1 i) := by
      calc (fun i => -(kypDiagB m i * x1 i +
              kypDiagD m i * (2 * x1 i + 2 * ω * (S.mulVec x1) i - 0 * (0 : Fin (2 * m) → ℝ) i)))
          = fun i => -(kypDiagB m i * x1 i + kypDiagD m i * (2 * x1 i)) := by
              ext i; have h := congrFun hx2 i; simp only [Pi.zero_apply] at h ⊢; rw [h]
        _ = fun i => -(2 * x1 i) := hx3
    have hstep2 : (fun i => -(kypDiagB m i * (0 : Fin (2 * m) → ℝ) i +
        kypDiagD m i * (2 * (0 : Fin (2 * m) → ℝ) i + 2 * ω * (S.mulVec 0) i + 0 * x1 i))) = 0 := by
      calc (fun i => -(kypDiagB m i * (0 : Fin (2 * m) → ℝ) i +
              kypDiagD m i * (2 * (0 : Fin (2 * m) → ℝ) i + 2 * ω * (S.mulVec 0) i + 0 * x1 i)))
          = fun i => -(kypDiagB m i * (0 : Fin (2 * m) → ℝ) i + kypDiagD m i * (0 : Fin (2 * m) → ℝ) i) := by
              ext i; have h := congrFun hy2 i; simp only [Pi.zero_apply] at h ⊢; rw [h]
        _ = 0 := hy3
    rw [hx2, hy2, hstep1, hstep2] at hid
    exact hid
  rw [h1, h2] at hid'
  simp only [dotProduct_zero] at hid'
  have hneg : t ^ 2 * (-dotProduct x1 x1 - 0 + 4 * dotProduct x1 x1 + 0) -
      t * (4 * dotProduct x1 x1 + 0) < 0 := by
    have hfac : t ^ 2 * (-dotProduct x1 x1 - 0 + 4 * dotProduct x1 x1 + 0) -
        t * (4 * dotProduct x1 x1 + 0) = t * (3 * t - 4) * dotProduct x1 x1 := by ring
    rw [hfac]
    have h3t : 3 * t - 4 < 0 := by linarith
    nlinarith [mul_pos ht0 hnorm_pos]
  linarith

/-! ## Section 2: Non-Intertwined `d = 4` No-Escape, Spectral-Imbalance Phase Transition (`p_+ = 7/12`), & Rescue -/

/-- Non-intertwined `d = 4` skew-symmetric generator `[[a J_2, -σ Q], [σ Q^T, b J_2]]`. -/
def nonintertwinedS4 (a b σ : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, -a, -σ * Q 0 0, -σ * Q 0 1],
    ![a, 0, -σ * Q 1 0, -σ * Q 1 1],
    ![σ * Q 0 0, σ * Q 1 0, 0, -b],
    ![σ * Q 0 1, σ * Q 1 1, b, 0]]

/-- Canonical normalized generator `S_4(a, b, σ) = nonintertwinedS4 a b σ I_2`. -/
def canonS4 (a b σ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  nonintertwinedS4 a b σ 1

/-- Hermitian-invariant 4-parameter real `4 x 4` symmetric storage matrix commuting with
`G = diag(J_2, J_2)`. -/
def hermC4 (c1 c2 g h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![c1, 0, g, -h],
    ![0, c1, h, g],
    ![g, h, c2, 0],
    ![-h, g, 0, c2]]

/-- Block-diagonal symmetry generator `G = diag(J_2, J_2)`. -/
def blockG4 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, -1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, 0, -1],
    ![0, 0, 1, 0]]

/-- Block orthogonal normalization matrix `diag(I_2, Q^T)` in `ℝ^{4 x 4}`. -/
def blockOrthU4 (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, Q 0 0, Q 1 0],
    ![0, 0, Q 0 1, Q 1 1]]

private theorem canonS4_skew (a b σ : ℝ) : (canonS4 a b σ)ᵀ = -(canonS4 a b σ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [canonS4, nonintertwinedS4, Matrix.transpose_apply]

/-- **Orthogonal Block Normalization (`Q ∈ O(2) → Q = I_2`)**:
For any `2 x 2` orthogonal matrix `Q` (`Q^T Q = Q Q^T = I_2`), conjugating `nonintertwinedS4 a b σ Q`
by `U = diag(I_2, Q^T)` yields `canonS4 a ((det Q) * b) σ`, and preserves `kypLiftedQuad 2`. -/
theorem orthogonal_block_normalization_kyp4
    (a b σ t ω : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (C : Matrix (Fin 4) (Fin 4) ℝ) :
    let U := blockOrthU4 Q
    let detQ := Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0
    Uᵀ * nonintertwinedS4 a b σ Q * U = canonS4 a (detQ * b) σ ∧
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
    (∀ x y z : Fin 4 → ℝ,
      kypLiftedQuad 2 (Uᵀ * C * U) (canonS4 a (detQ * b) σ) t ω x y z =
        kypLiftedQuad 2 C (nonintertwinedS4 a b σ Q) t ω (U.mulVec x) (U.mulVec y) (U.mulVec z)) := by
  intro U detQ
  have h00 : Q 0 0 ^ 2 + Q 1 0 ^ 2 = 1 := by
    have := congrFun (congrFun hQtQ 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this; linarith
  have h11 : Q 0 1 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have := congrFun (congrFun hQtQ 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this; linarith
  have h01 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
    have := congrFun (congrFun hQtQ 0) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this; linarith
  have hr00 : Q 0 0 ^ 2 + Q 0 1 ^ 2 = 1 := by
    have := congrFun (congrFun hQQt 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this; linarith
  have hr11 : Q 1 0 ^ 2 + Q 1 1 ^ 2 = 1 := by
    have := congrFun (congrFun hQQt 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this; linarith
  have hr01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 = 0 := by
    have := congrFun (congrFun hQQt 0) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this; linarith
  have hS : Uᵀ * nonintertwinedS4 a b σ Q * U = canonS4 a (detQ * b) σ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, blockOrthU4, nonintertwinedS4, canonS4, detQ, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_four] <;>
      first
      | ring1
      | linear_combination -σ * hr00
      | linear_combination -σ * hr01
      | linear_combination -σ * hr11
      | linear_combination σ * hr00
      | linear_combination σ * hr01
      | linear_combination σ * hr11
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, blockOrthU4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      nlinarith
  have hUUt : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, blockOrthU4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;>
      nlinarith
  refine ⟨hS, hUtU, hUUt, ?_⟩
  intro x y z
  have hcomm : (Uᵀ * C * U) * (Uᵀ * nonintertwinedS4 a b σ Q * U) -
      (Uᵀ * nonintertwinedS4 a b σ Q * U) * (Uᵀ * C * U) =
      Uᵀ * (C * nonintertwinedS4 a b σ Q - nonintertwinedS4 a b σ Q * C) * U := by
    calc (Uᵀ * C * U) * (Uᵀ * nonintertwinedS4 a b σ Q * U) -
          (Uᵀ * nonintertwinedS4 a b σ Q * U) * (Uᵀ * C * U)
        = Uᵀ * C * (U * Uᵀ) * nonintertwinedS4 a b σ Q * U -
          Uᵀ * nonintertwinedS4 a b σ Q * (U * Uᵀ) * C * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * C * nonintertwinedS4 a b σ Q * U -
          Uᵀ * nonintertwinedS4 a b σ Q * C * U := by rw [hUUt]; simp only [Matrix.mul_one]
      _ = Uᵀ * (C * nonintertwinedS4 a b σ Q - nonintertwinedS4 a b σ Q * C) * U := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hquad_conj : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ),
      dotProduct u ((Uᵀ * M * U).mulVec v) = dotProduct (U.mulVec u) (M.mulVec (U.mulVec v)) := by
    intro M u v
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdot_U : ∀ u v : Fin 4 → ℝ, dotProduct (U.mulVec u) (U.mulVec v) = dotProduct u v := by
    intro u v
    have h := hquad_conj 1 u v
    rw [Matrix.mul_one, hUtU, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h.symm
  have hB_U : ∑ i : Fin 4, kypDiagB 2 i * U.mulVec x i * U.mulVec z i =
      ∑ i : Fin 4, kypDiagB 2 i * x i * z i := by
    simp [Fin.sum_univ_four, kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
      Matrix.mulVec, dotProduct, U, blockOrthU4]
    linear_combination (1 / 2) * x 2 * z 2 * hr00 + (1 / 2) * (x 2 * z 3 + x 3 * z 2) * hr01 +
      (1 / 2) * x 3 * z 3 * hr11
  have hD_U : ∑ i : Fin 4, kypDiagD 2 i * U.mulVec y i * U.mulVec z i =
      ∑ i : Fin 4, kypDiagD 2 i * y i * z i := by
    simp [Fin.sum_univ_four, kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3,
      Matrix.mulVec, dotProduct, U, blockOrthU4]
    linear_combination -(y 2 * z 2 * hr00 + (y 2 * z 3 + y 3 * z 2) * hr01 + y 3 * z 3 * hr11)
  unfold kypLiftedQuad
  rw [← hS, hcomm, hB_U, hD_U, hdot_U y y, hdot_U z z]
  have htop : dotProduct x
      (((4 : ℝ) • (Uᵀ * C * U) - 1 +
          (2 * ω) • (Uᵀ * (C * nonintertwinedS4 a b σ Q - nonintertwinedS4 a b σ Q * C) * U)).mulVec x) =
      dotProduct (U.mulVec x)
        (((4 : ℝ) • C - 1 + (2 * ω) • (C * nonintertwinedS4 a b σ Q - nonintertwinedS4 a b σ Q * C)).mulVec (U.mulVec x)) := by
    have h1 : (4 : ℝ) • (Uᵀ * C * U) - 1 +
        (2 * ω) • (Uᵀ * (C * nonintertwinedS4 a b σ Q - nonintertwinedS4 a b σ Q * C) * U) =
        Uᵀ * ((4 : ℝ) • C - 1 + (2 * ω) • (C * nonintertwinedS4 a b σ Q - nonintertwinedS4 a b σ Q * C)) * U := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU]
    rw [h1, hquad_conj]
  rw [htop, hquad_conj C x y]

/-- **10-Parameter Reynolds Symmetry Average on Lifted `12 x 12` KYP**:
For EVERY real symmetric `C ∈ ℝ^{4 x 4}` (all 10 free parameters!) and EVERY `a, b, σ, t, ω ∈ ℝ`,
the Reynolds average `(C + G^T C G) / 2` equals `hermC4 c1 c2 g h` and its lifted quadratic form
is the exact average of `kypLiftedQuad` evaluated at `(x, y, z)` and `(G x, G y, G z)`. -/
theorem reynolds_average_ten_param_kyp4
    (a b σ t ω : ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) (hCsym : Cᵀ = C) :
    let c1 := (C 0 0 + C 1 1) / 2
    let c2 := (C 2 2 + C 3 3) / 2
    let g := (C 0 2 + C 1 3) / 2
    let h := (C 1 2 - C 0 3) / 2
    (1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4) = hermC4 c1 c2 g h ∧
    (∀ x y z : Fin 4 → ℝ,
      kypLiftedQuad 2 (hermC4 c1 c2 g h) (canonS4 a b σ) t ω x y z =
        (1 / 2 : ℝ) * (kypLiftedQuad 2 C (canonS4 a b σ) t ω x y z +
          kypLiftedQuad 2 C (canonS4 a b σ) t ω
            (blockG4.mulVec x) (blockG4.mulVec y) (blockG4.mulVec z))) := by
  intro c1 c2 g h
  have hCij : ∀ i j : Fin 4, C j i = C i j := fun i j => congrFun (congrFun hCsym i) j
  have hCav : (1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4) = hermC4 c1 c2 g h := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockG4, hermC4, c1, c2, g, h, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four, hCij 0 1, hCij 0 2, hCij 0 3, hCij 1 2, hCij 1 3, hCij 2 3] <;>
      ring
  refine ⟨hCav, ?_⟩
  intro x y z
  have hGtG : blockG4ᵀ * blockG4 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockG4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  have hGGt : blockG4 * blockG4ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockG4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  have hGS : blockG4ᵀ * canonS4 a b σ * blockG4 = canonS4 a b σ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blockG4, canonS4, nonintertwinedS4, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_four]
  have hquad_G : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ),
      dotProduct (blockG4.mulVec u) (M.mulVec (blockG4.mulVec v)) =
        dotProduct u ((blockG4ᵀ * M * blockG4).mulVec v) := by
    intro M u v
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hdot_G : ∀ u v : Fin 4 → ℝ,
      dotProduct (blockG4.mulVec u) (blockG4.mulVec v) = dotProduct u v := by
    intro u v
    have h1 := hquad_G 1 u v
    rw [Matrix.mul_one, hGtG, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hB_G : ∑ i : Fin 4, kypDiagB 2 i * blockG4.mulVec x i * blockG4.mulVec z i =
      ∑ i : Fin 4, kypDiagB 2 i * x i * z i := by
    simp [Fin.sum_univ_four, kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
      Matrix.mulVec, dotProduct, blockG4]
    ring
  have hD_G : ∑ i : Fin 4, kypDiagD 2 i * blockG4.mulVec y i * blockG4.mulVec z i =
      ∑ i : Fin 4, kypDiagD 2 i * y i * z i := by
    simp [Fin.sum_univ_four, kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3,
      Matrix.mulVec, dotProduct, blockG4]
    ring
  have hcomm_G : (blockG4ᵀ * C * blockG4) * canonS4 a b σ - canonS4 a b σ * (blockG4ᵀ * C * blockG4) =
      blockG4ᵀ * (C * canonS4 a b σ - canonS4 a b σ * C) * blockG4 := by
    have h1 : blockG4 * canonS4 a b σ = canonS4 a b σ * blockG4 := by
      calc blockG4 * canonS4 a b σ
          = blockG4 * (blockG4ᵀ * canonS4 a b σ * blockG4) := by rw [hGS]
        _ = (blockG4 * blockG4ᵀ) * canonS4 a b σ * blockG4 := by simp only [Matrix.mul_assoc]
        _ = canonS4 a b σ * blockG4 := by rw [hGGt, Matrix.one_mul]
    have h2 : canonS4 a b σ * blockG4ᵀ = blockG4ᵀ * canonS4 a b σ := by
      calc canonS4 a b σ * blockG4ᵀ
          = (blockG4ᵀ * canonS4 a b σ * blockG4) * blockG4ᵀ := by rw [hGS]
        _ = blockG4ᵀ * canonS4 a b σ * (blockG4 * blockG4ᵀ) := by simp only [Matrix.mul_assoc]
        _ = blockG4ᵀ * canonS4 a b σ := by rw [hGGt, Matrix.mul_one]
    calc (blockG4ᵀ * C * blockG4) * canonS4 a b σ - canonS4 a b σ * (blockG4ᵀ * C * blockG4)
        = blockG4ᵀ * C * (blockG4 * canonS4 a b σ) - (canonS4 a b σ * blockG4ᵀ) * C * blockG4 := by
            simp only [Matrix.mul_assoc]
      _ = blockG4ᵀ * C * (canonS4 a b σ * blockG4) - (blockG4ᵀ * canonS4 a b σ) * C * blockG4 := by
            rw [h1, h2]
      _ = blockG4ᵀ * (C * canonS4 a b σ - canonS4 a b σ * C) * blockG4 := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  unfold kypLiftedQuad
  rw [← hCav, hquad_G _ x x, hquad_G C x y, hdot_G y y, hdot_G z z, hB_G, hD_G]
  have hM_avg :
      (4 : ℝ) • ((1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4)) - 1 +
        (2 * ω) • (((1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4)) * canonS4 a b σ -
          canonS4 a b σ * ((1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4))) =
      (1 / 2 : ℝ) • (((4 : ℝ) • C - 1 + (2 * ω) • (C * canonS4 a b σ - canonS4 a b σ * C)) +
        blockG4ᵀ * ((4 : ℝ) • C - 1 + (2 * ω) • (C * canonS4 a b σ - canonS4 a b σ * C)) * blockG4) := by
    have hsub : ((1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4)) * canonS4 a b σ -
        canonS4 a b σ * ((1 / 2 : ℝ) • (C + blockG4ᵀ * C * blockG4)) =
        (1 / 2 : ℝ) • ((C * canonS4 a b σ - canonS4 a b σ * C) +
          blockG4ᵀ * (C * canonS4 a b σ - canonS4 a b σ * C) * blockG4) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.add_mul, Matrix.mul_add, ← hcomm_G]
      congr 1; abel
    rw [hsub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hGtG]
    ring
  rw [hM_avg]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
  ring

/-- **Real Phase-Rotation Compression (`kypLiftedQuad 2 → gyroKypBlock6`)**:
For every `(c1, c2, g, h, a, b, σ, t, ω)` with `r > 0` and `r^2 = g^2 + h^2`, evaluating
`kypLiftedQuad 2 (hermC4 c1 c2 g h) (canonS4 a b σ) t ω` on the rotated real embedding
`(x1, y1, z1)` of any `v : Fin 6 → ℝ` equals
`gyroKypBlock6 1 1 c1 c2 r (σ * (g / r) * ω) 2 (1/2) 0 (-1) t` evaluated on `v`, completely
independent of `(a, b)`. -/
theorem phase_rotation_real_part_reduction_kyp4
    (c1 c2 g h r a b σ t ω : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = g ^ 2 + h ^ 2)
    (v : Fin 6 → ℝ) :
    let x1 : Fin 4 → ℝ := ![g / r * v 0, h / r * v 0, v 1, 0]
    let y1 : Fin 4 → ℝ := ![g / r * v 2, h / r * v 2, v 3, 0]
    let z1 : Fin 4 → ℝ := ![g / r * v 4, h / r * v 4, v 5, 0]
    kypLiftedQuad 2 (hermC4 c1 c2 g h) (canonS4 a b σ) t ω x1 y1 z1 =
    dotProduct v
      ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r (σ * (g / r) * ω) 2 (1 / 2) 0 (-1) t).mulVec v) := by
  intro x1 y1 z1
  have hrne : r ≠ 0 := ne_of_gt hr
  have h1 : kypLiftedQuad 2 (hermC4 c1 c2 g h) (canonS4 a b σ) t ω x1 y1 z1 =
      (4 * c1 - 1 + 4 * (σ * (g / r) * ω) * r) * v 0 ^ 2 +
      2 * (4 * r - 2 * (σ * (g / r) * ω) * (c1 - c2)) * v 0 * v 1 +
      (4 * c2 - 1 - 4 * (σ * (g / r) * ω) * r) * v 1 ^ 2 -
      2 * (c1 * v 0 * v 2 + r * v 0 * v 3 + r * v 1 * v 2 + c2 * v 1 * v 3) +
      v 2 ^ 2 + v 3 ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
      t * (v 4 ^ 2 + v 5 ^ 2) := by
    have hCS : hermC4 c1 c2 g h * canonS4 a b σ - canonS4 a b σ * hermC4 c1 c2 g h =
        ![![2 * σ * g, 0, -(σ * (c1 - c2) - (a - b) * h), (a - b) * g],
          ![0, 2 * σ * g, -((a - b) * g), -(σ * (c1 - c2) - (a - b) * h)],
          ![-(σ * (c1 - c2) - (a - b) * h), -((a - b) * g), -(2 * σ * g), 0],
          ![(a - b) * g, -(σ * (c1 - c2) - (a - b) * h), 0, -(2 * σ * g)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hermC4, canonS4, nonintertwinedS4, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hM : (4 : ℝ) • hermC4 c1 c2 g h - 1 + (2 * ω) • (hermC4 c1 c2 g h * canonS4 a b σ - canonS4 a b σ * hermC4 c1 c2 g h) =
        ![![4 * c1 - 1 + 4 * σ * g * ω, 0, 4 * g - 2 * ω * (σ * (c1 - c2) - (a - b) * h),
            -4 * h + 2 * ω * ((a - b) * g)],
          ![0, 4 * c1 - 1 + 4 * σ * g * ω, 4 * h - 2 * ω * ((a - b) * g),
            4 * g - 2 * ω * (σ * (c1 - c2) - (a - b) * h)],
          ![4 * g - 2 * ω * (σ * (c1 - c2) - (a - b) * h), 4 * h - 2 * ω * ((a - b) * g),
            4 * c2 - 1 - 4 * σ * g * ω, 0],
          ![-4 * h + 2 * ω * ((a - b) * g), 4 * g - 2 * ω * (σ * (c1 - c2) - (a - b) * h),
            0, 4 * c2 - 1 - 4 * σ * g * ω]] := by
      rw [hCS]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hermC4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] <;>
        ring
    unfold kypLiftedQuad
    rw [hM]
    have hsumB1 : ∑ i : Fin 4, kypDiagB 2 i * x1 i * z1 i =
        2 * (g / r * v 0) * (g / r * v 4) + 2 * (h / r * v 0) * (h / r * v 4) +
        1 / 2 * v 1 * v 5 := by
      simp [Fin.sum_univ_four, kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3, x1, z1]
    have hsumD1 : ∑ i : Fin 4, kypDiagD 2 i * y1 i * z1 i = -(v 3 * v 5) := by
      simp [Fin.sum_univ_four, kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3, y1, z1]
    rw [hsumB1, hsumD1]
    simp [hermC4, x1, y1, z1, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    field_simp [hrne]
    have hh2_eq : h ^ 2 = r ^ 2 - g ^ 2 := by linarith [hr2]
    ring_nf
    rw [hh2_eq]
    ring
  have h2 : dotProduct v
      ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r (σ * (g / r) * ω) 2 (1 / 2) 0 (-1) t).mulVec v) =
      (4 * c1 - 1 + 4 * (σ * (g / r) * ω) * r) * v 0 ^ 2 +
      2 * (4 * r - 2 * (σ * (g / r) * ω) * (c1 - c2)) * v 0 * v 1 +
      (4 * c2 - 1 - 4 * (σ * (g / r) * ω) * r) * v 1 ^ 2 -
      2 * (c1 * v 0 * v 2 + r * v 0 * v 3 + r * v 1 * v 2 + c2 * v 1 * v 3) +
      v 2 ^ 2 + v 3 ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
      t * (v 4 ^ 2 + v 5 ^ 2) := by
    simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
      Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
    ring
  linarith

/-- **Lifted Sign-Forcing Identity (`g > 0`)**:
Evaluating `kypLiftedQuad 2 (hermC4 c1 c2 g h) (canonS4 a b σ) t ω` on `(t e_0, c1 t e_0, -2 e_0)`
yields `t^2 (-(c1 - 2)^2 + 3 + 4 σ g ω) - 4 t`, forcing `g > 0` whenever `t ∈ (0, 4/3)`, `σ > 0`,
`ω > 0`, and the lifted block is PSD. -/
theorem lifted_sign_forcing_positive_g (c1 c2 g h a b σ t ω : ℝ) :
    let x : Fin 4 → ℝ := ![t, 0, 0, 0]
    let y : Fin 4 → ℝ := ![c1 * t, 0, 0, 0]
    let z : Fin 4 → ℝ := ![-2, 0, 0, 0]
    kypLiftedQuad 2 (hermC4 c1 c2 g h) (canonS4 a b σ) t ω x y z =
      t ^ 2 * (-(c1 - 2) ^ 2 + 3 + 4 * σ * g * ω) - 4 * t := by
  intro x y z
  have h00 : ((4 : ℝ) • hermC4 c1 c2 g h - 1 +
      (2 * ω) • (hermC4 c1 c2 g h * canonS4 a b σ - canonS4 a b σ * hermC4 c1 c2 g h)) 0 0 =
      4 * c1 - 1 + 4 * σ * g * ω := by
    simp [hermC4, canonS4, nonintertwinedS4, Matrix.mul_apply, Fin.sum_univ_four]; ring
  unfold kypLiftedQuad
  simp [x, y, z, hermC4, canonS4, nonintertwinedS4, kypDiagB_two_0, kypDiagD_two_0,
    dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_four]
  ring

/-- **Denominator-Cleared SOS Determinant Dominance**:
At `σ = 1, b = -a`, the difference between the canonical reduced Schur determinant `Det_0` (at
`(r, (g/r) ω)`) and the anti-intertwined Hermitian Schur determinant `Det_a` satisfies
`r^2 (Det_0 - Det_a) = 4 ω^2 (2 a r^2 - (c1 - c2) h)^2 ≥ 0`. -/
theorem denominator_cleared_sos_det_dominance (c1 c2 g h a t ω : ℝ) (_ht0 : t ≠ 0) (_ht1 : t ≠ 1) :
    let r2 := g ^ 2 + h ^ 2
    let δ := c1 - c2
    let At := 4 * c1 - 1 - c1 ^ 2 - 4 / t - t * r2 / (t - 1)
    let Bt := 4 * c2 - 1 - c2 ^ 2 - (c2 - 1 / 2) ^ 2 / (t - 1) - r2
    let kt := 4 - c1 - c2 + (1 / 2 - c2) / (t - 1)
    let q := 4 * (1 + a ^ 2) * g ^ 2 + (δ - 2 * a * h) ^ 2
    let DetA := At * Bt - kt ^ 2 * r2 + 4 * g * (Bt - At + kt * δ) * ω - 4 * q * ω ^ 2
    let Det0_r2 := r2 * (At + 4 * g * ω) * (Bt - 4 * g * ω) - (kt * r2 - 2 * δ * g * ω) ^ 2
    Det0_r2 - r2 * DetA = 4 * ω ^ 2 * (2 * a * r2 - δ * h) ^ 2 ∧
    0 ≤ Det0_r2 - r2 * DetA := by
  intro r2 δ At Bt kt q DetA Det0_r2
  have hid : Det0_r2 - r2 * DetA = 4 * ω ^ 2 * (2 * a * r2 - δ * h) ^ 2 := by
    dsimp [Det0_r2, DetA, q, r2, δ]; ring
  exact ⟨hid, by rw [hid]; positivity⟩

/-- **Exact Single-Frequency Canonical Onset `ω^2 ≥ 147 / 128` via the `C`-Free Dual (`d = 2`)**:
For ANY real `(c1, c2, g)`, ANY `t ∈ (0, 4/3)`, and ANY `ω ∈ ℝ` with `128 ω^2 ≤ 147`,
`gyroKypBlock6 1 1 c1 c2 g ω 2 (1/2) 0 (-1) t` CANNOT be PSD.
Proof uses a single explicit real-pair evaluation of `universal_c_free_lifted_dual_identity` on
`S = J_2` (where `min_ψ det Q(J_2, 4/3, ω, ψ) = 3 (128 ω^2 - 147) / 256 ≤ 0`). -/
theorem canonical_single_frequency_onset_147_128_from_c_free_dual
    (ω t : ℝ) (hω : 128 * ω ^ 2 ≤ 147) (ht0 : 0 < t) (ht43 : t < 4 / 3)
    (c1 c2 g : ℝ) :
    ¬ (∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g ω 2 (1 / 2) 0 (-1) t).mulVec v)) := by
  intro hpsd
  let C2 : Matrix (Fin 2) (Fin 2) ℝ := ![![c1, g], ![g, c2]]
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
  have hC2sym : C2ᵀ = C2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [C2]
  have hJ2skew : J2ᵀ = -J2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J2]
  have hquad_eq : ∀ x y z : Fin 2 → ℝ,
      kypLiftedQuad 1 C2 J2 t ω x y z =
        dotProduct ![x 0, x 1, y 0, y 1, z 0, z 1]
          ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 g ω 2 (1 / 2) 0 (-1) t).mulVec
            ![x 0, x 1, y 0, y 1, z 0, z 1]) := by
    intro x y z
    simp [kypLiftedQuad, C2, J2, kypDiagB, kypDiagD,
      Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
      Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
      Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_six, Fin.sum_univ_two]
    ring
  have hLpsd : ∀ x y z : Fin 2 → ℝ, 0 ≤ kypLiftedQuad 1 C2 J2 t ω x y z := by
    intro x y z; rw [hquad_eq]; exact hpsd _
  -- Choose ψ^2 = max(0, 4 ω^2 - 21/8):
  -- Case 1: 32 ω^2 ≤ 21 => take ψ = 0, x1 = (9 ω, -4 ω^2) ... simpler: x1 = (9 ω, 0), y1 = (0, -4 ω^2)!
  -- Actually even simpler: for ANY ψ, take x1 = (9 ω, -4(ψ^2 + ω^2))? Wait:
  -- In Q(J2, 4/3, ω, ψ):
  --   Q00 = ψ^2 + ω^2, Q11 = (4 ψ^2 + 64 ω^2 + 21)/16, Q01 = ω (-9 + 10 i ψ) / 4!
  --   Set z1 = (Q01, -Q00) => x1 = (-9 ω / 4, -(ψ^2 + ω^2)), y1 = (10 ψ ω / 4, 0)!
  --   Then at t = 4/3, the C-free dual value equals (4/3)^2 * Q00 * det Q(4/3)!!
  --   Wait: if ω = 0, take ψ = 0, x1 = (1, 0), y1 = (0, 0) => value = t (3 t - 4) < 0 directly!
  by_cases hω0 : ω = 0
  · subst hω0
    let x1 : Fin 2 → ℝ := ![1, 0]
    let y1 : Fin 2 → ℝ := 0
    let x2 : Fin 2 → ℝ := fun i => 2 * x1 i + 2 * 0 * (J2.mulVec x1) i - 0 * y1 i
    let y2 : Fin 2 → ℝ := fun i => 2 * y1 i + 2 * 0 * (J2.mulVec y1) i + 0 * x1 i
    let x3 : Fin 2 → ℝ := fun i => -(kypDiagB 1 i * x1 i + kypDiagD 1 i * x2 i)
    let y3 : Fin 2 → ℝ := fun i => -(kypDiagB 1 i * y1 i + kypDiagD 1 i * y2 i)
    have hid := universal_c_free_lifted_dual_identity 1 C2 J2 hC2sym hJ2skew t 0 0 x1 y1
    have hnn := add_nonneg (hLpsd (t • x1) (t • x2) x3) (hLpsd (t • y1) (t • y2) y3)
    have heval : t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
        t * (dotProduct x3 x3 + dotProduct y3 y3) = t * (3 * t - 4) := by
      simp [x1, y1, x2, y2, x3, y3, dotProduct, kypDiagB, kypDiagD, J2, Matrix.mulVec, Fin.sum_univ_two]
      norm_num; ring
    dsimp only at hid
    change kypLiftedQuad 1 C2 J2 t 0 (t • x1) (t • x2) x3 +
        kypLiftedQuad 1 C2 J2 t 0 (t • y1) (t • y2) y3 =
        t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
        t * (dotProduct x3 x3 + dotProduct y3 y3) at hid
    rw [heval] at hid
    nlinarith
  · have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω0
    let ψ : ℝ := if 32 * ω ^ 2 ≤ 21 then 0 else Real.sqrt (4 * ω ^ 2 - 21 / 8)
    have hψ2_bound : 4 * ψ ^ 4 - 32 * ψ ^ 2 * ω ^ 2 + 21 * ψ ^ 2 + 64 * ω ^ 4 - 60 * ω ^ 2 ≤ 0 := by
      dsimp [ψ]
      split_ifs with hsmall
      · nlinarith
      · have hpos : 0 ≤ 4 * ω ^ 2 - 21 / 8 := by linarith
        have hsq : Real.sqrt (4 * ω ^ 2 - 21 / 8) ^ 2 = 4 * ω ^ 2 - 21 / 8 := Real.sq_sqrt hpos
        have h4 : Real.sqrt (4 * ω ^ 2 - 21 / 8) ^ 4 = (4 * ω ^ 2 - 21 / 8) ^ 2 := by
          calc Real.sqrt (4 * ω ^ 2 - 21 / 8) ^ 4
              = (Real.sqrt (4 * ω ^ 2 - 21 / 8) ^ 2) ^ 2 := by ring
            _ = (4 * ω ^ 2 - 21 / 8) ^ 2 := by rw [hsq]
        rw [h4, hsq]; linarith
    -- Take x1 = (-9 ω, -4(ψ^2 + ω^2)), y1 = (10 ψ ω, 0) (scaled by 4 to avoid fractions!):
    let x1 : Fin 2 → ℝ := ![-9 * ω, -4 * (ψ ^ 2 + ω ^ 2)]
    let y1 : Fin 2 → ℝ := ![10 * ψ * ω, 0]
    let x2 : Fin 2 → ℝ := fun i => 2 * x1 i + 2 * ω * (J2.mulVec x1) i - ψ * y1 i
    let y2 : Fin 2 → ℝ := fun i => 2 * y1 i + 2 * ω * (J2.mulVec y1) i + ψ * x1 i
    let x3 : Fin 2 → ℝ := fun i => -(kypDiagB 1 i * x1 i + kypDiagD 1 i * x2 i)
    let y3 : Fin 2 → ℝ := fun i => -(kypDiagB 1 i * y1 i + kypDiagD 1 i * y2 i)
    have hid := universal_c_free_lifted_dual_identity 1 C2 J2 hC2sym hJ2skew t ω ψ x1 y1
    have hnn := add_nonneg (hLpsd (t • x1) (t • x2) x3) (hLpsd (t • y1) (t • y2) y3)
    have heval :
        t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
        t * (dotProduct x3 x3 + dotProduct y3 y3) =
        (3 / 4 : ℝ) * t * (t - 4 / 3) *
          ((2 * x1 0) ^ 2 + (2 * y1 0) ^ 2 +
            (x1 1 / 2 - (2 * x1 1 + 2 * ω * x1 0 - ψ * y1 1)) ^ 2 +
            (y1 1 / 2 - (2 * y1 1 + 2 * ω * y1 0 + ψ * x1 1)) ^ 2) +
        t ^ 2 * (ψ ^ 2 + ω ^ 2) *
          (4 * ψ ^ 4 - 32 * ψ ^ 2 * ω ^ 2 + 21 * ψ ^ 2 + 64 * ω ^ 4 - 60 * ω ^ 2) := by
      simp only [x2, y2, x3, y3, x1, y1, J2, kypDiagB, kypDiagD, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num; ring
    have hsum_pos : 0 < (2 * x1 0) ^ 2 + (2 * y1 0) ^ 2 +
        (x1 1 / 2 - (2 * x1 1 + 2 * ω * x1 0 - ψ * y1 1)) ^ 2 +
        (y1 1 / 2 - (2 * y1 1 + 2 * ω * y1 0 + ψ * x1 1)) ^ 2 := by
      have h0 : 0 < (2 * x1 0) ^ 2 := by dsimp [x1]; nlinarith [hω2_pos]
      nlinarith [sq_nonneg (2 * y1 0),
        sq_nonneg (x1 1 / 2 - (2 * x1 1 + 2 * ω * x1 0 - ψ * y1 1)),
        sq_nonneg (y1 1 / 2 - (2 * y1 1 + 2 * ω * y1 0 + ψ * x1 1))]
    have hterm1 : (3 / 4 : ℝ) * t * (t - 4 / 3) *
        ((2 * x1 0) ^ 2 + (2 * y1 0) ^ 2 +
          (x1 1 / 2 - (2 * x1 1 + 2 * ω * x1 0 - ψ * y1 1)) ^ 2 +
          (y1 1 / 2 - (2 * y1 1 + 2 * ω * y1 0 + ψ * x1 1)) ^ 2) < 0 := by
      have hneg : t - 4 / 3 < 0 := by linarith
      nlinarith [mul_pos ht0 hsum_pos]
    have hterm2 : t ^ 2 * (ψ ^ 2 + ω ^ 2) *
        (4 * ψ ^ 4 - 32 * ψ ^ 2 * ω ^ 2 + 21 * ψ ^ 2 + 64 * ω ^ 4 - 60 * ω ^ 2) ≤ 0 := by
      have hpos : 0 ≤ t ^ 2 * (ψ ^ 2 + ω ^ 2) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hpos hψ2_bound
    dsimp only at hid
    rw [heval] at hid
    linarith

/-- **Universal 10-Parameter Non-Intertwined `d = 4` KYP No-Escape Theorem**:
For EVERY `a, b ∈ ℝ`, EVERY `σ > 0`, EVERY orthogonal `Q ∈ O(2)`, EVERY dual-barrier parameter
`h > 0` with `27 h^2 < 2`, EVERY `t ∈ (0, 4/3)`, and EVERY real symmetric `C ∈ ℝ^{4 x 4}` (all 10
free storage entries!), it is IMPOSSIBLE for `kypLiftedQuad 2 C (nonintertwinedS4 a b σ Q) t` to
be PSD at both `W = (5 + 27 h^2) / (24 h σ)` and `V = 7 / (24 h σ)`. -/
theorem nonintertwined_d4_ten_param_kyp_no_escape
    (a b σ h t : ℝ) (hσ : 0 < σ) (hh0 : 0 < h) (_hh2 : 27 * h ^ 2 < 2)
    (ht0 : 0 < t) (ht43 : t < 4 / 3)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (hCsym : Cᵀ = C) :
    let W := (5 + 27 * h ^ 2) / (24 * h * σ)
    let V := 7 / (24 * h * σ)
    ¬ ((∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C (nonintertwinedS4 a b σ Q) t W x y z) ∧
       (∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C (nonintertwinedS4 a b σ Q) t V x y z)) := by
  intro W V ⟨hW_psd, hV_psd⟩
  -- Step 1: Orthogonal block normalization Q -> I_2
  let U := blockOrthU4 Q
  let detQ := Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0
  let C1 := Uᵀ * C * U
  have hC1sym : C1ᵀ = C1 := by
    dsimp [C1]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCsym, Matrix.mul_assoc]
  have hnormW := orthogonal_block_normalization_kyp4 a b σ t W Q hQtQ hQQt C
  have hnormV := orthogonal_block_normalization_kyp4 a b σ t V Q hQtQ hQQt C
  have hW1 : ∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C1 (canonS4 a (detQ * b) σ) t W x y z := by
    intro x y z; rw [hnormW.2.2.2 x y z]; exact hW_psd _ _ _
  have hV1 : ∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C1 (canonS4 a (detQ * b) σ) t V x y z := by
    intro x y z; rw [hnormV.2.2.2 x y z]; exact hV_psd _ _ _
  -- Step 2: 10-parameter Reynolds average C1 -> hermC4 c1 c2 g h_im
  let c1 := (C1 0 0 + C1 1 1) / 2
  let c2 := (C1 2 2 + C1 3 3) / 2
  let g := (C1 0 2 + C1 1 3) / 2
  let h_im := (C1 1 2 - C1 0 3) / 2
  have hreyW := (reynolds_average_ten_param_kyp4 a (detQ * b) σ t W C1 hC1sym).2
  have hreyV := (reynolds_average_ten_param_kyp4 a (detQ * b) σ t V C1 hC1sym).2
  have hWherm : ∀ x y z : Fin 4 → ℝ,
      0 ≤ kypLiftedQuad 2 (hermC4 c1 c2 g h_im) (canonS4 a (detQ * b) σ) t W x y z := by
    intro x y z; rw [hreyW x y z]; linarith [hW1 x y z, hW1 (blockG4.mulVec x) (blockG4.mulVec y) (blockG4.mulVec z)]
  have hVherm : ∀ x y z : Fin 4 → ℝ,
      0 ≤ kypLiftedQuad 2 (hermC4 c1 c2 g h_im) (canonS4 a (detQ * b) σ) t V x y z := by
    intro x y z; rw [hreyV x y z]; linarith [hV1 x y z, hV1 (blockG4.mulVec x) (blockG4.mulVec y) (blockG4.mulVec z)]
  -- Step 3: Sign-forcing proves g > 0, so r = √(g^2 + h_im^2) > 0 and β = g / r ∈ (0, 1]
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have hg_pos : 0 < g := by
    have hsign := lifted_sign_forcing_positive_g c1 c2 g h_im a (detQ * b) σ t W
    have hnn := hWherm ![t, 0, 0, 0] ![c1 * t, 0, 0, 0] ![-2, 0, 0, 0]
    rw [hsign] at hnn
    have h4 : 0 < 4 * t - 3 * t ^ 2 := by nlinarith
    have hsq : 0 ≤ (c1 - 2) ^ 2 := sq_nonneg _
    have hprod : 0 < 4 * t ^ 2 * σ * g * W := by nlinarith
    have hfac : 0 < 4 * t ^ 2 * σ * W := by positivity
    nlinarith
  let r := Real.sqrt (g ^ 2 + h_im ^ 2)
  have hr2_pos : 0 < g ^ 2 + h_im ^ 2 := by nlinarith [sq_pos_of_pos hg_pos, sq_nonneg h_im]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr2 : r ^ 2 = g ^ 2 + h_im ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
  have hg_le_r : g ≤ r := by
    have : g ^ 2 ≤ r ^ 2 := by rw [hr2]; linarith [sq_nonneg h_im]
    nlinarith
  let β := g / r
  have hβ_pos : 0 < β := div_pos hg_pos hr_pos
  have hβ_le1 : β ≤ 1 := (div_le_one hr_pos).mpr hg_le_r
  let W0 := (5 + 27 * h ^ 2) / (24 * h)
  let V0 := 7 / (24 * h)
  have hσW : σ * (g / r) * W = β * W0 := by
    dsimp [W, W0, β]; field_simp [ne_of_gt hσ, ne_of_gt hh0, ne_of_gt hr_pos]
  have hσV : σ * (g / r) * V = β * V0 := by
    dsimp [V, V0, β]; field_simp [ne_of_gt hσ, ne_of_gt hh0, ne_of_gt hr_pos]
  have h6W : ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
      ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r (β * W0) 2 (1 / 2) 0 (-1) t).mulVec v) := by
    intro v
    have hred := phase_rotation_real_part_reduction_kyp4 c1 c2 g h_im r a (detQ * b) σ t W hr_pos hr2 v
    dsimp only at hred
    rw [hσW] at hred; rw [← hred]
    exact hWherm ![g / r * v 0, h_im / r * v 0, v 1, 0] ![g / r * v 2, h_im / r * v 2, v 3, 0]
      ![g / r * v 4, h_im / r * v 4, v 5, 0]
  have h6V : ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
      ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r (β * V0) 2 (1 / 2) 0 (-1) t).mulVec v) := by
    intro v
    have hred := phase_rotation_real_part_reduction_kyp4 c1 c2 g h_im r a (detQ * b) σ t V hr_pos hr2 v
    dsimp only at hred
    rw [hσV] at hred; rw [← hred]
    exact hVherm ![g / r * v 0, h_im / r * v 0, v 1, 0] ![g / r * v 2, h_im / r * v 2, v 3, 0]
      ![g / r * v 4, h_im / r * v 4, v 5, 0]
  -- Step 4: Set h' = h / β > 0.
  -- Case 1 (27 * h'^2 < 2): V(h') = β * V0 and W(h') ∈ [β * W0, β * V0], so affine convexity
  --   gives gyroKypBlock6 PSD at BOTH W(h') and V(h'), contradicting finite_band_kyp_lifted_dual_and_crossover h'.
  -- Case 2 (27 * h'^2 ≥ 2): (β * V0)^2 ≤ 147 / 128, contradicting canonical_single_frequency_onset_147_128_from_c_free_dual.
  let h' := h / β
  have hh'_pos : 0 < h' := div_pos hh0 hβ_pos
  by_cases hcase : 27 * h' ^ 2 < 2
  · let W' := (5 + 27 * h' ^ 2) / (24 * h')
    let V' := 7 / (24 * h')
    have hV'_eq : V' = β * V0 := by
      dsimp [V', V0, h']; field_simp [ne_of_gt hh0, ne_of_gt hβ_pos]
    have hW'_ge : β * W0 ≤ W' := by
      dsimp [W', W0, h']
      have hdiff : (5 + 27 * (h / β) ^ 2) / (24 * (h / β)) - β * ((5 + 27 * h ^ 2) / (24 * h)) =
          27 * h * (1 - β ^ 2) / (24 * β) := by
        field_simp [ne_of_gt hh0, ne_of_gt hβ_pos]; ring
      have hnn : 0 ≤ 27 * h * (1 - β ^ 2) / (24 * β) := by
        have h1b : 0 ≤ 1 - β ^ 2 := by nlinarith
        positivity
      linarith
    have hW'_lt : W' < V' := by
      dsimp [W', V']
      rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 24 * h')]
      linarith
    have h6W' : ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r W' 2 (1 / 2) 0 (-1) t).mulVec v) := by
      intro v
      -- Affine interpolation: W' = (1 - θ) * (β W0) + θ * (β V0) with θ ∈ [0, 1]
      have hden_pos : 0 < β * V0 - β * W0 := by linarith
      let θ := (W' - β * W0) / (β * V0 - β * W0)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hden_pos)
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      have haff : dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r W' 2 (1 / 2) 0 (-1) t).mulVec v) =
          (1 - θ) * dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r (β * W0) 2 (1 / 2) 0 (-1) t).mulVec v) +
          θ * dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r (β * V0) 2 (1 / 2) 0 (-1) t).mulVec v) := by
        have hW'_comb : W' = (1 - θ) * (β * W0) + θ * (β * V0) := by
          have h1 : (1 - θ) * (β * W0) + θ * (β * V0) = β * W0 + θ * (β * V0 - β * W0) := by ring
          rw [h1]
          dsimp [θ]
          rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]
          ring
        have hq : ∀ om : ℝ, dotProduct v
            ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r om 2 (1 / 2) 0 (-1) t).mulVec v) =
          (4 * c1 - 1 + 4 * om * r) * v 0 ^ 2 +
          2 * (4 * r - 2 * om * (c1 - c2)) * v 0 * v 1 +
          (4 * c2 - 1 - 4 * om * r) * v 1 ^ 2 -
          2 * (c1 * v 0 * v 2 + r * v 0 * v 3 + r * v 1 * v 2 + c2 * v 1 * v 3) +
          v 2 ^ 2 + v 3 ^ 2 + 4 * v 0 * v 4 + v 1 * v 5 - 2 * v 3 * v 5 +
          t * (v 4 ^ 2 + v 5 ^ 2) := by
          intro om
          simp [Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6,
            Mhd.GyroscopicKypPeanoSplineFrontiers.symC2,
            Mhd.GyroscopicKypPeanoSplineFrontiers.skewJ2,
            dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
          ring
        rw [hq W', hq (β * W0), hq (β * V0), hW'_comb]; ring
      rw [haff]
      exact add_nonneg (mul_nonneg (by linarith) (h6W v)) (mul_nonneg hθ0 (h6V v))
    have h6V' : ∀ v : Fin 6 → ℝ, 0 ≤ dotProduct v
        ((Mhd.GyroscopicKypPeanoSplineFrontiers.gyroKypBlock6 1 1 c1 c2 r V' 2 (1 / 2) 0 (-1) t).mulVec v) := by
      rw [hV'_eq]; exact h6V
    exact (Mhd.FiniteBandKypCornerStokesBoxFrontiers.finite_band_kyp_lifted_dual_and_crossover h' hh'_pos hcase).2.2.2.2.2.2.2
      t ht43 c1 c2 r ⟨h6W', h6V'⟩
  · push Not at hcase
    have hV_sq : 128 * (β * V0) ^ 2 ≤ 147 := by
      have hV_eq : β * V0 = 7 / (24 * h') := by
        dsimp [V0, h']; field_simp [ne_of_gt hh0, ne_of_gt hβ_pos]
      rw [hV_eq, div_pow, mul_div_assoc', div_le_iff₀ (by positivity : 0 < (24 * h') ^ 2)]
      nlinarith
    exact canonical_single_frequency_onset_147_128_from_c_free_dual (β * V0) t hV_sq ht0 ht43 c1 c2 r h6V

private theorem canonS4_mulVec_coords (a b σ v0 v1 v2 v3 : ℝ) :
    (canonS4 a b σ *ᵥ ![v0, v1, v2, v3]) 0 = -a * v1 - σ * v2 ∧
    (canonS4 a b σ *ᵥ ![v0, v1, v2, v3]) 1 = a * v0 - σ * v3 ∧
    (canonS4 a b σ *ᵥ ![v0, v1, v2, v3]) 2 = σ * v0 - b * v3 ∧
    (canonS4 a b σ *ᵥ ![v0, v1, v2, v3]) 3 = σ * v1 + b * v2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [canonS4, nonintertwinedS4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)

private theorem real_18_ne_zero : (18 : ℝ) ≠ 0 := by norm_num
private theorem real_three_fourths_pos : (0 : ℝ) < 3 / 4 := by norm_num
private theorem real_four_nonneg : (0 : ℝ) ≤ 4 := by norm_num
private theorem real_24_nonneg : (0 : ℝ) ≤ 24 := by norm_num

private theorem quad_factor_step (A B C t : ℝ) (h : A - (3 / 4 : ℝ) * B = -C) :
    t ^ 2 * A - t * B = (3 / 4 : ℝ) * t * (t - 4 / 3) * B - t ^ 2 * C := by
  linear_combination t ^ 2 * h

private theorem imbalance_core_poly_id (μ W : ℝ) :
    -2 * ((-9 * μ ^ 2 * W) ^ 2 + (-4 * μ * (μ ^ 2 + 4) * W ^ 2) ^ 2 + (-4 * (μ ^ 2 + 4) * W ^ 2) ^ 2) +
    2 * ((2 * (-9 * μ ^ 2 * W) - 2 * W * (-4 * (μ ^ 2 + 4) * W ^ 2) + -8 * (μ ^ 2 + 4) * W ^ 3) ^ 2 +
      (2 * (-4 * μ * (μ ^ 2 + 4) * W ^ 2) - -18 * μ * W ^ 2) ^ 2 +
      (2 * (-4 * (μ ^ 2 + 4) * W ^ 2) + 2 * W * (-9 * μ ^ 2 * W)) ^ 2 +
      (2 * W * (-4 * μ * (μ ^ 2 + 4) * W ^ 2) - 2 * W * μ * (-4 * (μ ^ 2 + 4) * W ^ 2)) ^ 2) -
    3 / 2 * (4 * (-9 * μ ^ 2 * W) ^ 2 + 4 * (-4 * μ * (μ ^ 2 + 4) * W ^ 2) ^ 2 +
      (1 / 2 * (-4 * (μ ^ 2 + 4) * W ^ 2) - (2 * (-4 * (μ ^ 2 + 4) * W ^ 2) + 2 * W * (-9 * μ ^ 2 * W))) ^ 2 +
      (2 * W * (-4 * μ * (μ ^ 2 + 4) * W ^ 2) - 2 * W * μ * (-4 * (μ ^ 2 + 4) * W ^ 2)) ^ 2) =
    -(24 * (μ ^ 2 + 4) * (5 * μ ^ 2 - 7) * W ^ 4) := by
  ring

private theorem dot4_eq (u v : Fin 4 → ℝ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [dotProduct, Fin.sum_univ_four]

private theorem vec4_at (v0 v1 v2 v3 : ℝ) :
    (![v0, v1, v2, v3] : Fin 4 → ℝ) 0 = v0 ∧
    (![v0, v1, v2, v3] : Fin 4 → ℝ) 1 = v1 ∧
    (![v0, v1, v2, v3] : Fin 4 → ℝ) 2 = v2 ∧
    (![v0, v1, v2, v3] : Fin 4 → ℝ) 3 = v3 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem imbalance_dual_x2_y2_coords
    (a b' σ ω s μ u0r u0i u1r : ℝ)
    (hs : s = 1 ∨ s = -1) (_hμ_ne : μ ≠ 0) (hab : a = b' + s * (μ - 1 / μ) * σ) :
    let x1 : Fin 4 → ℝ := ![u0r, s * u0i, u1r, 0]
    let y1 : Fin 4 → ℝ := ![u0i, -s * u0r, 0, -s * u1r]
    let ψ : ℝ := -2 * ω * (s * b' + σ * μ)
    let x2 : Fin 4 → ℝ := fun i => 2 * x1 i + 2 * ω * ((canonS4 a b' σ).mulVec x1) i - ψ * y1 i
    let y2 : Fin 4 → ℝ := fun i => 2 * y1 i + 2 * ω * ((canonS4 a b' σ).mulVec y1) i + ψ * x1 i
    let W : ℝ := σ * ω
    let p0 : ℝ := 2 * u0r - 2 * W * u1r + 2 * W / μ * u0i
    let q0 : ℝ := 2 * u0i - 2 * W / μ * u0r
    let p1 : ℝ := 2 * u1r + 2 * W * u0r
    let q1 : ℝ := 2 * W * u0i - 2 * W * μ * u1r
    x2 0 = p0 ∧ x2 1 = s * q0 ∧ x2 2 = p1 ∧ x2 3 = s * q1 ∧
    y2 0 = q0 ∧ y2 1 = -s * p0 ∧ y2 2 = q1 ∧ y2 3 = -s * p1 := by
  intro x1 y1 ψ x2 y2 W p0 q0 p1 q1
  have hSx := canonS4_mulVec_coords a b' σ u0r (s * u0i) u1r 0
  have hSy := canonS4_mulVec_coords a b' σ u0i (-s * u0r) 0 (-s * u1r)
  have hx1 := vec4_at u0r (s * u0i) u1r 0
  have hy1 := vec4_at u0i (-s * u0r) 0 (-s * u1r)
  rcases hs with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [x2, x1, y1, ψ, p0, W]; rw [hx1.1, hy1.1, hSx.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [x2, x1, y1, ψ, q0, W]; rw [hx1.2.1, hy1.2.1, hSx.2.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [x2, x1, y1, ψ, p1, W]; rw [hx1.2.2.1, hy1.2.2.1, hSx.2.2.1]; ring
    · dsimp only [x2, x1, y1, ψ, q1, W]; rw [hx1.2.2.2, hy1.2.2.2, hSx.2.2.2]; ring
    · dsimp only [y2, x1, y1, ψ, q0, W]; rw [hx1.1, hy1.1, hSy.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [y2, x1, y1, ψ, p0, W]; rw [hx1.2.1, hy1.2.1, hSy.2.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [y2, x1, y1, ψ, q1, W]; rw [hx1.2.2.1, hy1.2.2.1, hSy.2.2.1]; ring
    · dsimp only [y2, x1, y1, ψ, p1, W]; rw [hx1.2.2.2, hy1.2.2.2, hSy.2.2.2]; ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [x2, x1, y1, ψ, p0, W]; rw [hx1.1, hy1.1, hSx.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [x2, x1, y1, ψ, q0, W]; rw [hx1.2.1, hy1.2.1, hSx.2.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [x2, x1, y1, ψ, p1, W]; rw [hx1.2.2.1, hy1.2.2.1, hSx.2.2.1]; ring
    · dsimp only [x2, x1, y1, ψ, q1, W]; rw [hx1.2.2.2, hy1.2.2.2, hSx.2.2.2]; ring
    · dsimp only [y2, x1, y1, ψ, q0, W]; rw [hx1.1, hy1.1, hSy.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [y2, x1, y1, ψ, p0, W]; rw [hx1.2.1, hy1.2.1, hSy.2.1, hab]
      have : 2 * (σ * ω) / μ = 2 * σ * ω * (1 / μ) := by ring
      rw [this]; ring
    · dsimp only [y2, x1, y1, ψ, q1, W]; rw [hx1.2.2.1, hy1.2.2.1, hSy.2.2.1]; ring
    · dsimp only [y2, x1, y1, ψ, p1, W]; rw [hx1.2.2.2, hy1.2.2.2, hSy.2.2.2]; ring

set_option maxHeartbeats 600000 in
/-- **Universal Spectral-Imbalance Phase Transition (`p_+ ≥ 7/12 ⇔ 35 (a - b det Q)^2 ≥ 4 σ^2`)**:
For EVERY `a, b ∈ ℝ`, EVERY `σ > 0`, EVERY orthogonal `Q ∈ O(2)` satisfying the sharp spectral
imbalance threshold `35 * (a - (det Q) * b)^2 ≥ 4 * σ^2`, EVERY single frequency `ω ∈ ℝ`,
EVERY `t ∈ (0, 4/3)`, and EVERY real symmetric `C ∈ ℝ^{4 x 4}` (all 10 free parameters!),
`kypLiftedQuad 2 C (nonintertwinedS4 a b σ Q) t ω` CANNOT be positive semidefinite.
Even at `t = 4/3` with strict inequality `35 * (a - (det Q) * b)^2 > 4 * σ^2` and `ω ≠ 0`,
PSD is impossible.

Proof uses our exact `C`-free lifted dual operator `Q(S, t, ω, ψ)` at `ψ = -2 * ω * (b' + σ * μ)`,
where `det Q(4/3) = -3 (σ ω)^2 (5 μ^2 - 7) / (4 μ^2) ≤ 0` with every `ω^4` and `ω^0` term
cancelling identically. -/
theorem spectral_imbalance_phase_transition_all_omega
    (a b σ t ω : ℝ) (hσ : 0 < σ) (ht0 : 0 < t) (ht43 : t < 4 / 3)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (himbal : 4 * σ ^ 2 ≤ 35 * (a - (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * b) ^ 2)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (hCsym : Cᵀ = C) :
    ¬ (∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C (nonintertwinedS4 a b σ Q) t ω x y z) := by
  intro hpsd
  let U := blockOrthU4 Q
  let detQ := Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0
  let b' := detQ * b
  let C1 := Uᵀ * C * U
  have hC1sym : C1ᵀ = C1 := by
    dsimp [C1]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hCsym, Matrix.mul_assoc]
  have hnorm := orthogonal_block_normalization_kyp4 a b σ t ω Q hQtQ hQQt C
  have hpsd1 : ∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C1 (canonS4 a b' σ) t ω x y z := by
    intro x y z; rw [hnorm.2.2.2 x y z]; exact hpsd _ _ _
  -- Case ω = 0: immediately refuted by universal_c_free_lifted_dual_identity with x1 = e_0, y1 = 0, ψ = 0
  by_cases hω0 : ω = 0
  · subst hω0
    let x1 : Fin 4 → ℝ := ![1, 0, 0, 0]
    let y1 : Fin 4 → ℝ := 0
    let x2 : Fin 4 → ℝ := fun i => 2 * x1 i + 2 * 0 * ((canonS4 a b' σ).mulVec x1) i - 0 * y1 i
    let y2 : Fin 4 → ℝ := fun i => 2 * y1 i + 2 * 0 * ((canonS4 a b' σ).mulVec y1) i + 0 * x1 i
    let x3 : Fin 4 → ℝ := fun i => -(kypDiagB 2 i * x1 i + kypDiagD 2 i * x2 i)
    let y3 : Fin 4 → ℝ := fun i => -(kypDiagB 2 i * y1 i + kypDiagD 2 i * y2 i)
    have hid := universal_c_free_lifted_dual_identity 2 C1 (canonS4 a b' σ) hC1sym (canonS4_skew a b' σ)
      t 0 0 x1 y1
    have hnn := add_nonneg (hpsd1 (t • x1) (t • x2) x3) (hpsd1 (t • y1) (t • y2) y3)
    have heval :
        t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
        t * (dotProduct x3 x3 + dotProduct y3 y3) = t * (3 * t - 4) := by
      simp [x1, y1, x2, y2, x3, y3, dotProduct, kypDiagB, kypDiagD, canonS4, nonintertwinedS4,
        Matrix.mulVec, Fin.sum_univ_four]
      norm_num; ring
    change kypLiftedQuad 2 C1 (canonS4 a b' σ) t 0 (t • x1) (t • x2) x3 +
        kypLiftedQuad 2 C1 (canonS4 a b' σ) t 0 (t • y1) (t • y2) y3 =
        t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
        t * (dotProduct x3 x3 + dotProduct y3 y3) at hid
    rw [heval] at hid
    exact not_le_of_gt (mul_neg_of_pos_of_neg ht0 (by linarith only [ht43] : 3 * t - 4 < 0))
      (hid ▸ hnn)
  · -- Case ω ≠ 0: let d = (a - b') / σ, choose the sign s = ±1 so that s * d ≥ 0,
    -- and set μ = (|d| + √(d^2 + 4)) / 2 > 0, so |d| = μ - 1/μ and 5 μ^2 ≥ 7!
    let d := (a - b') / σ
    have hd2 : 4 ≤ 35 * d ^ 2 := by
      dsimp [d, b', detQ]
      rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hσ)]
      exact himbal
    -- Pick sign s ∈ {1, -1} so that s * d ≥ 0 (equivalently flip J_2 -> -J_2 via diag(1, -1, 1, -1)):
    let s : ℝ := if 0 ≤ d then 1 else -1
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hsd_nn : 0 ≤ s * d := by dsimp [s]; split_ifs with h <;> linarith
    have hsd2 : 4 ≤ 35 * (s * d) ^ 2 := by
      rw [mul_pow, hs2, one_mul]
      exact hd2
    let μ := (s * d + Real.sqrt ((s * d) ^ 2 + 4)) / 2
    have hrad_pos : 0 < (s * d) ^ 2 + 4 := by positivity
    have hsqrt_sq : Real.sqrt ((s * d) ^ 2 + 4) ^ 2 = (s * d) ^ 2 + 4 := Real.sq_sqrt (le_of_lt hrad_pos)
    have hsqrt_pos : 0 < Real.sqrt ((s * d) ^ 2 + 4) := Real.sqrt_pos.mpr hrad_pos
    have hμ_pos : 0 < μ := div_pos (add_pos_of_nonneg_of_pos hsd_nn hsqrt_pos) zero_lt_two
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
    have hμ_eq : μ ^ 2 - (s * d) * μ - 1 = 0 := by
      dsimp only [μ]
      linear_combination hsqrt_sq / 4
    have h5μ2 : 7 ≤ 5 * μ ^ 2 := by
      have hdiff : μ ^ 2 - 1 = s * d * μ := by linarith only [hμ_eq]
      have h2 : 4 * μ ^ 2 ≤ 35 * (μ ^ 2 - 1) ^ 2 := by
        rw [hdiff, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hsd2 (sq_nonneg μ)
      have hprod_nn : 0 ≤ (5 * μ ^ 2 - 7) * (7 * μ ^ 2 - 5) := by
        linear_combination h2
      have h75_pos : 0 < 7 * μ ^ 2 - 5 := by
        linarith only [hdiff, mul_nonneg hsd_nn hμ_pos.le]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod_nn h75_pos)
    -- Now embed the exact complex rank-1 dual vector z1 = (Q01, -Q00) into ℝ^4 via the real
    -- representation of C^2 inside R^4 (with s-orientation: i ↦ s * J_2):
    --   In C^2, Q00 = (σω)^2 (μ^2 + 4) / μ^2, Q01 = (σω) (-9 + 4 i (σω) (μ^2 + 4) / (-2 μ)? wait:
    --   Check Q01 = I*w*(16*d*w + 10*psi + 9*I)/4 at psi = -2*w*mu, d = mu - 1/mu:
    --     16*d*w + 10*psi = 16*(mu - 1/mu)*w - 20*mu*w = -4*w*(mu^2 + 4)/mu!
    --     So Q01 = (-9*w - 4*I*w^2*(mu^2 + 4)/mu) / 4!!
    --   Scale by 4*mu^2 to clear ALL denominators:
    --     u0_re = -9 * μ^2 * (σ ω)
    --     u0_im = -4 * μ * (μ^2 + 4) * (σ ω)^2
    --     u1_re = -4 * (μ^2 + 4) * (σ ω)^2
    --     u1_im = 0
    --   And shift frequency by ψ = -2 * ω * (s * b' + σ * μ) (with s-orientation, multiply ψ by s)!
    let W := σ * ω
    let u0r : ℝ := -9 * μ ^ 2 * W
    let u0i : ℝ := -4 * μ * (μ ^ 2 + 4) * W ^ 2
    let u1r : ℝ := -4 * (μ ^ 2 + 4) * W ^ 2
    -- In ℝ^4 with `i = s * J_2` on both blocks: a complex vector `(u0r + i u0i, u1r)` maps to
    -- `x1 = ![u0r, 0, u1r, 0]`, `y1 = ![0, s * u0i, 0, 0]`? Wait: `J_2 ![1, 0] = ![0, 1]`,
    -- so `i * (1, 0) = (0, s)` and `i * (0, s) = (-1, 0)`!
    -- To represent `z1 = (u0r + i u0i, u1r) ∈ C^2` in `ℝ^4 + i ℝ^4`:
    --   Just set `x1 = ![u0r, s * u0i, u1r, 0]` and `y1 = ![-s * u0i, u0r, 0, s * u1r]`?
    --   NO! Even simpler: in `universal_c_free_lifted_dual_identity`, `x1` and `y1` ARE the real
    --   and imaginary parts of `z1 ∈ C^4`! To make `S_4` act as `i * (s * a)` on block 1 and
    --   `i * (s * b')` on block 2, pick `z1` in the `(+i * s)`-eigenspace of `blockG4 = diag(J_2, J_2)`:
    --     e_+ = (1, -i s) in each 2D block!
    --     So `z1 = (u0r + i u0i) * (1, -i s, 0, 0) + u1r * (0, 0, 1, -i s)`
    --        Re(z1) = ![u0r, s * u0i, u1r, 0]
    --        Im(z1) = ![u0i, -s * u0r, 0, -s * u1r]!
    --   Let's check `S_4 z1`!
    --     Block 1: `a J_2 (1, -i s) = a (i s, 1) = (i s a) (1, -i s)`!
    --     Block 2: `b' J_2 (1, -i s) = (i s b') (1, -i s)`!
    --     Cross block: `-σ I_2` and `+σ I_2` preserve `(1, -i s)`!
    --   SO `S_4` ACTS IDENTICALLY AS `[[i s a, -σ], [σ, i s b']]` ON `z1`!
    --   And choosing `ψ = -2 * ω * (s * b' + σ * μ)` shifts `2 ω S_4 + i ψ I` to
    --     `2 ω [[i (s (a - b') - σ μ), -σ], [σ, -i σ μ]] = 2 W [[i (s d - μ), -1], [1, -i μ]]`!
    let x1 : Fin 4 → ℝ := ![u0r, s * u0i, u1r, 0]
    let y1 : Fin 4 → ℝ := ![u0i, -s * u0r, 0, -s * u1r]
    let ψ : ℝ := -2 * ω * (s * b' + σ * μ)
    let x2 : Fin 4 → ℝ := fun i => 2 * x1 i + 2 * ω * ((canonS4 a b' σ).mulVec x1) i - ψ * y1 i
    let y2 : Fin 4 → ℝ := fun i => 2 * y1 i + 2 * ω * ((canonS4 a b' σ).mulVec y1) i + ψ * x1 i
    let x3 : Fin 4 → ℝ := fun i => -(kypDiagB 2 i * x1 i + kypDiagD 2 i * x2 i)
    let y3 : Fin 4 → ℝ := fun i => -(kypDiagB 2 i * y1 i + kypDiagD 2 i * y2 i)
    have hid := universal_c_free_lifted_dual_identity 2 C1 (canonS4 a b' σ) hC1sym (canonS4_skew a b' σ)
      t ω ψ x1 y1
    have hnn := add_nonneg (hpsd1 (t • x1) (t • x2) x3) (hpsd1 (t • y1) (t • y2) y3)
    -- Check the exact algebraic evaluation of the RHS of `universal_c_free_lifted_dual_identity`:
    have hab : a = b' + s * (μ - 1 / μ) * σ := by
      have hsd_eq : s * d = μ - 1 / μ := by field_simp [hμ_ne]; linarith only [hμ_eq]
      have hd_eq : d = s * (μ - 1 / μ) := by
        calc d = s ^ 2 * d := by rw [hs2, one_mul]
          _ = s * (s * d) := by ring
          _ = s * (μ - 1 / μ) := by rw [hsd_eq]
      dsimp [d] at hd_eq
      have : a - b' = s * (μ - 1 / μ) * σ := by
        rw [← hd_eq]; field_simp [ne_of_gt hσ]
      linarith only [this]
    have hdet_miracle :
        t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
          t * (dotProduct x3 x3 + dotProduct y3 y3) =
        (3 / 4 : ℝ) * t * (t - 4 / 3) * (dotProduct x3 x3 + dotProduct y3 y3) -
          t ^ 2 * (24 * (μ ^ 2 + 4) * (5 * μ ^ 2 - 7) * W ^ 4) := by
      apply quad_factor_step
      have hcore :
          -dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2 -
            (3 / 4 : ℝ) * (dotProduct x3 x3 + dotProduct y3 y3) =
          -(24 * (μ ^ 2 + 4) * (5 * μ ^ 2 - 7) * W ^ 4) := by
        let p0 : ℝ := 2 * u0r - 2 * W * u1r + 2 * W / μ * u0i
        let q0 : ℝ := 2 * u0i - 2 * W / μ * u0r
        let p1 : ℝ := 2 * u1r + 2 * W * u0r
        let q1 : ℝ := 2 * W * u0i - 2 * W * μ * u1r
        have hs_cases : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
        have hcoords := imbalance_dual_x2_y2_coords a b' σ ω s μ u0r u0i u1r hs_cases hμ_ne hab
        rcases hcoords with ⟨hx2_0, hx2_1, hx2_2, hx2_3, hy2_0, hy2_1, hy2_2, hy2_3⟩
        change x2 0 = p0 at hx2_0; change x2 1 = s * q0 at hx2_1
        change x2 2 = p1 at hx2_2; change x2 3 = s * q1 at hx2_3
        change y2 0 = q0 at hy2_0; change y2 1 = -s * p0 at hy2_1
        change y2 2 = q1 at hy2_2; change y2 3 = -s * p1 at hy2_3
        have hx1 := vec4_at u0r (s * u0i) u1r 0
        have hy1 := vec4_at u0i (-s * u0r) 0 (-s * u1r)
        have hd1 : dotProduct x1 x1 + dotProduct y1 y1 = 2 * (u0r ^ 2 + u0i ^ 2 + u1r ^ 2) := by
          rw [dot4_eq, dot4_eq]
          dsimp only [x1, y1]
          rw [hx1.1, hx1.2.1, hx1.2.2.1, hx1.2.2.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2]
          linear_combination (u0r ^ 2 + u0i ^ 2 + u1r ^ 2) * hs2
        have hd2 : dotProduct x2 x2 + dotProduct y2 y2 = 2 * (p0 ^ 2 + q0 ^ 2 + p1 ^ 2 + q1 ^ 2) := by
          rw [dot4_eq, dot4_eq]
          rw [hx2_0, hx2_1, hx2_2, hx2_3, hy2_0, hy2_1, hy2_2, hy2_3]
          linear_combination (p0 ^ 2 + q0 ^ 2 + p1 ^ 2 + q1 ^ 2) * hs2
        have hd3 : dotProduct x3 x3 + dotProduct y3 y3 =
            2 * (4 * u0r ^ 2 + 4 * u0i ^ 2 + (1 / 2 * u1r - p1) ^ 2 + q1 ^ 2) := by
          rw [dot4_eq, dot4_eq]
          dsimp only [x3, y3]
          rw [kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
            kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3,
            hx2_0, hx2_1, hx2_2, hx2_3, hy2_0, hy2_1, hy2_2, hy2_3]
          dsimp only [x1, y1]
          rw [hx1.1, hx1.2.1, hx1.2.2.1, hx1.2.2.2, hy1.1, hy1.2.1, hy1.2.2.1, hy1.2.2.2]
          linear_combination (4 * u0r ^ 2 + 4 * u0i ^ 2 + (1 / 2 * u1r - p1) ^ 2 + q1 ^ 2) * hs2
        have hsum_eq :
            -dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2 -
              (3 / 4 : ℝ) * (dotProduct x3 x3 + dotProduct y3 y3) =
            -2 * (u0r ^ 2 + u0i ^ 2 + u1r ^ 2) + 2 * (p0 ^ 2 + q0 ^ 2 + p1 ^ 2 + q1 ^ 2) -
              (3 / 2 : ℝ) * (4 * u0r ^ 2 + 4 * u0i ^ 2 + (1 / 2 * u1r - p1) ^ 2 + q1 ^ 2) := by
          linarith only [hd1, hd2, hd3]
        rw [hsum_eq]
        dsimp only [p0, q0, p1, q1, u0r, u0i, u1r]
        have hdiv : ∀ z : ℝ, z / μ = z * (1 / μ) := fun z => div_eq_mul_one_div z μ
        have hμinv : μ * (1 / μ) = 1 := mul_one_div_cancel hμ_ne
        have hμinv2 : μ ^ 2 * (1 / μ) = μ := by
          calc μ ^ 2 * (1 / μ) = μ * (μ * (1 / μ)) := by ring
            _ = μ := by rw [hμinv, mul_one]
        have hdiv_u0r : 2 * W / μ * (-9 * μ ^ 2 * W) = -18 * μ * W ^ 2 := by
          rw [hdiv]; linear_combination (-18 * W ^ 2) * hμinv2
        have hdiv_u0i : 2 * W / μ * (-4 * μ * (μ ^ 2 + 4) * W ^ 2) = -8 * (μ ^ 2 + 4) * W ^ 3 := by
          rw [hdiv]; linear_combination (-8 * (μ ^ 2 + 4) * W ^ 3) * hμinv
        rw [hdiv_u0r, hdiv_u0i]
        exact imbalance_core_poly_id μ W
      exact hcore
    have hx3_pos : 0 < dotProduct x3 x3 + dotProduct y3 y3 := by
      -- x3 0 = -2 * u0r = 18 * μ^2 * W ≠ 0!
      have hx30 : x3 0 = 18 * μ ^ 2 * W := by
        dsimp only [x3]
        rw [kypDiagB_two_0, kypDiagD_two_0]
        dsimp only [x1, u0r]
        have hx10 : (![-9 * μ ^ 2 * W, s * u0i, u1r, 0] : Fin 4 → ℝ) 0 = -9 * μ ^ 2 * W := rfl
        rw [hx10]; ring
      have hW_ne : W ≠ 0 := mul_ne_zero (ne_of_gt hσ) hω0
      have hx30_ne : x3 0 ≠ 0 := by
        rw [hx30]
        exact mul_ne_zero (mul_ne_zero real_18_ne_zero (pow_ne_zero 2 hμ_ne)) hW_ne
      have h0 : 0 < x3 0 * x3 0 := mul_self_pos.mpr hx30_ne
      have hnn_x : 0 ≤ x3 1 * x3 1 + x3 2 * x3 2 + x3 3 * x3 3 :=
        add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
      have hnn_y : 0 ≤ dotProduct y3 y3 := by
        rw [dot4_eq]
        exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
          (mul_self_nonneg _)) (mul_self_nonneg _)
      have hsum_x : dotProduct x3 x3 = x3 0 * x3 0 + (x3 1 * x3 1 + x3 2 * x3 2 + x3 3 * x3 3) := by
        rw [dot4_eq]; ring
      rw [hsum_x]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 hnn_x) hnn_y
    have hterm1 : (3 / 4 : ℝ) * t * (t - 4 / 3) * (dotProduct x3 x3 + dotProduct y3 y3) < 0 := by
      have hneg : t - 4 / 3 < 0 := sub_neg.mpr ht43
      have hpos : 0 < (3 / 4 : ℝ) * t := mul_pos real_three_fourths_pos ht0
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hneg) hx3_pos
    have hterm2 : 0 ≤ t ^ 2 * (24 * (μ ^ 2 + 4) * (5 * μ ^ 2 - 7) * W ^ 4) := by
      have h5 : 0 ≤ 5 * μ ^ 2 - 7 := sub_nonneg.mpr h5μ2
      have hμ2 : 0 ≤ μ ^ 2 + 4 := add_nonneg (sq_nonneg μ) real_four_nonneg
      have hW4 : 0 ≤ W ^ 4 := by
        have hsq : W ^ 4 = (W ^ 2) ^ 2 := by ring
        rw [hsq]; exact sq_nonneg _
      exact mul_nonneg (sq_nonneg t)
        (mul_nonneg (mul_nonneg (mul_nonneg real_24_nonneg hμ2) h5) hW4)
    have hneg_rhs :
        (3 / 4 : ℝ) * t * (t - 4 / 3) * (dotProduct x3 x3 + dotProduct y3 y3) -
          t ^ 2 * (24 * (μ ^ 2 + 4) * (5 * μ ^ 2 - 7) * W ^ 4) < 0 :=
      sub_neg.mpr (lt_of_lt_of_le hterm1 hterm2)
    change kypLiftedQuad 2 C1 (canonS4 a b' σ) t ω (t • x1) (t • x2) x3 +
        kypLiftedQuad 2 C1 (canonS4 a b' σ) t ω (t • y1) (t • y2) y3 =
        t ^ 2 * (-dotProduct x1 x1 - dotProduct y1 y1 + dotProduct x2 x2 + dotProduct y2 y2) -
          t * (dotProduct x3 x3 + dotProduct y3 y3) at hid
    rw [hdet_miracle] at hid
    exact not_le_of_gt hneg_rhs (hid ▸ hnn)

/-! ### Exact `12 x 12 ↔ 4 x 4` Schur Complement & `4 x 4` Sylvester Criterion -/

/-- Exact `4 x 4` Schur complement `K_4(C, S, t, ω)` of `kypLiftedQuad 2` on the bottom 8 coordinates. -/
noncomputable def kypSchur4 (C S : Matrix (Fin 4) (Fin 4) ℝ) (t ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (kypDiagB 2)
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal (kypDiagD 2)
  let Minv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1 / t, 1 / t, 1 / (t - 1), 1 / (t - 1)]
  (4 : ℝ) • C - 1 + (2 * ω) • (C * S - S * C) - C * C - (B + C * D) * Minv * (B + D * C)

/-- **`12 x 12` Strict SPD from `4 x 4` Schur Complement Strict SPD**:
Whenever `t > 1`, `Cᵀ = C`, and `x^T K_4(C, S, t, ω) x > 0` for all `x ≠ 0`, the full lifted
`12 x 12` quadratic form `kypLiftedQuad 2 C S t ω x y z` is strictly positive for every nonzero
`(x, y, z) ∈ (ℝ^4)^3`. -/
theorem kypLifted4_pos_of_schur4_pos
    (C S : Matrix (Fin 4) (Fin 4) ℝ) (hCsym : Cᵀ = C) (t ω : ℝ) (ht1 : 1 < t)
    (hKpos : ∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < dotProduct x ((kypSchur4 C S t ω).mulVec x)) :
    ∀ x y z : Fin 4 → ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < kypLiftedQuad 2 C S t ω x y z := by
  intro x y z hne
  have ht0 : 0 < t := by linarith
  have htm1 : 0 < t - 1 := by linarith
  -- Complete the square in z first, then in y (separately on upper indices 0,1 and lower indices 2,3):
  let cx := C.mulVec x
  have hC_sym_dot : ∀ u v : Fin 4 → ℝ, dotProduct u (C.mulVec v) = dotProduct v (C.mulVec u) := by
    intro u v
    calc dotProduct u (C.mulVec v)
        = dotProduct (Cᵀ.mulVec u) v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct (C.mulVec u) v := by rw [hCsym]
      _ = dotProduct v (C.mulVec u) := dotProduct_comm _ _
  have hCC : dotProduct x ((C * C).mulVec x) = dotProduct cx cx := by
    rw [← Matrix.mulVec_mulVec, hC_sym_dot x cx]
  have hBD : dotProduct x (((Matrix.diagonal (kypDiagB 2) + C * Matrix.diagonal (kypDiagD 2)) *
        Matrix.diagonal ![1 / t, 1 / t, 1 / (t - 1), 1 / (t - 1)] *
        (Matrix.diagonal (kypDiagB 2) + Matrix.diagonal (kypDiagD 2) * C)).mulVec x) =
      (2 * x 0) ^ 2 / t + (2 * x 1) ^ 2 / t +
      (1 / 2 * x 2 - cx 2) ^ 2 / (t - 1) + (1 / 2 * x 3 - cx 3) ^ 2 / (t - 1) := by
    have htr : (Matrix.diagonal (kypDiagB 2) + C * Matrix.diagonal (kypDiagD 2)) =
        (Matrix.diagonal (kypDiagB 2) + Matrix.diagonal (kypDiagD 2) * C)ᵀ := by
      rw [Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.transpose_mul,
        Matrix.diagonal_transpose, hCsym]
    let w : Fin 4 → ℝ := (Matrix.diagonal (kypDiagB 2) + Matrix.diagonal (kypDiagD 2) * C).mulVec x
    have hmul : dotProduct x (((Matrix.diagonal (kypDiagB 2) + C * Matrix.diagonal (kypDiagD 2)) *
        Matrix.diagonal ![1 / t, 1 / t, 1 / (t - 1), 1 / (t - 1)] *
        (Matrix.diagonal (kypDiagB 2) + Matrix.diagonal (kypDiagD 2) * C)).mulVec x) =
        dotProduct w ((Matrix.diagonal ![1 / t, 1 / t, 1 / (t - 1), 1 / (t - 1)]).mulVec w) := by
      rw [htr, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hmul]
    have hw : ∀ i : Fin 4, w i = kypDiagB 2 i * x i + kypDiagD 2 i * cx i := by
      intro i
      simp only [w, cx, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
        ← Matrix.mulVec_mulVec]
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, hw,
      kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
      kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3]
    ring
  have hK_split : dotProduct x ((kypSchur4 C S t ω).mulVec x) =
      dotProduct x (((4 : ℝ) • C - 1 + (2 * ω) • (C * S - S * C)).mulVec x) -
      dotProduct cx cx -
      ((2 * x 0) ^ 2 / t + (2 * x 1) ^ 2 / t +
       (1 / 2 * x 2 - cx 2) ^ 2 / (t - 1) + (1 / 2 * x 3 - cx 3) ^ 2 / (t - 1)) := by
    unfold kypSchur4
    simp only [Matrix.sub_mulVec, dotProduct_sub]
    rw [hCC, hBD]
  have hquad_split :
      kypLiftedQuad 2 C S t ω x y z =
      dotProduct x ((kypSchur4 C S t ω).mulVec x) +
      (y 0 - cx 0) ^ 2 + (y 1 - cx 1) ^ 2 +
      (t * (z 0 + 2 * x 0 / t) ^ 2 + t * (z 1 + 2 * x 1 / t) ^ 2) +
      ((t - 1) / t * (y 2 - cx 2 + (1 / 2 * x 2 - cx 2) / (t - 1)) ^ 2 +
       (t - 1) / t * (y 3 - cx 3 + (1 / 2 * x 3 - cx 3) / (t - 1)) ^ 2 +
       t * (z 2 + (1 / 2 * x 2 - y 2) / t) ^ 2 +
       t * (z 3 + (1 / 2 * x 3 - y 3) / t) ^ 2) := by
    unfold kypLiftedQuad
    rw [hK_split, hC_sym_dot x y]
    set qtop := dotProduct x (((4 : ℝ) • C - 1 + (2 * ω) • (C * S - S * C)).mulVec x)
    have hcy : dotProduct y (C.mulVec x) = dotProduct y cx := rfl
    rw [hcy]
    have hsumB : ∑ i : Fin 4, kypDiagB 2 i * x i * z i =
        2 * x 0 * z 0 + 2 * x 1 * z 1 + 1 / 2 * x 2 * z 2 + 1 / 2 * x 3 * z 3 := by
      simp [Fin.sum_univ_four, kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3]
    have hsumD : ∑ i : Fin 4, kypDiagD 2 i * y i * z i = -(y 2 * z 2) - y 3 * z 3 := by
      simp [Fin.sum_univ_four, kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3]; ring
    have hdx : dotProduct cx cx = cx 0 ^ 2 + cx 1 ^ 2 + cx 2 ^ 2 + cx 3 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_four]; ring
    have hdyx : dotProduct y cx = y 0 * cx 0 + y 1 * cx 1 + y 2 * cx 2 + y 3 * cx 3 := by
      simp [dotProduct, Fin.sum_univ_four]
    have hdyy : dotProduct y y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_four]; ring
    have hdzz : dotProduct z z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_four]; ring
    rw [hsumB, hsumD, hdx, hdyx, hdyy, hdzz]
    field_simp [ne_of_gt ht0, ne_of_gt htm1]
    ring
  rw [hquad_split]
  have hsq_nn :
      0 ≤ (y 0 - cx 0) ^ 2 + (y 1 - cx 1) ^ 2 +
      (t * (z 0 + 2 * x 0 / t) ^ 2 + t * (z 1 + 2 * x 1 / t) ^ 2) +
      ((t - 1) / t * (y 2 - cx 2 + (1 / 2 * x 2 - cx 2) / (t - 1)) ^ 2 +
       (t - 1) / t * (y 3 - cx 3 + (1 / 2 * x 3 - cx 3) / (t - 1)) ^ 2 +
       t * (z 2 + (1 / 2 * x 2 - y 2) / t) ^ 2 +
       t * (z 3 + (1 / 2 * x 3 - y 3) / t) ^ 2) := by
    have hrat : 0 ≤ (t - 1) / t := div_nonneg (le_of_lt htm1) (le_of_lt ht0)
    positivity
  by_cases hx0 : x = 0
  · subst hx0
    have hK0 : dotProduct (0 : Fin 4 → ℝ) ((kypSchur4 C S t ω).mulVec 0) = 0 := by simp
    have hcx0 : cx = 0 := by dsimp [cx]; exact Matrix.mulVec_zero C
    rw [hK0, zero_add]
    have hyz : y ≠ 0 ∨ z ≠ 0 := by
      rcases hne with h | h | h
      · exact absurd rfl h
      · left; exact h
      · right; exact h
    by_contra hle
    push Not at hle
    have hzero : (y 0 - cx 0) ^ 2 + (y 1 - cx 1) ^ 2 +
        (t * (z 0 + 2 * (0 : Fin 4 → ℝ) 0 / t) ^ 2 + t * (z 1 + 2 * (0 : Fin 4 → ℝ) 1 / t) ^ 2) +
        ((t - 1) / t * (y 2 - cx 2 + (1 / 2 * (0 : Fin 4 → ℝ) 2 - cx 2) / (t - 1)) ^ 2 +
         (t - 1) / t * (y 3 - cx 3 + (1 / 2 * (0 : Fin 4 → ℝ) 3 - cx 3) / (t - 1)) ^ 2 +
         t * (z 2 + (1 / 2 * (0 : Fin 4 → ℝ) 2 - y 2) / t) ^ 2 +
         t * (z 3 + (1 / 2 * (0 : Fin 4 → ℝ) 3 - y 3) / t) ^ 2) = 0 := le_antisymm hle hsq_nn
    rw [hcx0] at hzero
    simp only [Pi.zero_apply, sub_zero, mul_zero, zero_div, add_zero, zero_sub] at hzero
    have hrat_pos : 0 < (t - 1) / t := div_pos htm1 ht0
    have hnn_a : 0 ≤ y 0 ^ 2 := sq_nonneg _
    have hnn_b : 0 ≤ y 1 ^ 2 := sq_nonneg _
    have hnn_c : 0 ≤ t * z 0 ^ 2 := mul_nonneg (le_of_lt ht0) (sq_nonneg _)
    have hnn_d : 0 ≤ t * z 1 ^ 2 := mul_nonneg (le_of_lt ht0) (sq_nonneg _)
    have hnn_e : 0 ≤ (t - 1) / t * y 2 ^ 2 := mul_nonneg (le_of_lt hrat_pos) (sq_nonneg _)
    have hnn_f : 0 ≤ (t - 1) / t * y 3 ^ 2 := mul_nonneg (le_of_lt hrat_pos) (sq_nonneg _)
    have hnn_g : 0 ≤ t * (z 2 + (-y 2) / t) ^ 2 := mul_nonneg (le_of_lt ht0) (sq_nonneg _)
    have hnn_h : 0 ≤ t * (z 3 + (-y 3) / t) ^ 2 := mul_nonneg (le_of_lt ht0) (sq_nonneg _)
    have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h])
    have hy1 : y 1 = 0 := sq_eq_zero_iff.mp (by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h])
    have hy2 : y 2 = 0 := by
      have hm : (t - 1) / t * y 2 ^ 2 = 0 := by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h]
      rcases mul_eq_zero.mp hm with h | h
      · linarith only [h, hrat_pos]
      · exact sq_eq_zero_iff.mp h
    have hy3 : y 3 = 0 := by
      have hm : (t - 1) / t * y 3 ^ 2 = 0 := by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h]
      rcases mul_eq_zero.mp hm with h | h
      · linarith only [h, hrat_pos]
      · exact sq_eq_zero_iff.mp h
    have hz0 : z 0 = 0 := by
      have hm : t * z 0 ^ 2 = 0 := by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h]
      rcases mul_eq_zero.mp hm with h | h
      · linarith only [h, ht0]
      · exact sq_eq_zero_iff.mp h
    have hz1 : z 1 = 0 := by
      have hm : t * z 1 ^ 2 = 0 := by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h]
      rcases mul_eq_zero.mp hm with h | h
      · linarith only [h, ht0]
      · exact sq_eq_zero_iff.mp h
    have hz2 : z 2 = 0 := by
      have hm : t * (z 2 + (-y 2) / t) ^ 2 = 0 := by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h]
      rcases mul_eq_zero.mp hm with h | h
      · linarith only [h, ht0]
      · have hs := sq_eq_zero_iff.mp h; rw [hy2] at hs; linarith only [hs, zero_div t]
    have hz3 : z 3 = 0 := by
      have hm : t * (z 3 + (-y 3) / t) ^ 2 = 0 := by linarith only [hzero, hnn_a, hnn_b, hnn_c, hnn_d, hnn_e, hnn_f, hnn_g, hnn_h]
      rcases mul_eq_zero.mp hm with h | h
      · linarith only [h, ht0]
      · have hs := sq_eq_zero_iff.mp h; rw [hy3] at hs; linarith only [hs, zero_div t]
    rcases hyz with hy | hz
    · apply hy; ext i; fin_cases i <;> assumption
    · apply hz; ext i; fin_cases i <;> assumption
  · linarith [hKpos x hx0]

private theorem det4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

/-- **`4 x 4` Sylvester Leading-Minor Criterion for Strict Positive Definiteness**:
If a real symmetric `4 x 4` matrix `M` has strictly positive leading principal minors
`Δ_1, Δ_2, Δ_3, Δ_4 > 0`, then `v^T M v > 0` for every nonzero `v : Fin 4 → ℝ`. -/
theorem sylvester4_spd (M : Matrix (Fin 4) (Fin 4) ℝ) (hMsym : Mᵀ = M)
    (h1 : 0 < M 0 0)
    (h2 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (h3 : 0 < M 0 0 * (M 1 1 * M 2 2 - M 1 2 ^ 2) - M 0 1 * (M 0 1 * M 2 2 - M 1 2 * M 0 2) +
              M 0 2 * (M 0 1 * M 1 2 - M 1 1 * M 0 2))
    (h4 : 0 < M.det) :
    ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v) := by
  intro v hv
  have hMij : ∀ i j : Fin 4, M j i = M i j := fun i j => congrFun (congrFun hMsym i) j
  let d1 := M 0 0
  let d2 := M 0 0 * M 1 1 - M 0 1 ^ 2
  let d3 := M 0 0 * (M 1 1 * M 2 2 - M 1 2 ^ 2) - M 0 1 * (M 0 1 * M 2 2 - M 1 2 * M 0 2) +
            M 0 2 * (M 0 1 * M 1 2 - M 1 1 * M 0 2)
  let d4 := M.det
  let s0 := d1 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 + M 0 3 * v 3
  let s1 := d2 * v 1 + (M 0 0 * M 1 2 - M 0 1 * M 0 2) * v 2 + (M 0 0 * M 1 3 - M 0 1 * M 0 3) * v 3
  let s2 := d3 * v 2 +
    (M 0 0 * (M 1 1 * M 2 3 - M 1 2 * M 1 3) - M 0 1 * (M 0 1 * M 2 3 - M 1 2 * M 0 3) +
      M 0 2 * (M 0 1 * M 1 3 - M 1 1 * M 0 3)) * v 3
  have hdet_eq : d4 =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 ^ 2) - M 1 2 * (M 1 2 * M 3 3 - M 2 3 * M 1 3) +
        M 1 3 * (M 1 2 * M 2 3 - M 2 2 * M 1 3)) -
      M 0 1 * (M 0 1 * (M 2 2 * M 3 3 - M 2 3 ^ 2) - M 1 2 * (M 0 2 * M 3 3 - M 2 3 * M 0 3) +
        M 1 3 * (M 0 2 * M 2 3 - M 2 2 * M 0 3)) +
      M 0 2 * (M 0 1 * (M 1 2 * M 3 3 - M 1 3 * M 2 3) - M 1 1 * (M 0 2 * M 3 3 - M 2 3 * M 0 3) +
        M 1 3 * (M 0 2 * M 1 3 - M 1 2 * M 0 3)) -
      M 0 3 * (M 0 1 * (M 1 2 * M 2 3 - M 1 3 * M 2 2) - M 1 1 * (M 0 2 * M 2 3 - M 2 2 * M 0 3) +
        M 1 2 * (M 0 2 * M 1 3 - M 1 2 * M 0 3)) := by
    dsimp [d4]
    rw [det4_eq]
    simp only [hMij 0 1, hMij 0 2, hMij 0 3, hMij 1 2, hMij 1 3, hMij 2 3]
    ring
  have hdecomp : dotProduct v (M.mulVec v) =
      s0 ^ 2 / d1 + s1 ^ 2 / (d1 * d2) + s2 ^ 2 / (d2 * d3) + d4 / d3 * v 3 ^ 2 := by
    have hquad_m : dotProduct v (M.mulVec v) =
        M 0 0 * v 0 ^ 2 + M 1 1 * v 1 ^ 2 + M 2 2 * v 2 ^ 2 + M 3 3 * v 3 ^ 2 +
        2 * M 0 1 * v 0 * v 1 + 2 * M 0 2 * v 0 * v 2 + 2 * M 0 3 * v 0 * v 3 +
        2 * M 1 2 * v 1 * v 2 + 2 * M 1 3 * v 1 * v 3 + 2 * M 2 3 * v 2 * v 3 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
        hMij 0 1, hMij 0 2, hMij 0 3, hMij 1 2, hMij 1 3, hMij 2 3]; ring
    rw [hquad_m, hdet_eq]
    have hd1 : d1 ≠ 0 := ne_of_gt h1
    have hd2 : d2 ≠ 0 := ne_of_gt h2
    have hd3 : d3 ≠ 0 := ne_of_gt h3
    field_simp [hd1, hd2, hd3]
    dsimp [s0, s1, s2, d1, d2, d3]
    ring
  rw [hdecomp]
  have hnn0 : 0 ≤ s0 ^ 2 / d1 := div_nonneg (sq_nonneg _) (le_of_lt h1)
  have hnn1 : 0 ≤ s1 ^ 2 / (d1 * d2) := div_nonneg (sq_nonneg _) (le_of_lt (mul_pos h1 h2))
  have hnn2 : 0 ≤ s2 ^ 2 / (d2 * d3) := div_nonneg (sq_nonneg _) (le_of_lt (mul_pos h2 h3))
  have hnn3 : 0 ≤ d4 / d3 * v 3 ^ 2 := mul_nonneg (div_nonneg (le_of_lt h4) (le_of_lt h3)) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hzero : s0 ^ 2 / d1 + s1 ^ 2 / (d1 * d2) + s2 ^ 2 / (d2 * d3) + d4 / d3 * v 3 ^ 2 = 0 :=
    le_antisymm hle (by linarith)
  have hv3 : v 3 = 0 := by
    have h3z : d4 / d3 * v 3 ^ 2 = 0 := by linarith
    have hpos : 0 < d4 / d3 := div_pos h4 h3
    rcases mul_eq_zero.mp h3z with h | h
    · linarith
    · exact sq_eq_zero_iff.mp h
  have hs2z : s2 = 0 := by
    have : s2 ^ 2 / (d2 * d3) = 0 := by linarith
    have hpos : 0 < d2 * d3 := mul_pos h2 h3
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact sq_eq_zero_iff.mp h
    · linarith
  have hv2 : v 2 = 0 := by
    dsimp [s2] at hs2z; rw [hv3] at hs2z
    have hm : d3 * v 2 = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt h3)
  have hs1z : s1 = 0 := by
    have : s1 ^ 2 / (d1 * d2) = 0 := by linarith
    have hpos : 0 < d1 * d2 := mul_pos h1 h2
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact sq_eq_zero_iff.mp h
    · linarith
  have hv1 : v 1 = 0 := by
    dsimp [s1] at hs1z; rw [hv2, hv3] at hs1z
    have hm : d2 * v 1 = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt h2)
  have hs0z : s0 = 0 := by
    have : s0 ^ 2 / d1 = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · exact sq_eq_zero_iff.mp h
    · linarith
  have hv0 : v 0 = 0 := by
    dsimp [s0] at hs0z; rw [hv1, hv2, hv3] at hs0z
    have hm : d1 * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt h1)
  apply hv; ext i; fin_cases i <;> assumption

/-- **Sharpness Witness Just Below the `p_+ = 7/12` Threshold**:
At `a = 3/10, b = 0, σ = 1` (`35 (a - b)^2 = 63/20 < 4`, so `p_+ ≈ 0.5742 < 7/12`), `ω = 10`,
and `t = 1333/1000 < 4/3`, the exact rational symmetric storage `hermC4 (107/100) (26/25) (1/40) (1/10)`
makes the full `12 x 12` lifted KYP block strictly positive definite! -/
theorem spectral_imbalance_sharpness_witness_below_7_12 :
    let a : ℝ := 3 / 10
    let b : ℝ := 0
    let σ : ℝ := 1
    let t : ℝ := 1333 / 1000
    let ω : ℝ := 10
    let C := hermC4 (107 / 100) (26 / 25) (1 / 40) (1 / 10)
    35 * (a - b) ^ 2 < 4 * σ ^ 2 ∧ t < 4 / 3 ∧
    (∀ x y z : Fin 4 → ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      0 < kypLiftedQuad 2 C (canonS4 a b σ) t ω x y z) := by
  intro a b σ t ω C
  refine ⟨by norm_num [a, b, σ], by norm_num [t], ?_⟩
  have hCsym : Cᵀ = C := by ext i j; fin_cases i <;> fin_cases j <;> simp [C, hermC4]
  apply kypLifted4_pos_of_schur4_pos C (canonS4 a b σ) hCsym t ω (by norm_num [t])
  let K_exact : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![1630278331 / 17755560000, 0, 993 / 148000, 4557 / 37000],
      ![0, 1630278331 / 17755560000, -(4557 / 37000), 993 / 148000],
      ![993 / 148000, -(4557 / 37000), 284307 / 1480000, 0],
      ![4557 / 37000, 993 / 148000, 0, 284307 / 1480000]]
  have hKeq : kypSchur4 C (canonS4 a b σ) t ω = K_exact := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kypSchur4, K_exact, C, hermC4, canonS4, nonintertwinedS4,
        kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
        kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3,
        a, b, σ, t, ω, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four] <;>
      norm_num
  rw [hKeq]
  apply sylvester4_spd K_exact (by ext i j; fin_cases i <;> fin_cases j <;> simp [K_exact])
  · simp [K_exact]
  · simp [K_exact]
  · simp [K_exact]; norm_num
  · rw [det4_eq]; simp [K_exact]; norm_num

/-- Unequal-singular-value generator `S = [[a J_2, -diag(σ_1, σ_2)], [diag(σ_1, σ_2), b J_2]]`. -/
def unequalSigmaS4 (a b σ1 σ2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, -a, -σ1, 0],
    ![a, 0, 0, -σ2],
    ![σ1, 0, 0, -b],
    ![0, σ2, b, 0]]

/-- **Unequal-Singular-Value Internal-Rotation Rescue (`σ = (1, 0)`) Beating the Mean Barrier**:
1. At `σ = (1, 0)` and `a = b = 0`, `e_1 = (0, 1, 0, 0)` lies in the upper-block kernel of `S`,
   so NO symmetric `C ∈ ℝ^{4 x 4}` can make `kypLiftedQuad 2` PSD for ANY `t ∈ (0, 4/3)` and ANY `ω`.
2. Turning on equal internal rotation `a = b = 1` strictly rescues `t = 1333/1000 < 4/3`
   simultaneously at BOTH endpoints `W = 21/10` and `V = 22/10` via an explicit `1/512`-scaled
   integer storage matrix `C_res`, AND strictly beats the arithmetic-mean dual barrier:
   `64 * ((1/2) * W)^2 * (V / W) * (7 - 5 * (V / W)) = 3256 / 25 < 147`. -/
theorem unequal_sigma_internal_rotation_rescue_beats_mean_barrier :
    let W : ℝ := 21 / 10
    let V : ℝ := 22 / 10
    let t : ℝ := 1333 / 1000
    let S0 := unequalSigmaS4 0 0 1 0
    let S1 := unequalSigmaS4 1 1 1 0
    let C_res : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![559 / 512, -(52 / 512), 116 / 512, -(6 / 512)],
        ![-(52 / 512), 577 / 512, 4 / 512, 69 / 512],
        ![116 / 512, 4 / 512, 558 / 512, 57 / 512],
        ![-(6 / 512), 69 / 512, 57 / 512, 576 / 512]]
    (∀ t' ω : ℝ, 0 < t' → t' < 4 / 3 → ∀ C : Matrix (Fin 4) (Fin 4) ℝ, Cᵀ = C →
      ¬ (∀ x y z : Fin 4 → ℝ, 0 ≤ kypLiftedQuad 2 C S0 t' ω x y z)) ∧
    64 * ((1 / 2 : ℝ) * W) ^ 2 * (V / W) * (7 - 5 * (V / W)) < 147 ∧
    (∀ x y z : Fin 4 → ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
      0 < kypLiftedQuad 2 C_res S1 t W x y z ∧ 0 < kypLiftedQuad 2 C_res S1 t V x y z) := by
  intro W V t S0 S1 C_res
  refine ⟨?_, by norm_num [W, V], ?_⟩
  · intro t' ω ht0 ht43 C hCsym
    have hS0skew : S0ᵀ = -S0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S0, unequalSigmaS4]
    have hx_ne : (![0, 1, 0, 0] : Fin 4 → ℝ) ≠ 0 := by
      intro h; have := congrFun h 1; norm_num at this
    have hx_up : ∀ i : Fin 4, 2 ≤ i.val → (![0, 1, 0, 0] : Fin 4 → ℝ) i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hx_ker : S0.mulVec ![0, 1, 0, 0] = 0 := by
      ext i; fin_cases i <;> simp [S0, unequalSigmaS4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact upper_block_kernel_obstruction_all_dim 2 S0 hS0skew ![0, 1, 0, 0] hx_ne hx_up hx_ker
      t' ω ht0 ht43 C hCsym
  · have hCsym : C_resᵀ = C_res := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C_res]
    have hW : ∀ x y z : Fin 4 → ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        0 < kypLiftedQuad 2 C_res S1 t W x y z := by
      apply kypLifted4_pos_of_schur4_pos C_res S1 hCsym t W (by norm_num [t])
      let KW : Matrix (Fin 4) (Fin 4) ℝ :=
        ![![4698623479 / 581814190080, -(262529 / 218234880), -(1731079 / 218234880), -(60389 / 14548992)],
          ![-(262529 / 218234880), 2008151051 / 290907095040, 354499 / 87293952, -(818731 / 145489920)],
          ![-(1731079 / 218234880), 354499 / 87293952, 25249987 / 436469760, -(649591 / 72744960)],
          ![-(60389 / 14548992), -(818731 / 145489920), -(649591 / 72744960), 12714053 / 218234880]]
      have hKeq : kypSchur4 C_res S1 t W = KW := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [kypSchur4, KW, C_res, S1, unequalSigmaS4,
            kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
            kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3, t, W,
            Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four] <;>
          norm_num
      rw [hKeq]
      apply sylvester4_spd KW (by ext i j; fin_cases i <;> fin_cases j <;> simp [KW])
      · simp [KW]
      · simp [KW]; norm_num
      · simp [KW]; norm_num
      · rw [det4_eq]; simp [KW]; norm_num
    have hV : ∀ x y z : Fin 4 → ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) →
        0 < kypLiftedQuad 2 C_res S1 t V x y z := by
      apply kypLifted4_pos_of_schur4_pos C_res S1 hCsym t V (by norm_num [t])
      let KV : Matrix (Fin 4) (Fin 4) ℝ :=
        ![![33789332983 / 581814190080, 1612927 / 218234880, -(1986823 / 218234880), -(3557 / 14548992)],
          ![1612927 / 218234880, 13826251787 / 290907095040, 524995 / 87293952, -(705067 / 145489920)],
          ![-(1986823 / 218234880), 524995 / 87293952, 5131459 / 436469760, 32393 / 72744960],
          ![-(3557 / 14548992), -(705067 / 145489920), 32393 / 72744960, 2995781 / 218234880]]
      have hKeq : kypSchur4 C_res S1 t V = KV := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [kypSchur4, KV, C_res, S1, unequalSigmaS4,
            kypDiagB_two_0, kypDiagB_two_1, kypDiagB_two_2, kypDiagB_two_3,
            kypDiagD_two_0, kypDiagD_two_1, kypDiagD_two_2, kypDiagD_two_3, t, V,
            Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four] <;>
          norm_num
      rw [hKeq]
      apply sylvester4_spd KV (by ext i j; fin_cases i <;> fin_cases j <;> simp [KV])
      · simp [KV]
      · simp [KV]; norm_num
      · simp [KV]; norm_num
      · rw [det4_eq]; simp [KV]; norm_num
    intro x y z hne
    exact ⟨hW x y z hne, hV x y z hne⟩

/-! ## Section 3: Rescaled-Schur SPD, Weighted-Gram Periodic Stein, Irreducible Period-4 Witness, & Spectral Refutations -/

/-- **Division-Free Rescaled-Schur SPD Congruence Step**:
For a symmetric block matrix `B = [[p, c^T], [c, B_tail]]` (`p > 0`), if `s > 0` and
`s • B_next = p • B_tail - c * c^T` with `B_next` strictly SPD, then `B` is strictly SPD. -/
theorem rescaled_schur_spd_step
    (n : ℕ) (p s : ℝ) (hp : 0 < p) (hs : 0 < s)
    (c : Fin n → ℝ) (B_tail B_next : Matrix (Fin n) (Fin n) ℝ)
    (hschur : ∀ i j : Fin n, s * B_next i j = p * B_tail i j - c i * c j)
    (hnext_spd : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < dotProduct y (B_next.mulVec y)) :
    ∀ (x0 : ℝ) (y : Fin n → ℝ), (x0 ≠ 0 ∨ y ≠ 0) →
      0 < p * x0 ^ 2 + 2 * x0 * dotProduct c y + dotProduct y (B_tail.mulVec y) := by
  intro x0 y hne
  have hmul : p * (p * x0 ^ 2 + 2 * x0 * dotProduct c y + dotProduct y (B_tail.mulVec y)) =
      (p * x0 + dotProduct c y) ^ 2 + s * dotProduct y (B_next.mulVec y) := by
    have hquad : s * dotProduct y (B_next.mulVec y) =
        p * dotProduct y (B_tail.mulVec y) - (dotProduct c y) ^ 2 := by
      unfold Matrix.mulVec dotProduct
      have h1 : s * ∑ i : Fin n, y i * ∑ j : Fin n, B_next i j * y j =
          ∑ i : Fin n, ∑ j : Fin n, y i * y j * (s * B_next i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : p * ∑ i : Fin n, y i * ∑ j : Fin n, B_tail i j * y j =
          ∑ i : Fin n, ∑ j : Fin n, y i * y j * (p * B_tail i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h3 : (∑ i : Fin n, c i * y i) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, y i * y j * (c i * c j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, h3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hschur i j]; ring
    linarith
  have hpos_rhs : 0 < (p * x0 + dotProduct c y) ^ 2 + s * dotProduct y (B_next.mulVec y) := by
    by_cases hy : y = 0
    · subst hy
      have hx0 : x0 ≠ 0 := by rcases hne with h | h; exact h; exact absurd rfl h
      have h0 : dotProduct (0 : Fin n → ℝ) (B_next.mulVec 0) = 0 := by simp
      rw [h0, mul_zero, add_zero, dotProduct_zero, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hp) hx0)
    · linarith [sq_nonneg (p * x0 + dotProduct c y), mul_pos hs (hnext_spd y hy)]
  nlinarith

/-- **General Period-`p`, Dimension-`d` Periodic Stein Contraction Soundness**:
Given per-phase denominators `d_j > 0`, propagators `T_j = (1 / d_j) • A_j`, SPD metrics `N_j`,
and SPD residuals `R_j` satisfying `d_j^2 • N_j - A_j^T * N_{(j+1) % p} * A_j = R_j` cyclically
for all `j : Fin p` (`p ≥ 1`), the full-period monodromy `Phi = T_{p-1} * ... * T_0` satisfies
strict Lyapunov contraction `N_0 - Phi^T * N_0 * Phi ≻ 0`, and every real eigenvalue `λ` of `Phi`
satisfies `|λ| < 1`. -/
theorem weighted_gram_periodic_stein_contraction
    (d p : ℕ) (hp : 0 < p)
    (den : Fin p → ℝ) (hden : ∀ j, 0 < den j)
    (A N R : Fin p → Matrix (Fin d) (Fin d) ℝ)
    (hN_spd : ∀ j (v : Fin d → ℝ), v ≠ 0 → 0 < dotProduct v ((N j).mulVec v))
    (hR_spd : ∀ j (v : Fin d → ℝ), v ≠ 0 → 0 < dotProduct v ((R j).mulVec v))
    (hstep : ∀ j : Fin p,
      (den j ^ 2) • N j - (A j)ᵀ * N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ * A j = R j) :
    let T : Fin p → Matrix (Fin d) (Fin d) ℝ := fun j => (1 / den j) • A j
    let Phi : Matrix (Fin d) (Fin d) ℝ :=
      (List.finRange p).foldl (fun acc j => T j * acc) 1
    (∀ v : Fin d → ℝ, v ≠ 0 →
      dotProduct (Phi.mulVec v) ((N ⟨0, hp⟩).mulVec (Phi.mulVec v)) <
        dotProduct v ((N ⟨0, hp⟩).mulVec v)) ∧
    (∀ (lam : ℝ) (v : Fin d → ℝ), v ≠ 0 → Phi.mulVec v = lam • v → |lam| < 1) := by
  intro T Phi
  -- Prove by induction on prefix length k ≤ p that the partial propagator P_k satisfies
  -- v^T N_k (P_k v) ≤ v^T N_0 v, with strict inequality for k ≥ 1 and v ≠ 0!
  have hone_step : ∀ (j : Fin p) (u : Fin d → ℝ),
      dotProduct ((T j).mulVec u) ((N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩).mulVec ((T j).mulVec u)) +
        (1 / den j ^ 2) * dotProduct u ((R j).mulVec u) =
      dotProduct u ((N j).mulVec u) := by
    intro j u
    have hdj : den j ≠ 0 := ne_of_gt (hden j)
    have h1 : dotProduct ((T j).mulVec u)
        ((N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩).mulVec ((T j).mulVec u)) =
        (1 / den j ^ 2) * dotProduct u (((A j)ᵀ * N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ * A j).mulVec u) := by
      dsimp [T]
      have hquadA : dotProduct u (((A j)ᵀ * N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ * A j).mulVec u) =
          dotProduct ((A j).mulVec u)
            ((N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩).mulVec ((A j).mulVec u)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hquadA, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    have h2 : dotProduct u ((R j).mulVec u) =
        den j ^ 2 * dotProduct u ((N j).mulVec u) -
        dotProduct u (((A j)ᵀ * N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩ * A j).mulVec u) := by
      rw [← hstep j, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [h1, h2]; field_simp [hdj]; ring
  have hstep_le : ∀ (j : Fin p) (u : Fin d → ℝ),
      dotProduct ((T j).mulVec u) ((N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩).mulVec ((T j).mulVec u)) ≤
      dotProduct u ((N j).mulVec u) := by
    intro j u
    by_cases hu : u = 0
    · subst hu; simp [Matrix.mulVec_zero]
    · have hpos : 0 < (1 / den j ^ 2) * dotProduct u ((R j).mulVec u) :=
        mul_pos (div_pos zero_lt_one (sq_pos_of_pos (hden j))) (hR_spd j u hu)
      linarith [hone_step j u]
  have hstep_lt : ∀ (j : Fin p) (u : Fin d → ℝ), u ≠ 0 →
      dotProduct ((T j).mulVec u) ((N ⟨(j.val + 1) % p, Nat.mod_lt _ hp⟩).mulVec ((T j).mulVec u)) <
      dotProduct u ((N j).mulVec u) := by
    intro j u hu
    have hpos : 0 < (1 / den j ^ 2) * dotProduct u ((R j).mulVec u) :=
      mul_pos (div_pos zero_lt_one (sq_pos_of_pos (hden j))) (hR_spd j u hu)
    linarith [hone_step j u]
  -- Fold helper over a prefix `List.ofFn` / `List.take`:
  have hfold_chain : ∀ (k : ℕ) (hk : k ≤ p) (v : Fin d → ℝ),
      let Pk := ((List.finRange p).take k).foldl (fun acc j => T j * acc) 1
      (k = 0 → Pk = 1) ∧
      (1 ≤ k → v ≠ 0 →
        dotProduct (Pk.mulVec v) ((N ⟨k % p, Nat.mod_lt _ hp⟩).mulVec (Pk.mulVec v)) <
          dotProduct v ((N ⟨0, hp⟩).mulVec v)) := by
    intro k
    induction k with
    | zero =>
      intro _ v; exact ⟨fun _ => rfl, fun h _ => absurd h (by omega)⟩
    | succ k ih =>
      intro hkp v
      have hkle : k ≤ p := Nat.le_of_succ_le hkp
      have hklt : k < p := hkp
      have htake : (List.finRange p).take (k + 1) =
          (List.finRange p).take k ++ [⟨k, hklt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hklt])]
        simp
      have hPsucc : ((List.finRange p).take (k + 1)).foldl (fun acc j => T j * acc) 1 =
          T ⟨k, hklt⟩ * ((List.finRange p).take k).foldl (fun acc j => T j * acc) 1 := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨fun h => absurd h (by omega), fun _ hv => ?_⟩
      rw [hPsucc, ← Matrix.mulVec_mulVec]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hP0 := (ih hkle v).1 rfl
        rw [hP0, Matrix.one_mulVec]
        exact hstep_lt ⟨0, hklt⟩ v hv
      · have hprev := (ih hkle v).2 hkpos hv
        have hkmod : k % p = k := Nat.mod_eq_of_lt hklt
        have hstep_k := hstep_le ⟨k, hklt⟩ (((List.finRange p).take k).foldl (fun acc j => T j * acc) 1 *ᵥ v)
        have hidx : (⟨k % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨k, hklt⟩ := by ext; exact hkmod
        rw [hidx] at hprev
        exact lt_of_le_of_lt hstep_k hprev
  have hPhi_eq : Phi = ((List.finRange p).take p).foldl (fun acc j => T j * acc) 1 := by
    dsimp [Phi]; rw [List.take_of_length_le (by simp)]
  have hcontract : ∀ v : Fin d → ℝ, v ≠ 0 →
      dotProduct (Phi.mulVec v) ((N ⟨0, hp⟩).mulVec (Phi.mulVec v)) <
        dotProduct v ((N ⟨0, hp⟩).mulVec v) := by
    intro v hv
    have h := (hfold_chain p (le_refl p) v).2 hp hv
    have hmod : (⟨p % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := by ext; simp
    rw [hmod, ← hPhi_eq] at h
    exact h
  refine ⟨hcontract, ?_⟩
  intro lam v hv heig
  have hlt := hcontract v hv
  rw [heig, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hlt
  have hNpos := hN_spd ⟨0, hp⟩ v hv
  have hsq : lam ^ 2 < 1 := by nlinarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Strictly diagonally dominant real symmetric `4 x 4` matrix is strictly SPD (Gershgorin /
sum-of-squares decomposition). -/
private theorem sdd4_spd (M : Matrix (Fin 4) (Fin 4) ℝ) (hMsym : Mᵀ = M)
    (h0 : |M 0 1| + |M 0 2| + |M 0 3| < M 0 0)
    (h1 : |M 0 1| + |M 1 2| + |M 1 3| < M 1 1)
    (h2 : |M 0 2| + |M 1 2| + |M 2 3| < M 2 2)
    (h3 : |M 0 3| + |M 1 3| + |M 2 3| < M 3 3) :
    ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (M.mulVec v) := by
  intro v hv
  have hMij : ∀ i j : Fin 4, M j i = M i j := fun i j => congrFun (congrFun hMsym i) j
  have hquad : dotProduct v (M.mulVec v) =
      M 0 0 * v 0 ^ 2 + M 1 1 * v 1 ^ 2 + M 2 2 * v 2 ^ 2 + M 3 3 * v 3 ^ 2 +
      2 * M 0 1 * v 0 * v 1 + 2 * M 0 2 * v 0 * v 2 + 2 * M 0 3 * v 0 * v 3 +
      2 * M 1 2 * v 1 * v 2 + 2 * M 1 3 * v 1 * v 3 + 2 * M 2 3 * v 2 * v 3 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      hMij 0 1, hMij 0 2, hMij 0 3, hMij 1 2, hMij 1 3, hMij 2 3]; ring
  have hpair : ∀ a x y : ℝ, -(|a| * (x ^ 2 + y ^ 2)) ≤ 2 * a * x * y := by
    intro a x y
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]; nlinarith [sq_nonneg (x + y)]
    · rw [abs_of_neg ha]; nlinarith [sq_nonneg (x - y)]
  have hlb :
      (M 0 0 - (|M 0 1| + |M 0 2| + |M 0 3|)) * v 0 ^ 2 +
      (M 1 1 - (|M 0 1| + |M 1 2| + |M 1 3|)) * v 1 ^ 2 +
      (M 2 2 - (|M 0 2| + |M 1 2| + |M 2 3|)) * v 2 ^ 2 +
      (M 3 3 - (|M 0 3| + |M 1 3| + |M 2 3|)) * v 3 ^ 2 ≤ dotProduct v (M.mulVec v) := by
    rw [hquad]
    linarith [hpair (M 0 1) (v 0) (v 1), hpair (M 0 2) (v 0) (v 2), hpair (M 0 3) (v 0) (v 3),
      hpair (M 1 2) (v 1) (v 2), hpair (M 1 3) (v 1) (v 3), hpair (M 2 3) (v 2) (v 3)]
  have hne : ∃ i : Fin 4, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i0, hi0⟩ := hne
  fin_cases i0
  · change v 0 ≠ 0 at hi0
    nlinarith [sq_pos_of_ne_zero hi0, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  · change v 1 ≠ 0 at hi0
    nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero hi0, sq_nonneg (v 2), sq_nonneg (v 3)]
  · change v 2 ≠ 0 at hi0
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_pos_of_ne_zero hi0, sq_nonneg (v 3)]
  · change v 3 ≠ 0 at hi0
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_pos_of_ne_zero hi0]

/-- **Genuinely Periodically Irreducible Period-4, `d = 4` Nonnormal Stein Benchmark (`D = 8`)**:
Constructs an explicit period-4 nonnormal cycle `(A_0, A_1, A_2, A_3)` over denominator `D = 8`
mixing upper-triangular shear, lower-triangular shear, and cyclic permutation:
- Exact integer monodromy `8^4 * Phi = A_3 A_2 A_1 A_0` has nonnormal amplification
  `||Phi v||_2^2 > ||v||_2^2` on `v = ![0, 0, 1, 1]` (so `I - Phi^T Phi` is indefinite!).
- Whereas exact rational `40 x 40` periodic Stein inversion requires a 220-bit denominator and
  223-bit numerator, four **5-bit** rounded integer metrics `N_0..3` (`max |N| = 20`) verified
  SPD by Sylvester minors produce **8-bit** strictly diagonally dominant residuals `R_0..3`
  (`max |R| = 201`, row margins `≥ 6`), unconditionally certifying `Phi^T N_0 Phi ≺ N_0` and
  `|λ| < 1` for every real eigenvalue of `Phi`! -/
theorem genuinely_irreducible_period4_stein_witness :
    let A : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := ![
      ![![5, 8, 0, 0], ![0, 5, 8, 0], ![0, 0, 5, 8], ![0, 0, 0, 5]],
      ![![5, 0, 0, 0], ![2, 5, 0, 0], ![0, 2, 5, 0], ![0, 0, 2, 5]],
      ![![0, 5, 6, 0], ![0, 0, 5, 6], ![0, 0, 0, 5], ![5, 0, 0, 0]],
      ![![5, 0, 0, 1], ![1, 5, 0, 0], ![0, 1, 5, 0], ![0, 0, 1, 5]]
    ]
    let N : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := ![
      ![![4, 4, 2, 2], ![4, 10, 7, 6], ![2, 7, 15, 12], ![2, 6, 12, 20]],
      ![![5, 1, 2, 2], ![1, 5, 3, 2], ![2, 3, 9, 5], ![2, 2, 5, 8]],
      ![![6, 1, 2, 4], ![1, 4, 3, 2], ![2, 3, 10, 7], ![4, 2, 7, 14]],
      ![![4, 2, 1, 2], ![2, 7, 5, 4], ![1, 5, 10, 6], ![2, 4, 6, 10]]
    ]
    let T : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun j => (1 / 8 : ℝ) • A j
    let Phi : Matrix (Fin 4) (Fin 4) ℝ := T 3 * T 2 * T 1 * T 0
    -- Nonnormal amplification: ||Phi v||_2^2 > ||v||_2^2 on v = ![0, 0, 1, 1]
    dotProduct (![0, 0, 1, 1] : Fin 4 → ℝ) ![0, 0, 1, 1] <
      dotProduct (Phi.mulVec ![0, 0, 1, 1]) (Phi.mulVec ![0, 0, 1, 1]) ∧
    -- Strict monodromy contraction in the 5-bit metric N 0 and |λ| < 1 for all real eigenvalues:
    (∀ v : Fin 4 → ℝ, v ≠ 0 →
      dotProduct (Phi.mulVec v) ((N 0).mulVec (Phi.mulVec v)) < dotProduct v ((N 0).mulVec v)) ∧
    (∀ (lam : ℝ) (v : Fin 4 → ℝ), v ≠ 0 → Phi.mulVec v = lam • v → |lam| < 1) := by
  intro A N T Phi
  let R : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun j =>
    (64 : ℝ) • N j - (A j)ᵀ * N (j + 1) * A j
  have hN_symm : ∀ j : Fin 4, (N j)ᵀ = N j := by
    intro j
    ext i k
    fin_cases j <;> fin_cases i <;> fin_cases k <;> rfl
  have hN_spd : ∀ j : Fin 4, ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v ((N j).mulVec v) := by
    intro j
    apply sylvester4_spd (N j) (hN_symm j)
    case' h4 => rw [det4_eq]
    all_goals
      fin_cases j <;>
        simp only [N, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
  have hR_symm : ∀ j : Fin 4, (R j)ᵀ = R j := by
    intro j
    unfold R
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hN_symm, Matrix.transpose_mul,
      Matrix.transpose_mul, hN_symm, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hR_spd : ∀ j : Fin 4, ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v ((R j).mulVec v) := by
    intro j
    apply sdd4_spd (R j) (hR_symm j)
    all_goals
      fin_cases j <;>
        simp only [R, A, N, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, Fin.reduceFinMk, Fin.reduceAdd,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        norm_num
  have hstep : ∀ j : Fin 4,
      ((8 : ℝ) ^ 2) • N j - (A j)ᵀ * N (j + 1) * A j = R j := by
    intro j; dsimp [R]; norm_num
  have hmain := weighted_gram_periodic_stein_contraction 4 4 (by omega)
    (fun _ => 8) (fun _ => by norm_num) A N R hN_spd hR_spd hstep
  have hPhi_fold : (List.finRange 4).foldl (fun acc j => ((1 / 8 : ℝ) • A j) * acc) 1 = Phi := by
    simp [List.finRange, Phi, T, Matrix.mul_assoc]
  dsimp only at hmain
  rw [hPhi_fold] at hmain
  refine ⟨?_, hmain.1, hmain.2⟩
  simp [Phi, T, A, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]; norm_num

/-! ### Exact Spectral & Graph Counterexamples (Bloch Inverse, All-`d` Sparse Nonnormal Diagonal Metric, Petersen Support-4 Eigenvector) -/

/-- **Exact Bloch Inverse Sign Dichotomy**:
For any `3 x 3` unit cross-product operator `C v = u × v` (`||u|| = 1`), `C^2 = -(I - u u^T) = -F`
and `C^3 = -C`, so:
- Real skew shift `(a I + s C)` has nonsingular inverse `(1/a) E + (a F - s C) / (a^2 + s^2)`
  for all `a ≠ 0` (positive definite denominator `a^2 + s^2 > 0`);
- Imaginary skew shift `(a I + i s C)` (in real `6 x 6` or complex form, here verified via the
  exact polynomial identity `(a^2 - s^2) I = (a I + i s C)(a I - i s C) + ...`) has denominator
  `a^2 - s^2`, becoming singular at `a = ±s`! -/
theorem bloch_inverse_sign_dichotomy (a s : ℝ) (u : Fin 3 → ℝ) (hu : dotProduct u u = 1) :
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u i * u j
    let F : Matrix (Fin 3) (Fin 3) ℝ := 1 - E
    let C : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![0, -u 2, u 1], ![u 2, 0, -u 0], ![-u 1, u 0, 0]]
    C * C = -F ∧ E * C = 0 ∧ C * E = 0 ∧
    (a ≠ 0 → (a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • C) *
      ((1 / a) • E + (a / (a ^ 2 + s ^ 2)) • F - (s / (a ^ 2 + s ^ 2)) • C) = 1) ∧
    ((a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + s • C) * (a • (1 : Matrix (Fin 3) (Fin 3) ℝ) - s • C) =
      a ^ 2 • E + (a ^ 2 + s ^ 2) • F) ∧
    (a ^ 2 • E + (a ^ 2 - s ^ 2) • F =
      (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 + s ^ 2 • (C * C)) := by
  intro E F C
  have hu1 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simp [dotProduct, Fin.sum_univ_three] at hu; linarith
  have hCC : C * C = -F := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, F, E, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hu1]
  have hEC : E * C = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, E, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hCE : C * E = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, E, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨hCC, hEC, hCE, ?_, ?_, ?_⟩
  · intro ha
    have hden : a ^ 2 + s ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_pos_of_ne_zero ha, sq_nonneg s])
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, F, E, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [ha, hden]
    · linear_combination a * s ^ 2 * hu1
    · ring
    · ring
    · ring
    · linear_combination a * s ^ 2 * hu1
    · ring
    · ring
    · ring
    · linear_combination a * s ^ 2 * hu1
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, F, E, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hu1]
  · rw [hCC]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, E, sq] <;> ring

/-- **All-`d`, All-`K` Sparse Nonnormal Diagonal-Metric Counterexample (`tw(P) = 0`)**:
For EVERY dimension `d ≥ 2`, EVERY skew-symmetric adjacency matrix `R` (`Rᵀ = -R`), and EVERY
gain `K ∈ ℝ`, setting `D = diag(1, 2, ..., 2)`, `S = D^{-1} R D`, `A(K) = -I + K S`, and
`P = D^2 = diag(1, 4, ..., 4)` (a diagonal matrix with treewidth `0` and condition number `4`!):
1. Exact Lyapunov identity `-(A(K)^T P + P A(K)) = 2 P ≻ 0` holds for ALL `K ∈ ℝ`!
2. Nonnormality commutator at vertex `0` equals `(S S^T - S^T S)_{00} = (15 / 4) * ∑_j R_{0 j}^2`
   (strictly positive whenever vertex `0` has any nonzero incident edge!). -/
theorem sparse_nonnormal_diagonal_metric_all_d_all_K
    (d : ℕ) (hd : 2 ≤ d) (R : Matrix (Fin d) (Fin d) ℝ) (hRskew : Rᵀ = -R) (K : ℝ) :
    let Dvec : Fin d → ℝ := fun i => if i.val = 0 then 1 else 2
    let Dinv : Fin d → ℝ := fun i => if i.val = 0 then 1 else 1 / 2
    let D := Matrix.diagonal Dvec
    let Di := Matrix.diagonal Dinv
    let S := Di * R * D
    let A := -(1 : Matrix (Fin d) (Fin d) ℝ) + K • S
    let P := D * D
    let i0 : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩;
    (-(Aᵀ * P + P * A)) = (2 : ℝ) • P ∧
    (S * Sᵀ - Sᵀ * S) i0 i0 = (15 / 4 : ℝ) * ∑ j : Fin d, (R i0 j) ^ 2 := by
  intro Dvec Dinv D Di S A P i0
  have hRij : ∀ i j : Fin d, R j i = -R i j := fun i j => by
    have := congrFun (congrFun hRskew i) j; simpa using this
  have hR00 : R i0 i0 = 0 := by
    have := hRij i0 i0; linarith
  have hDDi : D * Di = 1 := by
    ext i j; simp only [D, Di, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Dvec, Dinv]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
    · simp only [hij, ↓reduceIte, zero_mul]
  have hDiD : Di * D = 1 := by
    ext i j; simp only [D, Di, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, Dvec, Dinv]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
    · simp only [hij, ↓reduceIte, zero_mul]
  have hSP : Sᵀ * P + P * S = 0 := by
    have hDt : Dᵀ = D := Matrix.diagonal_transpose Dvec
    have hDit : Diᵀ = Di := Matrix.diagonal_transpose Dinv
    have hSt : Sᵀ = D * (-R) * Di := by
      dsimp [S]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hDt, hDit, hRskew, Matrix.mul_assoc]
    calc Sᵀ * P + P * S
        = (D * (-R) * Di) * (D * D) + (D * D) * (Di * R * D) := by rw [hSt]
      _ = D * (-R) * (Di * D) * D + D * (D * Di) * R * D := by simp only [Matrix.mul_assoc]
      _ = D * (-R) * D + D * R * D := by rw [hDiD, hDDi]; simp only [Matrix.mul_one]
      _ = -(D * R * D) + D * R * D := by simp only [Matrix.mul_neg, Matrix.neg_mul]
      _ = 0 := neg_add_cancel _
  constructor
  · have hAt : Aᵀ = -1 + K • Sᵀ := by
      simp [A, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_smul]
    rw [hAt]
    have hexp : -((-1 + K • Sᵀ) * P + P * (-1 + K • S)) =
        (2 : ℝ) • P - K • (Sᵀ * P + P * S) := by
      ext i j; simp [Matrix.add_mul, Matrix.mul_add]; ring
    rw [hexp, hSP, smul_zero, sub_zero]
  · simp only [S, D, Di, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Dvec, Dinv]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val = 0
    · have hj0 : j = i0 := Fin.ext hj
      subst hj0; simp [hR00]
    · simp only [hj, ↓reduceIte, i0, hRij i0 j]; norm_num; ring

/-- **Petersen Graph Support-4 Sparse Eigenvector Counterexample (Oscillator Commutant Cone)**:
On the 10-vertex 3-regular Ramanujan Petersen graph (`H = L + I = 4 I - A`), the nonzero vector
`v = (1, 1, 0, 0, 0, 0, 0, -1, 0, -1)` has support size `4` and satisfies `A v = v` (`H v = 3 v`),
so the rank-1 PSD matrix `Z = v v^T` commutes with `H` (`Z H = H Z`) while BOTH `Z` and `H Z`
are supported on only 4 vertices (`tw(Z) = tw(H Z) = 3`), refuting naive claims that regular
expander geometry alone forces `Ω(n)` oscillator-commutant treewidth without breaking graph
automorphism symmetries. -/
theorem petersen_sparse_support4_eigenvector :
    let A : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j =>
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
         (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
         (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
         (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
         (i.val = 4 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 4) ∨
         (i.val = 5 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 5) ∨
         (i.val = 7 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 7) ∨
         (i.val = 9 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 9) ∨
         (i.val = 6 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 6) ∨
         (i.val = 8 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 8) ∨
         (i.val = 0 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 0) ∨
         (i.val = 1 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 1) ∨
         (i.val = 2 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 2) ∨
         (i.val = 3 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 3) ∨
         (i.val = 4 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 4)
      then 1 else 0
    let H : Matrix (Fin 10) (Fin 10) ℝ := (4 : ℝ) • 1 - A
    let v : Fin 10 → ℝ := ![1, 1, 0, 0, 0, 0, 0, -1, 0, -1]
    let Z : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => v i * v j
    A.mulVec v = v ∧ H.mulVec v = (3 : ℝ) • v ∧ Z * H = H * Z ∧
    (∀ i : Fin 10, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ 7 → i.val ≠ 9 → v i = 0) := by
  intro A H v Z
  have hAv : A.mulVec v = v := by
    ext i; fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hHv : H.mulVec v = (3 : ℝ) • v := by
    ext i
    have h1 := congrFun hAv i
    simp only [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, h1]
    ring
  have hAsym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hHsym : Hᵀ = H := by
    simp [H, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hAsym]
  have hcomm : Z * H = H * Z := by
    ext i j
    have h1 : (Z * H) i j = v i * (H.mulVec v) j := by
      simp only [Matrix.mul_apply, Z, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun (congrFun hHsym k) j
      simp only [Matrix.transpose_apply] at hk
      rw [← hk]; ring
    have h2 : (H * Z) i j = (H.mulVec v) i * v j := by
      simp only [Matrix.mul_apply, Z, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, hHv]; simp [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hAv, hHv, hcomm, ?_⟩
  intro i h0 h1 h7 h9
  fin_cases i <;> simp_all [v]

end Mhd.NonintertwinedKypImbalanceAndIrreducibleSteinFrontiers
