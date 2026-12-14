import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Streamed Schur Comparison Envelopes,
   Accretive Scalar Contraction, Diagonal Subspace Rescaling No-Free-Lunch Theorem,
   Skew-Coupled Conservatism Gap, and Neumann Tail & Crossover Arithmetic)**
   - `schur_comparison_envelope_and_sylvester`
   - `accretive_scalar_contraction`
   - `schur_diagonal_rescaling_no_free_lunch`
   - `skew_coupled_schur_conservatism_gap`
   - `neumann_tail_and_crossover_arithmetic`

2. **Section 2 (& High-Block KYP Completed Square & Tri-Optimum Theorem,
   Cross-Block Coupling Undecidability, Finite-Horizon Riccati Completed Square, and Exact
   All-Period `M >= 1` Nilpotent Diagonal-Lyapunov Dichotomy)**
   - `high_gram_factorization_and_coupling_witness`
   - `high_kyp_gram_tri_optimum_theorem`
   - `high_kyp_counterexample_cp_fails_where_ciso_and_cd_succeed`
   - `riccati_step_completed_square_identity`
   - `nilpotent_all_period_diagonal_lyapunov_dichotomy`

3. **Section 3 (& Continuum Shear Scalar Radii-Polynomial Inequalities &
   Reflection Conjugation, Enclosure-Aware Discrete Collapse Envelope, Fundamental Beltrami
   Conditional `sin(pi/8)` Norm Lower Bound, Pontryagin Neutrality & Orthogonality, Single-Mode
   Beltrami Purely-Imaginary Eigenvalue Obstruction, and Formal Weyl Cutoff Polynomial Moments &
   Lattice Negative-Index Counts)**
   - `scalar_radii_polynomial_inequalities_and_symmetry`
   - `enclosure_aware_discrete_collapse_envelope`
   - `beltrami_fundamental_conditional_norm_floor`
   - `pontryagin_neutrality_and_orthogonality`
   - `single_mode_beltrami_no_off_axis_eigenvalue`
   - `latticeBox3Triples_filter_length_eq`
   - `weyl_cutoff_formal_moments_and_lattice_index_counts`
-/

namespace Mhd
namespace HallSpectralKypFrontiers

/-! ## Section 1: & (Schur Envelopes & Separator Bounds) -/

/-- block-elimination norm majorant and rational `2 x 2` Sylvester certification for the
streamed coarse/fine Schur comparison envelope `T = [[g, g b d], [d c g, d + d^2 c g b]]`:
1. From the block-elimination norm inequalities `xH ≤ d (fH + c xL)` and `xL ≤ g (fL + b d fH)`
   with nonnegative norms and envelope bounds, `x` is bounded componentwise by `T f`.
2. If `I - sigma^2 * T^T * T > 0` by its two leading principal minors `p > 0` and `det > 0`,
   then `sigma^2 * (xL^2 + xH^2) ≤ sigma^2 * ((T f)_1^2 + (T f)_2^2) ≤ fL^2 + fH^2`.
3. Exact demonstration matrix `A = [[129/64, 1/8], [1/8, 1]]` (`alpha = 1, e = f = 1/8,
   w = 1/2, delta = rho = 0 => g = 1/2, d = 1`) certifies `sigma = 9/10` with exact rational
   minors `p0 = 20335/25600 > 0` and `det0 = 5426839/40960000 > 0`. -/
theorem schur_comparison_envelope_and_sylvester
    (g b c d sigma xL xH fL fH : ℝ)
    (hg : 0 ≤ g) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hxL0 : 0 ≤ xL) (hxH0 : 0 ≤ xH) (hfL0 : 0 ≤ fL) (hfH0 : 0 ≤ fH)
    (hxH : xH ≤ d * (fH + c * xL))
    (hxL : xL ≤ g * (fL + b * d * fH))
    (hp : 0 < 1 - sigma ^ 2 * (g ^ 2 + (d * c * g) ^ 2))
    (hdet : 0 < (1 - sigma ^ 2 * (g ^ 2 + (d * c * g) ^ 2)) *
        (1 - sigma ^ 2 * ((g * b * d) ^ 2 + (d + d ^ 2 * c * g * b) ^ 2)) -
        (-sigma ^ 2 * (g * (g * b * d) + (d * c * g) * (d + d ^ 2 * c * g * b))) ^ 2) :
    let t11 : ℝ := g
    let t12 : ℝ := g * b * d
    let t21 : ℝ := d * c * g
    let t22 : ℝ := d + d ^ 2 * c * g * b
    (xL ≤ t11 * fL + t12 * fH) ∧
    (xH ≤ t21 * fL + t22 * fH) ∧
    (sigma ^ 2 * (xL ^ 2 + xH ^ 2) ≤ fL ^ 2 + fH ^ 2) ∧
    (let g0 : ℝ := 1 / 2
     let b0 : ℝ := 1 / 8
     let c0 : ℝ := 1 / 8
     let d0 : ℝ := 1
     let a11 : ℝ := g0
     let a12 : ℝ := g0 * b0 * d0
     let a21 : ℝ := d0 * c0 * g0
     let a22 : ℝ := d0 + d0 ^ 2 * c0 * g0 * b0
     let s0 : ℝ := 9 / 10
     let p0 : ℝ := 1 - s0 ^ 2 * (a11 ^ 2 + a21 ^ 2)
     let z0 : ℝ := -s0 ^ 2 * (a11 * a12 + a21 * a22)
     let q0 : ℝ := 1 - s0 ^ 2 * (a12 ^ 2 + a22 ^ 2)
     a11 = 1 / 2 ∧ a12 = 1 / 16 ∧ a21 = 1 / 16 ∧ a22 = 129 / 128 ∧
     p0 = 20335 / 25600 ∧ p0 * q0 - z0 ^ 2 = 5426839 / 40960000 ∧
     0 < p0 ∧ 0 < p0 * q0 - z0 ^ 2) := by
  set t11 := g
  set t12 := g * b * d
  set t21 := d * c * g
  set t22 := d + d ^ 2 * c * g * b
  have hL_maj : xL ≤ t11 * fL + t12 * fH := by
    dsimp [t11, t12]
    linarith
  have hH_maj : xH ≤ t21 * fL + t22 * fH := by
    have hdc : 0 ≤ d * c := mul_nonneg hd hc
    have hmul : d * c * xL ≤ d * c * (g * (fL + b * d * fH)) :=
      mul_le_mul_of_nonneg_left hxL hdc
    dsimp [t21, t22]
    linarith
  refine ⟨hL_maj, hH_maj, ?_, by norm_num⟩
  set p := 1 - sigma ^ 2 * (t11 ^ 2 + t21 ^ 2)
  set z := -sigma ^ 2 * (t11 * t12 + t21 * t22)
  set q := 1 - sigma ^ 2 * (t12 ^ 2 + t22 ^ 2)
  have hquad : fL ^ 2 + fH ^ 2 -
      sigma ^ 2 * ((t11 * fL + t12 * fH) ^ 2 + (t21 * fL + t22 * fH) ^ 2) =
      p * fL ^ 2 + 2 * z * fL * fH + q * fH ^ 2 := by
    dsimp [p, z, q]
    ring
  have hcomp : p * (p * fL ^ 2 + 2 * z * fL * fH + q * fH ^ 2) =
      (p * fL + z * fH) ^ 2 + (p * q - z ^ 2) * fH ^ 2 := by
    ring
  have hnn : 0 ≤ p * (p * fL ^ 2 + 2 * z * fL * fH + q * fH ^ 2) := by
    rw [hcomp]
    have h1 : 0 ≤ (p * fL + z * fH) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (p * q - z ^ 2) * fH ^ 2 := mul_nonneg (le_of_lt hdet) (sq_nonneg _)
    linarith
  have hdiff_nn : 0 ≤ p * fL ^ 2 + 2 * z * fL * fH + q * fH ^ 2 :=
    nonneg_of_mul_nonneg_right hnn hp
  have hsylv : sigma ^ 2 * ((t11 * fL + t12 * fH) ^ 2 + (t21 * fL + t22 * fH) ^ 2) ≤
      fL ^ 2 + fH ^ 2 := by
    linarith
  have hsqL : xL ^ 2 ≤ (t11 * fL + t12 * fH) ^ 2 := by
    have ht1 : 0 ≤ t11 * fL + t12 * fH := by positivity
    nlinarith
  have hsqH : xH ^ 2 ≤ (t21 * fL + t22 * fH) ^ 2 := by
    have ht2 : 0 ≤ t21 * fL + t22 * fH := by positivity
    nlinarith
  have hsum_le : xL ^ 2 + xH ^ 2 ≤ (t11 * fL + t12 * fH) ^ 2 + (t21 * fL + t22 * fH) ^ 2 :=
    add_le_add hsqL hsqH
  have hmono : sigma ^ 2 * (xL ^ 2 + xH ^ 2) ≤
      sigma ^ 2 * ((t11 * fL + t12 * fH) ^ 2 + (t21 * fL + t22 * fH) ^ 2) :=
    mul_le_mul_of_nonneg_left hsum_le (sq_nonneg sigma)
  exact le_trans hmono hsylv

/-- universal slow accretive scalar contraction (refuting the universal ideal
no-contraction falsifier): for ANY `alpha > 0`, `L >= alpha`, finite dimension `n`, real operator
`D : (Fin n → ℝ) → (Fin n → ℝ)`, and vector `u : Fin n → ℝ` satisfying the accretivity lower bound
`alpha * ||u||_2^2 ≤ ⟨u, D u⟩` and norm upper bound `||D u||_2^2 ≤ L^2 * ||u||_2^2` (covering any
complex accretive matrix `D ∈ ℂ^{m x m}` via the real isometry `ℂ^m ≅ ℝ^{2 m}`), choosing
`omega = alpha / L^2` gives:
1. `1 - 2 * omega * alpha + omega^2 * L^2 = 1 - alpha^2 / L^2 ∈ [0, 1)`, AND
2. The Euclidean contraction `||(I - omega D) u||_2^2 ≤ (1 - alpha^2 / L^2) * ||u||_2^2`. -/
theorem accretive_scalar_contraction
    {n : ℕ} (alpha L : ℝ) (ha : 0 < alpha) (hL : alpha ≤ L)
    (D : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ)
    (hacc : alpha * (∑ i : Fin n, (u i) ^ 2) ≤ ∑ i : Fin n, u i * D u i)
    (hnorm : (∑ i : Fin n, (D u i) ^ 2) ≤ L ^ 2 * (∑ i : Fin n, (u i) ^ 2)) :
    let omega : ℝ := alpha / L ^ 2
    (1 - 2 * omega * alpha + omega ^ 2 * L ^ 2 = 1 - alpha ^ 2 / L ^ 2) ∧
    (0 ≤ 1 - alpha ^ 2 / L ^ 2) ∧
    (1 - alpha ^ 2 / L ^ 2 < 1) ∧
    ((∑ i : Fin n, (u i - omega * D u i) ^ 2) ≤
      (1 - alpha ^ 2 / L ^ 2) * (∑ i : Fin n, (u i) ^ 2)) := by
  have hLpos : 0 < L := lt_of_lt_of_le ha hL
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hL2pos : 0 < L ^ 2 := by positivity
  have hcoeff : 1 - 2 * (alpha / L ^ 2) * alpha + (alpha / L ^ 2) ^ 2 * L ^ 2 =
      1 - alpha ^ 2 / L ^ 2 := by
    field_simp [hLne]
    ring
  refine ⟨hcoeff, ?_, ?_, ?_⟩
  · have hsq : alpha ^ 2 ≤ L ^ 2 := by nlinarith
    have hle1 : alpha ^ 2 / L ^ 2 ≤ 1 := (div_le_one hL2pos).mpr hsq
    linarith
  · have hpos : 0 < alpha ^ 2 / L ^ 2 := by positivity
    linarith
  · set omega : ℝ := alpha / L ^ 2
    have homega_nn : 0 ≤ omega := by positivity
    have hexpand :
        (∑ i : Fin n, (u i - omega * D u i) ^ 2) =
          (∑ i : Fin n, (u i) ^ 2) - 2 * omega * (∑ i : Fin n, u i * D u i) +
            omega ^ 2 * (∑ i : Fin n, (D u i) ^ 2) := by
      have hterm : ∀ i : Fin n,
          (u i - omega * D u i) ^ 2 =
            (u i) ^ 2 - 2 * omega * (u i * D u i) + omega ^ 2 * (D u i) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand, ← hcoeff]
    have h1 : 2 * omega * (alpha * ∑ i : Fin n, (u i) ^ 2) ≤
        2 * omega * (∑ i : Fin n, u i * D u i) :=
      mul_le_mul_of_nonneg_left hacc (by positivity)
    have h2 : omega ^ 2 * (∑ i : Fin n, (D u i) ^ 2) ≤
        omega ^ 2 * (L ^ 2 * ∑ i : Fin n, (u i) ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm (sq_nonneg omega)
    nlinarith

/-- Universal No-Free-Lunch Theorem for Diagonal Subspace Rescaling of Schur Comparison
Matrices (correcting the unconstrained scalar bound):
1. Under ANY positive diagonal left/right rescaling `L = diag(lL I_L, lH I_H)`,
   `R = diag(rL I_L, rH I_H)` (`A_s = L A R^{-1}`), the induced `2 x 2` Schur comparison matrix
   `T_s` transforms identically as `T_s = diag(rL, rH) * T * diag(lL^{-1}, lH^{-1})`.
2. Consequently, for EVERY `(uL, uH) : ℝ × ℝ` and EVERY valid operator-norm upper bound `Ms >= 0`
   on `T_s` (meaning `||T_s v||_2^2 <= Ms^2 ||v||_2^2` for all `v`), recovering Euclidean norm via
   `||R^{-1}||_2 * ||L||_2 * Ms = max(1/rL, 1/rH) * max(lL, lH) * Ms` satisfies
   `||T u||_2^2 <= (max(1/rL, 1/rH) * max(lL, lH) * Ms)^2 * ||u||_2^2`, so rescaling + Euclidean
   condition-number recovery can NEVER beat the sharp Euclidean bound `||T||_2`.
3. Conversely, when BOTH couplings are strictly positive (`b > 0` and `c > 0`), any similarity
   `S = diag(rho I_L, I_H)` (`rho > 0`) with `rho^2 * b = c` (i.e. `rho = sqrt(c / b)`) equalizes
   the off-diagonal entries of `T_s`: `rho * (g * b * d) = (1 / rho) * (d * c * g)`. On the
   explicit asymmetric witness `g = d = 1, b = 100, c = 1/100`, balancing `rho = 1/100` equalizes
   both off-diagonals to `1` and drops squared Frobenius norm from `100050001/10000` to `7`,
   whereas even the second-column lower bound `100^2 * ||T_bal e_2||_2^2 = 100^2 * (1^2 + 2^2) = 50000`
   on any valid squared Euclidean recovery `(kappa(S) * Ms)^2` already strictly exceeds
   `||T||_F^2 = 100050001/10000 >= ||T||_2^2`! -/
theorem schur_diagonal_rescaling_no_free_lunch
    (g d b c lL lH rL rH rho Ms uL uH : ℝ)
    (hlL : 0 < lL) (hlH : 0 < lH) (hrL : 0 < rL) (hrH : 0 < rH) (hMs : 0 ≤ Ms)
    (hTs_bound : ∀ vL vH : ℝ,
      ((rL / lL * g) * vL + (rL / lH * (g * b * d)) * vH) ^ 2 +
      ((rH / lL * (d * c * g)) * vL + (rH / lH * (d + d ^ 2 * c * g * b)) * vH) ^ 2 ≤
      Ms ^ 2 * (vL ^ 2 + vH ^ 2)) :
    let d_s : ℝ := (rH / lH) * d
    let b_s : ℝ := (lL / rH) * b
    let c_s : ℝ := (lH / rL) * c
    let g_s : ℝ := (rL / lL) * g
    let K : ℝ := max (1 / rL) (1 / rH) * max lL lH
    (g_s * b_s * d_s = (rL / lH) * (g * b * d)) ∧
    (d_s * c_s * g_s = (rH / lL) * (d * c * g)) ∧
    (d_s + d_s ^ 2 * c_s * g_s * b_s = (rH / lH) * (d + d ^ 2 * c * g * b)) ∧
    ((g * uL + (g * b * d) * uH) ^ 2 +
     ((d * c * g) * uL + (d + d ^ 2 * c * g * b) * uH) ^ 2 ≤
     (K * Ms) ^ 2 * (uL ^ 2 + uH ^ 2)) ∧
    (0 < b → 0 < c → 0 < rho → rho ^ 2 * b = c →
      rho * (g * b * d) = (1 / rho) * (d * c * g)) ∧
    ((1 : ℝ) ^ 2 + 100 ^ 2 + (1 / 100 : ℝ) ^ 2 + 2 ^ 2 = 100050001 / 10000 ∧
     ((1 / 100 : ℝ) * 100 = 1 ∧ 100 * (1 / 100 : ℝ) = 1 ∧
      (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 7 ∧ (7 : ℝ) < 100050001 / 10000) ∧
     (100050001 / 10000 : ℝ) < 100 ^ 2 * ((1 : ℝ) ^ 2 + 2 ^ 2)) := by
  have hlLne : lL ≠ 0 := ne_of_gt hlL
  have hlHne : lH ≠ 0 := ne_of_gt hlH
  have hrLne : rL ≠ 0 := ne_of_gt hrL
  have hrHne : rH ≠ 0 := ne_of_gt hrH
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · field_simp [hlLne, hlHne, hrLne, hrHne]
  · field_simp [hlLne, hlHne, hrLne, hrHne]
  · field_simp [hlLne, hlHne, hrLne, hrHne]
  · set yL := g * uL + (g * b * d) * uH
    set yH := (d * c * g) * uL + (d + d ^ 2 * c * g * b) * uH
    set vL := lL * uL
    set vH := lH * uH
    have h1 : (rL / lL * g) * vL + (rL / lH * (g * b * d)) * vH = rL * yL := by
      dsimp [yL, vL, vH]
      field_simp [hlLne, hlHne]
    have h2 : (rH / lL * (d * c * g)) * vL + (rH / lH * (d + d ^ 2 * c * g * b)) * vH =
        rH * yH := by
      dsimp [yH, vL, vH]
      field_simp [hlLne, hlHne]
    have hv := hTs_bound vL vH
    rw [h1, h2] at hv
    set invR := max (1 / rL) (1 / rH)
    set maxL := max lL lH
    have hinvR_pos : 0 < invR := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hmaxL_pos : 0 < maxL := lt_of_lt_of_le hlL (le_max_left _ _)
    have hyL : yL ^ 2 ≤ invR ^ 2 * (rL * yL) ^ 2 := by
      have hle : 1 / rL ≤ invR := le_max_left _ _
      have hmul : 1 ≤ invR * rL := by
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hrL)
        rwa [one_div_mul_cancel hrLne] at this
      have hsq : 1 ≤ (invR * rL) ^ 2 := by nlinarith
      calc
        yL ^ 2 = 1 * yL ^ 2 := by ring
        _ ≤ (invR * rL) ^ 2 * yL ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg yL)
        _ = invR ^ 2 * (rL * yL) ^ 2 := by ring
    have hyH : yH ^ 2 ≤ invR ^ 2 * (rH * yH) ^ 2 := by
      have hle : 1 / rH ≤ invR := le_max_right _ _
      have hmul : 1 ≤ invR * rH := by
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hrH)
        rwa [one_div_mul_cancel hrHne] at this
      have hsq : 1 ≤ (invR * rH) ^ 2 := by nlinarith
      calc
        yH ^ 2 = 1 * yH ^ 2 := by ring
        _ ≤ (invR * rH) ^ 2 * yH ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg yH)
        _ = invR ^ 2 * (rH * yH) ^ 2 := by ring
    have hv_bound : vL ^ 2 + vH ^ 2 ≤ maxL ^ 2 * (uL ^ 2 + uH ^ 2) := by
      have hleL : lL ≤ maxL := le_max_left _ _
      have hleH : lH ≤ maxL := le_max_right _ _
      have hsqL : lL ^ 2 ≤ maxL ^ 2 := by nlinarith
      have hsqH : lH ^ 2 ≤ maxL ^ 2 := by nlinarith
      have h1' : (lL * uL) ^ 2 ≤ maxL ^ 2 * uL ^ 2 := by
        calc
          (lL * uL) ^ 2 = lL ^ 2 * uL ^ 2 := by ring
          _ ≤ maxL ^ 2 * uL ^ 2 := mul_le_mul_of_nonneg_right hsqL (sq_nonneg uL)
      have h2' : (lH * uH) ^ 2 ≤ maxL ^ 2 * uH ^ 2 := by
        calc
          (lH * uH) ^ 2 = lH ^ 2 * uH ^ 2 := by ring
          _ ≤ maxL ^ 2 * uH ^ 2 := mul_le_mul_of_nonneg_right hsqH (sq_nonneg uH)
      dsimp [vL, vH]
      linarith
    have hstep1 : yL ^ 2 + yH ^ 2 ≤ invR ^ 2 * ((rL * yL) ^ 2 + (rH * yH) ^ 2) := by
      linarith
    have hstep2 : invR ^ 2 * ((rL * yL) ^ 2 + (rH * yH) ^ 2) ≤
        invR ^ 2 * (Ms ^ 2 * (vL ^ 2 + vH ^ 2)) :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg invR)
    have hstep3 : invR ^ 2 * (Ms ^ 2 * (vL ^ 2 + vH ^ 2)) ≤
        invR ^ 2 * (Ms ^ 2 * (maxL ^ 2 * (uL ^ 2 + uH ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_bound (sq_nonneg Ms)) (sq_nonneg invR)
    have hring : invR ^ 2 * (Ms ^ 2 * (maxL ^ 2 * (uL ^ 2 + uH ^ 2))) =
        (invR * maxL * Ms) ^ 2 * (uL ^ 2 + uH ^ 2) := by
      ring
    have _ := hMs
    linarith
  · intro _ _ hrho hbal
    have hrne : rho ≠ 0 := ne_of_gt hrho
    rw [← hbal]
    field_simp [hrne]

/-- Skew-Coupled Schur Conservatism Gap vs Accretive Cancellation on the `2 x 2`
skew-coupled family `A_skew(b) = [[1, b], [-b, 1]]` (`b > 0`):
1. The forward matrix `A_skew(b)` satisfies `||A_skew(b) u||_2^2 = (1 + b^2) ||u||_2^2`, so
   `sigma_min(A_skew(b))^2 = 1 + b^2` grows quadratically in `b` (and
   `||A_skew(b)^{-1}||_2^2 = 1 / (1 + b^2)`).
2. Yet the triangle-inequality nonnegative Schur majorant `T(b)` has
   `T22 = (1 + 2 b^2) / (1 + b^2) > 1` and `||T(b) e_2||_2^2 > 1` for EVERY `b > 0`
   (and `> 39/10` at `b = 10`, where `1 + b^2 = 101`), capping `1 / ||T(b)||_2^2 < 1` uniformly.
3. Exploiting skew cancellation (`C = -B^*`) on `A_skew(b)` replaces `+ b^2 g` by `- b^2 g`, giving
   `1 - b^2 / (1 + b^2) = 1 / (1 + b^2) ≤ 1` and eliminating the `d^2 c g b` blowup. -/
theorem skew_coupled_schur_conservatism_gap (b uL uH : ℝ) (hb : 0 < b) :
    let g : ℝ := 1 / (1 + b ^ 2)
    let t12 : ℝ := g * b
    let t22 : ℝ := 1 + b ^ 2 * g
    ((uL + b * uH) ^ 2 + (-b * uL + uH) ^ 2 = (1 + b ^ 2) * (uL ^ 2 + uH ^ 2)) ∧
    (1 < t22) ∧
    (1 < t12 ^ 2 + t22 ^ 2) ∧
    (1 - b ^ 2 * g = 1 / (1 + b ^ 2) ∧ 1 - b ^ 2 * g ≤ 1) ∧
    ((39 / 10 : ℝ) < ((1 + 2 * (10 : ℝ) ^ 2) / (1 + 10 ^ 2)) ^ 2) := by
  have hden : 0 < 1 + b ^ 2 := by positivity
  have hne : 1 + b ^ 2 ≠ 0 := ne_of_gt hden
  refine ⟨by ring, ?_, ?_, ⟨?_, ?_⟩, by norm_num⟩
  · have hpos : 0 < b ^ 2 * (1 / (1 + b ^ 2)) := by positivity
    linarith
  · have hpos : 0 < b ^ 2 * (1 / (1 + b ^ 2)) := by positivity
    have h1 : 1 < 1 + b ^ 2 * (1 / (1 + b ^ 2)) := by linarith
    have h2 : 0 ≤ (1 / (1 + b ^ 2) * b) ^ 2 := sq_nonneg _
    nlinarith
  · field_simp [hne]
    ring
  · have hpos : 0 < b ^ 2 * (1 / (1 + b ^ 2)) := by positivity
    linarith

/-- Neumann tail-bound and finite-`n` crossover scalar arithmetic:
(The physical-space shear operator construction, Schur remainder derivation, and coplanar periodic
half-plane strip rank bound are external operator results from Section 5; this theorem
certifies the exact scalar tail evaluations and crossover equivalence.)
1. At `q = 1/4, m = 10`, the scalar geometric tail `q^(13) / (1 - q) = 1 / 50331648` is strictly
   below `2 / 10^8` and `(3 / 10^8) * (1 - q / (1 - q))`, and `31 * 15 * (1 / 1860) = 1/4`.
2. For EVERY `p > 0, R, m, n > 0`, the linear strip formula `2 * p * R * (m + 2) * n` is strictly
   less than `p * n^2` iff `n > 2 * R * (m + 2)` (`n > 24` at `R = 1, m = 10`; `n > 48` at
   `R = 2, m = 10`). -/
theorem neumann_tail_and_crossover_arithmetic
    (p R m n : ℝ) (hp : 0 < p) (hn : 0 < n) :
    ((1 / 4 : ℝ) ^ 13 / (1 - 1 / 4) = 1 / 50331648) ∧
    ((1 / 50331648 : ℝ) < 2 / 100000000) ∧
    ((1 / 50331648 : ℝ) < (3 / 100000000) * (1 - (1 / 4) / (1 - 1 / 4))) ∧
    ((31 : ℝ) * 15 * (1 / 1860) = 1 / 4) ∧
    ((2 * p * R * (m + 2) * n < p * n ^ 2) ↔ (2 * R * (m + 2) < n)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpn : 0 < p * n := mul_pos hp hn
  constructor <;> intro h <;> nlinarith

/-! ## Section 2: & (High-Block KYP Optima & Diagonal-Lyapunov Dichotomy) -/

/-- high-block completed-square Gram factorization, isotropic `2/25` margin certificate
(both Sylvester minors and full quadratic-form positivity for all `(p, d)`), and low/high
cross-coupling undecidability witness:
At `alpha = 15/34, kappa = 17/14, c = 255/196, mu = 29/196`:
1. `R_H = (1/196) [[254, -255], [-255, 289]] = T_H^T diag(29/196, 1) T_H` with
   `T_H = [[1, 0], [15/14, -17/14]]`.
2. `R_H - (2/25) I` has strictly positive leading principal minors AND satisfies the full
   isotropic quadratic bound `(2/25) (p^2 + d^2) ≤ R_H(p, d)` for every `(p, d) : ℝ × ℝ`.
3. For the reduced `2 x 2` coupled Gram `[[mu_L, -beta], [-beta, mu_H]]` with `mu_L = 1/7` and
   `mu_H = 29/196` where `beta` is measured in the SAME completed-square (`T_H`-transformed)
   coordinates as `mu_H = 29/196`: `beta = 1/7` gives `det = 1/1372 > 0` (reduced margin `1/400`
   passes), whereas `beta = 1/6` gives `det = -41/6174 < 0` (fails). -/
theorem high_gram_factorization_and_coupling_witness (p d : ℝ) :
    let alpha : ℝ := 15 / 34
    let kappa : ℝ := 17 / 14
    let c : ℝ := 255 / 196
    let mu : ℝ := 29 / 196
    ((4 * alpha * c - 1) * p ^ 2 - 2 * c * p * d + kappa ^ 2 * d ^ 2 =
      mu * p ^ 2 + ((15 / 14) * p - (17 / 14) * d) ^ 2) ∧
    (0 < (4 * alpha * c - 1 - 2 / 25)) ∧
    (0 < (4 * alpha * c - 1 - 2 / 25) * (kappa ^ 2 - 2 / 25) - c ^ 2) ∧
    ((2 / 25 : ℝ) * (p ^ 2 + d ^ 2) ≤
      (4 * alpha * c - 1) * p ^ 2 - 2 * c * p * d + kappa ^ 2 * d ^ 2) ∧
    ((1 / 7 : ℝ) * mu - (1 / 7) ^ 2 = 1 / 1372 ∧
     0 < ((1 / 7 : ℝ) - 1 / 400) * (mu - 1 / 400) - (1 / 7) ^ 2) ∧
    ((1 / 7 : ℝ) * mu - (1 / 6) ^ 2 = -41 / 6174) := by
  refine ⟨by ring, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  have hsq :
      (4 * (15 / 34 : ℝ) * (255 / 196) - 1) * p ^ 2 - 2 * (255 / 196) * p * d +
        (17 / 14) ^ 2 * d ^ 2 - (2 / 25) * (p ^ 2 + d ^ 2) =
      (2979 / 2450) * (p - (2125 / 1986) * d) ^ 2 + (7821 / 3243800) * d ^ 2 := by
    ring
  have hnn : 0 ≤ (2979 / 2450 : ℝ) * (p - (2125 / 1986) * d) ^ 2 +
      (7821 / 3243800) * d ^ 2 := by
    positivity
  linarith

/-- Universal Tri-Optimum Theorem for the Decoupled High-Block Descriptor Gram
`R_H(c, kappa) = [[4 alpha c - 1, -c], [-c, kappa^2]]`:
For EVERY `alpha > 0, kappa > 0` with positive gain margin `mu_max = 4 alpha^2 kappa^2 - 1 > 0`,
define the three exact rational storage weights:
- `c_d = 1 / (2 alpha)` (`d`-channel Schur optimum),
- `c_iso = 2 alpha (kappa^2 + 1) / (1 + 4 alpha^2)` (full `(p, d)` isotropic optimum),
- `c_p = 2 alpha kappa^2` (`p`-channel margin optimum),
and exact rational isotropic peak `q_* = mu_max / (1 + 4 alpha^2)`. Then:
1. Strict ordering `c_d < c_iso < c_p` and exact convex combination
   `c_iso = (4 alpha^2 c_d + c_p) / (1 + 4 alpha^2)`.
2. `c_p` uniquely maximizes `mu(c) = 4 alpha c - c^2 / kappa^2 - 1` (`mu(c_p) - mu(c) = (c - c_p)^2 / kappa^2`).
3. Over the positive-Gram feasible domain `mu(c) > 0`, `c_d` is feasible (`mu(c_d) = mu_max / (4 alpha^2 kappa^2) > 0`)
   and uniquely minimizes `(R_H^{-1})_{dd} = (4 alpha c - 1) / (kappa^2 mu(c))` with exact minimum
   `4 alpha^2 / mu_max` (attained iff `c = c_d`).
4. `c_iso` uniquely maximizes `lambda_min(R_H(c))` with exact square-root-free rational peak `q_*`:
   (a) `R_H(c_iso) - q_* I` is exact rank-1 PSD for all `(p, d)`, AND
   (b) for EVERY `c : ℝ`, `det(R_H(c) - q_* I) = -(c - c_iso)^2 ≤ 0` (strictly `< 0` for `c ≠ c_iso`)! -/
theorem high_kyp_gram_tri_optimum_theorem
    (alpha kappa c p d : ℝ)
    (ha : 0 < alpha) (hk : 0 < kappa) (hmu_max : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1) :
    let mu_max : ℝ := 4 * alpha ^ 2 * kappa ^ 2 - 1
    let c_d : ℝ := 1 / (2 * alpha)
    let c_iso : ℝ := 2 * alpha * (kappa ^ 2 + 1) / (1 + 4 * alpha ^ 2)
    let c_p : ℝ := 2 * alpha * kappa ^ 2
    let q_star : ℝ := mu_max / (1 + 4 * alpha ^ 2)
    let mu := fun x : ℝ => 4 * alpha * x - x ^ 2 / kappa ^ 2 - 1
    (c_d < c_iso ∧ c_iso < c_p) ∧
    (c_iso = (4 * alpha ^ 2 * c_d + c_p) / (1 + 4 * alpha ^ 2)) ∧
    (mu c_p - mu c = (c - c_p) ^ 2 / kappa ^ 2) ∧
    (0 < mu c_d ∧
     (0 < mu c →
       4 * alpha ^ 2 / mu_max ≤ (4 * alpha * c - 1) / (kappa ^ 2 * mu c) ∧
       ((4 * alpha * c - 1) / (kappa ^ 2 * mu c) = 4 * alpha ^ 2 / mu_max ↔ c = c_d))) ∧
    (0 < kappa ^ 2 - q_star ∧
     (4 * alpha * c_iso - 1 - q_star) * p ^ 2 - 2 * c_iso * p * d + (kappa ^ 2 - q_star) * d ^ 2 =
       (c_iso * p - (kappa ^ 2 - q_star) * d) ^ 2 / (kappa ^ 2 - q_star)) ∧
    ((4 * alpha * c - 1 - q_star) * (kappa ^ 2 - q_star) - c ^ 2 = -(c - c_iso) ^ 2) := by
  have hane : alpha ≠ 0 := ne_of_gt ha
  have hkne : kappa ≠ 0 := ne_of_gt hk
  have h14 : 0 < 1 + 4 * alpha ^ 2 := by positivity
  have h14ne : 1 + 4 * alpha ^ 2 ≠ 0 := ne_of_gt h14
  have hkq_eq : kappa ^ 2 - (4 * alpha ^ 2 * kappa ^ 2 - 1) / (1 + 4 * alpha ^ 2) =
      (kappa ^ 2 + 1) / (1 + 4 * alpha ^ 2) := by
    field_simp [h14ne]
    ring
  have hkq_pos : 0 < kappa ^ 2 - (4 * alpha ^ 2 * kappa ^ 2 - 1) / (1 + 4 * alpha ^ 2) := by
    rw [hkq_eq]
    positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨hkq_pos, ?_⟩, ?_⟩
  · have hdiff : 2 * alpha * (kappa ^ 2 + 1) / (1 + 4 * alpha ^ 2) - 1 / (2 * alpha) =
        (4 * alpha ^ 2 * kappa ^ 2 - 1) / (2 * alpha * (1 + 4 * alpha ^ 2)) := by
      field_simp [hane, h14ne]
      ring
    have hpos : 0 < (4 * alpha ^ 2 * kappa ^ 2 - 1) / (2 * alpha * (1 + 4 * alpha ^ 2)) :=
      div_pos hmu_max (by positivity)
    linarith
  · have hdiff : 2 * alpha * kappa ^ 2 - 2 * alpha * (kappa ^ 2 + 1) / (1 + 4 * alpha ^ 2) =
        2 * alpha * (4 * alpha ^ 2 * kappa ^ 2 - 1) / (1 + 4 * alpha ^ 2) := by
      field_simp [h14ne]
      ring
    have hpos : 0 < 2 * alpha * (4 * alpha ^ 2 * kappa ^ 2 - 1) / (1 + 4 * alpha ^ 2) :=
      div_pos (mul_pos (by positivity) hmu_max) h14
    linarith
  · field_simp [hane, h14ne]
    ring
  · field_simp [hkne]
    ring
  · dsimp only
    have hcd : 4 * alpha * (1 / (2 * alpha)) - (1 / (2 * alpha)) ^ 2 / kappa ^ 2 - 1 =
        (4 * alpha ^ 2 * kappa ^ 2 - 1) / (4 * alpha ^ 2 * kappa ^ 2) := by
      field_simp [hane, hkne]
      ring
    rw [hcd]
    exact div_pos hmu_max (by positivity)
  · intro hmuc
    have hden_pos : 0 < kappa ^ 2 * (4 * alpha * c - c ^ 2 / kappa ^ 2 - 1) :=
      mul_pos (by positivity) hmuc
    have hid : (4 * alpha * c - 1) * (4 * alpha ^ 2 * kappa ^ 2 - 1) -
        4 * alpha ^ 2 * (kappa ^ 2 * (4 * alpha * c - c ^ 2 / kappa ^ 2 - 1)) =
        (2 * alpha * c - 1) ^ 2 := by
      field_simp [hkne]
      ring
    constructor
    · rw [div_le_div_iff₀ hmu_max hden_pos]
      have hsq : 0 ≤ (2 * alpha * c - 1) ^ 2 := sq_nonneg _
      linarith
    · rw [div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hmu_max)]
      constructor
      · intro heq
        have hsq0 : (2 * alpha * c - 1) ^ 2 = 0 := by linarith
        have hlin0 : 2 * alpha * c - 1 = 0 := sq_eq_zero_iff.mp hsq0
        field_simp [hane]
        linarith
      · intro hc
        subst hc
        have hlin0 : 2 * alpha * (1 / (2 * alpha)) - 1 = 0 := by
          field_simp [hane]
          ring
        have hsq0 : (2 * alpha * (1 / (2 * alpha)) - 1) ^ 2 = 0 := by rw [hlin0]; ring
        linarith
  · have hk2ne : kappa ^ 2 + 1 ≠ 0 := by positivity
    rw [hkq_eq]
    field_simp [h14ne, hk2ne]
    ring
  · field_simp [h14ne]
    ring

/-- Concrete Counterexample at `(alpha, kappa) = (15/34, 17/14)`:
Using the decoupled `p`-margin optimizer `c_p = 255/196` FAILS both isotropic coupling at
`q = 41/500 = 0.082` (`det < 0`) and pure `d`-channel coupling `beta_d = 3/7` at `mu_L = 1`,
whereas `c_iso = 123675/100744` certifies isotropic margins up to `q_* = 8381/100744 > 41/500`
and `c_d = 17/15` certifies `beta_d = 3/7`! -/
theorem high_kyp_counterexample_cp_fails_where_ciso_and_cd_succeed :
    let alpha : ℝ := 15 / 34
    let kappa : ℝ := 17 / 14
    let c_d : ℝ := 17 / 15
    let c_iso : ℝ := 123675 / 100744
    let c_p : ℝ := 255 / 196
    let q_star : ℝ := 8381 / 100744
    let q_test : ℝ := 41 / 500
    let beta_d : ℝ := 3 / 7
    let mu := fun x : ℝ => 4 * alpha * x - x ^ 2 / kappa ^ 2 - 1
    (c_d = 1 / (2 * alpha) ∧
     c_iso = 2 * alpha * (kappa ^ 2 + 1) / (1 + 4 * alpha ^ 2) ∧
     c_p = 2 * alpha * kappa ^ 2 ∧
     q_star = (4 * alpha ^ 2 * kappa ^ 2 - 1) / (1 + 4 * alpha ^ 2)) ∧
    ((4 * alpha * c_p - 1 - q_test) * (kappa ^ 2 - q_test) - c_p ^ 2 < 0) ∧
    (0 < (4 * alpha * c_iso - 1 - q_test) * (kappa ^ 2 - q_test) - c_iso ^ 2) ∧
    (1 < beta_d ^ 2 * (4 * alpha * c_p - 1) / (kappa ^ 2 * mu c_p)) ∧
    (beta_d ^ 2 * (4 * alpha * c_d - 1) / (kappa ^ 2 * mu c_d) < 1) := by
  norm_num

/-- exact scalar (`1 x 1`) finite-horizon discrete Riccati step completed-square identity
(no infinite-horizon stabilizability or normality assumption needed): for any scalar step
`x' = T x + U u`, `y = C x + D u` with `R = gamma^2 - D^2 - U^2 P' > 0`, `N = T P' U + C D`, and
`P = T^2 P' + C^2 + N^2 / R + eps`:
1. For arbitrary `eps : ℝ`, the quadratic dissipation expression equals `-eps x^2 - R (u - (N / R) x)^2`.
2. Whenever `eps ≥ 0`, this yields nonpositivity `P_next x_next^2 - P x^2 + y^2 - gamma^2 u^2 ≤ 0`. -/
theorem riccati_step_completed_square_identity
    (T U C D P_next gamma eps x u : ℝ)
    (hR : 0 < gamma ^ 2 - D ^ 2 - U ^ 2 * P_next) :
    let R : ℝ := gamma ^ 2 - D ^ 2 - U ^ 2 * P_next
    let N : ℝ := T * P_next * U + C * D
    let P : ℝ := T ^ 2 * P_next + C ^ 2 + N ^ 2 / R + eps
    let x_next : ℝ := T * x + U * u
    let y : ℝ := C * x + D * u
    (P_next * x_next ^ 2 - P * x ^ 2 + y ^ 2 - gamma ^ 2 * u ^ 2 =
      -eps * x ^ 2 - R * (u - (N / R) * x) ^ 2) ∧
    (0 ≤ eps → P_next * x_next ^ 2 - P * x ^ 2 + y ^ 2 - gamma ^ 2 * u ^ 2 ≤ 0) := by
  dsimp only
  set R := gamma ^ 2 - D ^ 2 - U ^ 2 * P_next
  have hRne : R ≠ 0 := ne_of_gt hR
  have hid : P_next * (T * x + U * u) ^ 2 -
      (T ^ 2 * P_next + C ^ 2 + (T * P_next * U + C * D) ^ 2 / R + eps) * x ^ 2 +
      (C * x + D * u) ^ 2 - gamma ^ 2 * u ^ 2 =
      -eps * x ^ 2 - R * (u - (T * P_next * U + C * D) / R * x) ^ 2 := by
    field_simp [hRne]
    have hRdef : R = gamma ^ 2 - D ^ 2 - U ^ 2 * P_next := rfl
    rw [hRdef]
    ring
  refine ⟨hid, fun heps => ?_⟩
  rw [hid]
  have h1 : 0 ≤ eps * x ^ 2 := mul_nonneg heps (sq_nonneg x)
  have h2 : 0 ≤ R * (u - (T * P_next * U + C * D) / R * x) ^ 2 :=
    mul_nonneg (le_of_lt hR) (sq_nonneg _)
  linarith

/-- Exact All-Period `M >= 1` Dichotomy for Static and Periodic Diagonal Lyapunov Storage
of Arbitrary `2 x 2` Nilpotent Transitions `T = [[s, r], [-s^2 / r, -s]]` (`r ≠ 0`):
1. `T^2 = 0` identically, and the full rational metric `P = I + T^T T` always satisfies
   `P - T^T P T = I`.
2. Complete Sufficiency (`4 s^2 < 1`, i.e. `|s| < 1/2`, INCLUDING `s = 0`): a static positive
   diagonal witness `D = diag(a, b) > 0` satisfying `D - T^T D T > 0` always exists (taking
   `D = diag(1, 1 + r^2)` at `s = 0` where `D - T^T D T = I`, and `D = diag(s^2, r^2)` for
   `s ≠ 0` with exact determinant `s^2 r^2 (1 - 4 s^2) > 0`).
3. All-Period Necessity (`|s| >= 1/2`, i.e. `4 s^2 >= 1`): for EVERY period `M >= 1` and EVERY
   positive diagonal sequence `D_j = diag(a_j, b_j) > 0` (`j : Fin M`), it is IMPOSSIBLE that
   every cyclic step `j -> (j + 1) mod M` satisfies `D_j - T^T D_{j+1} T > 0` (even when `T` is
   a unit-norm contraction!).
4. Twin Sharp Counterexamples:
   - Contraction `T_unit = [[1/2, 1/2], [-1/2, -1/2]]` (`||T_unit x||_2^2 <= ||x||_2^2`) fails
     diagonal storage at EVERY period `M >= 1` (`4 s^2 = 1`).
   - Huge transient `T_skew = [[1/3, 100], [-1/900, -1/3]]` (`||T_skew e_2||_2^2 > 10000`) STILL
     admits static diagonal Lyapunov storage `D = diag(1, 90000)` (`4 s^2 = 4/9 < 1`). -/
theorem nilpotent_all_period_diagonal_lyapunov_dichotomy
    (s r x1 x2 : ℝ) (hr : r ≠ 0) :
    let t11 : ℝ := s
    let t12 : ℝ := r
    let t21 : ℝ := -s ^ 2 / r
    let t22 : ℝ := -s
    let tx1 : ℝ := t11 * x1 + t12 * x2
    let tx2 : ℝ := t21 * x1 + t22 * x2
    -- 1. T^2 = 0 and P = I + T^T T satisfies x^T (P - T^T P T) x = x1^2 + x2^2.
    (t11 * tx1 + t12 * tx2 = 0 ∧ t21 * tx1 + t22 * tx2 = 0) ∧
    (((x1 ^ 2 + x2 ^ 2) + (tx1 ^ 2 + tx2 ^ 2)) -
      ((tx1 ^ 2 + tx2 ^ 2) + ((t11 * tx1 + t12 * tx2) ^ 2 + (t21 * tx1 + t22 * tx2) ^ 2)) =
      x1 ^ 2 + x2 ^ 2) ∧
    -- 2. Complete sufficiency for ALL 4 s^2 < 1 (covering both s = 0 and 0 < s^2 < 1/4).
    (4 * s ^ 2 < 1 →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        let m11 : ℝ := a - (t11 ^ 2 * a + t21 ^ 2 * b)
        let m12 : ℝ := -(t11 * t12 * a + t21 * t22 * b)
        let m22 : ℝ := b - (t12 ^ 2 * a + t22 ^ 2 * b)
        0 < m11 ∧ 0 < m11 * m22 - m12 ^ 2) ∧
    -- 3. All-period necessity: 4 s^2 >= 1 => NO M-periodic positive diagonal sequence exists.
    (1 ≤ 4 * s ^ 2 → ∀ (M : ℕ) (hM : 0 < M) (a b : Fin M → ℝ),
      (∀ j, 0 < a j ∧ 0 < b j) →
      ¬ (∀ j : Fin M,
        let jnext : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩
        let an := a jnext
        let bn := b jnext
        let d11 := a j - (t11 ^ 2 * an + t21 ^ 2 * bn)
        let d12 := -(t11 * t12 * an + t21 * t22 * bn)
        let d22 := b j - (t12 ^ 2 * an + t22 ^ 2 * bn)
        0 < d11 ∧ 0 < d11 * d22 - d12 ^ 2)) ∧
    -- 4. Twin sharp counterexamples: T_unit contraction vs T_skew giant transient.
    (((x1 / 2 + x2 / 2) ^ 2 + (-x1 / 2 - x2 / 2) ^ 2 ≤ x1 ^ 2 + x2 ^ 2) ∧
     ((100 : ℝ) ^ 2 < (100 : ℝ) ^ 2 + (-1 / 3 : ℝ) ^ 2 ∧
      4 * (1 / 3 : ℝ) ^ 2 < 1)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ⟨?_, by norm_num⟩⟩
  · field_simp [hr]; ring
  · field_simp [hr]; ring
  · have hz1 : s * (s * x1 + r * x2) + r * (-s ^ 2 / r * x1 + -s * x2) = 0 := by
      field_simp [hr]; ring
    have hz2 : -s ^ 2 / r * (s * x1 + r * x2) + -s * (-s ^ 2 / r * x1 + -s * x2) = 0 := by
      field_simp [hr]; ring
    rw [hz1, hz2]
    ring
  · intro hs4
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨1, 1 + r ^ 2, by positivity, by positivity, ?_, ?_⟩
      · norm_num
      · ring_nf; norm_num
    · have hspos : 0 < s ^ 2 := sq_pos_of_ne_zero hs0
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      refine ⟨s ^ 2, r ^ 2, hspos, hr2, ?_, ?_⟩
      · have hm11 : s ^ 2 - (s ^ 2 * s ^ 2 + (-s ^ 2 / r) ^ 2 * r ^ 2) = s ^ 2 * (1 - 2 * s ^ 2) := by
          field_simp [hr]; ring
        rw [hm11]; nlinarith
      · have hdet : (s ^ 2 - (s ^ 2 * s ^ 2 + (-s ^ 2 / r) ^ 2 * r ^ 2)) *
            (r ^ 2 - (r ^ 2 * s ^ 2 + (-s) ^ 2 * r ^ 2)) -
            (-(s * r * s ^ 2 + -s ^ 2 / r * -s * r ^ 2)) ^ 2 =
            s ^ 2 * r ^ 2 * (1 - 4 * s ^ 2) := by
          field_simp [hr]; ring
        rw [hdet]; exact mul_pos (mul_pos hspos hr2) (by linarith)
  · intro hs4 M hM a b hab hstep
    -- Each step forces a_{j+1} * b_{j+1} < a_j * b_j via AM-GM + Sylvester determinant!
    have hdec : ∀ j : Fin M,
        a ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩ * b ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩ < a j * b j := by
      intro j
      set jn : Fin M := ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩
      have ha_pos := (hab j).1
      have hb_pos := (hab j).2
      have han_pos := (hab jn).1
      have hbn_pos := (hab jn).2
      have hdet := (hstep j).2
      -- Exact determinant identity:
      -- det(D_j - T^T D_{jn} T) = a_j * b_j - (a_{jn} * r^2 + b_{jn} * s^2) * (a_j * r^2 + b_j * s^2) ...
      -- Wait: simplify exact formula directly!
      have hdet_eq :
          (a j - (s ^ 2 * a jn + (-s ^ 2 / r) ^ 2 * b jn)) *
          (b j - (r ^ 2 * a jn + (-s) ^ 2 * b jn)) -
          (-(s * r * a jn + -s ^ 2 / r * -s * b jn)) ^ 2 =
          a j * b j - (r ^ 2 * a jn + s ^ 2 * b jn) * (s ^ 2 / r ^ 2 * b j + a j) := by
        field_simp [hr]; ring
      have hprod_lt : (r ^ 2 * a jn + s ^ 2 * b jn) * (s ^ 2 / r ^ 2 * b j + a j) < a j * b j := by
        linarith
      -- Square both sides? Even cleaner: multiply by (a j * b j) > 0 and use AM-GM on squares!
      -- Wait: (r^2 a_jn + s^2 b_jn)^2 >= 4 r^2 s^2 a_jn b_jn AND
      --       (s^2/r^2 b_j + a_j)^2 >= 4 s^2/r^2 a_j b_j!
      have ham1 : 4 * r ^ 2 * s ^ 2 * (a jn * b jn) ≤ (r ^ 2 * a jn + s ^ 2 * b jn) ^ 2 := by
        have : 0 ≤ (r ^ 2 * a jn - s ^ 2 * b jn) ^ 2 := sq_nonneg _
        linarith
      have ham2 : 4 * (s ^ 2 / r ^ 2) * (a j * b j) ≤ (s ^ 2 / r ^ 2 * b j + a j) ^ 2 := by
        have : 0 ≤ (s ^ 2 / r ^ 2 * b j - a j) ^ 2 := sq_nonneg _
        linarith
      have hmul_am : (4 * r ^ 2 * s ^ 2 * (a jn * b jn)) * (4 * (s ^ 2 / r ^ 2) * (a j * b j)) ≤
          ((r ^ 2 * a jn + s ^ 2 * b jn) * (s ^ 2 / r ^ 2 * b j + a j)) ^ 2 := by
        have h1nn : 0 ≤ 4 * r ^ 2 * s ^ 2 * (a jn * b jn) := by positivity
        have h2nn : 0 ≤ (s ^ 2 / r ^ 2 * b j + a j) ^ 2 := sq_nonneg _
        calc
          (4 * r ^ 2 * s ^ 2 * (a jn * b jn)) * (4 * (s ^ 2 / r ^ 2) * (a j * b j))
              ≤ (r ^ 2 * a jn + s ^ 2 * b jn) ^ 2 * (s ^ 2 / r ^ 2 * b j + a j) ^ 2 :=
                mul_le_mul ham1 ham2 (by positivity) (sq_nonneg _)
          _ = ((r ^ 2 * a jn + s ^ 2 * b jn) * (s ^ 2 / r ^ 2 * b j + a j)) ^ 2 := by ring
      have hsimp : (4 * r ^ 2 * s ^ 2 * (a jn * b jn)) * (4 * (s ^ 2 / r ^ 2) * (a j * b j)) =
          (4 * s ^ 2) ^ 2 * (a jn * b jn) * (a j * b j) := by
        field_simp [hr]
      have hsq_lt : ((r ^ 2 * a jn + s ^ 2 * b jn) * (s ^ 2 / r ^ 2 * b j + a j)) ^ 2 <
          (a j * b j) ^ 2 := by
        have hnn : 0 ≤ (r ^ 2 * a jn + s ^ 2 * b jn) * (s ^ 2 / r ^ 2 * b j + a j) := by positivity
        nlinarith
      have hlt_ab : (4 * s ^ 2) ^ 2 * (a jn * b jn) * (a j * b j) < (a j * b j) * (a j * b j) := by
        nlinarith [hmul_am, hsimp, hsq_lt]
      have h16 : (1 : ℝ) ≤ (4 * s ^ 2) ^ 2 := by nlinarith
      have hab_pos : 0 < a j * b j := mul_pos ha_pos hb_pos
      have habn_pos : 0 < a jn * b jn := mul_pos han_pos hbn_pos
      have h16ab : a jn * b jn ≤ (4 * s ^ 2) ^ 2 * (a jn * b jn) := by
        calc
          a jn * b jn = 1 * (a jn * b jn) := by ring
          _ ≤ (4 * s ^ 2) ^ 2 * (a jn * b jn) := mul_le_mul_of_nonneg_right h16 (le_of_lt habn_pos)
      have hlt_cancel : (4 * s ^ 2) ^ 2 * (a jn * b jn) < a j * b j := by
        nlinarith
      linarith
    -- Strictly decreasing along the cycle Fin M gives an immediate contradiction via Finset.min'!
    -- Even simpler: prove by induction on k that a (k mod M) * b (k mod M) < a 0 * b 0 for 1 <= k <= M!
    have hchain : ∀ k : ℕ, 1 ≤ k →
        a ⟨k % M, Nat.mod_lt _ hM⟩ * b ⟨k % M, Nat.mod_lt _ hM⟩ <
        a ⟨0, hM⟩ * b ⟨0, hM⟩ := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm
          exact hdec ⟨0, hM⟩
        · have hm1 : 1 ≤ m := by omega
          have hprev := ih hm1
          have hstep_m := hdec ⟨m % M, Nat.mod_lt _ hM⟩
          have hmod : (m % M + 1) % M = (m + 1) % M := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hfin : (⟨(m % M + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) =
              ⟨(m + 1) % M, Nat.mod_lt _ hM⟩ := Fin.ext hmod
          rw [hfin] at hstep_m
          linarith
    have hcontra := hchain M hM
    have hMmod : (⟨M % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨0, hM⟩ := Fin.ext (Nat.mod_self M)
    rw [hMmod] at hcontra
    exact lt_irrefl _ hcontra
  · have h : (x1 ^ 2 + x2 ^ 2) - ((x1 / 2 + x2 / 2) ^ 2 + (-x1 / 2 - x2 / 2) ^ 2) =
        (x1 - x2) ^ 2 / 2 := by ring
    have hnn : 0 ≤ (x1 - x2) ^ 2 / 2 := by positivity
    linarith

/-! ## Section 3: & (Radii-Polynomial Shear, Beltrami Pontryagin Spectra) -/

/-- Explicit `2 x 2` matrix multiplication `(a11, a12, a21, a22) * (b11, b12, b21, b22)` for
exact block-conjugation identities in the baseline H3a. -/
def mat2Mul (a b : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((a.1.1 * b.1.1 + a.1.2 * b.2.1, a.1.1 * b.1.2 + a.1.2 * b.2.2),
   (a.2.1 * b.1.1 + a.2.2 * b.2.1, a.2.1 * b.1.2 + a.2.2 * b.2.2))

/-- Negate a `2 x 2` matrix entrywise. -/
def mat2Neg (a : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((-a.1.1, -a.1.2), (-a.2.1, -a.2.2))

/-- scalar radii-polynomial and `Z_far` algebraic inequalities, exact `2 x 2` matrix
reflection conjugation `S H_b S = -H_{-b}`, non-equilibrium check, and isolated singular time
`tau = 1 / lam0`:
1. Scalar self-map rearrangement: `Y_0 + (Z - 1) r + C_R r^2 < 0` implies `Y_0 + Z r + C_R r^2 < r`.
2. For both shear parameter sets (`(B0, k) = (1/2, 1)` and `(1/4, 2)` at `r = 10^{-18}`),
   verifies the exact scalar inequalities `Y_0 + (Z - 1) r + C_R r^2 < 0`, `Z + 2 C_R r < 1`,
   `C2 <= C1`, and the rational formula evaluation `Z_far < Z` used in the infinite-dimensional
   contraction proof (this declaration certifies the scalar rational inequalities only; operator-level
   tail bounding and map-level contraction remain external to this algebraic check).
3. Reflecting transverse mode `b -> -b` conjugates the exact `2 x 2` diagonal and off-diagonal
   shear blocks by `S = diag(1, -1)`: `S * D_m * S = -D_m` and `S * C(b) * S = -C(-b)`.
4. Frozen-state non-equilibrium (`B_0 ≠ 0 → k ≠ 0 → B_0 k^2 ≠ 0`) and isolated singular time
   (`lam0 ≠ 0 → (1 - tau * lam0 = 0 ↔ tau = 1 / lam0)`). -/
theorem scalar_radii_polynomial_inequalities_and_symmetry
    (Y0 Z CR rad B0 k b m l sm sl lam0 tau : ℝ) (hsm : sm ≠ 0) :
    let r : ℝ := 1 / 10 ^ 18
    let nu : ℝ := 6 / 5
    -- All-tail formula Z_far(B0, k, M=20, nu=6/5, L=1) with C = max(C1, C2)
    let z0_1 : ℝ := 22
    let d1 : ℝ := 1 - 1 / z0_1
    let C1_1 : ℝ := 1 / (2 * d1) + 1 / (2 * z0_1) + 3 / (2 * d1 * z0_1 ^ 2)
    let C2_1 : ℝ := (1 / 2) * (1 + 1 / z0_1)
    let Zfar_1 : ℝ := (2 * nu * C1_1 / z0_1) *
      (1 / ((1 / 2 : ℝ) ^ 2 * d1 ^ 4 * z0_1 ^ 2) + (1 + 1 / (d1 * z0_1)) / ((1 / 2) * d1 ^ 2))
    let z0_2 : ℝ := 44
    let d2 : ℝ := 1 - 2 / z0_2
    let C1_2 : ℝ := 1 / (2 * d2) + 2 / (2 * z0_2) + 6 / (2 * d2 * z0_2 ^ 2)
    let C2_2 : ℝ := (1 / 2) * (1 + 1 / z0_2)
    let Zfar_2 : ℝ := (2 * nu * C1_2 / z0_2) *
      (1 / ((1 / 4 : ℝ) ^ 2 * d2 ^ 4 * z0_2 ^ 2) + (1 + 1 / (d2 * z0_2)) / ((1 / 4) * d2 ^ 2))
    let S : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (0, -1))
    let Dm : (ℝ × ℝ) × (ℝ × ℝ) := ((0, B0 * m * sm), (-B0 * m * (m ^ 2 + 2) / sm, 0))
    let Cplus : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun bb =>
      ((bb * k / 2, -sl / 2), ((l ^ 2 + 2 - k ^ 2) / (2 * sm), 0))
    let Cminus : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun bb =>
      ((-bb * k / 2, -sl / 2), ((l ^ 2 + 2 - k ^ 2) / (2 * sm), 0))
    -- 1. General radii-polynomial self-map implication
    (Y0 + (Z - 1) * rad + CR * rad ^ 2 < 0 → Y0 + Z * rad + CR * rad ^ 2 < rad) ∧
    -- 2. Both compact rational closures & all-tail bounds (including C2 <= C1 and Z + 2 C_R r < 1)
    ((511 / 10 ^ 21 : ℝ) + (139 / 1000 - 1) * r + 6 * r ^ 2 < 0 ∧
     (139 / 1000 : ℝ) + 2 * 6 * r < 1 ∧
     C2_1 ≤ C1_1 ∧ Zfar_1 < 139 / 1000) ∧
    ((466 / 10 ^ 21 : ℝ) + (135 / 1000 - 1) * r + 4 * r ^ 2 < 0 ∧
     (135 / 1000 : ℝ) + 2 * 4 * r < 1 ∧
     C2_2 ≤ C1_2 ∧ Zfar_2 < 135 / 1000) ∧
    -- 3. Exact 2 x 2 matrix reflection conjugations S * D_m * S = -D_m and S * C_±(b) * S = -C_±(-b)
    (mat2Mul (mat2Mul S Dm) S = mat2Neg Dm ∧
     mat2Mul (mat2Mul S (Cplus b)) S = mat2Neg (Cplus (-b)) ∧
     mat2Mul (mat2Mul S (Cminus b)) S = mat2Neg (Cminus (-b))) ∧
    -- 4. Non-equilibrium and isolated physical singular time
    ((B0 ≠ 0 → k ≠ 0 → B0 * k ^ 2 ≠ 0) ∧
     (lam0 ≠ 0 → (1 - tau * lam0 = 0 ↔ tau = 1 / lam0))) := by
  refine ⟨?_, by norm_num, by norm_num, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hpoly; linarith
  · simp only [mat2Mul, mat2Neg, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by field_simp [hsm]; ring, by ring⟩⟩
  · simp only [mat2Mul, mat2Neg, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by field_simp [hsm]; ring, by ring⟩⟩
  · simp only [mat2Mul, mat2Neg, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by field_simp [hsm]; ring, by ring⟩⟩
  · intro hB0 hk
    exact mul_ne_zero hB0 (pow_ne_zero 2 hk)
  · intro hlam0
    constructor
    · intro h0
      have h1 : tau * lam0 = 1 := by linarith
      field_simp [hlam0]
      linarith
    · intro htau
      rw [htau]
      field_simp [hlam0]
      ring

/-- enclosure-aware discrete trial-vector collapse envelope and eigenvalue nonzero isolation:
1. Nonzero isolation under eigenvalue-coordinate norm dominance (`|lam - lam_center| ≤ r`): if
   `r < |lam_center|`, then `lam ≠ 0`.
2. Enclosure-aware discrete collapse triangle inequality: for any `tau > 0`, `lam0, lam_center,
   lam_radius` with `|lam0 - lam_center| ≤ lam_radius`, and `C_cons, h, c_w, delta_h, sigma_upper`
   with `|1 - tau * lam_center| + tau * (lam_radius + C_cons * h^2 / c_w + delta_h) ≤ sigma_upper`,
   the true continuum eigenvalue satisfies `|1 - tau * lam0| + tau * (C_cons * h^2 / c_w + delta_h)
   ≤ sigma_upper` (under the caller's commuting interpolation, stencil consistency, sample lower
   bound, and physically scaled induced-norm perturbation bound `||Delta H_h||_{h->h} ≤ delta_h`). -/
theorem enclosure_aware_discrete_collapse_envelope
    (lam0 lam_center r tau C_cons h c_w delta_h sigma_upper : ℝ)
    (htau : 0 < tau) (hball : |lam0 - lam_center| ≤ r) :
    (r < |lam_center| → lam0 ≠ 0) ∧
    (|1 - tau * lam_center| + tau * (r + C_cons * h ^ 2 / c_w + delta_h) ≤ sigma_upper →
      |1 - tau * lam0| + tau * (C_cons * h ^ 2 / c_w + delta_h) ≤ sigma_upper) := by
  constructor
  · intro hr hzero
    subst hzero
    simp only [zero_sub, abs_neg] at hball
    linarith
  · intro henv
    have hdiff : 1 - tau * lam0 = (1 - tau * lam_center) + tau * (lam_center - lam0) := by ring
    have habs_tri : |1 - tau * lam0| ≤ |1 - tau * lam_center| + |tau * (lam_center - lam0)| := by
      rw [hdiff]
      exact abs_add_le _ _
    have habs_mul : |tau * (lam_center - lam0)| = tau * |lam0 - lam_center| := by
      rw [abs_mul, abs_of_pos htau, abs_sub_comm]
    have hmul_le : tau * |lam0 - lam_center| ≤ tau * r :=
      mul_le_mul_of_nonneg_left hball (le_of_lt htau)
    linarith

/-- Fundamental Beltrami (`|kappa| = 1`) Conditional Norm Lower Bound:
For any positive real `r2` with `r2^2 = 2` (i.e. `r2 = sqrt(2)`), assuming the two scalar metric
hypotheses `hu_lo` and `hout_hi` (which on the mean-zero divergence-free space `L^2_{sigma,0}(T^3_{2 pi})`
correspond to `Q = I - C^{-1}` on `E_1^perp`, retaining the `-1` curl eigenspace where `Q = 2` and
modes with `|mu| >= sqrt(2)` where `Q >= 1 - 1 / sqrt(2)`; finite-grid realizations must separately
certify BOTH discrete metric bounds implying `q_min / q_max >= (2 - r2) / 4` AND discrete
skew-symmetry `T_h^* Q_h + Q_h T_h = 0` on the discrete subspace; continuum operator surjectivity is
not proved here):
1. Conditional Euclidean norm lower bound: `out2^2 >= (q_min / q_max) * u2^2 = ((2 - r2) / 4) * u2^2`
   for ALL `t : ℝ`.
2. Any rational `beta > 0` satisfying `2 - 4 beta^2 > 0` and `(2 - 4 beta^2)^2 > 2` (for instance
   `beta = 38/100`, whereas `39/100` fails) satisfies `beta^2 < (1 - 1 / r2) / 2 = sin^2(pi / 8)`. -/
theorem beltrami_fundamental_conditional_norm_floor
    (r2 u2 uQ TuQ out2 t beta : ℝ)
    (hr2_pos : 0 < r2) (hr2_sq : r2 ^ 2 = 2)
    (hu_lo : (1 - 1 / r2) * u2 ^ 2 ≤ uQ ^ 2)
    (hout_hi : uQ ^ 2 + t ^ 2 * TuQ ^ 2 ≤ 2 * out2 ^ 2)
    (hbeta_lin : 0 < 2 - 4 * beta ^ 2) (hbeta_sq : 2 < (2 - 4 * beta ^ 2) ^ 2) :
    ((1 - 1 / r2) / 2 * u2 ^ 2 ≤ out2 ^ 2) ∧
    (beta ^ 2 < (1 - 1 / r2) / 2) ∧
    (0 < 2 - 4 * (38 / 100 : ℝ) ^ 2 ∧ 2 < (2 - 4 * (38 / 100 : ℝ) ^ 2) ^ 2) ∧
    ((2 - 4 * (39 / 100 : ℝ) ^ 2) ^ 2 < 2) := by
  have hr2ne : r2 ≠ 0 := ne_of_gt hr2_pos
  have h1 : (1 - 1 / r2) / 2 = (2 - r2) / 4 := by
    field_simp [hr2ne]
    nlinarith [hr2_sq]
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · have hnn : 0 ≤ t ^ 2 * TuQ ^ 2 := by positivity
    linarith
  · rw [h1]
    have hlt : r2 < 2 - 4 * beta ^ 2 := by nlinarith [hr2_sq, hr2_pos, hbeta_lin, hbeta_sq]
    linarith

/-- Finite-Dimensional Pontryagin Metric Neutrality & Orthogonality:
On ANY finite-dimensional diagonal invertible metric `q : Fin n → ℝ` with `Q`-skew operator `H`
(`∑ i, q i * (H u i) * v i = - ∑ i, q i * u i * (H v i)`):
1. Any two real eigenvectors `(lam, u)` and `(mu, v)` satisfy `(lam + mu) * ⟨Q u, v⟩ = 0`.
2. In particular, every nonzero real eigenvector (`lam ≠ 0`) is `Q`-neutral (`⟨Q u, u⟩ = 0`).
3. If `Q` is strictly positive definite (`∀ i, 0 < q i`, the `N_- = 0` fundamental Beltrami case),
   then EVERY real eigenvector has `lam = 0` or `u = 0` (no nonzero real eigenvalues exist). -/
theorem pontryagin_neutrality_and_orthogonality
    {n : ℕ} (q : Fin n → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ))
    (hskew : ∀ u v, (∑ i : Fin n, q i * H u i * v i) = -(∑ i : Fin n, q i * u i * H v i))
    (lam mu : ℝ) (u v : Fin n → ℝ)
    (hu : ∀ i, H u i = lam * u i) (hv : ∀ i, H v i = mu * v i) :
    ((lam + mu) * (∑ i : Fin n, q i * u i * v i) = 0) ∧
    (lam ≠ 0 → (∑ i : Fin n, q i * u i * u i) = 0) ∧
    ((∀ i, 0 < q i) → lam ≠ 0 → ∀ i, u i = 0) := by
  have horth : (lam + mu) * (∑ i : Fin n, q i * u i * v i) = 0 := by
    have hsk := hskew u v
    have hl : (∑ i : Fin n, q i * H u i * v i) = lam * (∑ i : Fin n, q i * u i * v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu i]; ring
    have hr : (∑ i : Fin n, q i * u i * H v i) = mu * (∑ i : Fin n, q i * u i * v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv i]; ring
    rw [hl, hr] at hsk
    linarith
  have hneut : lam ≠ 0 → (∑ i : Fin n, q i * u i * u i) = 0 := by
    intro hlam
    have hsk := hskew u u
    have hl : (∑ i : Fin n, q i * H u i * u i) = lam * (∑ i : Fin n, q i * u i * u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu i]; ring
    have hr : (∑ i : Fin n, q i * u i * H u i) = lam * (∑ i : Fin n, q i * u i * u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu i]; ring
    rw [hl, hr] at hsk
    have h2 : 2 * lam * (∑ i : Fin n, q i * u i * u i) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h2l | hsum
    · exfalso; apply hlam; linarith
    · exact hsum
  refine ⟨horth, hneut, ?_⟩
  intro hqpos hlam i
  have hzero := hneut hlam
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ q j * u j * u j := by
    intro j _
    have hq := hqpos j
    have : q j * u j * u j = q j * (u j) ^ 2 := by ring
    rw [this]
    positivity
  have hterm_zero : q i * u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i (Finset.mem_univ i)
  have hsq_zero : q i * (u i) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hsq_zero with hqi | hui
  · linarith [hqpos i]
  · exact sq_eq_zero_iff.mp hui

/-- Single-Mode Rotating Beltrami Purely-Imaginary Spectrum Obstruction:
In Section 10.1, any `L^2` distributional eigenpair `(lambda, P, T)` of a single rotating
Beltrami mode satisfies the exact integral quadratic `A lambda^2 - i B lambda + C = 0` with
`A > 0`, `B : ℝ`, `C >= 0`. Writing `lambda = re + i * im`, its real and imaginary parts
`A (re^2 - im^2) + B im + C = 0` and `2 A re im - B re = 0` force `re = 0` identically! -/
theorem single_mode_beltrami_no_off_axis_eigenvalue
    (A B C re im : ℝ) (hA : 0 < A) (hC : 0 ≤ C)
    (hreal : A * (re ^ 2 - im ^ 2) + B * im + C = 0)
    (himag : 2 * A * re * im - B * re = 0) :
    re = 0 := by
  by_contra hre
  have hfactor : re * (2 * A * im - B) = 0 := by linarith
  have h2Aim : 2 * A * im - B = 0 := (mul_eq_zero.mp hfactor).resolve_left hre
  have hB : B = 2 * A * im := by linarith
  rw [hB] at hreal
  have hpos : 0 < A * re ^ 2 := mul_pos hA (sq_pos_of_ne_zero hre)
  have hnn : 0 ≤ A * im ^ 2 := mul_nonneg (le_of_lt hA) (sq_nonneg im)
  nlinarith

/-- Formal univariate polynomial over `ℚ` stored in ascending degree `[c_0, c_1, ...]`. -/
def qPolyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: qPolyAdd p q

/-- Formal polynomial multiplication over `ℚ`. -/
def qPolyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => qPolyAdd (q.map (a * ·)) (0 :: qPolyMul p q)

/-- Formal derivative helper starting from degree index `k`. -/
def qPolyDerivAux (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | a :: p => ((k : ℚ) * a) :: qPolyDerivAux (k + 1) p

/-- Formal polynomial derivative `d/dt`. -/
def qPolyDeriv : List ℚ → List ℚ
  | [] => []
  | _ :: p => qPolyDerivAux 1 p

/-- Formal primitive helper dividing term at index `k - 1` by `k >= 1`. -/
def qPolyIntAux (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (a / (k : ℚ)) :: qPolyIntAux (k + 1) p

/-- Formal polynomial antiderivative with constant term `0`. -/
def qPolyInt (p : List ℚ) : List ℚ :=
  0 :: qPolyIntAux 1 p

/-- Formal algebraic `[0, 1]` primitive evaluation `(qPolyInt p)(1) - (qPolyInt p)(0)` over `ℚ`. -/
def qPolyDefInt01 (p : List ℚ) : ℚ :=
  (qPolyInt p).sum

/-- Evaluate a `ℚ`-coefficient polynomial at `t : ℝ` via Horner's rule. -/
def qPolyEvalR : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, t => (a : ℝ) + t * qPolyEvalR p t

/-- Fundamental theorem of calculus for formal polynomials: `d/dt (∫ p) = p`. -/
lemma qPolyDerivAux_qPolyIntAux (k : ℕ) (hk : 0 < k) :
    ∀ p : List ℚ, qPolyDerivAux k (qPolyIntAux k p) = p
  | [] => rfl
  | a :: p => by
    simp only [qPolyIntAux, qPolyDerivAux, List.cons.injEq]
    have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    exact ⟨mul_div_cancel₀ a hkne, qPolyDerivAux_qPolyIntAux (k + 1) (Nat.succ_pos k) p⟩

lemma qPolyDeriv_qPolyInt (p : List ℚ) : qPolyDeriv (qPolyInt p) = p :=
  qPolyDerivAux_qPolyIntAux 1 Nat.one_pos p

/-- Integer coordinate box `[-3, 3]` covering every 3D lattice point with `|m|^2 ≤ 9`. -/
def latticeBox3 : List ℤ := [-3, -2, -1, 0, 1, 2, 3]

/-- Exact multiplicity of each squared integer coordinate `{ i^2 : i ∈ latticeBox3 }` (`(s, mult)`). -/
def latticeSqMult : List (ℕ × ℕ) :=
  [0, 1, 4, 9].map fun s => (s, (latticeBox3.filter (fun x => x.natAbs * x.natAbs == s)).length)

/-- Exact 3D integer count over `latticeBox3^3` for any squared-norm predicate `P`, computed via
3-fold multiplicity convolution over `latticeSqMult`. -/
def latticeCountByPred (P : ℕ → Bool) : ℕ :=
  (latticeSqMult.map fun ⟨a, wa⟩ =>
    (latticeSqMult.map fun ⟨b, wb⟩ =>
      (latticeSqMult.map fun ⟨c, wc⟩ =>
        if P (a + b + c) then wa * wb * wc else 0).sum).sum).sum

/-- Exact 3D integer shell count `card { m ∈ [-3, 3]^3 : |m|^2 = r2 }`. -/
def latticeShellCount (r2 : ℕ) : ℕ :=
  latticeCountByPred (fun s => decide (s = r2))

/-- Exact 3D integer Pontryagin negative-index count `card { m ∈ [-3, 3]^3 : 0 < |m|^2 < k2 }`. -/
def latticeNegIndex (k2 : ℕ) : ℕ :=
  latticeCountByPred (fun s => decide (0 < s ∧ s < k2))

/-- Explicit duplicate-free Cartesian list of all `7^3 = 343` lattice triples in `[-3, 3]^3`. -/
def latticeBox3Triples : List (ℤ × ℤ × ℤ) :=
  latticeBox3.flatMap fun i => latticeBox3.flatMap fun j => latticeBox3.map fun k => (i, j, k)

lemma list_filter_length_eq_sum_ite {α : Type*} (l : List α) (q : α → Bool) :
    (l.filter q).length = (l.map fun x => if q x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases hqx : q x <;> simp [List.filter, hqx, ih, Nat.add_comm]

lemma list_flatMap_filter_length {α β : Type*} (l : List α) (g : α → List β) (q : β → Bool) :
    ((l.flatMap g).filter q).length = (l.map fun x => ((g x).filter q).length).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

lemma list_sum_map_mul_left {α : Type*} (l : List α) (w : ℕ) (f : α → ℕ) :
    w * (l.map f).sum = (l.map fun x => w * f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp [Nat.mul_add, ih]

lemma lattice1D_sum_eq (f : ℕ → ℕ) :
    (latticeBox3.map fun x => f (x.natAbs * x.natAbs)).sum =
      (latticeSqMult.map fun ⟨s, w⟩ => w * f s).sum := by
  have hsq : latticeSqMult = [(0, 1), (1, 2), (4, 2), (9, 2)] := rfl
  rw [hsq]
  simp only [latticeBox3, List.map, List.sum_cons, List.sum_nil]
  norm_num
  ring

/-- Exact equivalence between direct 3D Cartesian enumeration over `latticeBox3Triples` (`[-3, 3]^3`)
and the fast 3-fold multiplicity convolution `latticeCountByPred`, for EVERY predicate `P`. -/
theorem latticeBox3Triples_filter_length_eq (P : ℕ → Bool) :
    (latticeBox3Triples.filter fun ⟨i, j, k⟩ =>
      P (i.natAbs * i.natAbs + j.natAbs * j.natAbs + k.natAbs * k.natAbs)).length =
      latticeCountByPred P := by
  unfold latticeBox3Triples latticeCountByPred
  rw [list_flatMap_filter_length]
  have h1 : ∀ i : ℤ,
      ((latticeBox3.flatMap fun j => latticeBox3.map fun k => (i, j, k)).filter fun ⟨i', j', k'⟩ =>
        P (i'.natAbs * i'.natAbs + j'.natAbs * j'.natAbs + k'.natAbs * k'.natAbs)).length =
      (latticeSqMult.map fun ⟨b, wb⟩ =>
        (latticeSqMult.map fun ⟨c, wc⟩ =>
          if P (i.natAbs * i.natAbs + b + c) then wb * wc else 0).sum).sum := by
    intro i
    rw [list_flatMap_filter_length]
    have h2 : ∀ j : ℤ,
        ((latticeBox3.map fun k => (i, j, k)).filter fun ⟨i', j', k'⟩ =>
          P (i'.natAbs * i'.natAbs + j'.natAbs * j'.natAbs + k'.natAbs * k'.natAbs)).length =
        (latticeSqMult.map fun ⟨c, wc⟩ =>
          if P (i.natAbs * i.natAbs + j.natAbs * j.natAbs + c) then wc else 0).sum := by
      intro j
      rw [list_filter_length_eq_sum_ite, List.map_map]
      have hcomp :
          (latticeBox3.map ((fun x : ℤ × ℤ × ℤ =>
            if P (x.1.natAbs * x.1.natAbs + x.2.1.natAbs * x.2.1.natAbs +
                  x.2.2.natAbs * x.2.2.natAbs) then 1 else 0) ∘
            fun k => (i, j, k))) =
          (latticeBox3.map fun k =>
            if P (i.natAbs * i.natAbs + j.natAbs * j.natAbs + k.natAbs * k.natAbs) then 1 else 0) :=
        rfl
      rw [hcomp, lattice1D_sum_eq (fun s => if P (i.natAbs * i.natAbs + j.natAbs * j.natAbs + s) then 1 else 0)]
      congr 1
      refine List.map_congr_left fun ⟨c, wc⟩ _ => ?_
      cases P (i.natAbs * i.natAbs + j.natAbs * j.natAbs + c) <;> simp
    simp only [h2]
    rw [lattice1D_sum_eq (fun b =>
      (latticeSqMult.map fun ⟨c, wc⟩ =>
        if P (i.natAbs * i.natAbs + b + c) then wc else 0).sum)]
    congr 1
    refine List.map_congr_left fun ⟨b, wb⟩ _ => ?_
    dsimp only
    rw [list_sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun ⟨c, wc⟩ _ => ?_
    cases P (i.natAbs * i.natAbs + b + c) <;> simp
  simp only [h1]
  rw [lattice1D_sum_eq (fun a =>
    (latticeSqMult.map fun ⟨b, wb⟩ =>
      (latticeSqMult.map fun ⟨c, wc⟩ =>
        if P (a + b + c) then wb * wc else 0).sum).sum)]
  congr 1
  refine List.map_congr_left fun ⟨a, wa⟩ _ => ?_
  dsimp only
  rw [list_sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun ⟨b, wb⟩ _ => ?_
  dsimp only
  rw [list_sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun ⟨c, wc⟩ _ => ?_
  cases P (a + b + c) <;> simp [Nat.mul_assoc]

/-- Completeness of `latticeBox3` and `latticeSqMult`: every `(i, j, k) ∈ ℤ^3` with
`i^2 + j^2 + k^2 ≤ 9` has each coordinate in `latticeBox3`, each squared coordinate in
`[0, 1, 4, 9]`, and `latticeSqMult` accounts for all `7` elements of `latticeBox3`. -/
lemma latticeBox3_complete (i j k : ℤ) (h : i * i + j * j + k * k ≤ 9) :
    i ∈ latticeBox3 ∧ j ∈ latticeBox3 ∧ k ∈ latticeBox3 ∧
    (i.natAbs * i.natAbs ∈ ([0, 1, 4, 9] : List ℕ)) ∧
    (latticeSqMult = [(0, 1), (1, 2), (4, 2), (9, 2)]) := by
  have hi2 : i * i ≤ 9 := by nlinarith
  have hj2 : j * j ≤ 9 := by nlinarith
  have hk2 : k * k ≤ 9 := by nlinarith
  have mem_of_sq : ∀ x : ℤ, x * x ≤ 9 → x ∈ latticeBox3 := by
    intro x hx
    have hlo : -3 ≤ x := by nlinarith
    have hhi : x ≤ 3 := by nlinarith
    simp only [latticeBox3, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hi_mem := mem_of_sq i hi2
  have hi_sq : i.natAbs * i.natAbs ∈ ([0, 1, 4, 9] : List ℕ) := by
    simp only [latticeBox3, List.mem_cons, List.not_mem_nil, or_false] at hi_mem
    rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hi_mem, mem_of_sq j hj2, mem_of_sq k hk2, hi_sq, rfl⟩

/-- `latticeBox3Triples` contains no duplicate lattice triples `(i, j, k)`. -/
lemma latticeBox3Triples_nodup : latticeBox3Triples.Nodup := by
  have hnod : latticeBox3.Nodup := by decide
  unfold latticeBox3Triples
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · exact hnod.map fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2
    · refine hnod.imp fun {j1 j2} hne => ?_
      intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj hEq).2).1.symm
  · refine hnod.imp fun {i1 i2} hne => ?_
    intro x hx1 hx2
    simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩
    rcases hx2 with ⟨_, _, _, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Evaluation homomorphism for formal polynomial addition over `ℚ`. -/
lemma qPolyEvalR_add (p q : List ℚ) (t : ℝ) :
    qPolyEvalR (qPolyAdd p q) t = qPolyEvalR p t + qPolyEvalR q t := by
  induction p generalizing q with
  | nil => simp [qPolyAdd, qPolyEvalR]
  | cons a ps ih =>
    cases q with
    | nil => simp [qPolyAdd, qPolyEvalR]
    | cons b qs =>
      simp only [qPolyAdd, qPolyEvalR, Rat.cast_add, ih qs]
      ring

/-- Evaluation homomorphism for scalar multiplication of a formal polynomial over `ℚ`. -/
lemma qPolyEvalR_map_mul (a : ℚ) (q : List ℚ) (t : ℝ) :
    qPolyEvalR (q.map (a * ·)) t = (a : ℝ) * qPolyEvalR q t := by
  induction q with
  | nil => simp [qPolyEvalR]
  | cons b qs ih =>
    simp only [List.map_cons, qPolyEvalR, Rat.cast_mul, ih]
    ring

/-- Evaluation homomorphism for formal polynomial multiplication over `ℚ`. -/
lemma qPolyEvalR_mul (p q : List ℚ) (t : ℝ) :
    qPolyEvalR (qPolyMul p q) t = qPolyEvalR p t * qPolyEvalR q t := by
  induction p with
  | nil => simp [qPolyMul, qPolyEvalR]
  | cons a ps ih =>
    simp only [qPolyMul, qPolyEvalR_add, qPolyEvalR_map_mul, qPolyEvalR, Rat.cast_zero, zero_add, ih]
    ring

/-- Formal Weyl Cutoff Polynomial Moments and 3D Integer Lattice Negative-Index Counts:
1. For the `C^2 ∩ H^3` cutoff polynomial `chi(t) = t^3 (1 - t)^3`, real evaluation agrees on
   `chi`, its formal derivative `chi1` (`3 t^2 (1 - t)^2 (1 - 2 t)`), and its formal second
   derivative `chi2` (`6 t (1 - t) (1 - 5 t + 5 t^2)`), `qPolyEvalR_mul` connects formal product
   to real multiplication, `qPolyDeriv (qPolyInt p) = p`, and the formal algebraic `[0, 1]`
   primitive evaluations `qPolyDefInt01` (not Mathlib Lebesgue integrals) equal
   `1 / 12012`, `78 / (5 * 12012)`, and `3432 / (5 * 12012)`.
2. Over ALL of `ℤ^3` (certified complete by `latticeBox3_complete`, duplicate-free by
   `latticeBox3Triples_nodup`, and equal to direct 3D Cartesian filtering by
   `latticeBox3Triples_filter_length_eq`), the exact shell populations for `|m|^2 = 1..9` are
   `(6, 12, 8, 6, 24, 24, 0, 12, 30)` and the exact Pontryagin negative indices are
   `N_-(1) = 0, N_-(sqrt 2) = 6, N_-(2) = 26, N_-(sqrt 5) = 32, N_-(2 sqrt 2) = 80, N_-(3) = 92`. -/
theorem weyl_cutoff_formal_moments_and_lattice_index_counts (t : ℝ) :
    let chi : List ℚ := [0, 0, 0, 1, -3, 3, -1]
    let chi1 : List ℚ := qPolyDeriv chi
    let chi2 : List ℚ := qPolyDeriv chi1
    (qPolyEvalR chi t = t ^ 3 * (1 - t) ^ 3) ∧
    (qPolyEvalR chi1 t = 3 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)) ∧
    (qPolyEvalR chi2 t = 6 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)) ∧
    (qPolyEvalR (qPolyMul chi chi) t = (t ^ 3 * (1 - t) ^ 3) ^ 2) ∧
    (qPolyDeriv (qPolyInt (qPolyMul chi chi)) = qPolyMul chi chi) ∧
    ((12012 : ℚ) * qPolyDefInt01 (qPolyMul chi chi) = 1) ∧
    ((12012 : ℚ) * qPolyDefInt01 (qPolyMul chi1 chi1) = 78 / 5) ∧
    ((12012 : ℚ) * qPolyDefInt01 (qPolyMul chi2 chi2) = 3432 / 5) ∧
    (latticeBox3.Nodup ∧
     latticeShellCount 1 = 6 ∧ latticeShellCount 2 = 12 ∧ latticeShellCount 3 = 8 ∧
     latticeShellCount 4 = 6 ∧ latticeShellCount 5 = 24 ∧ latticeShellCount 6 = 24 ∧
     latticeShellCount 7 = 0 ∧ latticeShellCount 8 = 12 ∧ latticeShellCount 9 = 30 ∧
     latticeNegIndex 1 = 0 ∧ latticeNegIndex 2 = 6 ∧ latticeNegIndex 4 = 26 ∧
     latticeNegIndex 5 = 32 ∧ latticeNegIndex 8 = 80 ∧ latticeNegIndex 9 = 92) := by
  have hchi : qPolyEvalR [0, 0, 0, 1, -3, 3, -1] t = t ^ 3 * (1 - t) ^ 3 := by
    simp only [qPolyEvalR]; norm_num; ring
  refine ⟨hchi, ?_, ?_, ?_, qPolyDeriv_qPolyInt _, ?_, ?_, ?_,
    ⟨by simp [latticeBox3], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp only [qPolyDeriv, qPolyDerivAux, qPolyEvalR]; norm_num; ring
  · simp only [qPolyDeriv, qPolyDerivAux, qPolyEvalR]; norm_num; ring
  · rw [qPolyEvalR_mul, hchi]; ring
  · norm_num [qPolyDefInt01, qPolyInt, qPolyIntAux, qPolyMul, qPolyAdd]
  · norm_num [qPolyDefInt01, qPolyInt, qPolyIntAux, qPolyMul, qPolyAdd, qPolyDeriv, qPolyDerivAux]
  · norm_num [qPolyDefInt01, qPolyInt, qPolyIntAux, qPolyMul, qPolyAdd, qPolyDeriv, qPolyDerivAux]

end HallSpectralKypFrontiers
end Mhd
