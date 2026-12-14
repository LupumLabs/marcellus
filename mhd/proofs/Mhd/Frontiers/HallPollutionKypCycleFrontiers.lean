import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Finite `N = 3` Jacobi Pure-Imaginary Root, Scalar Sign &
   Coercivity Bound, Interior Recurrence Identities, and Exact `2 x 2` Commuting-Damping
   Stability Window)**
   - `jacobi_pollution_and_commuting_damping_window`

2. **Section 2 (& Scalar Factor-Rescaling Admissibility, `4 x 4` Sparse
   Cancellation, `3 x 3` Chordal Zero-Fill vs. Sum-of-Cliques, All-Length `m` Unequal-Dissipation
   Jordan Threshold `gamma_c = a * alpha` with Exact Tridiagonal Determinant `det(H_k) = k + 1`,
   and All-`n` Two-Plane Parity-Sum Schur Bounds)**
   - `metrics_chordal_jordan_and_hall_schur`

3. **Section 3 (& Commutator-Consistent `6 x 6` Operator-Weighted KYP Strict Gain
   on `[-1/10, 1/10]`, Exact Negative-Direction Skew Breakdown at `omega = 1/8`, Unconditional
   Rank-2 Scalar Dual and Rank-1 Operator Dual Lower Bounds, and Anticommuting `diag(J, J, -J)`
   No-Gain Symmetry)**
   - `commutator_kyp_gain_and_anticommuting_no_gain`

4. **Section 4 (& Complex `2 x 2` Transformed-Correlation Identity, Strict
   Imaginary-Correlation Penalty, General `M`-Phase Hermitian Storage Cycle Product Law, Extreme
   Negative-Correlation `2 x 2` SPD Compensation for All `delta ∈ (0, 1)`, and `4 x 4`
   Moving-Support Zero-Correlation Witness)**
   - `cycle_product_law_and_negative_compensation`
-/

namespace Mhd
namespace HallPollutionKypCycleFrontiers

open scoped BigOperators Matrix

/-! ## Section 1: & (Jacobi Pollution & Commuting-Damping Stability Window) -/

/-- Indefinite Pontryagin metric `Q = diag(-1, 1, 1, 1)` on the `N = 3` (`4 x 4`) odd section. -/
def jacobiQ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Parametric `N = 3` (`4 x 4`) odd-section Jacobi Pontryagin operator
`S_3(r, b) = [[0, b, 0, 0], [-b, 0, 1, 0], [0, 1, 0, r], [0, 0, r, 0]]`. -/
def jacobiSection4 (r b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, b, 0, 0], ![-b, 0, 1, 0], ![0, 1, 0, r], ![0, 0, r, 0]]

/-- Characteristic polynomial `p_3(x) = x^2 + (r^2 + 1 - b^2) x - b^2 r^2` evaluated at
`x = -lam^2` (for `x ≥ 0`, `p_3(x) = 0` iff `± i * sqrt x` is an eigenvalue of `jacobiSection4 r b`;
for `x > 0`, this yields a nonzero pure-imaginary eigenvalue). -/
def jacobiCharPoly4 (r b x : ℝ) : ℝ :=
  x ^ 2 + (r ^ 2 + 1 - b ^ 2) * x - b ^ 2 * r ^ 2

/-- Complex `2 x 2` damped Pontryagin operator `H_nu = nu * diag(r1, r2) + i * [[a, b], [-b, d]]`. -/
def dampingOp2C (a d b r1 r2 nu : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![((nu * r1 : ℝ) : ℂ) + Complex.I * (a : ℂ), Complex.I * (b : ℂ)],
    ![-(Complex.I * (b : ℂ)), ((nu * r2 : ℝ) : ℂ) + Complex.I * (d : ℂ)]]

private lemma det_sub_jacobiSection4_complex (r b : ℝ) (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (jacobiSection4 r b).map Complex.ofReal) =
      lam ^ 4 - ((r ^ 2 + 1 - b ^ 2 : ℝ) : ℂ) * lam ^ 2 - ((b ^ 2 * r ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, jacobiSection4, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, neg_one_sq, smul_eq_mul]
  simp [Fin.succAbove]
  ring

private lemma det_sub_dampingOp2C (a d b r1 r2 nu : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C a d b r1 r2 nu) =
      (z - (((nu * r1 : ℝ) : ℂ) + Complex.I * (a : ℂ))) *
        (z - (((nu * r2 : ℝ) : ℂ) + Complex.I * (d : ℂ))) - ((b ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [dampingOp2C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    smul_eq_mul, mul_one, mul_zero, zero_sub, sub_neg_eq_add]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination (b : ℂ) ^ 2 * hI2

private lemma complex_sqrt_exists (w : ℂ) : ∃ s : ℂ, s ^ 2 = w ∧ 0 ≤ s.re := by
  by_cases hre : 0 ≤ w.re
  · by_cases him : 0 ≤ w.im
    · set R := Real.sqrt (w.re ^ 2 + w.im ^ 2)
      set u := Real.sqrt ((R + w.re) / 2)
      set v := Real.sqrt ((R - w.re) / 2)
      have hR_ge : w.re ≤ R := by
        have hsq : w.re ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by nlinarith
        calc w.re = Real.sqrt (w.re ^ 2) := (Real.sqrt_sq hre).symm
          _ ≤ Real.sqrt (w.re ^ 2 + w.im ^ 2) := Real.sqrt_le_sqrt hsq
      have hu2 : u ^ 2 = (R + w.re) / 2 := Real.sq_sqrt (by linarith)
      have hv2 : v ^ 2 = (R - w.re) / 2 := Real.sq_sqrt (by linarith)
      have hR2 : R ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
      have huv : 2 * u * v = w.im := by
        have hnonneg : 0 ≤ 2 * u * v := by positivity
        have hsq : (2 * u * v) ^ 2 = w.im ^ 2 := by
          calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
            _ = 4 * ((R + w.re) / 2) * ((R - w.re) / 2) := by rw [hu2, hv2]
            _ = R ^ 2 - w.re ^ 2 := by ring
            _ = w.im ^ 2 := by linarith
        nlinarith [sq_eq_sq₀ hnonneg him |>.mp hsq]
      refine ⟨⟨u, v⟩, ?_, Real.sqrt_nonneg _⟩
      apply Complex.ext
      · simp [sq, Complex.mul_re]; linarith
      · simp [sq, Complex.mul_im]; linarith
    · push Not at him
      set R := Real.sqrt (w.re ^ 2 + w.im ^ 2)
      set u := Real.sqrt ((R + w.re) / 2)
      set v := Real.sqrt ((R - w.re) / 2)
      have hR_ge : w.re ≤ R := by
        have hsq : w.re ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by nlinarith
        calc w.re = Real.sqrt (w.re ^ 2) := (Real.sqrt_sq hre).symm
          _ ≤ Real.sqrt (w.re ^ 2 + w.im ^ 2) := Real.sqrt_le_sqrt hsq
      have hu2 : u ^ 2 = (R + w.re) / 2 := Real.sq_sqrt (by linarith)
      have hv2 : v ^ 2 = (R - w.re) / 2 := Real.sq_sqrt (by linarith)
      have hR2 : R ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
      have huv : 2 * u * v = -w.im := by
        have hnonneg : 0 ≤ 2 * u * v := by positivity
        have hsq : (2 * u * v) ^ 2 = (-w.im) ^ 2 := by
          calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
            _ = 4 * ((R + w.re) / 2) * ((R - w.re) / 2) := by rw [hu2, hv2]
            _ = R ^ 2 - w.re ^ 2 := by ring
            _ = (-w.im) ^ 2 := by linarith
        exact (sq_eq_sq₀ hnonneg (by linarith)).mp hsq
      refine ⟨⟨u, -v⟩, ?_, Real.sqrt_nonneg _⟩
      apply Complex.ext
      · simp [sq, Complex.mul_re]; linarith
      · simp [sq, Complex.mul_im]; linarith
  · push Not at hre
    by_cases him : 0 ≤ w.im
    · set R := Real.sqrt (w.re ^ 2 + w.im ^ 2)
      set u := Real.sqrt ((R + w.re) / 2)
      set v := Real.sqrt ((R - w.re) / 2)
      have hR_ge : -w.re ≤ R := by
        have hsq : (-w.re) ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by nlinarith
        calc -w.re = Real.sqrt ((-w.re) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (w.re ^ 2 + w.im ^ 2) := Real.sqrt_le_sqrt hsq
      have hu2 : u ^ 2 = (R + w.re) / 2 := Real.sq_sqrt (by linarith)
      have hv2 : v ^ 2 = (R - w.re) / 2 := Real.sq_sqrt (by linarith)
      have hR2 : R ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
      have huv : 2 * u * v = w.im := by
        have hnonneg : 0 ≤ 2 * u * v := by positivity
        have hsq : (2 * u * v) ^ 2 = w.im ^ 2 := by
          calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
            _ = 4 * ((R + w.re) / 2) * ((R - w.re) / 2) := by rw [hu2, hv2]
            _ = R ^ 2 - w.re ^ 2 := by ring
            _ = w.im ^ 2 := by linarith
        exact (sq_eq_sq₀ hnonneg him).mp hsq
      refine ⟨⟨u, v⟩, ?_, Real.sqrt_nonneg _⟩
      apply Complex.ext
      · simp [sq, Complex.mul_re]; linarith
      · simp [sq, Complex.mul_im]; linarith
    · push Not at him
      set R := Real.sqrt (w.re ^ 2 + w.im ^ 2)
      set u := Real.sqrt ((R + w.re) / 2)
      set v := Real.sqrt ((R - w.re) / 2)
      have hR_ge : -w.re ≤ R := by
        have hsq : (-w.re) ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by nlinarith
        calc -w.re = Real.sqrt ((-w.re) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (w.re ^ 2 + w.im ^ 2) := Real.sqrt_le_sqrt hsq
      have hu2 : u ^ 2 = (R + w.re) / 2 := Real.sq_sqrt (by linarith)
      have hv2 : v ^ 2 = (R - w.re) / 2 := Real.sq_sqrt (by linarith)
      have hR2 : R ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
      have huv : 2 * u * v = -w.im := by
        have hnonneg : 0 ≤ 2 * u * v := by positivity
        have hsq : (2 * u * v) ^ 2 = (-w.im) ^ 2 := by
          calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
            _ = 4 * ((R + w.re) / 2) * ((R - w.re) / 2) := by rw [hu2, hv2]
            _ = R ^ 2 - w.re ^ 2 := by ring
            _ = (-w.im) ^ 2 := by linarith
        exact (sq_eq_sq₀ hnonneg (by linarith)).mp hsq
      refine ⟨⟨u, -v⟩, ?_, Real.sqrt_nonneg _⟩
      apply Complex.ext
      · simp [sq, Complex.mul_re]; linarith
      · simp [sq, Complex.mul_im]; linarith

private lemma damping_growing_mode_iff
    (a d b r1 r2 nu : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2) (hnu : 0 < nu) :
    (∃ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C a d b r1 r2 nu) = 0 ∧
      z.re < 0) ↔
    nu ^ 2 * r1 * r2 * (r1 + r2) ^ 2 < b ^ 2 * (r1 + r2) ^ 2 - (a - d) ^ 2 * r1 * r2 := by
  set P := nu * (r1 + r2) / 2
  set M := nu * (r1 - r2) / 2
  set D := (a - d) / 2
  set mu : ℂ := ⟨P, (a + d) / 2⟩
  set disc : ℂ := ⟨M ^ 2 - D ^ 2 + b ^ 2, 2 * M * D⟩
  have hP_pos : 0 < P := by positivity
  have hquad : ∀ z : ℂ,
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C a d b r1 r2 nu) =
        (z - mu) ^ 2 - disc := by
    intro z
    rw [det_sub_dampingOp2C]
    apply Complex.ext
    · simp only [mu, disc, P, M, D, sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_im, Complex.add_im]
      ring
    · simp only [mu, disc, P, M, D, sq, Complex.sub_re, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_im, Complex.add_im]
      ring
  have hcond_equiv :
      P ^ 2 * (P ^ 2 - disc.re) < (disc.im / 2) ^ 2 ↔
        nu ^ 2 * r1 * r2 * (r1 + r2) ^ 2 < b ^ 2 * (r1 + r2) ^ 2 - (a - d) ^ 2 * r1 * r2 := by
    have hid :
        16 * ((disc.im / 2) ^ 2 - P ^ 2 * (P ^ 2 - disc.re)) =
          4 * nu ^ 2 *
            (b ^ 2 * (r1 + r2) ^ 2 - (a - d) ^ 2 * r1 * r2 - nu ^ 2 * r1 * r2 * (r1 + r2) ^ 2) := by
      simp only [disc, P, M, D]
      ring
    have hfac_pos : 0 < 4 * nu ^ 2 := by positivity
    constructor
    · intro h
      have hpos : 0 < 4 * nu ^ 2 *
          (b ^ 2 * (r1 + r2) ^ 2 - (a - d) ^ 2 * r1 * r2 - nu ^ 2 * r1 * r2 * (r1 + r2) ^ 2) := by
        linarith
      nlinarith
    · intro h
      have hpos : 0 < 16 * ((disc.im / 2) ^ 2 - P ^ 2 * (P ^ 2 - disc.re)) := by
        rw [hid]; exact mul_pos hfac_pos (by linarith)
      linarith
  rw [← hcond_equiv]
  constructor
  · rintro ⟨z, hdet, hre⟩
    rw [hquad] at hdet
    set s := z - mu
    have hs2 : s ^ 2 = disc := sub_eq_zero.mp hdet
    have hsre_neg : s.re < -P := by
      have : s.re = z.re - P := by simp [s, mu]
      linarith
    have hP_lt_sre2 : P ^ 2 < s.re ^ 2 := by nlinarith
    have hre_eq : s.re ^ 2 - s.im ^ 2 = disc.re := by
      have := congrArg Complex.re hs2
      simpa [sq, Complex.mul_re] using this
    have him_eq : 2 * s.re * s.im = disc.im := by
      have h := congrArg Complex.im hs2
      simp only [sq, Complex.mul_im] at h
      linarith
    have him_sq : s.re ^ 2 * s.im ^ 2 = (disc.im / 2) ^ 2 := by
      calc s.re ^ 2 * s.im ^ 2 = (2 * s.re * s.im / 2) ^ 2 := by ring
        _ = (disc.im / 2) ^ 2 := by rw [him_eq]
    have h1 : s.re ^ 2 * (s.re ^ 2 - disc.re) = (disc.im / 2) ^ 2 := by
      have : s.re ^ 2 - disc.re = s.im ^ 2 := by linarith
      rw [this, him_sq]
    have hdiff : s.re ^ 2 * (s.re ^ 2 - disc.re) - P ^ 2 * (P ^ 2 - disc.re) =
        (s.re ^ 2 - P ^ 2) * (s.re ^ 2 + P ^ 2 - disc.re) := by ring
    have h2 : 0 < s.re ^ 2 + P ^ 2 - disc.re := by
      have : 0 ≤ s.re ^ 2 - disc.re := by nlinarith
      nlinarith
    nlinarith
  · intro hlt
    obtain ⟨s, hs2, hsre_nn⟩ := complex_sqrt_exists disc
    have hre_eq : s.re ^ 2 - s.im ^ 2 = disc.re := by
      have := congrArg Complex.re hs2
      simpa [sq, Complex.mul_re] using this
    have him_eq : 2 * s.re * s.im = disc.im := by
      have h := congrArg Complex.im hs2
      simp only [sq, Complex.mul_im] at h
      linarith
    have him_sq : s.re ^ 2 * (s.re ^ 2 - disc.re) = (disc.im / 2) ^ 2 := by
      have : s.re ^ 2 - disc.re = s.im ^ 2 := by linarith
      rw [this]
      calc s.re ^ 2 * s.im ^ 2 = (2 * s.re * s.im / 2) ^ 2 := by ring
        _ = (disc.im / 2) ^ 2 := by rw [him_eq]
    have hP_lt_sre : P < s.re := by
      by_contra hle
      push Not at hle
      have hsre2_le : s.re ^ 2 ≤ P ^ 2 := by nlinarith
      have hdiff : P ^ 2 * (P ^ 2 - disc.re) - s.re ^ 2 * (s.re ^ 2 - disc.re) =
          (P ^ 2 - s.re ^ 2) * (P ^ 2 + s.re ^ 2 - disc.re) := by ring
      have hpos : 0 ≤ P ^ 2 + s.re ^ 2 - disc.re := by
        have : 0 ≤ s.re ^ 2 - disc.re := by nlinarith
        nlinarith
      nlinarith
    refine ⟨mu - s, ?_, ?_⟩
    · rw [hquad]
      have : mu - s - mu = -s := by ring
      rw [this, neg_sq, hs2, sub_self]
    · simp only [Complex.sub_re, mu]
      linarith

/-- Parametric `N = 3` Jacobi Nonreal Root, Formal Limit-Circle Recurrences,
Sharp Scalar `w^{perp_Q}` Coercivity Bound, and Exact `2 x 2` Commuting-Damping Stability Window:
1. Exact `Q`-self-adjointness `(jacobiQ4 * jacobiSection4 r b)ᵀ = jacobiQ4 * jacobiSection4 r b`
   and complex characteristic determinant `lam^4 - (r^2 + 1 - b^2) lam^2 - b^2 r^2`.
2. Finite `N = 3` (`4 x 4`) pure-imaginary determinant root for ALL `r > 1` and `b > 0`:
   `1 - 1 / r^2 < m_3 = r^2 / (r^2 + 1)`, `jacobiCharPoly4 r b (b^2 m_3) < 0 < jacobiCharPoly4 r b (b^2)`,
   and existence of a pure-imaginary root `i * eta` (`b^2 m_3 < eta^2 < b^2`) of
   `jacobiSection4 r b`. (Identifying this finite root as spectral pollution of the infinite
   limit-circle Jacobi operator uses the external spectral premise that the zero-free odd-solution
   self-adjoint realization has real spectrum on `b^2 ≤ 1 - 1 / r^2`.)
3. Scalar sign criterion `(b^2 r^2 - (r^2 - 1)) / (r^2 - 1) < 0 ↔ b^2 < 1 - 1 / r^2`, sharp scalar
   coercivity bound `-x_0^2 + n_sq ≥ c_Q(r, b) * (x_0^2 + n_sq)` under
   `x_0^2 ≤ n_sq * (b^2 r^2 / (r^2 - 1))` with `c_Q(r, b) = (r^2 - 1 - b^2 r^2) / (r^2 - 1 + b^2 r^2)`
   (attained at `x_0 = b * r, n_sq = r^2 - 1`, and equal to `11 / 13` at `(2, 1/4)`), and the two
   interior recurrence identities `r^(2k) (-1/r)^k + r^(2k+1) (-1/r)^(k+1) = 0` and
   `r^(2k+1) (-1/r)^k + r^(2k+2) (-1/r)^(k+1) = 0`. Identifying the scalar expression with the
   infinite-dimensional kernel Pontryagin norm `[w, w]_Q`, constructing `w^{perp_Q}`, and checking
   boundary equations `J_e u = e_0, J_e v = 0` on `ell^2` remain external analytic context.
4. Exact `2 x 2` commuting-damping stability window directly on `dampingOp2C`:
   `H_nu` has a growing mode (`z.re < 0`) iff `nu^2 r1 r2 (r1 + r2)^2 < b^2 (r1 + r2)^2 - (a - d)^2 r1 r2`,
   together with concrete witnesses at `(a = 5, d = 0, b = 2)`: growing mode at `(r1, r2) = (1, 5)`
   and `(5, 1)` (`nu = 1/10`), and uniform stability (`z.re > 0` for all eigenvalues and ALL `nu > 0`)
   at `(r1, r2) = (1, 4)`. -/
theorem jacobi_pollution_and_commuting_damping_window
    (r b : ℝ) (hr : 1 < r) (hb : 0 < b) :
    -- (1) Q-symmetry and complex characteristic determinant of the 4 x 4 odd section:
    ((jacobiQ4 * jacobiSection4 r b)ᵀ = jacobiQ4 * jacobiSection4 r b ∧
     (∀ lam : ℂ,
       Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (jacobiSection4 r b).map Complex.ofReal) =
         lam ^ 4 - ((r ^ 2 + 1 - b ^ 2 : ℝ) : ℂ) * lam ^ 2 - ((b ^ 2 * r ^ 2 : ℝ) : ℂ))) ∧
    -- (2) Finite N = 3 pure-imaginary determinant root in (b^2 * m_3, b^2):
    (let m3 := r ^ 2 / (r ^ 2 + 1)
     1 - 1 / r ^ 2 < m3 ∧
     jacobiCharPoly4 r b (b ^ 2 * m3) = -(b ^ 4 * r ^ 2) / (r ^ 2 + 1) ^ 2 ∧
     jacobiCharPoly4 r b (b ^ 2 * m3) < 0 ∧
     jacobiCharPoly4 r b (b ^ 2) = b ^ 2 ∧
     0 < jacobiCharPoly4 r b (b ^ 2) ∧
     ∃ eta : ℝ, b ^ 2 * m3 < eta ^ 2 ∧ eta ^ 2 < b ^ 2 ∧
       Matrix.det ((Complex.I * (eta : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
         (jacobiSection4 r b).map Complex.ofReal) = 0) ∧
    -- (3) Scalar sign criterion, sharp scalar coercivity bound + exact attainment, (2, 1/4) value 11/13,
    --     and two interior recurrence cancellation identities:
    (((b ^ 2 * r ^ 2 - (r ^ 2 - 1)) / (r ^ 2 - 1) < 0 ↔ b ^ 2 < 1 - 1 / r ^ 2) ∧
     (b ^ 2 < 1 - 1 / r ^ 2 →
       let cQ := (r ^ 2 - 1 - b ^ 2 * r ^ 2) / (r ^ 2 - 1 + b ^ 2 * r ^ 2)
       0 < cQ ∧
       (∀ x0 nsq : ℝ, 0 ≤ nsq → x0 ^ 2 ≤ nsq * (b ^ 2 * r ^ 2 / (r ^ 2 - 1)) →
         cQ * (x0 ^ 2 + nsq) ≤ -x0 ^ 2 + nsq) ∧
       (0 ≤ r ^ 2 - 1 ∧ (b * r) ^ 2 = (r ^ 2 - 1) * (b ^ 2 * r ^ 2 / (r ^ 2 - 1)) ∧
         cQ * ((b * r) ^ 2 + (r ^ 2 - 1)) = -(b * r) ^ 2 + (r ^ 2 - 1))) ∧
     (((2 : ℝ) ^ 2 - 1 - (1 / 4 : ℝ) ^ 2 * 2 ^ 2) / (2 ^ 2 - 1 + (1 / 4 : ℝ) ^ 2 * 2 ^ 2) =
       11 / 13) ∧
     (∀ k : ℕ,
       r ^ (2 * k) * ((-1 / r) ^ k) + r ^ (2 * k + 1) * ((-1 / r) ^ (k + 1)) = 0 ∧
       r ^ (2 * k + 1) * ((-1 / r) ^ k) + r ^ (2 * k + 2) * ((-1 / r) ^ (k + 1)) = 0)) ∧
    -- (4) Exact 2 x 2 commuting-damping stability window iff and concrete (1, 5), (1, 4), (5, 1) witnesses:
    ((∀ a d b0 r1 r2 nu : ℝ, 0 < r1 → 0 < r2 → 0 < nu →
       ((∃ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C a d b0 r1 r2 nu) = 0 ∧
          z.re < 0) ↔
        nu ^ 2 * r1 * r2 * (r1 + r2) ^ 2 < b0 ^ 2 * (r1 + r2) ^ 2 - (a - d) ^ 2 * r1 * r2)) ∧
     (∃ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C 5 0 2 1 5 (1 / 10)) = 0 ∧
       z.re < 0) ∧
     (∃ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C 5 0 2 5 1 (1 / 10)) = 0 ∧
       z.re < 0) ∧
     (∀ nu : ℝ, 0 < nu → ∀ z : ℂ,
       Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dampingOp2C 5 0 2 1 4 nu) = 0 →
       0 < z.re)) := by
  have hr2_gt1 : 1 < r ^ 2 := by nlinarith
  have hr2_pos : 0 < r ^ 2 := by positivity
  have hr2p1_pos : 0 < r ^ 2 + 1 := by positivity
  have hr2m1_pos : 0 < r ^ 2 - 1 := by linarith
  refine ⟨⟨?_, det_sub_jacobiSection4_complex r b⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobiQ4, jacobiSection4, Matrix.mul_apply, Fin.sum_univ_four]
  · dsimp only
    have hm3_gt : 1 - 1 / r ^ 2 < r ^ 2 / (r ^ 2 + 1) := by
      have hdiff : r ^ 2 / (r ^ 2 + 1) - (1 - 1 / r ^ 2) = 1 / (r ^ 2 * (r ^ 2 + 1)) := by
        field_simp; ring
      have hpos : 0 < 1 / (r ^ 2 * (r ^ 2 + 1)) := by positivity
      linarith
    have hp_lo : jacobiCharPoly4 r b (b ^ 2 * (r ^ 2 / (r ^ 2 + 1))) =
        -(b ^ 4 * r ^ 2) / (r ^ 2 + 1) ^ 2 := by
      unfold jacobiCharPoly4; field_simp; ring
    have hp_lo_neg : jacobiCharPoly4 r b (b ^ 2 * (r ^ 2 / (r ^ 2 + 1))) < 0 := by
      rw [hp_lo, neg_div]
      have : 0 < b ^ 4 * r ^ 2 / (r ^ 2 + 1) ^ 2 := by positivity
      linarith
    have hp_hi : jacobiCharPoly4 r b (b ^ 2) = b ^ 2 := by
      unfold jacobiCharPoly4; ring
    have hp_hi_pos : 0 < jacobiCharPoly4 r b (b ^ 2) := by rw [hp_hi]; positivity
    refine ⟨hm3_gt, hp_lo, hp_lo_neg, hp_hi, hp_hi_pos, ?_⟩
    set x_lo := b ^ 2 * (r ^ 2 / (r ^ 2 + 1))
    set x_hi := b ^ 2
    have hlt_x : x_lo < x_hi := by
      have h1 : r ^ 2 / (r ^ 2 + 1) < 1 := (div_lt_one hr2p1_pos).mpr (by linarith)
      have hb2 : 0 < b ^ 2 := by positivity
      nlinarith
    have hcont : ContinuousOn (jacobiCharPoly4 r b) (Set.Icc x_lo x_hi) := by
      unfold jacobiCharPoly4; fun_prop
    have h0_mem : (0 : ℝ) ∈ Set.Icc (jacobiCharPoly4 r b x_lo) (jacobiCharPoly4 r b x_hi) :=
      ⟨hp_lo_neg.le, hp_hi_pos.le⟩
    obtain ⟨x_star, hx_mem, hx_root⟩ := intermediate_value_Icc hlt_x.le hcont h0_mem
    have hx_gt : x_lo < x_star := by
      rcases eq_or_lt_of_le hx_mem.1 with heq | hlt
      · exfalso; rw [← heq] at hx_root; linarith
      · exact hlt
    have hx_lt : x_star < x_hi := by
      rcases eq_or_lt_of_le hx_mem.2 with heq | hlt
      · exfalso; rw [heq] at hx_root; linarith
      · exact hlt
    have hx_pos : 0 < x_star := lt_trans (by positivity) hx_gt
    refine ⟨Real.sqrt x_star, ?_, ?_, ?_⟩
    · rwa [Real.sq_sqrt hx_pos.le]
    · rwa [Real.sq_sqrt hx_pos.le]
    · rw [det_sub_jacobiSection4_complex]
      set eta := Real.sqrt x_star
      have heta2 : eta ^ 2 = x_star := Real.sq_sqrt hx_pos.le
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hIeta2 : (Complex.I * (eta : ℂ)) ^ 2 = -((x_star : ℝ) : ℂ) := by
        calc (Complex.I * (eta : ℂ)) ^ 2 = Complex.I ^ 2 * ((eta ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = -((x_star : ℝ) : ℂ) := by rw [hI2, heta2]; ring
      have hIeta4 : (Complex.I * (eta : ℂ)) ^ 4 = ((x_star ^ 2 : ℝ) : ℂ) := by
        calc (Complex.I * (eta : ℂ)) ^ 4 = ((Complex.I * (eta : ℂ)) ^ 2) ^ 2 := by ring
          _ = (-((x_star : ℝ) : ℂ)) ^ 2 := by rw [hIeta2]
          _ = ((x_star ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hIeta4, hIeta2]
      have hcast :
          ((x_star ^ 2 : ℝ) : ℂ) - ((r ^ 2 + 1 - b ^ 2 : ℝ) : ℂ) * -((x_star : ℝ) : ℂ) -
            ((b ^ 2 * r ^ 2 : ℝ) : ℂ) = ((jacobiCharPoly4 r b x_star : ℝ) : ℂ) := by
        unfold jacobiCharPoly4; push_cast; ring
      rw [hcast, hx_root, Complex.ofReal_zero]
  · refine ⟨?_, ?_, by norm_num, ?_⟩
    · constructor
      · intro h
        have hnum : b ^ 2 * r ^ 2 - (r ^ 2 - 1) < 0 := by
          by_contra hge
          push Not at hge
          exact absurd (div_nonneg hge hr2m1_pos.le) (not_le.mpr h)
        have : b ^ 2 * r ^ 2 < r ^ 2 - 1 := by linarith
        have hdiv : b ^ 2 < (r ^ 2 - 1) / r ^ 2 := (lt_div_iff₀ hr2_pos).mpr this
        have heq : (r ^ 2 - 1) / r ^ 2 = 1 - 1 / r ^ 2 := by field_simp
        linarith
      · intro h
        have h1 : b ^ 2 < (r ^ 2 - 1) / r ^ 2 := by
          have heq : (r ^ 2 - 1) / r ^ 2 = 1 - 1 / r ^ 2 := by field_simp
          linarith
        have hnum : b ^ 2 * r ^ 2 < r ^ 2 - 1 := (lt_div_iff₀ hr2_pos).mp h1
        exact div_neg_of_neg_of_pos (by linarith) hr2m1_pos
    · intro hb_lt
      dsimp only
      have h1 : b ^ 2 < (r ^ 2 - 1) / r ^ 2 := by
        have heq : (r ^ 2 - 1) / r ^ 2 = 1 - 1 / r ^ 2 := by field_simp
        linarith
      have hnum : 0 < r ^ 2 - 1 - b ^ 2 * r ^ 2 := by
        have := (lt_div_iff₀ hr2_pos).mp h1; linarith
      have hden : 0 < r ^ 2 - 1 + b ^ 2 * r ^ 2 := by positivity
      refine ⟨div_pos hnum hden, ?_, ⟨hr2m1_pos.le, ?_, ?_⟩⟩
      · intro x0 nsq hnsq hcs
        have hcs' : x0 ^ 2 * (r ^ 2 - 1) ≤ nsq * (b ^ 2 * r ^ 2) := by
          have := mul_le_mul_of_nonneg_right hcs hr2m1_pos.le
          have hrw : nsq * (b ^ 2 * r ^ 2 / (r ^ 2 - 1)) * (r ^ 2 - 1) = nsq * (b ^ 2 * r ^ 2) := by
            field_simp
          linarith
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith
      · field_simp [hr2m1_pos.ne']
      · field_simp [hden.ne']; ring
    · intro k
      have hr_ne : r ≠ 0 := by linarith
      have hinv : r * (-1 / r) = -1 := by field_simp [hr_ne]
      constructor
      · calc r ^ (2 * k) * (-1 / r) ^ k + r ^ (2 * k + 1) * (-1 / r) ^ (k + 1)
            = r ^ (2 * k) * (-1 / r) ^ k * (1 + r * (-1 / r)) := by ring
          _ = 0 := by rw [hinv]; ring
      · calc r ^ (2 * k + 1) * (-1 / r) ^ k + r ^ (2 * k + 2) * (-1 / r) ^ (k + 1)
            = r ^ (2 * k + 1) * (-1 / r) ^ k * (1 + r * (-1 / r)) := by ring
          _ = 0 := by rw [hinv]; ring
  · refine ⟨fun a d b0 r1 r2 nu hr1 hr2 hnu => damping_growing_mode_iff a d b0 r1 r2 nu hr1 hr2 hnu,
      ?_, ?_, ?_⟩
    · exact (damping_growing_mode_iff 5 0 2 1 5 (1 / 10) (by norm_num) (by norm_num) (by norm_num)).mpr
        (by norm_num)
    · exact (damping_growing_mode_iff 5 0 2 5 1 (1 / 10) (by norm_num) (by norm_num) (by norm_num)).mpr
        (by norm_num)
    · intro nu hnu z hdet
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | hzero
      · have hcond := (damping_growing_mode_iff 5 0 2 1 4 nu (by norm_num) (by norm_num) hnu).mp
          ⟨z, hdet, hlt⟩
        have hpos : 0 < nu ^ 2 * 1 * 4 * (1 + 4) ^ 2 := by positivity
        nlinarith
      · -- z.re = 0: check real & imag parts directly for det(z I - H_nu) = 0
        rw [det_sub_dampingOp2C] at hdet
        have hre := congrArg Complex.re hdet
        have him := congrArg Complex.im hdet
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, hzero] at hre him
        -- Simplify to: (4 nu^2 - (z.im - 5) z.im - 4) = 0 and nu (z.im + 4 (z.im - 5)) = 0
        -- => 5 z.im = 20 => z.im = 4 => 4 nu^2 - (-1)*4 - 4 = 4 nu^2 = 0, contradicting nu > 0!
        have hzim : z.im = 4 := by
          have h1 : nu * (5 * z.im - 20) = 0 := by linarith
          rcases mul_eq_zero.mp h1 with hnu0 | h2
          · linarith
          · linarith
        rw [hzim] at hre
        nlinarith

/-! ## Section 2: & (Metrics, Chordal Path, Jordan Threshold, & All-`n` Hall Schur) -/

/-- Section 2.1 scalar factor-rescaling operator `[[1, t], [-1 / t, 1]]`. -/
noncomputable def factorRescalingOp (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, t], ![-1 / t, 1]]

/-- Prop. 2.1 `4 x 4` sparse-cancellation operator `[[a I_2, I_2], [-G, alpha I_2]]`. -/
def sparseCancelOp4 (a alpha : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![a, 0, 1, 0],
    ![0, a, 0, 1],
    ![-G 0 0, -G 0 1, alpha, 0],
    ![-G 1 0, -G 1 1, 0, alpha]]

/-- Block-diagonal metric `diag(G, I_2)` for `sparseCancelOp4`. -/
def sparseCancelMetric4 (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![G 0 0, G 0 1, 0, 0],
    ![G 1 0, G 1 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Section 2.3 `3 x 3` chordal zero-fill non-SPD counterexample with positive clique minors. -/
noncomputable def chordalBad3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 9 / 10, 0], ![9 / 10, 1, 9 / 10], ![0, 9 / 10, 1]]

/-- Section 2.3 `3 x 3` chordal sum-of-cliques SPD witness `[[2, 1, 0], [1, 3, 1], [0, 1, 2]]`. -/
def chordalGood3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 1, 0], ![1, 3, 1], ![0, 1, 2]]

/-- Generalized `m = 2` (`4 x 4`) unequal-dissipation Jordan block `[[a I_2, I_2], [gamma N_2, alpha I_2]]`. -/
def jordanBlock4 (a alpha gamma : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![a, 0, 1, 0], ![0, a, 0, 1], ![0, gamma, alpha, 0], ![0, 0, 0, alpha]]

/-- Generalized `m = 3` (`6 x 6`) unequal-dissipation Jordan block `[[a I_3, I_3], [gamma N_3, alpha I_3]]`. -/
def jordanBlock6 (a alpha gamma : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![a, 0, 0, 1, 0, 0],
    ![0, a, 0, 0, 1, 0],
    ![0, 0, a, 0, 0, 1],
    ![0, gamma, 0, alpha, 0, 0],
    ![0, 0, gamma, 0, alpha, 0],
    ![0, 0, 0, 0, 0, alpha]]

/-- Leading principal minor recurrence `D_0 = 1, D_1 = 2, D_{k+2} = 2 D_{k+1} - D_k` for the
normalized interleaved tridiagonal symmetric part `2 I + N + N^T`. -/
def tridiagMinor : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * tridiagMinor (k + 1) - tridiagMinor k

/-- Normalized `k x k` symmetric tridiagonal matrix `H_k = 2 I_k + N_k + N_k^T` appearing as the
interleaved symmetric part of the rescaled `2 m x 2 m` Jordan Lyapunov residual. -/
def normJordanSym (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

/-- Arbitrary-length `2 m x 2 m` unequal-dissipation Jordan block
`A_m = [[a I_m, I_m], [gamma N_m, alpha I_m]]` on `Fin (2 * m)`. -/
def jordanBlockN (m : ℕ) (a alpha gamma : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j =>
    if i.1 < m then
      if j.1 = i.1 then a
      else if j.1 = i.1 + m then 1
      else 0
    else
      if j.1 = i.1 then alpha
      else if i.1 - m + 1 < m ∧ j.1 = i.1 - m + 1 then gamma
      else 0

/-- Diagonal accretivity metric for arbitrary-length `jordanBlockN m a alpha gamma`:
for `gamma ≤ a * alpha`, `M = diag(1, ..., 1, 1/gamma, ..., 1/gamma)`;
for `a * alpha < gamma`, `M = diag(rho^{2 k}, rho^{2 k} / (a * alpha))` with `rho = gamma / (a * alpha)`. -/
noncomputable def jordanDiagMetricN (m : ℕ) (a alpha gamma : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.diagonal fun i =>
    if gamma ≤ a * alpha then
      if i.1 < m then 1 else 1 / gamma
    else
      let rho := gamma / (a * alpha)
      if i.1 < m then rho ^ (2 * i.1) else rho ^ (2 * (i.1 - m)) / (a * alpha)

private lemma tridiagMinor_eq (k : ℕ) : tridiagMinor k = k + 1 := by
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp only [tridiagMinor]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      omega

private lemma det_normJordanSym_eq (k : ℕ) :
    Matrix.det (normJordanSym k) = (tridiagMinor k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [tridiagMinor]
    | 1 =>
      simp [normJordanSym, tridiagMinor]
    | m + 2 =>
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have htail :
          ∑ x : Fin m,
            (-1 : ℝ) ^ ((x.succ.succ : Fin (m + 2)) : ℕ) *
              normJordanSym (m + 2) 0 x.succ.succ *
              Matrix.det ((normJordanSym (m + 2)).submatrix Fin.succ x.succ.succ.succAbove) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hzero : normJordanSym (m + 2) 0 x.succ.succ = 0 := by
          simp only [normJordanSym, Matrix.of_apply]
          have h1 : (0 : Fin (m + 2)) ≠ x.succ.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [h1]
        rw [hzero, mul_zero, zero_mul]
      rw [htail, add_zero]
      have h00 : normJordanSym (m + 2) 0 0 = 2 := by simp [normJordanSym]
      have h01 : normJordanSym (m + 2) 0 (Fin.succ 0) = 1 := by
        simp [normJordanSym]
      have hsub0 : (normJordanSym (m + 2)).submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
          normJordanSym (m + 1) := by
        ext i j
        simp only [Matrix.submatrix_apply, normJordanSym, Matrix.of_apply, Fin.succAbove_zero,
          Fin.succ_inj, Fin.val_succ]
        simp
      have hsub1_det :
          Matrix.det ((normJordanSym (m + 2)).submatrix Fin.succ (Fin.succ 0 : Fin (m + 2)).succAbove) =
            Matrix.det (normJordanSym m) := by
        set M1 := (normJordanSym (m + 2)).submatrix Fin.succ (Fin.succ 0 : Fin (m + 2)).succAbove
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hcol_tail :
            ∑ x : Fin m,
              (-1 : ℝ) ^ (x.succ : ℕ) * M1 x.succ 0 *
                Matrix.det (M1.submatrix x.succ.succAbove Fin.succ) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hz : M1 x.succ 0 = 0 := by
            simp only [M1, Matrix.submatrix_apply, normJordanSym, Matrix.of_apply,
              show ((Fin.succ 0 : Fin (m + 2)).succAbove 0) = 0 from rfl]
            have h1 : x.succ.succ ≠ (0 : Fin (m + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [h1]
          rw [hz, mul_zero, zero_mul]
        rw [hcol_tail, add_zero]
        have h10 : M1 0 0 = 1 := by
          simp only [M1, Matrix.submatrix_apply, normJordanSym, Matrix.of_apply,
            show ((Fin.succ 0 : Fin (m + 2)).succAbove 0) = 0 from rfl]
          simp
        have hsub2 : M1.submatrix (0 : Fin (m + 1)).succAbove Fin.succ = normJordanSym m := by
          ext i j
          have hsa : (Fin.succ (0 : Fin (m + 1))).succAbove j.succ = j.succ.succ := by
            ext; simp [Fin.succAbove]
          simp only [M1, Matrix.submatrix_apply, Fin.succAbove_zero, hsa,
            normJordanSym, Matrix.of_apply, Fin.succ_inj, Fin.val_succ]
          simp
        rw [h10, hsub2]; simp
      rw [h00, h01, hsub0, hsub1_det, ih (m + 1) (by omega), ih m (by omega),
        tridiagMinor_eq (m + 1), tridiagMinor_eq m, tridiagMinor_eq (m + 2)]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero]
      push_cast
      ring

private lemma tridiag_sos_pos {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) (hz : z ≠ 0) :
    0 < (z ⟨0, hn⟩) ^ 2 + (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 +
      ∑ p ∈ Finset.range (n - 1),
        if hp : p + 1 < n then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0 := by
  have hterm_nn : ∀ p ∈ Finset.range (n - 1),
      0 ≤ (if hp : p + 1 < n then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0) := by
    intro p _; split_ifs <;> positivity
  have hsum_nn : 0 ≤ ∑ p ∈ Finset.range (n - 1),
      if hp : p + 1 < n then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0 :=
    Finset.sum_nonneg hterm_nn
  by_contra hle
  push Not at hle
  have hz0 : z ⟨0, hn⟩ = 0 := by
    have : (z ⟨0, hn⟩) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]
    nlinarith [sq_nonneg (z ⟨0, hn⟩)]
  have hsum0 : (∑ p ∈ Finset.range (n - 1),
      if hp : p + 1 < n then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0) = 0 := by
    nlinarith [sq_nonneg (z ⟨0, hn⟩), sq_nonneg (z ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]
  have hpair0 : ∀ p, (hp : p + 1 < n) → z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩ = 0 := by
    intro p hp
    have hmem : p ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by omega)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 p hmem
    rw [dif_pos hp] at h0
    exact sq_eq_zero_iff.mp h0
  have hall0 : ∀ k : ℕ, (hk : k < n) → z ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hz0
    | succ j ih =>
      intro hj
      have hj0 := ih (Nat.lt_of_succ_lt hj)
      have hp := hpair0 j hj
      linarith
  apply hz
  ext ⟨k, hk⟩
  exact hall0 k hk

private lemma diag_quad_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w x : Fin n → ℝ) :
    dotProduct x ((Aᵀ * Matrix.diagonal w + Matrix.diagonal w * A).mulVec x) =
      2 * ∑ i : Fin n, w i * x i * ∑ j : Fin n, A i j * x j := by
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply]
  have h1 : ∀ i : Fin n,
      x i * (∑ j : Fin n,
        ((∑ k : Fin n, A k i * (if k = j then w k else 0)) +
         (∑ k : Fin n, (if i = k then w i else 0) * A k j)) * x j) =
      (∑ j : Fin n, w j * x j * (A j i * x i)) +
      w i * x i * ∑ j : Fin n, A i j * x j := by
    intro i
    have ha_sum : ∀ j : Fin n,
        ((∑ k : Fin n, A k i * (if k = j then w k else 0)) +
         (∑ k : Fin n, (if i = k then w i else 0) * A k j)) =
        A j i * w j + w i * A i j := by
      intro j; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp_rw [ha_sum, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, w j * x j * (A j i * x i)) =
      ∑ i : Fin n, w i * x i * ∑ j : Fin n, A i j * x j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hswap]; ring

private lemma jordanN_row_top (m : ℕ) (a alpha gamma : ℝ) (x : Fin (2 * m) → ℝ) (k : Fin m) :
    (∑ j : Fin (2 * m), jordanBlockN m a alpha gamma ⟨k.1, by omega⟩ j * x j) =
      a * x ⟨k.1, by omega⟩ + x ⟨k.1 + m, by omega⟩ := by
  have hne : (⟨k.1, by omega⟩ : Fin (2 * m)) ≠ ⟨k.1 + m, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hA : ∀ j : Fin (2 * m), jordanBlockN m a alpha gamma ⟨k.1, by omega⟩ j * x j =
      (if j = ⟨k.1, by omega⟩ then a * x j else 0) +
      (if j = ⟨k.1 + m, by omega⟩ then x j else 0) := by
    intro j
    simp only [jordanBlockN, Matrix.of_apply, k.2, ↓reduceIte]
    by_cases hj1 : j.1 = k.1
    · have hjeq : j = ⟨k.1, by omega⟩ := Fin.ext hj1; simp [hjeq, hne]
    · have hjeq1 : j ≠ ⟨k.1, by omega⟩ := fun h => hj1 (congrArg Fin.val h)
      by_cases hj2 : j.1 = k.1 + m
      · have hjeq2 : j = ⟨k.1 + m, by omega⟩ := Fin.ext hj2
        have hm0 : m ≠ 0 := by omega
        simp [hjeq2, hm0]
      · have hjeq2 : j ≠ ⟨k.1 + m, by omega⟩ := fun h => hj2 (congrArg Fin.val h)
        simp [hj1, hj2, hjeq1, hjeq2]
  simp only [hA, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma jordanN_row_bot (m : ℕ) (a alpha gamma : ℝ) (x : Fin (2 * m) → ℝ) (k : Fin m) :
    (∑ j : Fin (2 * m), jordanBlockN m a alpha gamma ⟨m + k.1, by omega⟩ j * x j) =
      alpha * x ⟨m + k.1, by omega⟩ +
        if hk : k.1 + 1 < m then gamma * x ⟨k.1 + 1, by omega⟩ else 0 := by
  have hge : ¬ (m + k.1 < m) := by omega
  have hsub : m + k.1 - m = k.1 := by omega
  have hA : ∀ j : Fin (2 * m), jordanBlockN m a alpha gamma ⟨m + k.1, by omega⟩ j * x j =
      (if j = ⟨m + k.1, by omega⟩ then alpha * x j else 0) +
      (if hk : k.1 + 1 < m then if j = ⟨k.1 + 1, by omega⟩ then gamma * x j else 0 else 0) := by
    intro j
    simp only [jordanBlockN, Matrix.of_apply, hge, ↓reduceIte, hsub]
    by_cases hj1 : j.1 = m + k.1
    · have hjeq : j = ⟨m + k.1, by omega⟩ := Fin.ext hj1
      by_cases hk : k.1 + 1 < m
      · have hneq_mk : m + k.1 ≠ k.1 + 1 := by omega
        simp [hjeq, hk, hneq_mk]
      · simp [hjeq, hk]
    · have hjeq1 : j ≠ ⟨m + k.1, by omega⟩ := fun h => hj1 (congrArg Fin.val h)
      by_cases hk : k.1 + 1 < m
      · by_cases hj2 : j.1 = k.1 + 1
        · have hjeq2 : j = ⟨k.1 + 1, by omega⟩ := Fin.ext hj2
          have hneq_mk : k.1 + 1 ≠ m + k.1 := by omega
          simp [hk, hjeq2, hneq_mk]
        · have hjeq2 : j ≠ ⟨k.1 + 1, by omega⟩ := fun h => hj2 (congrArg Fin.val h)
          simp [hj1, hk, hj2, hjeq1, hjeq2]
      · simp [hj1, hk, hjeq1]
  simp only [hA, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hk
  · simp [Finset.sum_ite_eq']
  · simp

private lemma fin_sum_eq_range (n : ℕ) (g : Fin n → ℝ) :
    (∑ i : Fin n, g i) = ∑ p ∈ Finset.range n, if hp : p < n then g ⟨p, hp⟩ else 0 := by
  calc (∑ i : Fin n, g i)
      = ∑ i : Fin n, if hi : i.1 < n then g ⟨i.1, hi⟩ else 0 :=
          Finset.sum_congr rfl fun i _ => by simp [i.2]
    _ = ∑ p ∈ Finset.range n, if hp : p < n then g ⟨p, hp⟩ else 0 :=
          Fin.sum_univ_eq_sum_range (fun p => if hp : p < n then g ⟨p, hp⟩ else 0) n

private lemma sum_fin_two_mul_split (m : ℕ) (f : Fin (2 * m) → ℝ) :
    (∑ i : Fin (2 * m), f i) =
      (∑ k : Fin m, f ⟨k.1, by omega⟩) + (∑ k : Fin m, f ⟨m + k.1, by omega⟩) := by
  rw [fin_sum_eq_range (2 * m) f, fin_sum_eq_range m (fun k => f ⟨k.1, by omega⟩),
    fin_sum_eq_range m (fun k => f ⟨m + k.1, by omega⟩)]
  have h2m : Finset.range (2 * m) = Finset.range (m + m) := by congr 1; omega
  rw [h2m, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi; simp [him, show i < 2 * m by omega]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi; simp [him, show m + i < 2 * m by omega]

private lemma jordanFixedMetricN_converse (m : ℕ) (hm : 0 < m) (a alpha gamma : ℝ)
    (ha : 0 < a) (hgam : 0 < gamma) :
    let A := jordanBlockN m a alpha gamma
    let Mfix : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
      Matrix.diagonal (fun i => if i.1 < m then (1 : ℝ) else 1 / gamma)
    let x : Fin (2 * m) → ℝ := fun i => if i.1 < m then 1 / a else -1
    x ≠ 0 ∧ dotProduct x ((Aᵀ * Mfix + Mfix * A).mulVec x) =
      2 / a + 2 * (m : ℝ) * (alpha / gamma - 1 / a) := by
  dsimp only
  set w : Fin (2 * m) → ℝ := fun i => if i.1 < m then (1 : ℝ) else 1 / gamma
  set x : Fin (2 * m) → ℝ := fun i => if i.1 < m then 1 / a else -1
  refine ⟨?_, ?_⟩
  · intro hx0
    have h0 := congrFun hx0 ⟨m, by omega⟩
    simp [x] at h0
  · rw [diag_quad_expand (jordanBlockN m a alpha gamma) w x, sum_fin_two_mul_split m]
    simp_rw [jordanN_row_top m a alpha gamma x, jordanN_row_bot m a alpha gamma x]
    have htop : (∑ k : Fin m, w ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩ *
        (a * x ⟨k.1, by omega⟩ + x ⟨k.1 + m, by omega⟩)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hx1 : x ⟨k.1, by omega⟩ = 1 / a := by simp [x, k.2]
      have hx2 : x ⟨k.1 + m, by omega⟩ = -1 := by simp [x, show ¬ (k.1 + m < m) by omega]
      rw [hx1, hx2]; field_simp [ha.ne']; ring
    have hbot : (∑ k : Fin m, w ⟨m + k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ *
        (alpha * x ⟨m + k.1, by omega⟩ +
          if hk : k.1 + 1 < m then gamma * x ⟨k.1 + 1, by omega⟩ else 0)) =
        (m : ℝ) * (alpha / gamma - 1 / a) + 1 / a := by
      have hterm : ∀ k : Fin m, w ⟨m + k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ *
          (alpha * x ⟨m + k.1, by omega⟩ +
            if hk : k.1 + 1 < m then gamma * x ⟨k.1 + 1, by omega⟩ else 0) =
          (alpha / gamma - 1 / a) + (if k = ⟨m - 1, by omega⟩ then 1 / a else 0) := by
        intro k
        have hw : w ⟨m + k.1, by omega⟩ = 1 / gamma := by simp [w, show ¬ (m + k.1 < m) by omega]
        have hx : x ⟨m + k.1, by omega⟩ = -1 := by simp [x, show ¬ (m + k.1 < m) by omega]
        rw [hw, hx]
        by_cases hk : k.1 + 1 < m
        · have hne : k ≠ ⟨m - 1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; omega
          have hxk : x ⟨k.1 + 1, by omega⟩ = 1 / a := by simp [x, hk]
          simp only [dif_pos hk, if_neg hne, hxk]; field_simp [ha.ne', hgam.ne']; ring
        · have heq : k = ⟨m - 1, by omega⟩ := by ext; simp; omega
          simp only [dif_neg hk, if_pos heq]; field_simp [ha.ne', hgam.ne']; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [htop, hbot]; ring

private lemma jordanN_quad_identity (m : ℕ) (hm : 0 < m) (a alpha gamma : ℝ)
    (ha : 0 < a) (hal : 0 < alpha) (hgam : 0 < gamma) (x : Fin (2 * m) → ℝ) :
    let A := jordanBlockN m a alpha gamma
    let M := jordanDiagMetricN m a alpha gamma
    let rho := if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)
    let z : Fin (2 * m) → ℝ := fun p =>
      if h : p.1 % 2 = 0 then a * rho ^ (p.1 / 2) * x ⟨p.1 / 2, by omega⟩
      else rho ^ (p.1 / 2) * x ⟨m + p.1 / 2, by omega⟩
    let extra : ℝ := if gamma ≤ a * alpha then 2 * (alpha / gamma - 1 / a) else 0
    dotProduct x ((Aᵀ * M + M * A).mulVec x) =
      (1 / a) * ((z ⟨0, by omega⟩) ^ 2 + (z ⟨2 * m - 1, by omega⟩) ^ 2 +
        ∑ p ∈ Finset.range (2 * m - 1),
          if hp : p + 1 < 2 * m then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0) +
      extra * ∑ k : Fin m, (x ⟨m + k.1, by omega⟩) ^ 2 := by
  dsimp only
  set A := jordanBlockN m a alpha gamma
  set M := jordanDiagMetricN m a alpha gamma
  set w : Fin (2 * m) → ℝ := fun i =>
    if gamma ≤ a * alpha then if i.1 < m then 1 else 1 / gamma
    else let rho := gamma / (a * alpha)
      if i.1 < m then rho ^ (2 * i.1) else rho ^ (2 * (i.1 - m)) / (a * alpha)
  have hsym_exp : dotProduct x ((Aᵀ * M + M * A).mulVec x) =
      2 * ∑ i : Fin (2 * m), w i * x i * ∑ j : Fin (2 * m), A i j * x j :=
    diag_quad_expand A w x
  have hrow_top : ∀ k : Fin m, (∑ j : Fin (2 * m), A ⟨k.1, by omega⟩ j * x j) =
      a * x ⟨k.1, by omega⟩ + x ⟨k.1 + m, by omega⟩ := jordanN_row_top m a alpha gamma x
  have hrow_bot : ∀ k : Fin m, (∑ j : Fin (2 * m), A ⟨m + k.1, by omega⟩ j * x j) =
      alpha * x ⟨m + k.1, by omega⟩ + if hk : k.1 + 1 < m then gamma * x ⟨k.1 + 1, by omega⟩ else 0 :=
    jordanN_row_bot m a alpha gamma x
  have hfin_range := fin_sum_eq_range
  have hsplit_2m := sum_fin_two_mul_split m
  -- Split telescoping sum over range (2*m - 1) into even pairs (2k, 2k+1) and odd pairs (2k+1, 2k+2):
  have hsos_expand : ∀ z : Fin (2 * m) → ℝ,
      (z ⟨0, by omega⟩) ^ 2 + (z ⟨2 * m - 1, by omega⟩) ^ 2 +
        (∑ p ∈ Finset.range (2 * m - 1),
          if hp : p + 1 < 2 * m then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0) =
      (∑ k : Fin m, (2 * (z ⟨2 * k.1, by omega⟩) ^ 2 + 2 * (z ⟨2 * k.1 + 1, by omega⟩) ^ 2 +
          2 * z ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩)) +
      (∑ k : Fin m, if hk : k.1 + 1 < m then
          2 * z ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * (k.1 + 1), by omega⟩ else 0) := by
    intro z
    -- Prove by induction on m >= 1 via a general 1-variable telescoping identity on any array of length n >= 1:
    have htele : ∀ n : ℕ, (hn : 0 < n) → ∀ u : Fin n → ℝ,
        (u ⟨0, hn⟩) ^ 2 + (u ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 +
          (∑ p ∈ Finset.range (n - 1),
            if hp : p + 1 < n then (u ⟨p, Nat.lt_of_succ_lt hp⟩ + u ⟨p + 1, hp⟩) ^ 2 else 0) =
        2 * (∑ i : Fin n, (u i) ^ 2) +
        2 * (∑ p ∈ Finset.range (n - 1),
          if hp : p + 1 < n then u ⟨p, Nat.lt_of_succ_lt hp⟩ * u ⟨p + 1, hp⟩ else 0) := by
      intro n hn u
      induction n with
      | zero => omega
      | succ d ih =>
        cases d with
        | zero =>
          simp
          ring
        | succ d' =>
          have hd : 0 < d' + 1 := by omega
          let u' : Fin (d' + 1) → ℝ := fun i => u ⟨i.1, by omega⟩
          have hih := ih hd u'
          have hrange_set : Finset.range (d' + 1 + 1 - 1) = Finset.range ((d' + 1 - 1) + 1) := by
            congr 1
          rw [hrange_set, Finset.sum_range_succ, Finset.sum_range_succ]
          have hlast_lt : d' + 1 - 1 + 1 < d' + 1 + 1 := by omega
          rw [dif_pos hlast_lt, dif_pos hlast_lt]
          have hcongr1 :
              (∑ p ∈ Finset.range (d' + 1 - 1),
                if hp : p + 1 < d' + 1 + 1 then (u ⟨p, Nat.lt_of_succ_lt hp⟩ + u ⟨p + 1, hp⟩) ^ 2 else 0) =
              ∑ p ∈ Finset.range (d' + 1 - 1),
                if hp : p + 1 < d' + 1 then (u' ⟨p, Nat.lt_of_succ_lt hp⟩ + u' ⟨p + 1, hp⟩) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpm : p + 1 < d' + 1 := by have := Finset.mem_range.mp hp; omega
            have hpm2 : p + 1 < d' + 1 + 1 := by omega
            simp only [dif_pos hpm, dif_pos hpm2, u']
          have hcongr2 :
              (∑ p ∈ Finset.range (d' + 1 - 1),
                if hp : p + 1 < d' + 1 + 1 then u ⟨p, Nat.lt_of_succ_lt hp⟩ * u ⟨p + 1, hp⟩ else 0) =
              ∑ p ∈ Finset.range (d' + 1 - 1),
                if hp : p + 1 < d' + 1 then u' ⟨p, Nat.lt_of_succ_lt hp⟩ * u' ⟨p + 1, hp⟩ else 0 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpm : p + 1 < d' + 1 := by have := Finset.mem_range.mp hp; omega
            have hpm2 : p + 1 < d' + 1 + 1 := by omega
            simp only [dif_pos hpm, dif_pos hpm2, u']
          rw [hcongr1, hcongr2]
          have hsum_cast : (∑ i : Fin (d' + 1 + 1), (u i) ^ 2) =
              (∑ i : Fin (d' + 1), (u' i) ^ 2) + (u ⟨d' + 1, by omega⟩) ^ 2 := by
            rw [Fin.sum_univ_castSucc]; rfl
          rw [hsum_cast]
          have hidx1 : (⟨d' + 1 - 1, Nat.lt_of_succ_lt hlast_lt⟩ : Fin (d' + 1 + 1)) =
              ⟨d', by omega⟩ := by ext; simp
          have hidx2 : (⟨d' + 1 - 1 + 1, hlast_lt⟩ : Fin (d' + 1 + 1)) =
              ⟨d' + 1, by omega⟩ := by ext; simp
          have hidx3 : (⟨d' + 1 + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (d' + 1 + 1)) =
              ⟨d' + 1, by omega⟩ := by ext; simp
          have hidx4 : u' ⟨d' + 1 - 1, Nat.sub_lt hd Nat.one_pos⟩ = u ⟨d', by omega⟩ := rfl
          have hidx5 : u' ⟨0, hd⟩ = u ⟨0, hn⟩ := rfl
          rw [hidx1, hidx2, hidx3]
          rw [hidx4, hidx5] at hih
          linarith [show (u ⟨d', by omega⟩ + u ⟨d' + 1, by omega⟩) ^ 2 =
            (u ⟨d', by omega⟩) ^ 2 + 2 * (u ⟨d', by omega⟩ * u ⟨d' + 1, by omega⟩) +
            (u ⟨d' + 1, by omega⟩) ^ 2 by ring]
    rw [htele (2 * m) (by omega) z]
    -- Group Fin (2 * m) into pairs (2k, 2k+1) and range (2*m - 1) into even/odd indices:
    have hpair_sq : (∑ i : Fin (2 * m), (z i) ^ 2) =
        ∑ k : Fin m, ((z ⟨2 * k.1, by omega⟩) ^ 2 + (z ⟨2 * k.1 + 1, by omega⟩) ^ 2) := by
      have hrec : ∀ t : ℕ, (ht : t ≤ m) →
          (∑ p ∈ Finset.range (2 * t), if hp : p < 2 * m then (z ⟨p, hp⟩) ^ 2 else 0) =
          ∑ k ∈ Finset.range t, if hk : k < m then
            (z ⟨2 * k, by omega⟩) ^ 2 + (z ⟨2 * k + 1, by omega⟩) ^ 2 else 0 := by
        intro t ht
        induction t with
        | zero => simp
        | succ s ih =>
          rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
          have hs : s < m := by omega
          rw [dif_pos hs, dif_pos (by omega : 2 * s < 2 * m), dif_pos (by omega : 2 * s + 1 < 2 * m)]
          ring
      rw [hfin_range (2 * m) (fun i => (z i) ^ 2), hrec m le_rfl,
        hfin_range m (fun k => (z ⟨2 * k.1, by omega⟩) ^ 2 + (z ⟨2 * k.1 + 1, by omega⟩) ^ 2)]
    have hpair_cross :
        (∑ p ∈ Finset.range (2 * m - 1),
          if hp : p + 1 < 2 * m then z ⟨p, Nat.lt_of_succ_lt hp⟩ * z ⟨p + 1, hp⟩ else 0) =
        (∑ k : Fin m, z ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩) +
        (∑ k : Fin m, if hk : k.1 + 1 < m then
          z ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * (k.1 + 1), by omega⟩ else 0) := by
      have hrec : ∀ t : ℕ, (ht0 : 0 < t) → (ht : t ≤ m) →
          (∑ p ∈ Finset.range (2 * t - 1),
            if hp : p + 1 < 2 * m then z ⟨p, Nat.lt_of_succ_lt hp⟩ * z ⟨p + 1, hp⟩ else 0) =
          (∑ k ∈ Finset.range t, if hk : k < m then
            z ⟨2 * k, by omega⟩ * z ⟨2 * k + 1, by omega⟩ else 0) +
          (∑ k ∈ Finset.range t, if hk : k + 1 < t then
            z ⟨2 * k + 1, by omega⟩ * z ⟨2 * (k + 1), by omega⟩ else 0) := by
        intro t ht0 ht
        induction t with
        | zero => omega
        | succ s ih =>
          cases s with
          | zero =>
            simp [show 0 < m by omega, show 0 + 1 < 2 * m by omega]
          | succ s' =>
            have hs0 : 0 < s' + 1 := by omega
            have hih := ih hs0 (by omega)
            have hr : 2 * (s' + 1 + 1) - 1 = (2 * (s' + 1) - 1) + 1 + 1 := by omega
            rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, hih]
            rw [Finset.sum_range_succ (n := s' + 1), Finset.sum_range_succ (n := s' + 1)]
            have hcongr :
                (∑ k ∈ Finset.range (s' + 1),
                  if hk : k + 1 < s' + 1 + 1 then
                    z ⟨2 * k + 1, by omega⟩ * z ⟨2 * (k + 1), by omega⟩ else 0) =
                (∑ k ∈ Finset.range (s' + 1),
                  if hk : k + 1 < s' + 1 then
                    z ⟨2 * k + 1, by omega⟩ * z ⟨2 * (k + 1), by omega⟩ else 0) +
                z ⟨2 * s' + 1, by omega⟩ * z ⟨2 * (s' + 1), by omega⟩ := by
              rw [Finset.sum_range_succ (n := s'), Finset.sum_range_succ (n := s')]
              have hlt1 : s' + 1 < s' + 1 + 1 := by omega
              have hlt2 : ¬ (s' + 1 < s' + 1) := by omega
              rw [dif_pos hlt1, dif_neg hlt2, add_zero]
              congr 1
              refine Finset.sum_congr rfl fun k hk => ?_
              have hks : k < s' := Finset.mem_range.mp hk
              rw [dif_pos (by omega), dif_pos (by omega)]
            rw [hcongr]
            have hlt_a : 2 * (s' + 1) - 1 + 1 < 2 * m := by omega
            have hlt_b : 2 * (s' + 1) - 1 + 1 + 1 < 2 * m := by omega
            rw [dif_pos hlt_a, dif_pos hlt_b, dif_pos (by omega : s' + 1 < m),
              dif_neg (by omega : ¬ (s' + 1 + 1 < s' + 1 + 1)), add_zero]
            have heq1 : z ⟨2 * (s' + 1) - 1, Nat.lt_of_succ_lt hlt_a⟩ = z ⟨2 * s' + 1, by omega⟩ := by
              congr 1
            have heq2 : z ⟨2 * (s' + 1) - 1 + 1, hlt_a⟩ = z ⟨2 * (s' + 1), by omega⟩ := by
              congr 1
            have heq4 : z ⟨2 * (s' + 1) - 1 + 1 + 1, hlt_b⟩ = z ⟨2 * (s' + 1) + 1, by omega⟩ := by
              congr 1
            rw [heq1, heq2, heq4]
            ring
      rw [hrec m hm le_rfl,
        hfin_range m (fun k => z ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩),
        hfin_range m (fun k => if hk : k.1 + 1 < m then
          z ⟨2 * k.1 + 1, by omega⟩ * z ⟨2 * (k.1 + 1), by omega⟩ else 0)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      simp [hkm]
    rw [hpair_sq, hpair_cross, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by ring
    · refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hz_sos := hsos_expand (fun p =>
    if h : p.1 % 2 = 0 then
      a * (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ (p.1 / 2) *
        x ⟨p.1 / 2, by omega⟩
    else
      (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ (p.1 / 2) *
        x ⟨m + p.1 / 2, by omega⟩)
  dsimp only at hz_sos
  rw [hsym_exp, hsplit_2m, hz_sos]
  simp_rw [hrow_top, hrow_bot]
  have hze : ∀ k : Fin m,
      (if h : (2 * k.1) % 2 = 0 then
          a * (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ ((2 * k.1) / 2) *
            x ⟨(2 * k.1) / 2, by omega⟩
        else (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ ((2 * k.1) / 2) *
          x ⟨m + (2 * k.1) / 2, by omega⟩) =
      a * (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ k.1 * x ⟨k.1, by omega⟩ := by
    intro k
    have hm2 : (2 * k.1) % 2 = 0 := by omega
    have hd2 : (2 * k.1) / 2 = k.1 := by omega
    simp only [hm2, ↓reduceDIte, hd2]
  have hzo : ∀ k : Fin m,
      (if h : (2 * k.1 + 1) % 2 = 0 then
          a * (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ ((2 * k.1 + 1) / 2) *
            x ⟨(2 * k.1 + 1) / 2, by omega⟩
        else (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ ((2 * k.1 + 1) / 2) *
          x ⟨m + (2 * k.1 + 1) / 2, by omega⟩) =
      (if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)) ^ k.1 * x ⟨m + k.1, by omega⟩ := by
    intro k
    have hm2 : ¬ ((2 * k.1 + 1) % 2 = 0) := by omega
    have hd2 : (2 * k.1 + 1) / 2 = k.1 := by omega
    simp only [hm2, ↓reduceDIte, hd2]
  by_cases hle : gamma ≤ a * alpha
  · have h_lhs :
        2 * ((∑ k : Fin m, w ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩ *
              (a * x ⟨k.1, by omega⟩ + x ⟨k.1 + m, by omega⟩)) +
            (∑ k : Fin m, w ⟨m + k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ *
              (alpha * x ⟨m + k.1, by omega⟩ +
                if hk : k.1 + 1 < m then gamma * x ⟨k.1 + 1, by omega⟩ else 0))) =
        (∑ k : Fin m, (2 * a * (x ⟨k.1, by omega⟩) ^ 2 +
            2 * x ⟨k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ +
            (2 * alpha / gamma) * (x ⟨m + k.1, by omega⟩) ^ 2)) +
        (∑ k : Fin m, if hk : k.1 + 1 < m then
            2 * x ⟨m + k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ else 0) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : (⟨k.1 + m, by omega⟩ : Fin (2 * m)) = ⟨m + k.1, by omega⟩ := by ext; simp; omega
      have hwt : w ⟨k.1, by omega⟩ = 1 := by simp [w, hle, k.2]
      have hwb : w ⟨m + k.1, by omega⟩ = 1 / gamma := by
        simp [w, hle, show ¬ (m + k.1 < m) by omega]
      rw [hidx, hwt, hwb]
      split_ifs <;> field_simp [hgam.ne'] <;> ring
    rw [h_lhs]
    simp only [hle, ↓reduceIte, mul_add, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he1 : (if h : (2 * k.1) % 2 = 0 then a * (1 : ℝ) ^ ((2 * k.1) / 2) * x ⟨(2 * k.1) / 2, by omega⟩
        else (1 : ℝ) ^ ((2 * k.1) / 2) * x ⟨m + (2 * k.1) / 2, by omega⟩) = a * x ⟨k.1, by omega⟩ := by
      have := hze k; simp only [hle, ↓reduceIte] at this; rw [this]; ring
    have ho1 : (if h : (2 * k.1 + 1) % 2 = 0 then a * (1 : ℝ) ^ ((2 * k.1 + 1) / 2) * x ⟨(2 * k.1 + 1) / 2, by omega⟩
        else (1 : ℝ) ^ ((2 * k.1 + 1) / 2) * x ⟨m + (2 * k.1 + 1) / 2, by omega⟩) = x ⟨m + k.1, by omega⟩ := by
      have := hzo k; simp only [hle, ↓reduceIte] at this; rw [this]; ring
    rw [he1, ho1]
    by_cases hk : k.1 + 1 < m
    · simp only [dif_pos hk]
      have ho1' : (if h : (2 * k.1 + 1) % 2 = 0 then a * (1 : ℝ) ^ ((2 * k.1 + 1) / 2) * x ⟨(2 * k.1 + 1) / 2, by omega⟩
          else (1 : ℝ) ^ ((2 * k.1 + 1) / 2) * x ⟨m + (2 * k.1 + 1) / 2, by omega⟩) = x ⟨m + k.1, by omega⟩ := ho1
      have he2 : (if h : (2 * k.1 + 2 * 1) % 2 = 0 then
          a * (1 : ℝ) ^ ((2 * k.1 + 2 * 1) / 2) * x ⟨(2 * k.1 + 2 * 1) / 2, by omega⟩
        else (1 : ℝ) ^ ((2 * k.1 + 2 * 1) / 2) * x ⟨m + (2 * k.1 + 2 * 1) / 2, by omega⟩) =
        a * x ⟨k.1 + 1, by omega⟩ := by
        have hm2 : (2 * k.1 + 2 * 1) % 2 = 0 := by omega
        have hd2 : (2 * k.1 + 2 * 1) / 2 = k.1 + 1 := by omega
        simp only [hm2, ↓reduceDIte, hd2, one_pow, mul_one]
      rw [ho1', he2]; field_simp [ha.ne', hgam.ne']; ring
    · simp only [dif_neg hk]; field_simp [ha.ne', hgam.ne']; ring
  · set rho := gamma / (a * alpha)
    have h_lhs :
        2 * ((∑ k : Fin m, w ⟨k.1, by omega⟩ * x ⟨k.1, by omega⟩ *
              (a * x ⟨k.1, by omega⟩ + x ⟨k.1 + m, by omega⟩)) +
            (∑ k : Fin m, w ⟨m + k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ *
              (alpha * x ⟨m + k.1, by omega⟩ +
                if hk : k.1 + 1 < m then gamma * x ⟨k.1 + 1, by omega⟩ else 0))) =
        (∑ k : Fin m, (2 * a * rho ^ (2 * k.1) * (x ⟨k.1, by omega⟩) ^ 2 +
            2 * rho ^ (2 * k.1) * x ⟨k.1, by omega⟩ * x ⟨m + k.1, by omega⟩ +
            (2 / a) * rho ^ (2 * k.1) * (x ⟨m + k.1, by omega⟩) ^ 2)) +
        (∑ k : Fin m, if hk : k.1 + 1 < m then
            2 * rho ^ (2 * k.1 + 1) * x ⟨m + k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ else 0) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : (⟨k.1 + m, by omega⟩ : Fin (2 * m)) = ⟨m + k.1, by omega⟩ := by ext; simp; omega
      have hwt : w ⟨k.1, by omega⟩ = rho ^ (2 * k.1) := by simp [w, hle, k.2, rho]
      have hwb : w ⟨m + k.1, by omega⟩ = rho ^ (2 * k.1) / (a * alpha) := by
        simp [w, hle, show ¬ (m + k.1 < m) by omega, show m + k.1 - m = k.1 by omega, rho]
      rw [hidx, hwt, hwb]
      split_ifs with hk
      · have hrg : rho ^ (2 * k.1) / (a * alpha) * gamma = rho ^ (2 * k.1 + 1) := by
          rw [pow_succ]; simp only [rho]; field_simp [ha.ne', hal.ne']
        have h1 : 2 * (rho ^ (2 * k.1) / (a * alpha) * x ⟨m + k.1, by omega⟩ *
            (alpha * x ⟨m + k.1, by omega⟩ + gamma * x ⟨k.1 + 1, by omega⟩)) =
            (2 / a) * rho ^ (2 * k.1) * (x ⟨m + k.1, by omega⟩) ^ 2 +
            2 * (rho ^ (2 * k.1) / (a * alpha) * gamma) * x ⟨m + k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ := by
          field_simp [ha.ne', hal.ne']
        rw [h1, hrg]; ring
      · field_simp [ha.ne', hal.ne']; ring
    rw [h_lhs]
    simp only [hle, ↓reduceIte, zero_mul, add_zero]
    simp only [mul_add, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he1 : (if h : (2 * k.1) % 2 = 0 then a * rho ^ ((2 * k.1) / 2) * x ⟨(2 * k.1) / 2, by omega⟩
        else rho ^ ((2 * k.1) / 2) * x ⟨m + (2 * k.1) / 2, by omega⟩) = a * rho ^ k.1 * x ⟨k.1, by omega⟩ := by
      have := hze k; simp only [hle, ↓reduceIte] at this; exact this
    have ho1 : (if h : (2 * k.1 + 1) % 2 = 0 then a * rho ^ ((2 * k.1 + 1) / 2) * x ⟨(2 * k.1 + 1) / 2, by omega⟩
        else rho ^ ((2 * k.1 + 1) / 2) * x ⟨m + (2 * k.1 + 1) / 2, by omega⟩) = rho ^ k.1 * x ⟨m + k.1, by omega⟩ := by
      have := hzo k; simp only [hle, ↓reduceIte] at this; exact this
    rw [he1, ho1]
    have hpow2 : (rho ^ k.1) ^ 2 = rho ^ (2 * k.1) := by rw [← pow_mul, mul_comm]
    by_cases hk : k.1 + 1 < m
    · simp only [dif_pos hk]
      have ho1' : (if h : (2 * k.1 + 1) % 2 = 0 then a * rho ^ ((2 * k.1 + 1) / 2) * x ⟨(2 * k.1 + 1) / 2, by omega⟩
          else rho ^ ((2 * k.1 + 1) / 2) * x ⟨m + (2 * k.1 + 1) / 2, by omega⟩) = rho ^ k.1 * x ⟨m + k.1, by omega⟩ := ho1
      have he2 : (if h : (2 * k.1 + 2 * 1) % 2 = 0 then
          a * rho ^ ((2 * k.1 + 2 * 1) / 2) * x ⟨(2 * k.1 + 2 * 1) / 2, by omega⟩
        else rho ^ ((2 * k.1 + 2 * 1) / 2) * x ⟨m + (2 * k.1 + 2 * 1) / 2, by omega⟩) =
        a * rho ^ (k.1 + 1) * x ⟨k.1 + 1, by omega⟩ := by
        have hm2 : (2 * k.1 + 2 * 1) % 2 = 0 := by omega
        have hd2 : (2 * k.1 + 2 * 1) / 2 = k.1 + 1 := by omega
        simp only [hm2, ↓reduceDIte, hd2]
      rw [ho1', he2]
      have hpow21 : rho ^ k.1 * rho ^ (k.1 + 1) = rho ^ (2 * k.1 + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [← hpow2, ← hpow21]; field_simp [ha.ne']; ring
    · simp only [dif_neg hk]; rw [← hpow2]; field_simp [ha.ne']; ring

private lemma jordanN_spd_all_m (m : ℕ) (hm : 0 < m) (a alpha gamma : ℝ)
    (ha : 0 < a) (hal : 0 < alpha) (hgam : 0 < gamma) :
    ∀ x : Fin (2 * m) → ℝ, x ≠ 0 →
      0 < dotProduct x (((jordanBlockN m a alpha gamma)ᵀ * jordanDiagMetricN m a alpha gamma +
        jordanDiagMetricN m a alpha gamma * jordanBlockN m a alpha gamma).mulVec x) := by
  intro x hx
  rw [jordanN_quad_identity m hm a alpha gamma ha hal hgam x]
  set rho := if gamma ≤ a * alpha then (1 : ℝ) else gamma / (a * alpha)
  have hrho : 0 < rho := by
    simp only [rho]; split_ifs <;> positivity
  set z : Fin (2 * m) → ℝ := fun p =>
    if h : p.1 % 2 = 0 then a * rho ^ (p.1 / 2) * x ⟨p.1 / 2, by omega⟩
    else rho ^ (p.1 / 2) * x ⟨m + p.1 / 2, by omega⟩
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hx
    ext ⟨i, hi⟩
    by_cases him : i < m
    · have h0 := congrFun hz0 ⟨2 * i, by omega⟩
      simp only [z, show (2 * i) % 2 = 0 by omega, ↓reduceDIte, show (2 * i) / 2 = i by omega,
        Pi.zero_apply] at h0
      have hc : a * rho ^ i ≠ 0 := by positivity
      exact (mul_eq_zero.mp h0).resolve_left hc
    · have h0 := congrFun hz0 ⟨2 * (i - m) + 1, by omega⟩
      have hodd : ¬ ((2 * (i - m) + 1) % 2 = 0) := by omega
      have hdiv : (2 * (i - m) + 1) / 2 = i - m := by omega
      have hadd : m + (i - m) = i := by omega
      simp only [z, hodd, ↓reduceDIte, hdiv, Pi.zero_apply] at h0
      have hidx : (⟨m + (i - m), by omega⟩ : Fin (2 * m)) = ⟨i, hi⟩ := by ext; exact hadd
      rw [hidx] at h0
      have hc : rho ^ (i - m) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h0).resolve_left hc
  have hsos : 0 < (1 / a) * ((z ⟨0, by omega⟩) ^ 2 + (z ⟨2 * m - 1, by omega⟩) ^ 2 +
      ∑ p ∈ Finset.range (2 * m - 1),
        if hp : p + 1 < 2 * m then (z ⟨p, Nat.lt_of_succ_lt hp⟩ + z ⟨p + 1, hp⟩) ^ 2 else 0) :=
    mul_pos (by positivity) (tridiag_sos_pos (by omega) z hz_ne)
  have hextra : 0 ≤ (if gamma ≤ a * alpha then 2 * (alpha / gamma - 1 / a) else 0) *
      ∑ k : Fin m, (x ⟨m + k.1, by omega⟩) ^ 2 := by
    refine mul_nonneg ?_ (Finset.sum_nonneg fun k _ => sq_nonneg _)
    split_ifs with hle
    · have : 1 / a ≤ alpha / gamma := by rw [div_le_div_iff₀ ha hgam]; linarith
      linarith
    · exact le_rfl
  linarith

/-- Normal-mode damping factor `d_k = 1 + nu (Q + k^2)` in the baseline Prop. 2.3. -/
def hallNormalDamp (nu : ℝ) (Q : ℕ) (k : ℤ) : ℝ := 1 + nu * ((Q : ℝ) + (k : ℝ) ^ 2)
/-- Single normal-mode Fourier Green summand `g_k = d_k / (d_k^2 + k^2 (Q + k^2))`. -/
noncomputable def hallModeTerm (nu : ℝ) (Q : ℕ) (k : ℤ) : ℝ :=
  hallNormalDamp nu Q k / ((hallNormalDamp nu Q k) ^ 2 + (k : ℝ) ^ 2 * ((Q : ℝ) + (k : ℝ) ^ 2))
/-- Exact even normal-mode sum `s_even` over `k ∈ [-n/2, n/2)` (`k` even). -/
noncomputable def hallSEven (n : ℕ) (nu : ℝ) (Q : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ico (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)).filter (fun k : ℤ => k % 2 = 0),
    hallModeTerm nu Q k
/-- Exact odd normal-mode sum `s_odd` over `k ∈ [-n/2, n/2)` (`k` odd). -/
noncomputable def hallSOdd (n : ℕ) (nu : ℝ) (Q : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ico (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)).filter (fun k : ℤ => k % 2 ≠ 0),
    hallModeTerm nu Q k
/-- Parity-sum `2 x 2` matrix `G_q = (1 / n) [[s_even + s_odd, s_even - s_odd], [s_even - s_odd, s_even + s_odd]]`
(identifying `G_q` with the physical two-plane retained-polarization inverse Hall block at
`z ∈ {0, pi}` requires an external discrete Fourier derivation, as in `hall_pollution_kyp_cycle_cert`). -/
noncomputable def hallGreen2 (n : ℕ) (nu : ℝ) (Q : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let se := hallSEven n nu Q; let so := hallSOdd n nu Q
  ((1 : ℝ) / (n : ℝ)) • ![![se + so, se - so], ![se - so, se + so]]
/-- Exact `2 x 2` inverse `S_q = G_q^{-1}` of the parity-sum matrix `hallGreen2`, with off-diagonal
entry `b_q = (n / 4) (1 / s_even - 1 / s_odd)` (identifying `S_q` with the physical two-plane Hall
Schur complement relies on the same external Fourier premise as `hallGreen2`). -/
noncomputable def hallSchur2 (n : ℕ) (nu : ℝ) (Q : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let se := hallSEven n nu Q; let so := hallSOdd n nu Q
  (((n : ℝ) / 4)) • ![![1 / se + 1 / so, 1 / se - 1 / so], ![1 / se - 1 / so, 1 / se + 1 / so]]

private lemma odd_inv_sq_sum_le (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 : ℝ) / ((2 * (j : ℝ) + 1) ^ 2) ≤ 3 / 2 - 1 / (2 * (M : ℝ) + 1) := by
  induction M with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rcases m with _ | k
    · simp; norm_num
    · have hstep :
          (1 : ℝ) / ((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
            1 / (2 * ((k + 1 : ℕ) : ℝ) - 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        have hp1 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hp2 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        have hdiff :
            (1 / (2 * ((k + 1 : ℕ) : ℝ) - 1) - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) -
              1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 =
            (2 * ((k + 1 : ℕ) : ℝ) + 3) /
              ((2 * ((k + 1 : ℕ) : ℝ) - 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          field_simp; ring
        have hpos :
            0 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 3) /
              ((2 * ((k + 1 : ℕ) : ℝ) - 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by positivity
        linarith
      have hrew : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * ((k : ℝ) + 1) - 1 := by push_cast; ring
      have hrew2 : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
      have hprev : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * ((k : ℝ) + 1) - 1 := hrew
      have hbound : 3 / 2 - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) +
          1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          3 / 2 - 1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) := by
        have hp1 : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
        have hp2 : (0 : ℝ) < 2 * ((k + 2 : ℕ) : ℝ) + 1 := by positivity
        have hdiff :
            (3 / 2 - 1 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) -
              (3 / 2 - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) + 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) =
            (2 * (k : ℝ) + 1) /
              ((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 * ((k + 2 : ℕ) : ℝ) + 1)) := by
          field_simp; push_cast; ring
        have hpos :
            0 ≤ (2 * (k : ℝ) + 1) /
              ((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * (2 * ((k + 2 : ℕ) : ℝ) + 1)) := by positivity
        linarith
      have hstep_exact :
          (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
            1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) - 1 / (2 * ((k + 2 : ℕ) : ℝ) + 1) := by linarith
      have ih' : ∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((2 * (j : ℝ) + 1) ^ 2) ≤
          3 / 2 - 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := ih
      linarith

private lemma eq_zero_of_mul_sq_nonpos (c : ℝ) {y : ℝ} (hc : 0 < c) (h : c * y ^ 2 ≤ 0) : y = 0 := by
  by_contra hy
  have : 0 < c * y ^ 2 := mul_pos hc (sq_pos_of_ne_zero hy)
  linarith

private lemma jordan4_le_spd (a alpha gamma : ℝ) (ha : 0 < a) (hal : 0 < alpha) (hgam : 0 < gamma)
    (hle : gamma ≤ a * alpha) : ∀ x : Fin 4 → ℝ, x ≠ 0 →
      0 < dotProduct x (((jordanBlock4 a alpha gamma)ᵀ * Matrix.diagonal ![1, 1, 1 / gamma, 1 / gamma] +
        Matrix.diagonal ![1, 1, 1 / gamma, 1 / gamma] * jordanBlock4 a alpha gamma).mulVec x) := by
  have hA : jordanBlock4 a alpha gamma = jordanBlockN 2 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock4, jordanBlockN]
  have hM : Matrix.diagonal ![1, 1, 1 / gamma, 1 / gamma] = jordanDiagMetricN 2 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanDiagMetricN, hle]
  rw [hA, hM]; exact jordanN_spd_all_m 2 (by omega) a alpha gamma ha hal hgam

private lemma jordan6_le_spd (a alpha gamma : ℝ) (ha : 0 < a) (hal : 0 < alpha) (hgam : 0 < gamma)
    (hle : gamma ≤ a * alpha) : ∀ x : Fin 6 → ℝ, x ≠ 0 →
      0 < dotProduct x (((jordanBlock6 a alpha gamma)ᵀ * Matrix.diagonal ![1, 1, 1, 1 / gamma, 1 / gamma, 1 / gamma] +
        Matrix.diagonal ![1, 1, 1, 1 / gamma, 1 / gamma, 1 / gamma] * jordanBlock6 a alpha gamma).mulVec x) := by
  have hA : jordanBlock6 a alpha gamma = jordanBlockN 3 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock6, jordanBlockN]
  have hM : Matrix.diagonal ![1, 1, 1, 1 / gamma, 1 / gamma, 1 / gamma] = jordanDiagMetricN 3 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanDiagMetricN, hle]
  rw [hA, hM]; exact jordanN_spd_all_m 3 (by omega) a alpha gamma ha hal hgam

private lemma jordan4_gt_spd (a alpha gamma : ℝ) (ha : 0 < a) (hal : 0 < alpha) (hgam : 0 < gamma)
    (hgt : a * alpha < gamma) : let rho := gamma / (a * alpha); ∀ x : Fin 4 → ℝ, x ≠ 0 →
      0 < dotProduct x (((jordanBlock4 a alpha gamma)ᵀ * Matrix.diagonal ![1, rho ^ 2, 1 / (a * alpha), rho ^ 2 / (a * alpha)] +
        Matrix.diagonal ![1, rho ^ 2, 1 / (a * alpha), rho ^ 2 / (a * alpha)] * jordanBlock4 a alpha gamma).mulVec x) := by
  have hA : jordanBlock4 a alpha gamma = jordanBlockN 2 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock4, jordanBlockN]
  have hM : Matrix.diagonal ![1, (gamma / (a * alpha)) ^ 2, 1 / (a * alpha), (gamma / (a * alpha)) ^ 2 / (a * alpha)] =
      jordanDiagMetricN 2 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanDiagMetricN, not_le.mpr hgt]
  dsimp only; rw [hA, hM]; exact jordanN_spd_all_m 2 (by omega) a alpha gamma ha hal hgam

private lemma jordan6_gt_spd (a alpha gamma : ℝ) (ha : 0 < a) (hal : 0 < alpha) (hgam : 0 < gamma)
    (hgt : a * alpha < gamma) : let rho := gamma / (a * alpha); ∀ x : Fin 6 → ℝ, x ≠ 0 →
      0 < dotProduct x (((jordanBlock6 a alpha gamma)ᵀ * Matrix.diagonal ![1, rho ^ 2, rho ^ 4, 1 / (a * alpha), rho ^ 2 / (a * alpha), rho ^ 4 / (a * alpha)] +
        Matrix.diagonal ![1, rho ^ 2, rho ^ 4, 1 / (a * alpha), rho ^ 2 / (a * alpha), rho ^ 4 / (a * alpha)] * jordanBlock6 a alpha gamma).mulVec x) := by
  have hA : jordanBlock6 a alpha gamma = jordanBlockN 3 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock6, jordanBlockN]
  have hM : Matrix.diagonal ![1, (gamma / (a * alpha)) ^ 2, (gamma / (a * alpha)) ^ 4, 1 / (a * alpha),
      (gamma / (a * alpha)) ^ 2 / (a * alpha), (gamma / (a * alpha)) ^ 4 / (a * alpha)] = jordanDiagMetricN 3 a alpha gamma := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanDiagMetricN, not_le.mpr hgt]
  dsimp only; rw [hA, hM]; exact jordanN_spd_all_m 3 (by omega) a alpha gamma ha hal hgam

private lemma hall_two_plane_schur_witness
    (n : ℕ) (hn24 : 24 ≤ n) (h4n : 4 ∣ n) (nu : ℝ) (hnu : 0 ≤ nu) (hnun2 : nu * (n : ℝ) ^ 2 ≤ 1) :
    ((n : ℕ) ^ 2 / 2 ≤
      ((Finset.Ico (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)).filter
        (fun q1 : ℤ => n / 4 ≤ q1.natAbs)).card * n) ∧
    (∀ q1 q2 : ℤ,
      -((n / 2 : ℕ) : ℤ) ≤ q1 → q1 < ((n / 2 : ℕ) : ℤ) →
      -((n / 2 : ℕ) : ℤ) ≤ q2 → q2 < ((n / 2 : ℕ) : ℤ) →
      (q1 ≠ 0 ∨ q2 ≠ 0) →
      let Q : ℕ := q1.natAbs ^ 2 + q2.natAbs ^ 2
      let se := hallSEven n nu Q
      let so := hallSOdd n nu Q
      let bq := (hallSchur2 n nu Q) 0 1
      (∀ k : ℤ, -((n / 2 : ℕ) : ℤ) ≤ k → k < ((n / 2 : ℕ) : ℤ) →
        1 ≤ hallNormalDamp nu Q k ∧ hallNormalDamp nu Q k ≤ 2) ∧
      (1 / 2 : ℝ) ≤ se ∧
      (2 : ℝ) / ((Q : ℝ) + 5) ≤ so ∧ so ≤ (8 : ℝ) / (Q : ℝ) ∧
      hallGreen2 n nu Q * hallSchur2 n nu Q = 1 ∧
      bq = ((n : ℝ) / 4) * (1 / se - 1 / so) ∧
      |bq| ≤ (n : ℝ) * ((Q : ℝ) + 9) / 8 ∧
      (n : ℝ) * ((Q : ℝ) + 9) / 8 ≤ (n : ℝ) ^ 3 / 8 ∧
      (32 ≤ Q → (n : ℝ) * (Q : ℝ) / 64 ≤ |bq|) ∧
      (n / 4 ≤ q1.natAbs →
        32 ≤ Q ∧ (n : ℝ) ^ 3 / 1024 ≤ |bq| ∧ (1 / 128 : ℝ) * ((n : ℝ) ^ 3 / 8) ≤ |bq|)) := by
  obtain ⟨m, rfl⟩ := h4n
  have hm6 : 6 ≤ m := by omega
  have hn_pos : (0 : ℝ) < (4 * m : ℕ) := by positivity
  refine ⟨?_, ?_⟩
  · have hsub1 : Finset.Ico (-((2 * m : ℕ) : ℤ)) (-((m : ℕ) : ℤ)) ⊆
        (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun q1 : ℤ => (4 * m) / 4 ≤ q1.natAbs) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      omega
    have hsub2 : Finset.Ico ((m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) ⊆
        (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun q1 : ℤ => (4 * m) / 4 ≤ q1.natAbs) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      omega
    have hdisj : Disjoint
        (Finset.Ico (-((2 * m : ℕ) : ℤ)) (-((m : ℕ) : ℤ)))
        (Finset.Ico ((m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1 hx2
      omega
    have hcard_ge : 2 * m ≤
        ((Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun q1 : ℤ => (4 * m) / 4 ≤ q1.natAbs)).card := by
      have hun := Finset.union_subset hsub1 hsub2
      have hc := Finset.card_le_card hun
      rw [Finset.card_union_of_disjoint hdisj, Int.card_Ico, Int.card_Ico] at hc
      omega
    have hmul := Nat.mul_le_mul_right (4 * m) hcard_ge
    have heq : (4 * m) ^ 2 / 2 = 2 * m * (4 * m) := by
      rw [show (4 * m) ^ 2 = 2 * (2 * m * (4 * m)) by ring, Nat.mul_div_right _ (by norm_num)]
    omega
  · intro q1 q2 hq1lo hq1hi hq2lo hq2hi hqne
    dsimp only
    set Q : ℕ := q1.natAbs ^ 2 + q2.natAbs ^ 2
    have hq1_abs : q1.natAbs ≤ 2 * m := by omega
    have hq2_abs : q2.natAbs ≤ 2 * m := by omega
    have hQ_pos_nat : 1 ≤ Q := by
      rcases hqne with h1 | h2
      · have : 1 ≤ q1.natAbs := Int.natAbs_pos.mpr h1
        have : 1 ≤ q1.natAbs ^ 2 := by nlinarith
        omega
      · have : 1 ≤ q2.natAbs := Int.natAbs_pos.mpr h2
        have : 1 ≤ q2.natAbs ^ 2 := by nlinarith
        omega
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hQ_le : Q ≤ 8 * m ^ 2 := by
      have h1 : q1.natAbs ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hq1_abs 2
      have h2 : q2.natAbs ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hq2_abs 2
      have h3 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    have hdk_bounds : ∀ k : ℤ, -(((4 * m) / 2 : ℕ) : ℤ) ≤ k → k < (((4 * m) / 2 : ℕ) : ℤ) →
        1 ≤ hallNormalDamp nu Q k ∧ hallNormalDamp nu Q k ≤ 2 := by
      intro k hklo hkhi
      unfold hallNormalDamp
      have hk_abs : k.natAbs ≤ 2 * m := by omega
      have hk2 : (k : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
        have h1 : (k.natAbs : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk_abs
        have h2 : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
          have hk_int : k ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
          have hcast := congrArg (Int.cast : ℤ → ℝ) hk_int
          simp only [Int.cast_pow, Int.cast_natCast] at hcast
          exact hcast
        rw [h2]; nlinarith
      have hQ_r : (Q : ℝ) ≤ 8 * (m : ℝ) ^ 2 := by exact_mod_cast hQ_le
      have hsum_le : (Q : ℝ) + (k : ℝ) ^ 2 ≤ ((4 * m : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      constructor
      · have : 0 ≤ nu * ((Q : ℝ) + (k : ℝ) ^ 2) := by positivity
        linarith
      · have : nu * ((Q : ℝ) + (k : ℝ) ^ 2) ≤ nu * ((4 * m : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le hnu
        linarith
    have hterm_pos : ∀ k : ℤ, -(((4 * m) / 2 : ℕ) : ℤ) ≤ k → k < (((4 * m) / 2 : ℕ) : ℤ) →
        0 < hallModeTerm nu Q k := by
      intro k hklo hkhi
      have hdk := (hdk_bounds k hklo hkhi).1
      unfold hallModeTerm
      positivity
    have hse_ge : (1 / 2 : ℝ) ≤ hallSEven (4 * m) nu Q := by
      unfold hallSEven
      have h0_mem : (0 : ℤ) ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun k : ℤ => k % 2 = 0) := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, by norm_num⟩
      have hle_sum : hallModeTerm nu Q 0 ≤
          ∑ k ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
            (fun k : ℤ => k % 2 = 0), hallModeTerm nu Q k := by
        refine Finset.single_le_sum (fun k hk => ?_) h0_mem
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        exact (hterm_pos k hk.1.1 hk.1.2).le
      have hd0 := hdk_bounds 0 (by omega) (by omega)
      have hg0 : (1 / 2 : ℝ) ≤ hallModeTerm nu Q 0 := by
        unfold hallModeTerm
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul, add_zero]
        have hd0_pos : 0 < hallNormalDamp nu Q 0 := by linarith
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    have hso_ge : (2 : ℝ) / ((Q : ℝ) + 5) ≤ hallSOdd (4 * m) nu Q := by
      unfold hallSOdd
      have h1_mem : (1 : ℤ) ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun k : ℤ => k % 2 ≠ 0) := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, by norm_num⟩
      have hm1_mem : (-1 : ℤ) ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun k : ℤ => k % 2 ≠ 0) := by
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, by norm_num⟩
      have hpair_sub : ({1, -1} : Finset ℤ) ⊆
          (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
            (fun k : ℤ => k % 2 ≠ 0) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair_le : hallModeTerm nu Q 1 + hallModeTerm nu Q (-1) ≤
          ∑ k ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
            (fun k : ℤ => k % 2 ≠ 0), hallModeTerm nu Q k := by
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun k hk _ => by
          rw [Finset.mem_filter, Finset.mem_Ico] at hk
          exact (hterm_pos k hk.1.1 hk.1.2).le)
        rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)] at hs
        exact hs
      have hterm1 : (1 : ℝ) / ((Q : ℝ) + 5) ≤ hallModeTerm nu Q 1 := by
        have hd := hdk_bounds 1 (by omega) (by omega)
        unfold hallModeTerm
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simp only [Int.cast_one, one_pow, one_mul]
        nlinarith
      have htermm1 : (1 : ℝ) / ((Q : ℝ) + 5) ≤ hallModeTerm nu Q (-1) := by
        have hd := hdk_bounds (-1) (by omega) (by omega)
        unfold hallModeTerm
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simp only [Int.cast_neg, Int.cast_one, neg_sq, one_pow, one_mul]
        nlinarith
      linarith [show (1 : ℝ) / ((Q : ℝ) + 5) + 1 / ((Q : ℝ) + 5) = 2 / ((Q : ℝ) + 5) by ring]
    have hso_le : hallSOdd (4 * m) nu Q ≤ (8 : ℝ) / (Q : ℝ) := by
      unfold hallSOdd
      have hterm_le : ∀ k : ℤ, k ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun k : ℤ => k % 2 ≠ 0) →
          hallModeTerm nu Q k ≤ (2 / (Q : ℝ)) * (1 / (k : ℝ) ^ 2) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        have hd := hdk_bounds k hk.1.1 hk.1.2
        have hk_ne : (k : ℝ) ≠ 0 := by
          intro h0
          have hk0 : k = 0 := Int.cast_eq_zero.mp h0
          rw [hk0] at hk; norm_num at hk
        have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero hk_ne
        unfold hallModeTerm
        have hden_ge : (k : ℝ) ^ 2 * (Q : ℝ) ≤
            (hallNormalDamp nu Q k) ^ 2 + (k : ℝ) ^ 2 * ((Q : ℝ) + (k : ℝ) ^ 2) := by nlinarith
        calc hallNormalDamp nu Q k / ((hallNormalDamp nu Q k) ^ 2 + (k : ℝ) ^ 2 * ((Q : ℝ) + (k : ℝ) ^ 2))
            ≤ 2 / ((k : ℝ) ^ 2 * (Q : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have h1 : hallNormalDamp nu Q k * ((k : ℝ) ^ 2 * (Q : ℝ)) ≤ 2 * ((k : ℝ) ^ 2 * (Q : ℝ)) :=
                mul_le_mul_of_nonneg_right hd.2 (by positivity)
              have h2 : 2 * ((k : ℝ) ^ 2 * (Q : ℝ)) ≤
                  2 * ((hallNormalDamp nu Q k) ^ 2 + (k : ℝ) ^ 2 * ((Q : ℝ) + (k : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hden_ge (by norm_num)
              exact le_trans h1 h2
          _ = (2 / (Q : ℝ)) * (1 / (k : ℝ) ^ 2) := by ring
      have hsum_le1 := Finset.sum_le_sum hterm_le
      rw [← Finset.mul_sum] at hsum_le1
      set Spos := (Finset.range m).image (fun j : ℕ => (2 * (j : ℤ) + 1))
      set Sneg := (Finset.range m).image (fun j : ℕ => -(2 * (j : ℤ) + 1))
      have hcover : (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
          (fun k : ℤ => k % 2 ≠ 0) ⊆ Spos ∪ Sneg := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        rw [Finset.mem_union]
        by_cases hkn : 0 ≤ k
        · left
          rw [Finset.mem_image]
          refine ⟨((k - 1) / 2).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · right
          rw [Finset.mem_image]
          refine ⟨((-k - 1) / 2).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      have hdisj : Disjoint Spos Sneg := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨j1, _, rfl⟩
        rcases hx2 with ⟨j2, _, h⟩
        omega
      have hsum_inv :
          ∑ k ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
            (fun k : ℤ => k % 2 ≠ 0), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 3 := by
        have h1 :
            ∑ k ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
              (fun k : ℤ => k % 2 ≠ 0), (1 : ℝ) / (k : ℝ) ^ 2 ≤
            ∑ k ∈ Spos ∪ Sneg, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun k _ _ => by positivity)
        rw [Finset.sum_union hdisj] at h1
        have hinj1 : Function.Injective (fun j : ℕ => (2 * (j : ℤ) + 1)) := by
          intro a b h
          have : (a : ℤ) = (b : ℤ) := by linarith
          exact Int.ofNat.inj this
        have hinj2 : Function.Injective (fun j : ℕ => -(2 * (j : ℤ) + 1)) := by
          intro a b h
          have : (a : ℤ) = (b : ℤ) := by linarith
          exact Int.ofNat.inj this
        have hs1 : ∑ k ∈ Spos, (1 : ℝ) / (k : ℝ) ^ 2 =
            ∑ j ∈ Finset.range m, (1 : ℝ) / ((2 * (j : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj1 h)]
          apply Finset.sum_congr rfl; intro j _; push_cast; rfl
        have hs2 : ∑ k ∈ Sneg, (1 : ℝ) / (k : ℝ) ^ 2 =
            ∑ j ∈ Finset.range m, (1 : ℝ) / ((2 * (j : ℝ) + 1) ^ 2) := by
          rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
          apply Finset.sum_congr rfl; intro j _; push_cast; ring
        have hbound := odd_inv_sq_sum_le m
        have hpos_m : (0 : ℝ) < 1 / (2 * (m : ℝ) + 1) := by positivity
        linarith
      have h2Q : (0 : ℝ) ≤ 2 / (Q : ℝ) := by positivity
      have hmul : (2 / (Q : ℝ)) *
          ∑ k ∈ (Finset.Ico (-(((4 * m) / 2 : ℕ) : ℤ)) (((4 * m) / 2 : ℕ) : ℤ)).filter
            (fun k : ℤ => k % 2 ≠ 0), (1 : ℝ) / (k : ℝ) ^ 2 ≤ (2 / (Q : ℝ)) * 3 :=
        mul_le_mul_of_nonneg_left hsum_inv h2Q
      have h68 : (2 / (Q : ℝ)) * 3 ≤ 8 / (Q : ℝ) := by
        rw [show (2 / (Q : ℝ)) * 3 = 6 / (Q : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hQ_pos.le
      linarith
    have hse_pos : 0 < hallSEven (4 * m) nu Q := by linarith
    have hso_pos : 0 < hallSOdd (4 * m) nu Q := lt_of_lt_of_le (by positivity) hso_ge
    have hinv : hallGreen2 (4 * m) nu Q * hallSchur2 (4 * m) nu Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [hallGreen2, hallSchur2, Matrix.mul_apply, Fin.sum_univ_two]
         field_simp [hn_pos.ne', hse_pos.ne', hso_pos.ne']
         ring)
    have hbq_eq : (hallSchur2 (4 * m) nu Q) 0 1 =
        (((4 * m : ℕ) : ℝ) / 4) * (1 / hallSEven (4 * m) nu Q - 1 / hallSOdd (4 * m) nu Q) := by
      simp [hallSchur2]
    have hinv_se : 1 / hallSEven (4 * m) nu Q ≤ 2 := by
      rw [div_le_iff₀ hse_pos]; linarith
    have hinv_so_le : 1 / hallSOdd (4 * m) nu Q ≤ ((Q : ℝ) + 5) / 2 := by
      rw [div_le_iff₀ hso_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) + 5)).mp hso_ge
      linarith
    have hinv_so_ge : (Q : ℝ) / 8 ≤ 1 / hallSOdd (4 * m) nu Q := by
      rw [le_div_iff₀ hso_pos]
      have := (le_div_iff₀ hQ_pos).mp hso_le
      linarith
    have hbq_upper : |(hallSchur2 (4 * m) nu Q) 0 1| ≤
        ((4 * m : ℕ) : ℝ) * ((Q : ℝ) + 9) / 8 := by
      rw [hbq_eq, abs_mul, abs_of_pos (by positivity)]
      have habs_diff : |1 / hallSEven (4 * m) nu Q - 1 / hallSOdd (4 * m) nu Q| ≤
          1 / hallSEven (4 * m) nu Q + 1 / hallSOdd (4 * m) nu Q := by
        rw [abs_le]
        constructor
        · have : 0 < 1 / hallSEven (4 * m) nu Q := by positivity
          linarith
        · have : 0 < 1 / hallSOdd (4 * m) nu Q := by positivity
          linarith
      have hsum_le : 1 / hallSEven (4 * m) nu Q + 1 / hallSOdd (4 * m) nu Q ≤ ((Q : ℝ) + 9) / 2 := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left (le_trans habs_diff hsum_le)
        (by positivity : (0 : ℝ) ≤ ((4 * m : ℕ) : ℝ) / 4)
      linarith [show ((4 * m : ℕ) : ℝ) / 4 * (((Q : ℝ) + 9) / 2) =
          ((4 * m : ℕ) : ℝ) * ((Q : ℝ) + 9) / 8 by ring]
    have hQ9_le : ((4 * m : ℕ) : ℝ) * ((Q : ℝ) + 9) / 8 ≤ ((4 * m : ℕ) : ℝ) ^ 3 / 8 := by
      have hQ9 : (Q : ℝ) + 9 ≤ ((4 * m : ℕ) : ℝ) ^ 2 := by
        have hm2_ge : 36 ≤ m ^ 2 := Nat.pow_le_pow_left hm6 2
        have : Q + 9 ≤ (4 * m) ^ 2 := by
          have : (4 * m) ^ 2 = 16 * m ^ 2 := by ring
          omega
        exact_mod_cast this
      have hmul := mul_le_mul_of_nonneg_left hQ9 (by positivity : (0 : ℝ) ≤ ((4 * m : ℕ) : ℝ) / 8)
      linarith [show ((4 * m : ℕ) : ℝ) / 8 * ((Q : ℝ) + 9) =
          ((4 * m : ℕ) : ℝ) * ((Q : ℝ) + 9) / 8 by ring,
        show ((4 * m : ℕ) : ℝ) / 8 * ((4 * m : ℕ) : ℝ) ^ 2 = ((4 * m : ℕ) : ℝ) ^ 3 / 8 by ring]
    have hlo_32 : 32 ≤ Q → ((4 * m : ℕ) : ℝ) * (Q : ℝ) / 64 ≤ |(hallSchur2 (4 * m) nu Q) 0 1| := by
      intro hQ32
      have hQ32r : (32 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ32
      rw [hbq_eq, abs_mul, abs_of_pos (by positivity)]
      have hdiff_ge : (Q : ℝ) / 16 ≤ 1 / hallSOdd (4 * m) nu Q - 1 / hallSEven (4 * m) nu Q := by
        linarith
      have habs_ge : (Q : ℝ) / 16 ≤ |1 / hallSEven (4 * m) nu Q - 1 / hallSOdd (4 * m) nu Q| := by
        rw [abs_sub_comm]
        exact le_trans hdiff_ge (le_abs_self _)
      have hmul_ge := mul_le_mul_of_nonneg_left habs_ge
        (by positivity : (0 : ℝ) ≤ ((4 * m : ℕ) : ℝ) / 4)
      linarith [show ((4 * m : ℕ) : ℝ) / 4 * ((Q : ℝ) / 16) = ((4 * m : ℕ) : ℝ) * (Q : ℝ) / 64 by ring]
    refine ⟨hdk_bounds, hse_ge, hso_ge, hso_le, hinv, hbq_eq, hbq_upper, hQ9_le, hlo_32, ?_⟩
    intro hq1_hi
    have hq1_m : m ≤ q1.natAbs := by omega
    have hQ_m2 : m ^ 2 ≤ Q := by
      have : m ^ 2 ≤ q1.natAbs ^ 2 := Nat.pow_le_pow_left hq1_m 2
      omega
    have hQ32 : 32 ≤ Q := by
      have : 36 ≤ m ^ 2 := Nat.pow_le_pow_left hm6 2
      omega
    have hlo := hlo_32 hQ32
    have hQm2r : (m : ℝ) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hQ_m2
    have hcube : ((4 * m : ℕ) : ℝ) ^ 3 / 1024 ≤ ((4 * m : ℕ) : ℝ) * (Q : ℝ) / 64 := by
      have hmul := mul_le_mul_of_nonneg_left hQm2r (by positivity : (0 : ℝ) ≤ ((4 * m : ℕ) : ℝ) / 64)
      have hl : ((4 * m : ℕ) : ℝ) ^ 3 / 1024 = ((4 * m : ℕ) : ℝ) / 64 * (m : ℝ) ^ 2 := by
        push_cast; ring
      have hr : ((4 * m : ℕ) : ℝ) / 64 * (Q : ℝ) = ((4 * m : ℕ) : ℝ) * (Q : ℝ) / 64 := by ring
      linarith
    refine ⟨hQ32, le_trans hcube hlo, ?_⟩
    linarith

/-- Structured Accretivity Metrics, Chordal Path Counterexample vs.
Sum-of-Cliques, Generalized Unequal-Dissipation Jordan Threshold, and All-`n` Two-Plane Hall
Fourier Schur Witness:
1. Scalar factor-rescaling `A = [[1, t], [-1/t, 1]]` (`t, p, q > 0`):
   `A^T diag(p, q) + diag(p, q) A` is strictly SPD iff `(t^2 - q / p)^2 < 4 (q / p) t^2`, with
   exact cross-block cancellation at `q = p t^2` yielding `diag(2 p, 2 q)`.
2. `4 x 4` sparse cancellation: for every `a, alpha > 0` and every symmetric `2 x 2` SPD matrix `G`,
   `M = diag(G, I_2)` satisfies `A^T M + M A = diag(2 a G, 2 alpha I_2)` (strictly SPD, zero
   cross-block coupling).
3. `3 x 3` chordal path counterexample vs. sum-of-cliques:
   `chordalBad3` has both `2 x 2` clique minors equal to `19 / 100 > 0`, yet `det(chordalBad3) = -31 / 50 < 0`
   with `v = ![-9, 10, -9]` giving `v^T chordalBad3 v = -62 < 0`; meanwhile `chordalGood3`
   admits an exact PSD sum-of-cliques decomposition `E_1^T Z_1 E_1 + E_2^T Z_2 E_2` proving
   `∀ x ≠ 0, 0 < x^T chordalGood3 x`.
4. Sharp all-length unequal-dissipation Jordan threshold `gamma_c = a alpha`:
   - for `gamma ≤ a alpha`, the fixed unscaled metric `M_fix = diag(I_m, gamma^{-1} I_m)` renders
     `A_m^T M_fix + M_fix A_m` strictly SPD for EVERY chain length `m ≥ 1` (and explicitly on `m = 2, 3`);
   - sharp converse for `M_fix`: for EVERY `gamma > a alpha` and every `m ≥ 1`, `x = (1/a, ..., 1/a, -1, ..., -1)`
     has `x^T (A_m^T M_fix + M_fix A_m) x = 2 / a + 2 m (alpha / gamma - 1 / a)`, which is strictly
     negative for all `m > gamma / (gamma - a alpha)` (and such `m ≥ 1` always exists);
   - geometric rescaling `P_{jj} = (gamma / (a alpha))^{2 j}`, `Q_{jj} = P_{jj} / (a alpha)` restores
     strict SPD for EVERY `m ≥ 1` when `gamma > a alpha`;
   - exact tridiagonal determinant `Matrix.det (normJordanSym k) = tridiagMinor k = k + 1 > 0` for all `k`.
5. All-`n` parity-sum Schur witness (Prop. 2.3; identifying `hallGreen2`/`hallSchur2` with the
   physical two-plane retained-polarization Hall Green/Schur blocks is an external Fourier premise):
   for EVERY `n : ℕ` (`24 ≤ n, 4 ∣ n`), EVERY `nu : ℝ` (`0 ≤ nu, nu * n^2 ≤ 1`), and EVERY nonzero
   tangential mode `(q1, q2) ∈ [-n/2, n/2)^2` (`Q = q1.natAbs^2 + q2.natAbs^2`):
   - `1 ≤ d_k ≤ 2`, `1 / 2 ≤ s_even`, `2 / (Q + 5) ≤ s_odd ≤ 8 / Q`, exact inverse
     `hallGreen2 n nu Q * hallSchur2 n nu Q = 1`, `b_q = (n / 4) (1 / s_even - 1 / s_odd)`;
   - `|b_q| ≤ n (Q + 9) / 8 ≤ n^3 / 8`, high-band floor `32 ≤ Q → n Q / 64 ≤ |b_q|` and
     `n / 4 ≤ q1.natAbs → 32 ≤ Q ∧ n^3 / 1024 ≤ |b_q| ∧ (1 / 128) * (n^3 / 8) ≤ |b_q|`;
   - high-mode count floor: `n^2 / 2 ≤ ((Finset.Ico (-(n/2 : ℤ)) (n/2 : ℤ)).filter (fun q1 => n/4 ≤ q1.natAbs)).card * n`. -/
theorem metrics_chordal_jordan_and_hall_schur :
    -- (1) Scalar factor-rescaling iff and exact cancellation:
    ((∀ t p q : ℝ, 0 < t → 0 < p → 0 < q →
       let A := factorRescalingOp t
       let M := Matrix.diagonal ![p, q]
       let R := Aᵀ * M + M * A
       ((∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (R.mulVec x)) ↔
          (t ^ 2 - q / p) ^ 2 < 4 * (q / p) * t ^ 2) ∧
       (q = p * t ^ 2 → R = Matrix.diagonal ![2 * p, 2 * q]))) ∧
    -- (2) 4 x 4 sparse cancellation for any 2 x 2 symmetric SPD G:
    ((∀ a alpha : ℝ, 0 < a → 0 < alpha → ∀ G : Matrix (Fin 2) (Fin 2) ℝ,
       Gᵀ = G → (∀ u : Fin 2 → ℝ, u ≠ 0 → 0 < dotProduct u (G.mulVec u)) →
       let A := sparseCancelOp4 a alpha G
       let M := sparseCancelMetric4 G
       let R := Aᵀ * M + M * A
       (R = ![![2 * a * G 0 0, 2 * a * G 0 1, 0, 0],
              ![2 * a * G 1 0, 2 * a * G 1 1, 0, 0],
              ![0, 0, 2 * alpha, 0],
              ![0, 0, 0, 2 * alpha]]) ∧
       (∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < dotProduct x (R.mulVec x)))) ∧
    -- (3) Chordal zero-fill counterexample vs. sum-of-cliques SPD:
    ((chordalBad3 0 0 * chordalBad3 1 1 - chordalBad3 0 1 * chordalBad3 1 0 = 19 / 100 ∧
      chordalBad3 1 1 * chordalBad3 2 2 - chordalBad3 1 2 * chordalBad3 2 1 = 19 / 100 ∧
      Matrix.det chordalBad3 = -31 / 50 ∧
      dotProduct ![-9, 10, -9] (chordalBad3.mulVec ![-9, 10, -9]) = -62) ∧
     (let E1 : Matrix (Fin 2) (Fin 3) ℝ := ![![1, 0, 0], ![0, 1, 0]]
      let E2 : Matrix (Fin 2) (Fin 3) ℝ := ![![0, 1, 0], ![0, 0, 1]]
      let Z1 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 3 / 2]]
      let Z2 : Matrix (Fin 2) (Fin 2) ℝ := ![![3 / 2, 1], ![1, 2]]
      chordalGood3 = E1ᵀ * Z1 * E1 + E2ᵀ * Z2 * E2 ∧
      (∀ u : Fin 2 → ℝ, u ≠ 0 → 0 < dotProduct u (Z1.mulVec u) ∧ 0 < dotProduct u (Z2.mulVec u)) ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < dotProduct x (chordalGood3.mulVec x)))) ∧
    -- (4) Generalized unequal-dissipation Jordan threshold (m = 2, 3 AND ALL m >= 1) plus
    --     exact tridiagonal determinant Matrix.det (normJordanSym k) = tridiagMinor k = k + 1:
    ((∀ a alpha gamma : ℝ, 0 < a → 0 < alpha → 0 < gamma →
       (gamma ≤ a * alpha →
         let M4 := Matrix.diagonal ![1, 1, 1 / gamma, 1 / gamma]
         let M6 := Matrix.diagonal ![1, 1, 1, 1 / gamma, 1 / gamma, 1 / gamma]
         (∀ x : Fin 4 → ℝ, x ≠ 0 →
           0 < dotProduct x (((jordanBlock4 a alpha gamma)ᵀ * M4 + M4 * jordanBlock4 a alpha gamma).mulVec x)) ∧
         (∀ x : Fin 6 → ℝ, x ≠ 0 →
           0 < dotProduct x (((jordanBlock6 a alpha gamma)ᵀ * M6 + M6 * jordanBlock6 a alpha gamma).mulVec x))) ∧
       (a * alpha < gamma →
         let rho := gamma / (a * alpha)
         let M4 := Matrix.diagonal ![1, rho ^ 2, 1 / (a * alpha), rho ^ 2 / (a * alpha)]
         let M6 := Matrix.diagonal ![1, rho ^ 2, rho ^ 4,
           1 / (a * alpha), rho ^ 2 / (a * alpha), rho ^ 4 / (a * alpha)]
         (∀ x : Fin 4 → ℝ, x ≠ 0 →
           0 < dotProduct x (((jordanBlock4 a alpha gamma)ᵀ * M4 + M4 * jordanBlock4 a alpha gamma).mulVec x)) ∧
         (∀ x : Fin 6 → ℝ, x ≠ 0 →
           0 < dotProduct x (((jordanBlock6 a alpha gamma)ᵀ * M6 + M6 * jordanBlock6 a alpha gamma).mulVec x))) ∧
       (∀ m : ℕ, 0 < m → ∀ x : Fin (2 * m) → ℝ, x ≠ 0 →
         0 < dotProduct x (((jordanBlockN m a alpha gamma)ᵀ * jordanDiagMetricN m a alpha gamma +
           jordanDiagMetricN m a alpha gamma * jordanBlockN m a alpha gamma).mulVec x)) ∧
       (a * alpha < gamma →
         let Mfix : ∀ m : ℕ, Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
           fun m => Matrix.diagonal (fun i => if i.1 < m then (1 : ℝ) else 1 / gamma)
         let xvec : ∀ m : ℕ, Fin (2 * m) → ℝ := fun m i => if i.1 < m then 1 / a else -1
         (∀ m : ℕ, 0 < m → xvec m ≠ 0 ∧
           dotProduct (xvec m) (((jordanBlockN m a alpha gamma)ᵀ * Mfix m +
             Mfix m * jordanBlockN m a alpha gamma).mulVec (xvec m)) =
             2 / a + 2 * (m : ℝ) * (alpha / gamma - 1 / a) ∧
           (gamma < (m : ℝ) * (gamma - a * alpha) →
             dotProduct (xvec m) (((jordanBlockN m a alpha gamma)ᵀ * Mfix m +
               Mfix m * jordanBlockN m a alpha gamma).mulVec (xvec m)) < 0)) ∧
         (∃ m : ℕ, 0 < m ∧
           dotProduct (xvec m) (((jordanBlockN m a alpha gamma)ᵀ * Mfix m +
             Mfix m * jordanBlockN m a alpha gamma).mulVec (xvec m)) < 0))) ∧
     (∀ k : ℕ, Matrix.det (normJordanSym k) = (tridiagMinor k : ℝ) ∧ tridiagMinor k = k + 1)) ∧
    -- (5) All-n Prop. 2.3 two-plane Hall Fourier Schur witness:
    (∀ n : ℕ, 24 ≤ n → 4 ∣ n → ∀ nu : ℝ, 0 ≤ nu → nu * (n : ℝ) ^ 2 ≤ 1 →
       ((n : ℕ) ^ 2 / 2 ≤
         ((Finset.Ico (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)).filter
           (fun q1 : ℤ => n / 4 ≤ q1.natAbs)).card * n) ∧
       (∀ q1 q2 : ℤ,
         -((n / 2 : ℕ) : ℤ) ≤ q1 → q1 < ((n / 2 : ℕ) : ℤ) →
         -((n / 2 : ℕ) : ℤ) ≤ q2 → q2 < ((n / 2 : ℕ) : ℤ) →
         (q1 ≠ 0 ∨ q2 ≠ 0) →
         let Q : ℕ := q1.natAbs ^ 2 + q2.natAbs ^ 2
         let se := hallSEven n nu Q
         let so := hallSOdd n nu Q
         let bq := (hallSchur2 n nu Q) 0 1
         (∀ k : ℤ, -((n / 2 : ℕ) : ℤ) ≤ k → k < ((n / 2 : ℕ) : ℤ) →
           1 ≤ hallNormalDamp nu Q k ∧ hallNormalDamp nu Q k ≤ 2) ∧
         (1 / 2 : ℝ) ≤ se ∧
         (2 : ℝ) / ((Q : ℝ) + 5) ≤ so ∧ so ≤ (8 : ℝ) / (Q : ℝ) ∧
         hallGreen2 n nu Q * hallSchur2 n nu Q = 1 ∧
         bq = ((n : ℝ) / 4) * (1 / se - 1 / so) ∧
         |bq| ≤ (n : ℝ) * ((Q : ℝ) + 9) / 8 ∧
         (n : ℝ) * ((Q : ℝ) + 9) / 8 ≤ (n : ℝ) ^ 3 / 8 ∧
         (32 ≤ Q → (n : ℝ) * (Q : ℝ) / 64 ≤ |bq|) ∧
         (n / 4 ≤ q1.natAbs →
           32 ≤ Q ∧ (n : ℝ) ^ 3 / 1024 ≤ |bq| ∧ (1 / 128 : ℝ) * ((n : ℝ) ^ 3 / 8) ≤ |bq|))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Scalar factor-rescaling
    intro t p q ht hp hq
    dsimp only
    have hR : ∀ x : Fin 2 → ℝ,
        dotProduct x (((factorRescalingOp t)ᵀ * Matrix.diagonal ![p, q] +
          Matrix.diagonal ![p, q] * factorRescalingOp t).mulVec x) =
          2 * p * x 0 ^ 2 + 2 * (p * t - q / t) * x 0 * x 1 + 2 * q * x 1 ^ 2 := by
      intro x
      simp [factorRescalingOp, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    constructor
    · constructor
      · intro hspd
        have hne : ![-(p * t - q / t), 2 * p] ≠ (0 : Fin 2 → ℝ) := by
          intro h0
          have := congrFun h0 1
          simp at this
          linarith
        have hpos := hspd _ hne
        rw [hR] at hpos
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hpos
        have hid :
            2 * p * (-(p * t - q / t)) ^ 2 + 2 * (p * t - q / t) * -(p * t - q / t) * (2 * p) +
              2 * q * (2 * p) ^ 2 =
              2 * p ^ 3 / t ^ 2 * (4 * (q / p) * t ^ 2 - (t ^ 2 - q / p) ^ 2) := by
          field_simp; ring
        rw [hid] at hpos
        have hfac : 0 < 2 * p ^ 3 / t ^ 2 := by positivity
        nlinarith
      · intro hcond x hx
        rw [hR]
        have hdisc : 0 < 4 * p * q - (p * t - q / t) ^ 2 := by
          have hid : 4 * p * q - (p * t - q / t) ^ 2 =
              (p ^ 2 / t ^ 2) * (4 * (q / p) * t ^ 2 - (t ^ 2 - q / p) ^ 2) := by
            field_simp
          rw [hid]
          exact mul_pos (by positivity) (by linarith)
        have hcompl :
            2 * p * (2 * p * x 0 ^ 2 + 2 * (p * t - q / t) * x 0 * x 1 + 2 * q * x 1 ^ 2) =
              (2 * p * x 0 + (p * t - q / t) * x 1) ^ 2 +
                (4 * p * q - (p * t - q / t) ^ 2) * x 1 ^ 2 := by ring
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := by
            intro h0; apply hx; ext i; fin_cases i <;> simp [h0, hx1]
          have : 0 < 2 * p * x 0 ^ 2 := by positivity
          rw [hx1]; nlinarith
        · have h1 : 0 < (4 * p * q - (p * t - q / t) ^ 2) * x 1 ^ 2 :=
            mul_pos hdisc (sq_pos_of_ne_zero hx1)
          have h2 : 0 ≤ (2 * p * x 0 + (p * t - q / t) * x 1) ^ 2 := sq_nonneg _
          nlinarith
    · intro hqeq
      ext i j
      fin_cases i <;> fin_cases j
      · simp [factorRescalingOp, Matrix.mul_apply, Fin.sum_univ_two, hqeq]; ring
      · simp [factorRescalingOp, Matrix.mul_apply, Fin.sum_univ_two, hqeq]; field_simp; ring
      · simp [factorRescalingOp, Matrix.mul_apply, Fin.sum_univ_two, hqeq]; field_simp; ring
      · simp [factorRescalingOp, Matrix.mul_apply, Fin.sum_univ_two, hqeq]; ring
  · -- (2) 4 x 4 sparse cancellation
    intro a alpha ha hal G hGs hGspd
    dsimp only
    have hG01 : G 1 0 = G 0 1 := by
      have := congrFun (congrFun hGs 0) 1
      simpa [Matrix.transpose_apply] using this
    have hReq :
        (sparseCancelOp4 a alpha G)ᵀ * sparseCancelMetric4 G +
          sparseCancelMetric4 G * sparseCancelOp4 a alpha G =
        ![![2 * a * G 0 0, 2 * a * G 0 1, 0, 0],
          ![2 * a * G 1 0, 2 * a * G 1 1, 0, 0],
          ![0, 0, 2 * alpha, 0],
          ![0, 0, 0, 2 * alpha]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sparseCancelOp4, sparseCancelMetric4, Matrix.mul_apply, Fin.sum_univ_four, hG01] <;> ring
    refine ⟨hReq, ?_⟩
    intro x hx
    set u : Fin 2 → ℝ := ![x 0, x 1]
    have hquad :
        dotProduct x (((sparseCancelOp4 a alpha G)ᵀ * sparseCancelMetric4 G +
          sparseCancelMetric4 G * sparseCancelOp4 a alpha G).mulVec x) =
        2 * a * dotProduct u (G.mulVec u) + 2 * alpha * (x 2 ^ 2 + x 3 ^ 2) := by
      rw [hReq]
      simp [u, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hu_nn : 0 ≤ dotProduct u (G.mulVec u) := by
      by_cases hu : u = 0
      · simp [hu]
      · exact (hGspd u hu).le
    by_cases hu : u = 0
    · have h23 : x 2 ≠ 0 ∨ x 3 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hx0 : x 0 = 0 := by simpa [u] using congrFun hu 0
        have hx1 : x 1 = 0 := by simpa [u] using congrFun hu 1
        apply hx; ext i; fin_cases i <;> simp [hx0, hx1, hall.1, hall.2]
      have hpos : 0 < x 2 ^ 2 + x 3 ^ 2 := by
        rcases h23 with h2 | h3
        · linarith [sq_pos_of_ne_zero h2, sq_nonneg (x 3)]
        · linarith [sq_pos_of_ne_zero h3, sq_nonneg (x 2)]
      nlinarith
    · have hpos := hGspd u hu
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  · -- (3) Chordal counterexample vs sum-of-cliques
    refine ⟨⟨by simp [chordalBad3]; norm_num, by simp [chordalBad3]; norm_num, ?_, ?_⟩, ?_⟩
    · rw [Matrix.det_fin_three]; simp [chordalBad3]; norm_num
    · simp [chordalBad3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
    · dsimp only
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [chordalGood3, Matrix.mul_apply, Fin.sum_univ_two]
      · intro u hu
        have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hu; ext i; fin_cases i <;> simp [hall.1, hall.2]
        have h1 : dotProduct u (Matrix.mulVec (![![(2 : ℝ), 1], ![1, 3 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) u) =
            (u 0 + u 1) ^ 2 + u 0 ^ 2 + (1 / 2) * u 1 ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        have h2 : dotProduct u (Matrix.mulVec (![![(3 / 2 : ℝ), 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ) u) =
            (u 0 + u 1) ^ 2 + (1 / 2) * u 0 ^ 2 + u 1 ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        rw [h1, h2]
        rcases hne with h0 | h1'
        · exact ⟨by nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 0 + u 1), sq_nonneg (u 1)],
                 by nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 0 + u 1), sq_nonneg (u 1)]⟩
        · exact ⟨by nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (u 0 + u 1), sq_nonneg (u 0)],
                 by nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (u 0 + u 1), sq_nonneg (u 0)]⟩
      · intro x hx
        have hq : dotProduct x (chordalGood3.mulVec x) =
            (x 0 + x 1) ^ 2 + x 0 ^ 2 + (x 1 + x 2) ^ 2 + x 2 ^ 2 + x 1 ^ 2 := by
          simp [chordalGood3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
          ring
        rw [hq]
        have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hx; ext i; fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2]
        rcases hne with h0 | h1 | h2
        · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
            sq_nonneg (x 2), sq_nonneg (x 1)]
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
            sq_nonneg (x 2), sq_nonneg (x 0)]
        · linarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2),
            sq_nonneg (x 0), sq_nonneg (x 1)]
  · -- (4) Generalized unequal-dissipation Jordan threshold (m = 2, 3 and all m >= 1) + det(normJordanSym k)
    refine ⟨?_, fun k => ⟨det_normJordanSym_eq k, tridiagMinor_eq k⟩⟩
    intro a alpha gamma ha hal hgam
    refine ⟨fun hle => ⟨jordan4_le_spd a alpha gamma ha hal hgam hle, jordan6_le_spd a alpha gamma ha hal hgam hle⟩,
            fun hgt => ⟨jordan4_gt_spd a alpha gamma ha hal hgam hgt, jordan6_gt_spd a alpha gamma ha hal hgam hgt⟩,
            fun m hm => jordanN_spd_all_m m hm a alpha gamma ha hal hgam, ?_⟩
    intro hgt; dsimp only
    have hneg : ∀ m : ℕ, 0 < m → gamma < (m : ℝ) * (gamma - a * alpha) →
        2 / a + 2 * (m : ℝ) * (alpha / gamma - 1 / a) < 0 := by
      intro m _ hmg
      have hid : 2 / a + 2 * (m : ℝ) * (alpha / gamma - 1 / a) =
          (2 / (a * gamma)) * (gamma - (m : ℝ) * (gamma - a * alpha)) := by field_simp [ha.ne', hgam.ne']; ring
      rw [hid]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨hne, heq⟩ := jordanFixedMetricN_converse m hm a alpha gamma ha hgam
      exact ⟨hne, heq, fun hmg => by rw [heq]; exact hneg m hm hmg⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt (gamma / (gamma - a * alpha))
      have hmpos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0] at hm; simp only [Nat.cast_zero] at hm
        have : 0 < gamma / (gamma - a * alpha) := div_pos hgam (by linarith)
        linarith
      have hmg : gamma < (m : ℝ) * (gamma - a * alpha) := (div_lt_iff₀ (by linarith)).mp hm
      obtain ⟨_, heq⟩ := jordanFixedMetricN_converse m hmpos a alpha gamma ha hgam
      exact ⟨m, hmpos, by rw [heq]; exact hneg m hmpos hmg⟩
  · -- (5) All-n Prop. 2.3 two-plane Hall Fourier Schur witness
    exact hall_two_plane_schur_witness

/-! ## Section 3: & (Commutator KYP Strict Gain & Anticommuting No-Gain) -/

/-- Standard `2 x 2` skew-symmetric generator `J = [[0, -1], [1, 0]]`. -/
def skewJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, -1], ![1, 0]]

/-- Concrete `6 x 6` commutator-consistent KYP epigraph matrix `L(C, E_p, E_d, omega, t)` at
`alpha = kappa^2 = 1` with `D = I_2 + omega * J`, top-left block `2 (D^T C + C D) - I_2`,
off-diagonal `-C`, middle `I_2`, channel column `E = [E_p; E_d]`, and bottom-right `t I_2`. -/
def kypEpigraph6 (C Ep Ed : Matrix (Fin 2) (Fin 2) ℝ) (omega t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let D : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) + omega • skewJ2
  let K11 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (Dᵀ * C + C * D) - (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ![![K11 0 0, K11 0 1, -C 0 0, -C 0 1, Ep 0 0, Ep 0 1],
    ![K11 1 0, K11 1 1, -C 1 0, -C 1 1, Ep 1 0, Ep 1 1],
    ![-C 0 0, -C 1 0, 1, 0, Ed 0 0, Ed 0 1],
    ![-C 0 1, -C 1 1, 0, 1, Ed 1 0, Ed 1 1],
    ![Ep 0 0, Ep 1 0, Ed 0 0, Ed 1 0, t, 0],
    ![Ep 0 1, Ep 1 1, Ed 0 1, Ed 1 1, 0, t]]

/-- noncommuting channel witness `E_p = [[2, 1/100], [0, 1/2]]`. -/
noncomputable def pollEp : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2, 1 / 100], ![0, 1 / 2]]

/-- noncommuting channel witness `E_d = diag(0, -1)`. -/
def pollEd : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 0], ![0, -1]]

/-- operator-weighted storage `C_0 = diag(2, 1/2)`. -/
noncomputable def pollC0 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2, 0], ![0, 1 / 2]]

/-- anticommuting no-gain channel `F_p = diag(1, -1)`. -/
def pollFp : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 0], ![0, -1]]

/-- anticommuting no-gain channel `F_d = [[0, 1], [1, 0]]`. -/
def pollFd : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![1, 0]]

/-- Block-diagonal intertwining orthogonal matrix `U = diag(J, J, -J)` on `ℝ^6`. -/
def intertwineU6 : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0, -1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, -1, 0]]

private lemma ldl6_spd (M : Matrix (Fin 6) (Fin 6) ℝ) (d : Fin 6 → ℝ) (y : (Fin 6 → ℝ) → Fin 6 → ℝ)
    (hd : ∀ i : Fin 6, 0 < d i)
    (hquad : ∀ x : Fin 6 → ℝ, dotProduct x (M.mulVec x) = ∑ i : Fin 6, d i * (y x i) ^ 2)
    (hinj : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, y x i = 0) → x = 0) :
    ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 < dotProduct x (M.mulVec x) := by
  intro x hx
  rw [hquad]
  have hnn : ∀ i : Fin 6, 0 ≤ d i * (y x i) ^ 2 := fun i => mul_nonneg (hd i).le (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hzero : ∀ i : Fin 6, d i * (y x i) ^ 2 = 0 := by
    intro i
    have hsum_le : ∑ j : Fin 6, d j * (y x j) ^ 2 ≤ 0 := hle
    have hsum_ge : 0 ≤ ∑ j : Fin 6, d j * (y x j) ^ 2 := Finset.sum_nonneg (fun j _ => hnn j)
    have hsum0 : ∑ j : Fin 6, d j * (y x j) ^ 2 = 0 := le_antisymm hsum_le hsum_ge
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum0 i (Finset.mem_univ i)
  have hy0 : ∀ i : Fin 6, y x i = 0 := by
    intro i
    have h1 := hzero i
    rcases mul_eq_zero.mp h1 with hd0 | hy2
    · exact absurd hd0 (hd i).ne'
    · exact sq_eq_zero_iff.mp hy2
  exact hx (hinj x hy0)

private lemma kyp_epigraph_spd_pos_tenth :
    ∀ x : Fin 6 → ℝ, x ≠ 0 →
      0 < dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd (1 / 10) (7 / 5)).mulVec x) := by
  let d : Fin 6 → ℝ := ![7, 691 / 700, 291 / 691, 72 / 97, 1 / 90, 633 / 1600]
  let y : (Fin 6 → ℝ) → Fin 6 → ℝ := fun x =>
    ![x 0 - 3 / 70 * x 1 - 2 / 7 * x 2 + 2 / 7 * x 4 + 1 / 700 * x 5,
      x 1 - 60 / 691 * x 2 - 350 / 691 * x 3 + 60 / 691 * x 4 + 3503 / 6910 * x 5,
      x 2 - 10 / 97 * x 3 + 400 / 291 * x 4 + 32 / 291 * x 5,
      x 3 + 5 / 36 * x 4 - 1439 / 1440 * x 5,
      x 4 - 5 / 8 * x 5,
      x 5]
  refine ldl6_spd _ d y (fun i => by fin_cases i <;> simp [d]) ?_ ?_
  · intro x
    simp [kypEpigraph6, pollC0, pollEp, pollEd, skewJ2, d, y, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
    ring
  · intro x hy
    have h5 : x 5 = 0 := by simpa [y] using hy 5
    have h4 : x 4 - 5 / 8 * x 5 = 0 := by simpa [y] using hy 4
    have h3 : x 3 + 5 / 36 * x 4 - 1439 / 1440 * x 5 = 0 := by simpa [y] using hy 3
    have h2 : x 2 - 10 / 97 * x 3 + 400 / 291 * x 4 + 32 / 291 * x 5 = 0 := by simpa [y] using hy 2
    have h1 : x 1 - 60 / 691 * x 2 - 350 / 691 * x 3 + 60 / 691 * x 4 + 3503 / 6910 * x 5 = 0 := by
      simpa [y] using hy 1
    have h0 : x 0 - 3 / 70 * x 1 - 2 / 7 * x 2 + 2 / 7 * x 4 + 1 / 700 * x 5 = 0 := by
      simpa [y] using hy 0
    have hx4 : x 4 = 0 := by linarith
    have hx3 : x 3 = 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    have hx0 : x 0 = 0 := by linarith
    ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, h5]

private lemma kyp_epigraph_spd_neg_tenth :
    ∀ x : Fin 6 → ℝ, x ≠ 0 →
      0 < dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd (-1 / 10) (7 / 5)).mulVec x) := by
  let d : Fin 6 → ℝ := ![7, 691 / 700, 291 / 691, 72 / 97, 1 / 90, 633 / 1600]
  let y : (Fin 6 → ℝ) → Fin 6 → ℝ := fun x =>
    ![x 0 + 3 / 70 * x 1 - 2 / 7 * x 2 + 2 / 7 * x 4 + 1 / 700 * x 5,
      x 1 + 60 / 691 * x 2 - 350 / 691 * x 3 - 60 / 691 * x 4 + 3497 / 6910 * x 5,
      x 2 + 10 / 97 * x 3 + 400 / 291 * x 4 - 28 / 291 * x 5,
      x 3 - 5 / 36 * x 4 - 1441 / 1440 * x 5,
      x 4 - 5 / 8 * x 5,
      x 5]
  refine ldl6_spd _ d y (fun i => by fin_cases i <;> simp [d]) ?_ ?_
  · intro x
    simp [kypEpigraph6, pollC0, pollEp, pollEd, skewJ2, d, y, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
    ring
  · intro x hy
    have h5 : x 5 = 0 := by simpa [y] using hy 5
    have h4 : x 4 - 5 / 8 * x 5 = 0 := by simpa [y] using hy 4
    have h3 : x 3 - 5 / 36 * x 4 - 1441 / 1440 * x 5 = 0 := by simpa [y] using hy 3
    have h2 : x 2 + 10 / 97 * x 3 + 400 / 291 * x 4 - 28 / 291 * x 5 = 0 := by simpa [y] using hy 2
    have h1 : x 1 + 60 / 691 * x 2 - 350 / 691 * x 3 - 60 / 691 * x 4 + 3497 / 6910 * x 5 = 0 := by
      simpa [y] using hy 1
    have h0 : x 0 + 3 / 70 * x 1 - 2 / 7 * x 2 + 2 / 7 * x 4 + 1 / 700 * x 5 = 0 := by
      simpa [y] using hy 0
    have hx4 : x 4 = 0 := by linarith
    have hx3 : x 3 = 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    have hx0 : x 0 = 0 := by linarith
    ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, h5]

private lemma conj_intertwineU6 (A : Matrix (Fin 6) (Fin 6) ℝ) :
    intertwineU6ᵀ * A * intertwineU6 =
      ![![ A 1 1, -A 1 0,  A 1 3, -A 1 2, -A 1 5,  A 1 4],
        ![-A 0 1,  A 0 0, -A 0 3,  A 0 2,  A 0 5, -A 0 4],
        ![ A 3 1, -A 3 0,  A 3 3, -A 3 2, -A 3 5,  A 3 4],
        ![-A 2 1,  A 2 0, -A 2 3,  A 2 2,  A 2 5, -A 2 4],
        ![-A 5 1,  A 5 0, -A 5 3,  A 5 2,  A 5 5, -A 5 4],
        ![ A 4 1, -A 4 0,  A 4 3, -A 4 2, -A 4 5,  A 4 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [intertwineU6, Matrix.mul_apply, Fin.sum_univ_six]

private lemma kypEpigraph6_expand (C Ep Ed : Matrix (Fin 2) (Fin 2) ℝ) (omega t : ℝ) :
    kypEpigraph6 C Ep Ed omega t =
      ![![4 * C 0 0 + 2 * omega * (C 0 1 + C 1 0) - 1,
          4 * C 0 1 + 2 * omega * (C 1 1 - C 0 0), -C 0 0, -C 0 1, Ep 0 0, Ep 0 1],
        ![4 * C 1 0 + 2 * omega * (C 1 1 - C 0 0),
          4 * C 1 1 - 2 * omega * (C 0 1 + C 1 0) - 1, -C 1 0, -C 1 1, Ep 1 0, Ep 1 1],
        ![-C 0 0, -C 1 0, 1, 0, Ed 0 0, Ed 0 1],
        ![-C 0 1, -C 1 1, 0, 1, Ed 1 0, Ed 1 1],
        ![Ep 0 0, Ep 1 0, Ed 0 0, Ed 1 0, t, 0],
        ![Ep 0 1, Ep 1 1, Ed 0 1, Ed 1 1, 0, t]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [kypEpigraph6, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma intertwineU6_kyp_congruence (C : Matrix (Fin 2) (Fin 2) ℝ) (omega t : ℝ) :
    intertwineU6ᵀ * kypEpigraph6 C pollFp pollFd omega t * intertwineU6 =
      kypEpigraph6 (skewJ2ᵀ * C * skewJ2) pollFp pollFd omega t := by
  rw [conj_intertwineU6, kypEpigraph6_expand, kypEpigraph6_expand]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [pollFp, pollFd, skewJ2, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma kyp_anticommuting_lower_bound (C : Matrix (Fin 2) (Fin 2) ℝ) (hCs : Cᵀ = C)
    (omega t : ℝ)
    (hpsd : ∀ x : Fin 6 → ℝ, 0 ≤ dotProduct x ((kypEpigraph6 C pollFp pollFd omega t).mulVec x)) :
    2 ≤ t := by
  have hC10 : C 1 0 = C 0 1 := by
    have := congrFun (congrFun hCs 0) 1
    simpa [Matrix.transpose_apply] using this
  set c := (C 0 0 + C 1 1) / 2
  have havg_psd : ∀ x : Fin 6 → ℝ,
      0 ≤ dotProduct x
        ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollFp pollFd omega t).mulVec x) := by
    intro x
    have h1 := hpsd x
    have h2 := hpsd (intertwineU6.mulVec x)
    have hsym :
        dotProduct (intertwineU6.mulVec x)
          ((kypEpigraph6 C pollFp pollFd omega t).mulVec (intertwineU6.mulVec x)) +
        dotProduct x ((kypEpigraph6 C pollFp pollFd omega t).mulVec x) =
        2 * dotProduct x
          ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollFp pollFd omega t).mulVec x) := by
      simp [c, intertwineU6, kypEpigraph6, pollFp, pollFd, skewJ2, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two, hC10]
      ring
    linarith
  have hDel_nn : 0 ≤ 4 * c - 1 - c ^ 2 := by
    have h := havg_psd ![1, 0, c, 0, 0, 0]
    have hid :
        dotProduct ![1, 0, c, 0, 0, 0]
          ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollFp pollFd omega t).mulVec
            ![1, 0, c, 0, 0, 0]) = 4 * c - 1 - c ^ 2 := by
      simp [kypEpigraph6, pollFp, pollFd, skewJ2, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
      ring
    linarith
  have ht_nn : 0 ≤ t := by
    have h := havg_psd ![0, 0, 0, 0, 1, 0]
    have hid :
        dotProduct ![0, 0, 0, 0, 1, 0]
          ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollFp pollFd omega t).mulVec
            ![0, 0, 0, 0, 1, 0]) = t := by
      simp [kypEpigraph6, pollFp, pollFd, skewJ2, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
    linarith
  have hDel_pos : 0 < 4 * c - 1 - c ^ 2 := by
    rcases eq_or_lt_of_le hDel_nn with h0 | hpos
    · exfalso
      have h := havg_psd ![-(t + 1), 0, -c * (t + 1), 0, 1, 0]
      have hid :
          dotProduct ![-(t + 1), 0, -c * (t + 1), 0, 1, 0]
            ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollFp pollFd omega t).mulVec
              ![-(t + 1), 0, -c * (t + 1), 0, 1, 0]) =
          (t + 1) ^ 2 * (4 * c - 1 - c ^ 2) - 2 * (t + 1) + t := by
        simp [kypEpigraph6, pollFp, pollFd, skewJ2, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
        ring
      rw [hid, ← h0] at h
      linarith
    · exact hpos
  set Del := 4 * c - 1 - c ^ 2
  have h := havg_psd ![-1, -c, -c, -(4 * c - 1), Del, 0]
  have hid :
      dotProduct ![-1, -c, -c, -(4 * c - 1), Del, 0]
        ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollFp pollFd omega t).mulVec
          ![-1, -c, -c, -(4 * c - 1), Del, 0]) =
      Del * (t * Del - 4 * c) := by
    simp [Del, kypEpigraph6, pollFp, pollFd, skewJ2, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
    ring
  rw [hid] at h
  have h4c : 4 * c ≤ t * Del := by nlinarith
  have hsq : 4 * c - 2 * Del = 2 * (c - 1) ^ 2 := by simp only [Del]; ring
  nlinarith [sq_nonneg (c - 1)]

/-- Commutator-Consistent Operator-Weighted KYP Strict Gain, Extended
`[-1/10, 1/10]` Skew Window, Exact Skew-Breakdown Witness at `omega = 1/8`, Rank-2 Scalar &
Rank-1 Operator Duals, and Anticommuting No-Gain Symmetry:
1. Strict `6 x 6` SPD of `kypEpigraph6 pollC0 pollEp pollEd omega (7/5)` for EVERY
   `omega ∈ [-1/10, 1/10]` (10x wider than the `[-1/100, 1/100]`, via exact rational `L D L^T`
   at `omega = ±1/10` and affine convexity in `omega`).
2. Exact skew breakdown at the scalar lower bound `t = 576 / 407`:
   at `omega = 1/8`, `x_bad = ![-32, -16, -64, -8, 45, 0]` satisfies
   `x_bad^T kypEpigraph6 pollC0 pollEp pollEd (1/8) (576/407) x_bad = -5760 / 407 < 0`,
   while `7/5` on `[-1/10, 1/10]` lies strictly below the scalar floor `576/407` with exact gap
   `576 / 407 - 7 / 5 = 31 / 2035`.
3. Rank-2 scalar dual lower bound directly on `kypEpigraph6 (c • 1) pollEp pollEd omega t`:
   for EVERY scalar `c ∈ ℝ` with `4 c - 1 - c^2 > 0`, EVERY `omega ∈ ℝ`, and EVERY `t ∈ ℝ`, if
   `∀ x : Fin 6 → ℝ, 0 ≤ x^T L(c I_2, omega, t) x`, then `576 / 407 ≤ t`.
4. Rank-1 unrestricted symmetric-`C` operator dual at `omega = 1/100`:
   for EVERY symmetric `2 x 2` matrix `C` (`Cᵀ = C`) and EVERY `t ∈ ℝ`, with
   `v = ![-5000/7501, 0, -10000/7501, -100/7501, 1, 0]`,
   `v^T kypEpigraph6 C pollEp pollEd (1/100) t v = t - 10000 / 7501` (independent of `C`!),
   so PSD of `kypEpigraph6 C pollEp pollEd (1/100) t` forces `10000 / 7501 ≤ t`.
5. Anticommuting no-gain symmetry (`F_p = diag(1, -1)`, `F_d = [[0, 1], [1, 0]]`):
   - `F_p F_d = -(F_d F_p)` and `F_p F_d ≠ F_d F_p`;
   - exact congruence `U^T kypEpigraph6 C F_p F_d omega t U = kypEpigraph6 (J^T C J) F_p F_d omega t`
     for every `C, omega, t`;
   - averaging yields `2 ≤ t` for EVERY symmetric `C` and EVERY `omega ∈ ℝ` with PSD epigraph,
     while `(C = I_2, t = 2)` is PSD for every `omega ∈ ℝ`. -/
theorem commutator_kyp_gain_and_anticommuting_no_gain :
    -- (1) Strict SPD on all omega in [-1/10, 1/10] (covering [-1/100, 1/100]):
    ((∀ omega : ℝ, -(1 / 10 : ℝ) ≤ omega → omega ≤ 1 / 10 →
       ∀ x : Fin 6 → ℝ, x ≠ 0 →
         0 < dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd omega (7 / 5)).mulVec x)) ∧
     (576 / 407 : ℝ) - 7 / 5 = 31 / 2035) ∧
    -- (2) skew breakdown at omega = 1/8, t = 576/407:
    (dotProduct ![-32, -16, -64, -8, 45, 0]
       ((kypEpigraph6 pollC0 pollEp pollEd (1 / 8) (576 / 407)).mulVec ![-32, -16, -64, -8, 45, 0]) =
       -5760 / 407) ∧
    -- (3) Unconditional rank-2 scalar dual lower bound 576/407 <= t directly from PSD of kypEpigraph6 (c • 1):
    (∀ c omega t : ℝ,
       (∀ x : Fin 6 → ℝ,
         0 ≤ dotProduct x ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollEp pollEd omega t).mulVec x)) →
       0 < 4 * c - 1 - c ^ 2 ∧ (576 / 407 : ℝ) ≤ t) ∧
    -- (4) Rank-1 unrestricted symmetric-C operator dual 10000/7501 <= t at omega = 1/100:
    (let v : Fin 6 → ℝ := ![-5000 / 7501, 0, -10000 / 7501, -100 / 7501, 1, 0]
     ∀ C : Matrix (Fin 2) (Fin 2) ℝ, Cᵀ = C → ∀ t : ℝ,
       dotProduct v ((kypEpigraph6 C pollEp pollEd (1 / 100) t).mulVec v) = t - 10000 / 7501 ∧
       ((∀ x : Fin 6 → ℝ, 0 ≤ dotProduct x ((kypEpigraph6 C pollEp pollEd (1 / 100) t).mulVec x)) →
         (10000 / 7501 : ℝ) ≤ t)) ∧
    -- (5) Anticommuting no-gain symmetry forcing t_operator(omega) = t_scalar = 2:
    ((pollFp * pollFd = -(pollFd * pollFp) ∧ pollFp * pollFd ≠ pollFd * pollFp) ∧
     (∀ C : Matrix (Fin 2) (Fin 2) ℝ, ∀ omega t : ℝ,
       intertwineU6ᵀ * kypEpigraph6 C pollFp pollFd omega t * intertwineU6 =
         kypEpigraph6 (skewJ2ᵀ * C * skewJ2) pollFp pollFd omega t) ∧
     (∀ C : Matrix (Fin 2) (Fin 2) ℝ, Cᵀ = C → ∀ omega t : ℝ,
       (∀ x : Fin 6 → ℝ, 0 ≤ dotProduct x ((kypEpigraph6 C pollFp pollFd omega t).mulVec x)) →
       2 ≤ t) ∧
     (∀ omega : ℝ, ∀ x : Fin 6 → ℝ,
       0 ≤ dotProduct x ((kypEpigraph6 (1 : Matrix (Fin 2) (Fin 2) ℝ) pollFp pollFd omega 2).mulVec x))) := by
  refine ⟨⟨?_, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · -- (1) Affine convexity in omega between -1/10 and +1/10
    intro omega hlo hhi x hx
    set theta := (omega + 1 / 10) / (2 / 10)
    have hth0 : 0 ≤ theta := by simp only [theta]; linarith
    have hth1 : theta ≤ 1 := by simp only [theta]; linarith
    have haff :
        dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd omega (7 / 5)).mulVec x) =
        theta * dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd (1 / 10) (7 / 5)).mulVec x) +
        (1 - theta) * dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd (-1 / 10) (7 / 5)).mulVec x) := by
      simp [theta, kypEpigraph6, pollC0, pollEp, pollEd, skewJ2, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
      ring
    rw [haff]
    have hpos := kyp_epigraph_spd_pos_tenth x hx
    have hneg := kyp_epigraph_spd_neg_tenth x hx
    by_cases hth : theta = 0
    · rw [hth]; linarith
    · have hthp : 0 < theta := lt_of_le_of_ne hth0 (Ne.symm hth)
      have h1 : 0 < theta * dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd (1 / 10) (7 / 5)).mulVec x) :=
        mul_pos hthp hpos
      have h2 : 0 ≤ (1 - theta) * dotProduct x ((kypEpigraph6 pollC0 pollEp pollEd (-1 / 10) (7 / 5)).mulVec x) :=
        mul_nonneg (by linarith) hneg.le
      linarith
  · -- (2) Explicit negative-direction witness at omega = 1/8, t = 576/407
    simp [kypEpigraph6, pollC0, pollEp, pollEd, skewJ2, dotProduct, Matrix.mulVec,
      Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]
    norm_num
  · -- (3) Unconditional rank-2 scalar dual lower bound: first derive 0 < Del directly from PSD!
    intro c omega t hpsd
    set Del := 4 * c - 1 - c ^ 2
    have htest_s : ∀ s : ℝ, 0 ≤ Del + 4 * s + t * s ^ 2 := by
      intro s
      have hq := hpsd ![1, 0, c, 0, s, 0]
      have hid :
          dotProduct ![1, 0, c, 0, s, 0]
            ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollEp pollEd omega t).mulVec ![1, 0, c, 0, s, 0]) =
          Del + 4 * s + t * s ^ 2 := by
        simp [Del, kypEpigraph6, pollEp, pollEd, skewJ2, dotProduct, Matrix.mulVec,
          Fin.sum_univ_six]
        ring
      rwa [hid] at hq
    have hDel_nn : 0 ≤ Del := by
      have h0 := htest_s 0
      linarith
    have hDel : 0 < Del := by
      rcases eq_or_lt_of_le hDel_nn with hzero | hpos
      · exfalso
        set s : ℝ := -(1 / (|t| + 1))
        have hs_neg : s < 0 := by simp only [s]; exact neg_lt_zero.mpr (by positivity)
        have hts : -(1 : ℝ) ≤ t * s := by
          have habs : |t * s| ≤ 1 := by
            rw [abs_mul]
            have h1 : |s| = 1 / (|t| + 1) := by
              simp only [s, abs_neg, abs_of_pos (show 0 < 1 / (|t| + 1) by positivity)]
            rw [h1, mul_one_div, div_le_one (by positivity)]
            linarith
          exact (abs_le.mp habs).1
        have hq := htest_s s
        have hprod : Del + 4 * s + t * s ^ 2 = s * (4 + t * s) := by rw [← hzero]; ring
        rw [hprod] at hq
        have hfac : 0 < 4 + t * s := by linarith
        nlinarith
      · exact hpos
    refine ⟨hDel, ?_⟩
    -- For scalar C = c I_2, K = [[(4c-1) I_2, -c I_2], [-c I_2, I_2]] (independent of omega!).
    -- K^{-1} = (1 / Del) * [[I_2, c I_2], [c I_2, (4c-1) I_2]].
    -- For each column e_j (j = 0, 1), set x_j = [-K^{-1} E e_j; e_j] scaled by Del:
    -- x_0 = [-(2), 0, -2 c, 0, Del, 0]
    -- x_1 = [-(1/100), -(1/2 - c), -(c/100), -(c/2 - (4c - 1)), 0, Del]
    set x0 : Fin 6 → ℝ := ![-2, 0, -2 * c, 0, Del, 0]
    set x1 : Fin 6 → ℝ := ![-(1 / 100), c - 1 / 2, -(c / 100), 7 / 2 * c - 1, 0, Del]
    have hq0 := hpsd x0
    have hq1 := hpsd x1
    have h0_id :
        dotProduct x0
          ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollEp pollEd omega t).mulVec x0) =
        Del * (t * Del - 4) := by
      simp [x0, Del, kypEpigraph6, pollEp, pollEd, skewJ2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_six]
      ring
    have h1_id :
        dotProduct x1
          ((kypEpigraph6 (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) pollEp pollEd omega t).mulVec x1) =
        Del * (t * Del - (1 / 10000 - 3 / 4 + 3 * c)) := by
      simp [x1, Del, kypEpigraph6, pollEp, pollEd, skewJ2, dotProduct, Matrix.mulVec,
        Fin.sum_univ_six]
      ring
    rw [h0_id] at hq0
    rw [h1_id] at hq1
    have h0' : 4 ≤ t * Del := by nlinarith
    have h1' : 1 / 10000 - 3 / 4 + 3 * c ≤ t * Del := by nlinarith
    have hcomb : (247 / 407 : ℝ) * 4 + (160 / 407 : ℝ) * (1 / 10000 - 3 / 4 + 3 * c) ≤ t * Del := by
      nlinarith
    have hslack :
        (247 / 407 : ℝ) * 4 + (160 / 407 : ℝ) * (1 / 10000 - 3 / 4 + 3 * c) -
          (576 / 407 : ℝ) * Del =
        4 * (12 * c - 19) ^ 2 / 407 + 160 / 4070000 := by
      simp only [Del]; ring
    have hslack_pos : 0 ≤ 4 * (12 * c - 19) ^ 2 / 407 + 160 / 4070000 := by positivity
    nlinarith
  · -- (4) Rank-1 unrestricted symmetric-C operator dual at omega = 1/100
    dsimp only
    intro C hCs t
    have hC10 : C 1 0 = C 0 1 := by
      have := congrFun (congrFun hCs 0) 1
      simpa [Matrix.transpose_apply] using this
    have hval :
        dotProduct ![-5000 / 7501, 0, -10000 / 7501, -100 / 7501, 1, 0]
          ((kypEpigraph6 C pollEp pollEd (1 / 100) t).mulVec
            ![-5000 / 7501, 0, -10000 / 7501, -100 / 7501, 1, 0]) = t - 10000 / 7501 := by
      simp [kypEpigraph6, pollEp, pollEd, skewJ2, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        Fin.sum_univ_six, Fin.sum_univ_two, hC10]
      ring
    refine ⟨hval, ?_⟩
    intro hpsd
    have := hpsd ![-5000 / 7501, 0, -10000 / 7501, -100 / 7501, 1, 0]
    linarith
  · -- (5) Anticommuting no-gain symmetry
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pollFp, pollFd, Matrix.mul_apply, Fin.sum_univ_two]
    · intro h
      have := congrFun (congrFun h 0) 1
      simp [pollFp, pollFd, Matrix.mul_apply, Fin.sum_univ_two] at this
      norm_num at this
    · exact intertwineU6_kyp_congruence
    · exact kyp_anticommuting_lower_bound
    · intro omega x
      have hid :
          dotProduct x
            ((kypEpigraph6 (1 : Matrix (Fin 2) (Fin 2) ℝ) pollFp pollFd omega 2).mulVec x) =
          3 * (x 0 - x 2 / 3 + x 4 / 3) ^ 2 +
          3 * (x 1 - x 3 / 3 - x 5 / 3) ^ 2 +
          (2 / 3) * (x 2 + x 4 / 2 + 3 / 2 * x 5) ^ 2 +
          (2 / 3) * (x 3 + 3 / 2 * x 4 - x 5 / 2) ^ 2 := by
        simp [kypEpigraph6, pollFp, pollFd, skewJ2, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
        ring
      rw [hid]; positivity

/-! ## Section 4: & (Cycle Product Law & Negative-Correlation Compensation) -/

/-- Canonical rank-1 unit transition matrix `T_unit = [[1/2, 1/2], [-1/2, -1/2]]` (`T_unit^2 = 0`). -/
noncomputable def unitTrans2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2, 1 / 2], ![-1 / 2, -1 / 2]]

/-- Correlated `2 x 2` SPD storage matrix `(u / (1 - rho)) * [[1, rho], [rho, 1]]`. -/
noncomputable def corrStorage2 (u rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![u / (1 - rho), u * rho / (1 - rho)], ![u * rho / (1 - rho), u / (1 - rho)]]

/-- Complex `2 x 2` Hermitian matrix `[[a, x + i y], [x - i y, b]]`. -/
def herm2C (a b x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(a : ℂ), ⟨x, y⟩], ![⟨x, -y⟩, (b : ℂ)]]

/-- Explicit inverse of `herm2C a b x y` when `a * b - x^2 - y^2 ≠ 0`. -/
noncomputable def herm2CInv (a b x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let det : ℂ := ((a * b - x ^ 2 - y ^ 2 : ℝ) : ℂ)
  ![![(b : ℂ) / det, -(⟨x, y⟩ : ℂ) / det], ![-(⟨x, -y⟩ : ℂ) / det, (a : ℂ) / det]]

/-- `4 x 4` moving-support phase-0 transition `diag(2 T_unit, 0)`. -/
def movingT0 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- `4 x 4` moving-support phase-1 transition `diag(0, 2 T_unit)`. -/
def movingT1 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, -1, -1]]

/-- Complex rank-1 phase transition `T(r) = r * p q^* = (r / 2) [[1, 1], [-1, -1]]` on the fixed
reducing plane `p = (e_1 - e_2)/sqrt(2), q = (e_1 + e_2)/sqrt(2)`. -/
noncomputable def phaseTrans2C (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((r : ℂ) / 2) • ![![1, 1], ![-1, -1]]

/-- Equal-diagonal `2 x 2` complex Hermitian storage matrix `P(u, x, y) = u [[1, x + i y], [x - i y, 1]]`. -/
def eqDiagStorage2C (u x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  herm2C u u (u * x) (u * y)

private lemma per_phase_hermitian_quad_id (r u u' x y x' y' : ℝ) (h1mx : 1 - x ≠ 0) (v : Fin 2 → ℂ) :
    let R := eqDiagStorage2C u x y -
      (phaseTrans2C r).conjTranspose * eqDiagStorage2C u' x' y' * phaseTrans2C r
    let alr := (v 0 - v 1).re
    let ali := (v 0 - v 1).im
    let ber := (v 0 + v 1).re
    let bei := (v 0 + v 1).im
    (dotProduct (star v) (R.mulVec v)).re =
      (u * (1 - x) / 2) *
        ((alr - (y / (1 - x)) * bei) ^ 2 + (ali + (y / (1 - x)) * ber) ^ 2) +
      ((ber ^ 2 + bei ^ 2) / 2) *
        (u * (1 - x ^ 2 - y ^ 2) / (1 - x) - r ^ 2 * (u' * (1 - x'))) := by
  dsimp only
  set R := eqDiagStorage2C u x y -
    (phaseTrans2C r).conjTranspose * eqDiagStorage2C u' x' y' * phaseTrans2C r
  have hT00 : phaseTrans2C r 0 0 = ((r / 2 : ℝ) : ℂ) := by change ((r : ℂ) / 2) * (![![(1 : ℂ), 1], ![-1, -1]] 0 0) = _; simp
  have hT01 : phaseTrans2C r 0 1 = ((r / 2 : ℝ) : ℂ) := by change ((r : ℂ) / 2) * (![![(1 : ℂ), 1], ![-1, -1]] 0 1) = _; simp
  have hT10 : phaseTrans2C r 1 0 = ((-(r / 2) : ℝ) : ℂ) := by change ((r : ℂ) / 2) * (![![(1 : ℂ), 1], ![-1, -1]] 1 0) = _; simp
  have hT11 : phaseTrans2C r 1 1 = ((-(r / 2) : ℝ) : ℂ) := by change ((r : ℂ) / 2) * (![![(1 : ℂ), 1], ![-1, -1]] 1 1) = _; simp
  have hTH00 : (phaseTrans2C r).conjTranspose 0 0 = ((r / 2 : ℝ) : ℂ) := by rw [Matrix.conjTranspose_apply, hT00]; simp
  have hTH01 : (phaseTrans2C r).conjTranspose 0 1 = ((-(r / 2) : ℝ) : ℂ) := by rw [Matrix.conjTranspose_apply, hT10]; simp
  have hTH10 : (phaseTrans2C r).conjTranspose 1 0 = ((r / 2 : ℝ) : ℂ) := by rw [Matrix.conjTranspose_apply, hT01]; simp
  have hTH11 : (phaseTrans2C r).conjTranspose 1 1 = ((-(r / 2) : ℝ) : ℂ) := by rw [Matrix.conjTranspose_apply, hT11]; simp
  let Q := (phaseTrans2C r).conjTranspose * eqDiagStorage2C u' x' y' * phaseTrans2C r
  have hQ_eq : ∀ i j : Fin 2, Q i j = ((r ^ 2 * u' * (1 - x') / 2 : ℝ) : ℂ) := by
    intro i j
    have hPQ : ∀ a b : Fin 2, (eqDiagStorage2C u' x' y' * phaseTrans2C r) a b =
        if a = 0 then ⟨r / 2 * u' * (1 - x'), -(r / 2 * u' * y')⟩ else ⟨r / 2 * u' * (x' - 1), -(r / 2 * u' * y')⟩ := by
      intro a b; fin_cases a <;> fin_cases b <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, eqDiagStorage2C, herm2C, hT00, hT01, hT10, hT11,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.reduceEq]
         apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring)
    change ((phaseTrans2C r).conjTranspose * eqDiagStorage2C u' x' y' * phaseTrans2C r) i j = _; rw [Matrix.mul_assoc]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, hTH00, hTH01, hTH10, hTH11, hPQ, ↓reduceIte, Fin.reduceEq]
       apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring)
  have hR00 : R 0 0 = ((u - r ^ 2 * u' * (1 - x') / 2 : ℝ) : ℂ) := by
    change eqDiagStorage2C u x y 0 0 - Q 0 0 = _; rw [hQ_eq 0 0]
    apply Complex.ext <;> simp only [eqDiagStorage2C, herm2C, Matrix.cons_val_zero, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hR01 : R 0 1 = ⟨u * x - r ^ 2 * u' * (1 - x') / 2, u * y⟩ := by
    change eqDiagStorage2C u x y 0 1 - Q 0 1 = _; rw [hQ_eq 0 1]
    apply Complex.ext <;> simp only [eqDiagStorage2C, herm2C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hR10 : R 1 0 = ⟨u * x - r ^ 2 * u' * (1 - x') / 2, -(u * y)⟩ := by
    change eqDiagStorage2C u x y 1 0 - Q 1 0 = _; rw [hQ_eq 1 0]
    apply Complex.ext <;> simp only [eqDiagStorage2C, herm2C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hR11 : R 1 1 = ((u - r ^ 2 * u' * (1 - x') / 2 : ℝ) : ℂ) := by
    change eqDiagStorage2C u x y 1 1 - Q 1 1 = _; rw [hQ_eq 1 1]
    apply Complex.ext <;> simp only [eqDiagStorage2C, herm2C, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    hR00, hR01, hR10, hR11,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  field_simp [h1mx]
  ring

/-- Per-phase exact `2 x 2` complex Hermitian Stein positivity criterion with `w = u (1 - x)`:
`P(u, x, y) - T(r)^H P(u', x', y') T(r) > 0` iff
`r^2 * (u' * (1 - x')) < (u * (1 - x)) * ((1 - x^2 - y^2) / (1 - x)^2)`. -/
private lemma per_phase_hermitian_stein_iff (r u u' x y x' y' : ℝ)
    (hu : 0 < u) (hxy : x ^ 2 + y ^ 2 < 1) :
    let R := eqDiagStorage2C u x y -
      (phaseTrans2C r).conjTranspose * eqDiagStorage2C u' x' y' * phaseTrans2C r
    (∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (R.mulVec v)).re) ↔
      r ^ 2 * (u' * (1 - x')) < (u * (1 - x)) * ((1 - x ^ 2 - y ^ 2) / (1 - x) ^ 2) := by
  dsimp only
  have hx_lt1 : x < 1 := by nlinarith [sq_nonneg y]
  have h1mx : 0 < 1 - x := by linarith
  have hquad_id := fun v => per_phase_hermitian_quad_id r u u' x y x' y' h1mx.ne' v
  have hfac_eq : u * (1 - x ^ 2 - y ^ 2) / (1 - x) =
      (u * (1 - x)) * ((1 - x ^ 2 - y ^ 2) / (1 - x) ^ 2) := by
    field_simp [h1mx.ne']
  constructor
  · intro hspd
    -- Test on v = ((1 - i y/(1-x))/2, (1 + i y/(1-x))/2) so be = 1, al = -i y/(1-x):
    let v0 : ℂ := ⟨1 / 2, -(y / (2 * (1 - x)))⟩
    let v1 : ℂ := ⟨1 / 2, y / (2 * (1 - x))⟩
    let v : Fin 2 → ℂ := ![v0, v1]
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 := congrArg Complex.re (congrFun h0 0)
      simp [v, v0] at hv0
    have hpos := hspd v hv_ne
    rw [hquad_id v] at hpos
    have hval :
        (u * (1 - x) / 2) *
          (((v 0 - v 1).re - y / (1 - x) * (v 0 + v 1).im) ^ 2 +
            ((v 0 - v 1).im + y / (1 - x) * (v 0 + v 1).re) ^ 2) +
        (((v 0 + v 1).re ^ 2 + (v 0 + v 1).im ^ 2) / 2) *
          (u * (1 - x ^ 2 - y ^ 2) / (1 - x) - r ^ 2 * (u' * (1 - x'))) =
        (1 / 2 : ℝ) * (u * (1 - x ^ 2 - y ^ 2) / (1 - x) - r ^ 2 * (u' * (1 - x'))) := by
      simp only [v, v0, v1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      field_simp [h1mx.ne']; ring
    rw [hval] at hpos
    linarith
  · intro hlt v hv
    rw [hquad_id v]
    have hcoeff1 : 0 < u * (1 - x) / 2 := by positivity
    have hcoeff2 : 0 < u * (1 - x ^ 2 - y ^ 2) / (1 - x) - r ^ 2 * (u' * (1 - x')) := by
      rw [hfac_eq]; linarith
    set alr := (v 0 - v 1).re
    set ali := (v 0 - v 1).im
    set ber := (v 0 + v 1).re
    set bei := (v 0 + v 1).im
    by_contra hle
    push Not at hle
    have hbe0 : ber ^ 2 + bei ^ 2 = 0 := by
      have h1 : 0 ≤ (u * (1 - x) / 2) *
          ((alr - y / (1 - x) * bei) ^ 2 + (ali + y / (1 - x) * ber) ^ 2) := by positivity
      have h2 : 0 ≤ (ber ^ 2 + bei ^ 2) / 2 := by positivity
      nlinarith
    have hber : ber = 0 := by nlinarith [sq_nonneg ber, sq_nonneg bei]
    have hbei : bei = 0 := by nlinarith [sq_nonneg ber, sq_nonneg bei]
    have hal0 : (alr - y / (1 - x) * bei) ^ 2 + (ali + y / (1 - x) * ber) ^ 2 = 0 := by
      have hterm2 : ((ber ^ 2 + bei ^ 2) / 2) *
          (u * (1 - x ^ 2 - y ^ 2) / (1 - x) - r ^ 2 * (u' * (1 - x'))) = 0 := by
        rw [hbe0]; ring
      rw [hterm2, add_zero] at hle
      have hsum_nn : 0 ≤ (alr - y / (1 - x) * bei) ^ 2 + (ali + y / (1 - x) * ber) ^ 2 := by
        positivity
      nlinarith
    rw [hber, hbei] at hal0
    have hal0' : alr ^ 2 + ali ^ 2 = 0 := by linarith [show (alr - y / (1 - x) * 0) ^ 2 +
      (ali + y / (1 - x) * 0) ^ 2 = alr ^ 2 + ali ^ 2 by ring]
    have halr : alr = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg alr, sq_nonneg ali])
    have hali : ali = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg alr, sq_nonneg ali])
    apply hv
    ext i
    fin_cases i
    · apply Complex.ext
      · simp only [Fin.zero_eta, Pi.zero_apply, Complex.zero_re]
        have h1 : (v 0).re - (v 1).re = 0 := halr
        have h2 : (v 0).re + (v 1).re = 0 := hber
        linarith
      · simp only [Fin.zero_eta, Pi.zero_apply, Complex.zero_im]
        have h1 : (v 0).im - (v 1).im = 0 := hali
        have h2 : (v 0).im + (v 1).im = 0 := hbei
        linarith
    · apply Complex.ext
      · simp only [Fin.mk_one, Pi.zero_apply, Complex.zero_re]
        have h1 : (v 0).re - (v 1).re = 0 := halr
        have h2 : (v 0).re + (v 1).re = 0 := hber
        linarith
      · simp only [Fin.mk_one, Pi.zero_apply, Complex.zero_im]
        have h1 : (v 0).im - (v 1).im = 0 := hali
        have h2 : (v 0).im + (v 1).im = 0 := hbei
        linarith

/-- Complex Transformed-Correlation Identity, Imaginary-Correlation Penalty,
General `M`-Phase Hermitian Storage Cycle Product Law, Extreme Negative-Correlation `2 x 2` SPD
Compensation, and `4 x 4` Moving-Support Zero-Correlation Witness:
1. Exact complex `2 x 2` Hermitian identity (`a b - x^2 - y^2 > 0`):
   `herm2C a b x y * herm2CInv a b x y = 1`, and for `p = ![1, -1]`, `q = ![1, 1]`,
   `(p^T H p) * (q^T H^{-1} q) / 4 = ((a + b - 2 x)^2 / (4 (a b - x^2 - y^2)))`, specializing at
   `a = b = 1` to `(1 - x)^2 / (1 - x^2 - y^2)`.
2. strict imaginary-correlation penalty:
   for all `x, y ∈ ℝ` with `x^2 + y^2 < 1` and `y ≠ 0`,
   `(1 - x^2 - y^2) / (1 - x)^2 = (1 + x) / (1 - x) - y^2 / (1 - x)^2 < (1 + x) / (1 - x)`.
3. General `M`-phase (`M ≥ 1`) cyclic product law directly for equal-diagonal `2 x 2` complex
   Hermitian storage matrices `P_j = eqDiagStorage2C (u j) (x j) (y j)` and rank-1 phase
   transitions `T_j = phaseTrans2C (r j)` on the fixed reducing plane `p = (e_1 - e_2)/sqrt(2),
   q = (e_1 + e_2)/sqrt(2)`:
   for positive gains `r : Fin M → ℝ` and complex correlations `(x_j, y_j)` (`x_j^2 + y_j^2 < 1`),
   there exist strictly positive Hermitian storage scales `u : Fin M → ℝ` making every per-phase
   Stein residual `P_j - T_j^H P_{j+1 mod M} T_j` strictly positive definite (`v^H R_j v > 0` for
   all `v ≠ 0`) iff `∏ j, r_j^2 < ∏ j, (1 - x_j^2 - y_j^2) / (1 - x_j)^2` (via exact per-phase
   equivalence `w_j = u_j (1 - x_j)`).
4. extreme negative-correlation `2 x 2` SPD compensation:
   for EVERY `delta ∈ (0, 1)`, setting `rho_0 = -1 + delta`, `rho_1 = 1 - delta / 2`, `u_0 = 1`,
   `u_1 = delta / (2 (2 - delta))`, the cycle product equals `(4 - delta) / (2 - delta) > 2 > 1`
   and BOTH Stein residuals `corrStorage2 u_0 rho_0 - unitTrans2ᵀ * corrStorage2 u_1 rho_1 * unitTrans2`
   and `corrStorage2 u_1 rho_1 - unitTrans2ᵀ * corrStorage2 u_0 rho_0 * unitTrans2` are strictly SPD!
5. `4 x 4` moving-support zero-correlation witness:
   `movingT1 * movingT0 = 0`, and diagonal zero-correlation storages `Q_0 = diag(5, 5, 1, 1)`,
   `Q_1 = diag(1, 1, 5, 5)` satisfy `Q_0 - movingT0ᵀ * Q_1 * movingT0 - I_4 ≥ 0` and
   `Q_1 - movingT1ᵀ * Q_0 * movingT1 - I_4 ≥ 0` despite zero correlation in every phase. -/
theorem cycle_product_law_and_negative_compensation :
    -- (1) Exact 2 x 2 complex Hermitian transformed-correlation identity:
    ((∀ a b x y : ℝ, a * b - x ^ 2 - y ^ 2 ≠ 0 →
       let p : Fin 2 → ℂ := ![1, -1]
       let q : Fin 2 → ℂ := ![1, 1]
       herm2C a b x y * herm2CInv a b x y = 1 ∧
       (dotProduct p ((herm2C a b x y).mulVec p) * dotProduct q ((herm2CInv a b x y).mulVec q)) / 4 =
         (((a + b - 2 * x) ^ 2 / (4 * (a * b - x ^ 2 - y ^ 2)) : ℝ) : ℂ))) ∧
    -- (2) strict imaginary-correlation penalty:
    (∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → y ≠ 0 →
       (1 - x ^ 2 - y ^ 2) / (1 - x) ^ 2 = (1 + x) / (1 - x) - y ^ 2 / (1 - x) ^ 2 ∧
       (1 - x ^ 2 - y ^ 2) / (1 - x) ^ 2 < (1 + x) / (1 - x)) ∧
    -- (3) General M-phase cyclic product law directly on Hermitian storage matrices P_j - T_j^H P_{j+1} T_j > 0:
    (∀ M : ℕ, (hM : 0 < M) → ∀ r x y : Fin M → ℝ,
       (∀ j : Fin M, 0 < r j) → (∀ j : Fin M, x j ^ 2 + y j ^ 2 < 1) →
       ((∃ u : Fin M → ℝ, (∀ j : Fin M, 0 < u j) ∧
           ∀ j : Fin M,
             let jn : Fin M := ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩
             let Rj := eqDiagStorage2C (u j) (x j) (y j) -
               (phaseTrans2C (r j)).conjTranspose *
                 eqDiagStorage2C (u jn) (x jn) (y jn) * phaseTrans2C (r j)
             ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (Rj.mulVec v)).re) ↔
        (∏ j : Fin M, r j ^ 2 < ∏ j : Fin M, (1 - x j ^ 2 - y j ^ 2) / (1 - x j) ^ 2))) ∧
    -- (4) extreme negative-correlation 2 x 2 SPD compensation for ALL delta in (0, 1):
    (∀ delta : ℝ, 0 < delta → delta < 1 →
       let rho0 := -1 + delta
       let rho1 := 1 - delta / 2
       let P0 := corrStorage2 1 rho0
       let P1 := corrStorage2 (delta / (2 * (2 - delta))) rho1
       ((1 + rho0) / (1 - rho0)) * ((1 + rho1) / (1 - rho1)) = (4 - delta) / (2 - delta) ∧
       (2 : ℝ) < (4 - delta) / (2 - delta) ∧
       (∀ v : Fin 2 → ℝ, v ≠ 0 →
         0 < dotProduct v ((P0 - unitTrans2ᵀ * P1 * unitTrans2).mulVec v)) ∧
       (∀ v : Fin 2 → ℝ, v ≠ 0 →
         0 < dotProduct v ((P1 - unitTrans2ᵀ * P0 * unitTrans2).mulVec v))) ∧
    -- (5) 4 x 4 moving-support zero-correlation witness:
    (movingT1 * movingT0 = 0 ∧
     let Q0 := Matrix.diagonal (![5, 5, 1, 1] : Fin 4 → ℝ)
     let Q1 := Matrix.diagonal (![1, 1, 5, 5] : Fin 4 → ℝ)
     (∀ v : Fin 4 → ℝ, 0 ≤ dotProduct v ((Q0 - movingT0ᵀ * Q1 * movingT0 - 1).mulVec v)) ∧
     (∀ v : Fin 4 → ℝ, 0 ≤ dotProduct v ((Q1 - movingT1ᵀ * Q0 * movingT1 - 1).mulVec v))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Complex 2 x 2 Hermitian identity
    intro a b x y hdet
    dsimp only
    have hdet_c : ((a : ℂ) * (b : ℂ) - (x : ℂ) ^ 2 - (y : ℂ) ^ 2) ≠ 0 := by
      have h := Complex.ofReal_ne_zero.mpr hdet
      simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] using h
    have hxy1 : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hxy2 : (⟨x, -y⟩ : ℂ) = (x : ℂ) - (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    constructor
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [herm2C, herm2CInv, Matrix.mul_apply, Fin.sum_univ_two, hxy1, hxy2]
        field_simp [hdet_c]; linear_combination (y : ℂ) ^ 2 * hI2
      · simp [herm2C, herm2CInv, Matrix.mul_apply, Fin.sum_univ_two, hxy1, hxy2]
        field_simp [hdet_c]; ring
      · simp [herm2C, herm2CInv, Matrix.mul_apply, Fin.sum_univ_two, hxy1, hxy2]
        field_simp [hdet_c]; ring
      · simp [herm2C, herm2CInv, Matrix.mul_apply, Fin.sum_univ_two, hxy1, hxy2]
        field_simp [hdet_c]; linear_combination (y : ℂ) ^ 2 * hI2
    · simp only [herm2C, herm2CInv, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        hxy1, hxy2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
      field_simp [hdet_c]
      ring
  · -- (2) Imaginary-correlation penalty
    intro x y hlt hy
    have hx_lt1 : x < 1 := by nlinarith [sq_nonneg y]
    have h1mx : 0 < 1 - x := by linarith
    constructor
    · field_simp [h1mx.ne']; ring
    · have hpen : 0 < y ^ 2 / (1 - x) ^ 2 := div_pos (sq_pos_of_ne_zero hy) (sq_pos_of_ne_zero h1mx.ne')
      have heq : (1 - x ^ 2 - y ^ 2) / (1 - x) ^ 2 = (1 + x) / (1 - x) - y ^ 2 / (1 - x) ^ 2 := by
        field_simp [h1mx.ne']; ring
      linarith
  · -- (3) General M-phase cyclic product law directly on Hermitian storage scales u via w_j = u_j (1 - x_j)
    intro M hM r x y hr hxy
    have h1mx_pos : ∀ j : Fin M, 0 < 1 - x j := by
      intro j; have := hxy j; nlinarith [sq_nonneg (y j)]
    have hfac_pos : ∀ j : Fin M, 0 < (1 - x j ^ 2 - y j ^ 2) / (1 - x j) ^ 2 := by
      intro j
      have h1 : x j ^ 2 + y j ^ 2 < 1 := hxy j
      exact div_pos (by linarith) (sq_pos_of_ne_zero (h1mx_pos j).ne')
    set g : Fin M → ℝ := fun j => (1 - x j ^ 2 - y j ^ 2) / (1 - x j) ^ 2
    have hscalar_iff :
        (∃ w : Fin M → ℝ, (∀ j : Fin M, 0 < w j) ∧
          ∀ j : Fin M, r j ^ 2 * w ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ < w j * g j) ↔
        (∏ j : Fin M, r j ^ 2 < ∏ j : Fin M, g j) := by
      constructor
      · rintro ⟨w, hw_pos, hstep⟩
        have hprod_lt :
            ∏ j : Fin M, (r j ^ 2 * w ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩) <
            ∏ j : Fin M, (w j * g j) := by
          have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
            ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          exact Finset.prod_lt_prod_of_nonempty
            (fun j _ => mul_pos (sq_pos_of_ne_zero (hr j).ne') (hw_pos _))
            (fun j _ => hstep j) hne
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
        have hcyc : ∏ j : Fin M, w ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ = ∏ j : Fin M, w j := by
          let e : Fin M ≃ Fin M :=
            { toFun := fun j => ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩
              invFun := fun j => ⟨(j.1 + M - 1) % M, Nat.mod_lt _ hM⟩
              left_inv := fun j => by
                ext; dsimp
                have hj := j.2
                by_cases hlast : j.1 + 1 = M
                · have hjM : j.1 = M - 1 := by omega
                  rw [hlast, Nat.mod_self, zero_add, hjM]
                  exact Nat.mod_eq_of_lt (by omega)
                · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < M)]
                  have : j.1 + 1 + M - 1 = j.1 + M := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              right_inv := fun j => by
                ext; dsimp
                have hj := j.2
                by_cases h0 : j.1 = 0
                · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
                  have : M - 1 + 1 = M := by omega
                  rw [this, Nat.mod_self]
                · have : j.1 + M - 1 = (j.1 - 1) + M := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < M)]
                  have h2 : j.1 - 1 + 1 = j.1 := by omega
                  rw [h2, Nat.mod_eq_of_lt hj] }
          exact Fintype.prod_equiv e (fun j => w (e j)) w (fun _ => rfl)
        rw [hcyc] at hprod_lt
        have hw_prod_pos : 0 < ∏ j : Fin M, w j := Finset.prod_pos (fun j _ => hw_pos j)
        have hrw : (∏ j : Fin M, w j) * (∏ j : Fin M, g j) = (∏ j : Fin M, g j) * (∏ j : Fin M, w j) :=
          mul_comm _ _
        rw [hrw] at hprod_lt
        exact lt_of_mul_lt_mul_right hprod_lt hw_prod_pos.le
      · intro hprod
        set P_r := ∏ j : Fin M, r j ^ 2
        set P_g := ∏ j : Fin M, g j
        have hPr_pos : 0 < P_r := Finset.prod_pos (fun j _ => sq_pos_of_ne_zero (hr j).ne')
        have hPg_pos : 0 < P_g := Finset.prod_pos (fun j _ => hfac_pos j)
        set R_tot := P_r / P_g
        have hR_pos : 0 < R_tot := div_pos hPr_pos hPg_pos
        have hR_lt1 : R_tot < 1 := (div_lt_one hPg_pos).mpr hprod
        set alpha := 1 - (1 - R_tot) / (2 * (M : ℝ))
        have halpha_pos : 0 < alpha := by
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have h1 : (1 - R_tot) / (2 * (M : ℝ)) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          linarith
        have halpha_lt1 : alpha < 1 := by
          have : 0 < (1 - R_tot) / (2 * (M : ℝ)) := by positivity
          linarith
        -- Now bridge to Hermitian storage scales u_j = w_j / (1 - x_j) below; finish hscalar_iff first:
        -- Wait: keep original Bernoulli proof for hscalar_iff, then wrap outside!
        -- (Original continuation right below!)
        have hM_ge1 : 1 ≤ M := hM
        have hbern : ∀ k : ℕ, 1 - (k : ℝ) * ((1 - R_tot) / (2 * (M : ℝ))) ≤ alpha ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ n ih =>
            rw [pow_succ]
            set eps := (1 - R_tot) / (2 * (M : ℝ))
            have heps_nn : 0 ≤ eps := by positivity
            have h1 : (1 - (n : ℝ) * eps) * (1 - eps) ≤ alpha ^ n * alpha :=
              mul_le_mul_of_nonneg_right ih halpha_pos.le
            have h2 : 1 - ((n + 1 : ℕ) : ℝ) * eps ≤ (1 - (n : ℝ) * eps) * (1 - eps) := by
              push_cast
              have hsq : 0 ≤ (n : ℝ) * eps ^ 2 := by positivity
              nlinarith
            linarith
        have halpha_M_gt : R_tot < alpha ^ (M - 1) := by
          have hb := hbern (M - 1)
          have hMm1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
          have hbound : ((M - 1 : ℕ) : ℝ) * ((1 - R_tot) / (2 * (M : ℝ))) ≤ (1 - R_tot) / 2 := by
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
            have hstep : ((M - 1 : ℕ) : ℝ) * ((1 - R_tot) / (2 * (M : ℝ))) ≤
                (M : ℝ) * ((1 - R_tot) / (2 * (M : ℝ))) :=
              mul_le_mul_of_nonneg_right hMm1 (by positivity)
            have heq : (M : ℝ) * ((1 - R_tot) / (2 * (M : ℝ))) = (1 - R_tot) / 2 := by
              field_simp [hMpos.ne']
            linarith
          linarith
        let s : Fin M → ℝ := fun j => g j / r j ^ 2
        have hs_pos : ∀ j : Fin M, 0 < s j := fun j => div_pos (hfac_pos j) (sq_pos_of_ne_zero (hr j).ne')
        let w : Fin M → ℝ := fun j =>
          alpha ^ j.1 * ∏ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < j.1), s i
        refine ⟨w, ?_, ?_⟩
        · intro j
          exact mul_pos (pow_pos halpha_pos j.1)
            (Finset.prod_pos fun i _ => hs_pos i)
        · intro j
          by_cases hlast : j.1 + 1 = M
          · have hmod0 : (⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨0, hM⟩ := by
              ext; simp [hlast]
            rw [hmod0]
            have hw0 : w ⟨0, hM⟩ = 1 := by
              dsimp only [w]
              have hempty : (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < 0) = ∅ := by
                ext i; simp
              rw [hempty, Finset.prod_empty, pow_zero, one_mul]
            rw [hw0, mul_one]
            have hfilt_all :
                ((Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < j.1)).cons j
                  (by simp) = Finset.univ := by
              ext i
              simp only [Finset.mem_cons, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              by_cases hij : i = j
              · exact Or.inl hij
              · right
                have hi := i.2
                have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
                omega
            have hprod_s :
                s j * ∏ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < j.1), s i =
                  ∏ i : Fin M, s i := by
              rw [← Finset.prod_cons (a := j) (h := by simp), hfilt_all]
            have hprod_s_eq : (∏ i : Fin M, s i) = 1 / R_tot := by
              simp only [s, R_tot, P_r, P_g]
              rw [Finset.prod_div_distrib, one_div_div]
            have hj_eq : j.1 = M - 1 := by omega
            have hgoal : r j ^ 2 < w j * g j := by
              have hdiv : 1 < w j * s j := by
                have hwj_eq : w j = alpha ^ (M - 1) *
                    ∏ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < j.1), s i := by
                  simp only [w]; rw [hj_eq]
                rw [hwj_eq]
                calc (1 : ℝ) < alpha ^ (M - 1) * (1 / R_tot) := by
                      rw [mul_one_div, one_lt_div hR_pos]; exact halpha_M_gt
                  _ = alpha ^ (M - 1) * (∏ i : Fin M, s i) := by rw [hprod_s_eq]
                  _ = alpha ^ (M - 1) * (s j * ∏ i ∈ (Finset.univ : Finset (Fin M)).filter
                        (fun i : Fin M => i.1 < j.1), s i) := by rw [← hprod_s]
                  _ = (alpha ^ (M - 1) * ∏ i ∈ (Finset.univ : Finset (Fin M)).filter
                        (fun i : Fin M => i.1 < j.1), s i) * s j := by ring
              have hr2_pos : 0 < r j ^ 2 := sq_pos_of_ne_zero (hr j).ne'
              have hmul := mul_lt_mul_of_pos_right hdiv hr2_pos
              simp only [one_mul, s] at hmul
              have hrew : w j * (g j / r j ^ 2) * r j ^ 2 = w j * g j := by
                field_simp [(hr j).ne']
              linarith
            exact hgoal
          · have hltM : j.1 + 1 < M := by have := j.2; omega
            have hmodj : (⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ : Fin M) = ⟨j.1 + 1, hltM⟩ := by
              ext; exact Nat.mod_eq_of_lt hltM
            rw [hmodj]
            have hfilt_step :
                ((Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < j.1)).cons j
                  (by simp) =
                (Finset.univ : Finset (Fin M)).filter (fun i : Fin M => i.1 < j.1 + 1) := by
              ext i
              simp only [Finset.mem_cons, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro (rfl | h)
                · exact Nat.lt_succ_self _
                · exact Nat.lt_succ_of_lt h
              · intro h
                by_cases hij : i.1 = j.1
                · exact Or.inl (Fin.ext hij)
                · exact Or.inr (by omega)
            have hw_next : w ⟨j.1 + 1, hltM⟩ = alpha * s j * w j := by
              simp only [w]
              rw [← hfilt_step, Finset.prod_cons, pow_succ]
              ring
            rw [hw_next]
            have hrew : r j ^ 2 * (alpha * s j * w j) = alpha * (w j * g j) := by
              simp only [s]; field_simp [(hr j).ne']
            rw [hrew]
            have hwg_pos : 0 < w j * g j :=
              mul_pos (mul_pos (pow_pos halpha_pos j.1) (Finset.prod_pos fun i _ => hs_pos i))
                (hfac_pos j)
            nlinarith
    -- Now compose hscalar_iff with per_phase_hermitian_stein_iff via w_j = u_j (1 - x_j)!
    constructor
    · rintro ⟨u, hu_pos, hstein⟩
      refine hscalar_iff.mp ⟨fun j => u j * (1 - x j),
        fun j => mul_pos (hu_pos j) (h1mx_pos j), fun j => ?_⟩
      let jn : Fin M := ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩
      exact (per_phase_hermitian_stein_iff (r j) (u j) (u jn) (x j) (y j) (x jn) (y jn)
        (hu_pos j) (hxy j)).mp (hstein j)
    · intro hprod
      obtain ⟨w, hw_pos, hstep⟩ := hscalar_iff.mpr hprod
      let u : Fin M → ℝ := fun j => w j / (1 - x j)
      refine ⟨u, fun j => div_pos (hw_pos j) (h1mx_pos j), fun j => ?_⟩
      let jn : Fin M := ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩
      have hu_eq : ∀ k : Fin M, u k * (1 - x k) = w k := fun k => by
        simp only [u]; exact div_mul_cancel₀ (w k) (h1mx_pos k).ne'
      have hlt : r j ^ 2 * (u jn * (1 - x jn)) < (u j * (1 - x j)) * g j := by
        rw [hu_eq jn, hu_eq j]; exact hstep j
      exact (per_phase_hermitian_stein_iff (r j) (u j) (u jn) (x j) (y j) (x jn) (y jn)
        (div_pos (hw_pos j) (h1mx_pos j)) (hxy j)).mpr hlt
  · -- (4) extreme negative-correlation 2 x 2 SPD compensation
    intro delta hdel0 hdel1
    dsimp only
    have h2md : 0 < 2 - delta := by linarith
    have h1mr0 : 1 - (-1 + delta) = 2 - delta := by ring
    have h1mr1 : 1 - (1 - delta / 2) = delta / 2 := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1mr0, h1mr1]; field_simp [hdel0.ne', h2md.ne']; ring
    · rw [lt_div_iff₀ h2md]; linarith
    · intro v hv
      have hq :
          dotProduct v
            ((corrStorage2 1 (-1 + delta) -
              unitTrans2ᵀ * corrStorage2 (delta / (2 * (2 - delta))) (1 - delta / 2) * unitTrans2).mulVec v) =
          (1 / 2) * (v 0 - v 1) ^ 2 + (delta / (4 * (2 - delta))) * (v 0 + v 1) ^ 2 := by
        simp only [corrStorage2, h1mr0, h1mr1, unitTrans2, dotProduct, Matrix.mulVec,
          Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hdel0.ne', h2md.ne']; ring
      rw [hq]
      have ht1 : 0 ≤ (1 / 2 : ℝ) * (v 0 - v 1) ^ 2 := by positivity
      have ht2 : 0 ≤ (delta / (4 * (2 - delta))) * (v 0 + v 1) ^ 2 := by positivity
      by_contra hle
      push Not at hle
      have h1 : v 0 - v 1 = 0 := eq_zero_of_mul_sq_nonpos (1 / 2) (by norm_num) (by linarith)
      have h2 : v 0 + v 1 = 0 :=
        eq_zero_of_mul_sq_nonpos (delta / (4 * (2 - delta))) (by positivity) (by linarith)
      have hv0 : v 0 = 0 := by linarith
      have hv1 : v 1 = 0 := by linarith
      apply hv; ext i; fin_cases i <;> simp [hv0, hv1]
    · intro v hv
      have hq :
          dotProduct v
            ((corrStorage2 (delta / (2 * (2 - delta))) (1 - delta / 2) -
              unitTrans2ᵀ * corrStorage2 1 (-1 + delta) * unitTrans2).mulVec v) =
          (delta / (4 * (2 - delta))) * (v 0 - v 1) ^ 2 +
          (delta / (4 * (2 - delta))) * (v 0 + v 1) ^ 2 := by
        simp only [corrStorage2, h1mr0, h1mr1, unitTrans2, dotProduct, Matrix.mulVec,
          Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hdel0.ne', h2md.ne']; ring
      rw [hq]
      have ht1 : 0 ≤ (delta / (4 * (2 - delta))) * (v 0 - v 1) ^ 2 := by positivity
      have ht2 : 0 ≤ (delta / (4 * (2 - delta))) * (v 0 + v 1) ^ 2 := by positivity
      by_contra hle
      push Not at hle
      have h1 : v 0 - v 1 = 0 :=
        eq_zero_of_mul_sq_nonpos (delta / (4 * (2 - delta))) (by positivity) (by linarith)
      have h2 : v 0 + v 1 = 0 :=
        eq_zero_of_mul_sq_nonpos (delta / (4 * (2 - delta))) (by positivity) (by linarith)
      have hv0 : v 0 = 0 := by linarith
      have hv1 : v 1 = 0 := by linarith
      apply hv; ext i; fin_cases i <;> simp [hv0, hv1]
  · -- (5) 4 x 4 moving-support zero-correlation witness
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [movingT0, movingT1, Matrix.mul_apply, Fin.sum_univ_four]
    · intro v
      have hq :
          dotProduct v
            ((Matrix.diagonal (![5, 5, 1, 1] : Fin 4 → ℝ) -
              movingT0ᵀ * Matrix.diagonal (![1, 1, 5, 5] : Fin 4 → ℝ) * movingT0 - 1).mulVec v) =
          2 * (v 0 - v 1) ^ 2 := by
        simp [movingT0, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]
        ring
      rw [hq]; positivity
    · intro v
      have hq :
          dotProduct v
            ((Matrix.diagonal (![1, 1, 5, 5] : Fin 4 → ℝ) -
              movingT1ᵀ * Matrix.diagonal (![5, 5, 1, 1] : Fin 4 → ℝ) * movingT1 - 1).mulVec v) =
          2 * (v 2 - v 3) ^ 2 := by
        simp [movingT1, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]
        ring
      rw [hq]; positivity

end HallPollutionKypCycleFrontiers
end Mhd
