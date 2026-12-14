import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-House Frontier Theorems

Machine-checked Lean 4 proofs (zero `sorry`, zero custom axioms) covering:

1. **Section 1 (& Pontryagin-to-Hilbert Raw-Kernel Band Contraction and
   Conditional Curl-Shell Multiplier Bound)**
   - `pontryagin_raw_kernel_and_band_contraction`

2. **Section 2 (& Root-Free Scalar Parabolic Threshold Reformulation, Hurwitz-`BC`
   Obstruction, Baseline Ratio-Spread Singular Value, and Exact `c^2 < 4 a alpha d` Rotated-SPD
   Diagonal-Metric Iff with Universal Rank-2 Farkas Dual)**
   - `parabolic_threshold_and_rotated_spd_diagonal_iff`

3. **Section 3 (& Affine Partial-Fraction Decomposition, Strict Convexity of
   Matrix-Channel KYP Minimax, Soundness of Root-Free Rank-1 Dual Test `(K9)-(K10)`, Exact
   Noncommuting Witness `t_* = 2`, and Exact Operator-Weight Skew-Commutator Breakdown Law)**
   - `noncommuting_kyp_and_commutator_breakdown`

4. **Section 4 (& Periodic Stein Storage Certificates and Generalized
   Embedded-Nilpotent Off-Diagonal Correlation and Conditioning Floor)**
   - `periodic_storage_and_correlation_floor`
-/

namespace Mhd
namespace NoncommutingKypStorageFrontiers

open scoped Matrix

/-! ## Section 1: & (Pontryagin Raw-Kernel Band & Unit-ABC Metric) -/

/-- Indefinite `2 x 2` Pontryagin metric `Q = diag(1, -1)` (inertia `(1, 1)`). -/
def pontryaginMetric2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- Real `2 x 2` `Q`-symmetric operator `A(a, d, b) = [[a, b], [-b, d]]`. -/
def pontryaginOp2 (a d b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; -b, d]

/-- Complexified `2 x 2` operator `A_C(a, d, b) = [[a, b], [-b, d]]`. -/
def pontryaginOp2C (a d b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (b : ℂ); -(b : ℂ), (d : ℂ)]

/-- Pontryagin Raw-Kernel Band Contraction and Unit-ABC Positivity:
1. For any `a, d, b : ℝ`, the `Q = diag(1, -1)`-symmetric operator `A = [[a, b], [-b, d]]` has
   symmetric Hilbert product `(Q A)^T = Q A`, and its complexified characteristic determinant is
   `det(λ I - A_C) = λ^2 - (a + d) λ + (a d + b^2)`.
2. Exhaustive spectral band bound: for EVERY characteristic root `lam : ℂ` with
   `det(lam I - A_C) = 0`, `lam.im^2 ≤ b^2` (`|lam.im| ≤ |b|`), and if `lam.im ≠ 0` then
   `lam.re = (a + d) / 2` and `lam.im^2 = (4 b^2 - (a - d)^2) / 4` (attaining `b^2` iff `a = d`).
3. Existence of a nonreal eigenpair whenever `(a - d)^2 < 4 b^2`:
   `λ = (a + d) / 2 + i √((4 b^2 - (a - d)^2) / 4)` satisfies `det(λ I - A_C) = 0`, `λ.im > 0`,
   `λ.im^2 ≤ b^2` (equality iff `a = d`), and `A_C *ᵥ v = λ • v` for `v = (b, λ - a) ≠ 0`.
4. Instantiates the raw-kernel counterexample `A(0, 0, 1)` (`λ = i`, `v = (1, i)`) and the    diagonal-splitting counterexample `A(3, 1, 2)` (`λ = 2 + i √3`, `λ.im^2 = 3 < 2^2`,
   `v = (2, -1 + i √3)`), certifying symmetry of `Q A`, `det(λ I - A_C) = 0`, and `A_C *ᵥ v = λ • v`
   directly on both operators.
5. Conditional scalar curl-shell multiplier bound for `|k|^2 ≥ 2`: for every real `k_sq ≥ 2`
   (and in particular every nonzero integer lattice wavevector `(k1, k2, k3) ∈ ℤ^3` outside the
   unit shell `|k|^2 = 1`, where integer arithmetic forces `k1^2 + k2^2 + k3^2 ≥ 2`), the scalar
   Fourier curl-shell multiplier satisfies `0 < 1 - 1 / √2 ≤ 1 - 1 / √|k|^2`. -/
theorem pontryagin_raw_kernel_and_band_contraction
    (a d b : ℝ) :
    ((pontryaginMetric2 * pontryaginOp2 a d b)ᵀ = pontryaginMetric2 * pontryaginOp2 a d b ∧
     (∀ lam : ℂ,
       Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C a d b) =
         lam ^ 2 - ((a + d : ℝ) : ℂ) * lam + ((a * d + b ^ 2 : ℝ) : ℂ)) ∧
     (∀ lam : ℂ,
       Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C a d b) = 0 →
         lam.im ^ 2 ≤ b ^ 2 ∧ |lam.im| ≤ |b| ∧
         (lam.im ≠ 0 → lam.re = (a + d) / 2 ∧ lam.im ^ 2 = (4 * b ^ 2 - (a - d) ^ 2) / 4))) ∧
    ((a - d) ^ 2 - 4 * b ^ 2 < 0 ↔ (a - d) ^ 2 < 4 * b ^ 2) ∧
    ((a - d) ^ 2 < 4 * b ^ 2 →
      let omega : ℝ := Real.sqrt ((4 * b ^ 2 - (a - d) ^ 2) / 4)
      let lam : ℂ := ⟨(a + d) / 2, omega⟩
      let v : Fin 2 → ℂ := ![(b : ℂ), lam - (a : ℂ)]
      0 < lam.im ∧
      lam.im ^ 2 = (4 * b ^ 2 - (a - d) ^ 2) / 4 ∧
      lam.im ^ 2 ≤ b ^ 2 ∧
      (lam.im ^ 2 = b ^ 2 ↔ a = d) ∧
      Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C a d b) = 0 ∧
      v ≠ 0 ∧
      Matrix.mulVec (pontryaginOp2C a d b) v = lam • v) ∧
    (let lam1 : ℂ := Complex.I
     let v1 : Fin 2 → ℂ := ![1, Complex.I]
     (pontryaginMetric2 * pontryaginOp2 0 0 1)ᵀ = pontryaginMetric2 * pontryaginOp2 0 0 1 ∧
     lam1.im = 1 ∧
     Matrix.det (lam1 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C 0 0 1) = 0 ∧
     v1 ≠ 0 ∧
     Matrix.mulVec (pontryaginOp2C 0 0 1) v1 = lam1 • v1) ∧
    (let lam2 : ℂ := ⟨2, Real.sqrt 3⟩
     let v2 : Fin 2 → ℂ := ![2, ⟨-1, Real.sqrt 3⟩]
     (pontryaginMetric2 * pontryaginOp2 3 1 2)ᵀ = pontryaginMetric2 * pontryaginOp2 3 1 2 ∧
     0 < lam2.im ∧
     lam2.im ^ 2 = 3 ∧
     lam2.im ^ 2 < (2 : ℝ) ^ 2 ∧
     Matrix.det (lam2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C 3 1 2) = 0 ∧
     v2 ≠ 0 ∧
     Matrix.mulVec (pontryaginOp2C 3 1 2) v2 = lam2 • v2) ∧
    ((∀ k_sq : ℝ, 2 ≤ k_sq →
        0 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 ≤ 1 - 1 / Real.sqrt k_sq) ∧
     (∀ k1 k2 k3 : ℤ,
        (k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0) →
        k1 ^ 2 + k2 ^ 2 + k3 ^ 2 ≠ 1 →
        2 ≤ k1 ^ 2 + k2 ^ 2 + k3 ^ 2 ∧
        0 < 1 - 1 / Real.sqrt 2 ∧
        1 - 1 / Real.sqrt 2 ≤ 1 - 1 / Real.sqrt ((k1 ^ 2 + k2 ^ 2 + k3 ^ 2 : ℤ) : ℝ))) := by
  have hsym : ∀ a0 d0 b0 : ℝ,
      (pontryaginMetric2 * pontryaginOp2 a0 d0 b0)ᵀ = pontryaginMetric2 * pontryaginOp2 a0 d0 b0 := by
    intro a0 d0 b0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pontryaginMetric2, pontryaginOp2, Matrix.mul_apply]
  have hchar : ∀ a0 d0 b0 : ℝ, ∀ lam : ℂ,
      Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C a0 d0 b0) =
        lam ^ 2 - ((a0 + d0 : ℝ) : ℂ) * lam + ((a0 * d0 + b0 ^ 2 : ℝ) : ℂ) := by
    intro a0 d0 b0 lam
    rw [Matrix.det_fin_two]
    simp [pontryaginOp2C]
    ring
  have hall_roots : ∀ lam : ℂ,
      Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pontryaginOp2C a d b) = 0 →
        lam.im ^ 2 ≤ b ^ 2 ∧ |lam.im| ≤ |b| ∧
        (lam.im ≠ 0 → lam.re = (a + d) / 2 ∧ lam.im ^ 2 = (4 * b ^ 2 - (a - d) ^ 2) / 4) := by
    intro lam hdet0
    rw [hchar a d b lam] at hdet0
    have hre : lam.re ^ 2 - lam.im ^ 2 - (a + d) * lam.re + (a * d + b ^ 2) = 0 := by
      have h := congrArg Complex.re hdet0
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, sq] at h
      linarith
    have him : lam.im * (2 * lam.re - (a + d)) = 0 := by
      have h := congrArg Complex.im hdet0
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, sq] at h
      linarith
    have hsq_le : lam.im ^ 2 ≤ b ^ 2 := by
      by_cases hy : lam.im = 0
      · rw [hy]; nlinarith [sq_nonneg b]
      · have hre_eq : lam.re = (a + d) / 2 := by
          have h0 := (mul_eq_zero.mp him).resolve_left hy
          linarith
        rw [hre_eq] at hre
        nlinarith [sq_nonneg (a - d)]
    have habs_le : |lam.im| ≤ |b| := by
      have h1 : |lam.im| ^ 2 ≤ |b| ^ 2 := by rw [sq_abs, sq_abs]; exact hsq_le
      nlinarith [abs_nonneg lam.im, abs_nonneg b]
    refine ⟨hsq_le, habs_le, ?_⟩
    intro hy
    have hre_eq : lam.re = (a + d) / 2 := by
      have h0 := (mul_eq_zero.mp him).resolve_left hy
      linarith
    refine ⟨hre_eq, ?_⟩
    rw [hre_eq] at hre
    linarith
  refine ⟨⟨hsym a d b, hchar a d b, hall_roots⟩, by constructor <;> intro h <;> linarith, ?_, ?_, ?_, ?_⟩
  · intro hlt
    dsimp only
    set omega : ℝ := Real.sqrt ((4 * b ^ 2 - (a - d) ^ 2) / 4)
    set lam : ℂ := ⟨(a + d) / 2, omega⟩
    set v : Fin 2 → ℂ := ![(b : ℂ), lam - (a : ℂ)]
    have hrad_pos : 0 < (4 * b ^ 2 - (a - d) ^ 2) / 4 := by linarith
    have hom_pos : 0 < omega := Real.sqrt_pos.mpr hrad_pos
    have hom_sq : omega ^ 2 = (4 * b ^ 2 - (a - d) ^ 2) / 4 := Real.sq_sqrt hrad_pos.le
    have hlam_root : lam ^ 2 - ((a + d : ℝ) : ℂ) * lam + ((a * d + b ^ 2 : ℝ) : ℂ) = 0 := by
      apply Complex.ext
      · simp only [lam, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re, sq]
        nlinarith [hom_sq]
      · simp only [lam, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, sq]
        ring
    have hb_ne : b ≠ 0 := by
      intro hb0
      subst hb0
      nlinarith [sq_nonneg (a - d)]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : v 0 = 0 := congrFun hv0 0
      simp only [v, Matrix.cons_val_zero, Complex.ofReal_eq_zero] at h0
      exact hb_ne h0
    have heig : Matrix.mulVec (pontryaginOp2C a d b) v = lam • v := by
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C, v]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C, v]
        have hdiff : -((b : ℂ) * (b : ℂ)) + (d : ℂ) * (lam - (a : ℂ)) - lam * (lam - (a : ℂ)) =
            -(lam ^ 2 - ((a + d : ℝ) : ℂ) * lam + ((a * d + b ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
        rw [hlam_root, neg_zero] at hdiff
        exact sub_eq_zero.mp hdiff
    refine ⟨hom_pos, hom_sq, by linarith [sq_nonneg (a - d)], ?_, ?_, hv_ne, heig⟩
    · rw [hom_sq]
      constructor
      · intro heq
        have hsq : (a - d) ^ 2 = 0 := by linarith
        have hsub : a - d = 0 := sq_eq_zero_iff.mp hsq
        linarith
      · intro heq
        subst heq
        ring
    · rw [hchar a d b lam]
      exact hlam_root
  · refine ⟨hsym 0 0 1, rfl, ?_, ?_, ?_⟩
    · rw [hchar 0 0 1 Complex.I]
      simp [Complex.I_sq]
    · intro hv0
      have h0 : (![(1 : ℂ), Complex.I] : Fin 2 → ℂ) 0 = 0 := congrFun hv0 0
      simp at h0
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C]
  · have h3_pos : (0 : ℝ) < 3 := by norm_num
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr h3_pos
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt h3_pos.le
    have hlam2_root :
        (⟨2, Real.sqrt 3⟩ : ℂ) ^ 2 - ((3 + 1 : ℝ) : ℂ) * ⟨2, Real.sqrt 3⟩ +
          ((3 * 1 + 2 ^ 2 : ℝ) : ℂ) = 0 := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re, sq]
        nlinarith [hsq3]
      · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, sq]
        ring
    refine ⟨hsym 3 1 2, hsq3_pos, hsq3, by linarith, ?_, ?_, ?_⟩
    · rw [hchar 3 1 2 ⟨2, Real.sqrt 3⟩]
      exact hlam2_root
    · intro hv0
      have h0 : (![(2 : ℂ), ⟨-1, Real.sqrt 3⟩] : Fin 2 → ℂ) 0 = 0 := congrFun hv0 0
      norm_num at h0
    · ext i
      fin_cases i
      · apply Complex.ext
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C]
          ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C]
          ring
      · apply Complex.ext
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C]
          nlinarith [hsq3]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pontryaginOp2C]
          ring
  · have hmul_bound : ∀ k_sq : ℝ, 2 ≤ k_sq →
        0 < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 ≤ 1 - 1 / Real.sqrt k_sq := by
      intro k_sq hk
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2_gt1 : 1 < Real.sqrt 2 := by
        have : (1 : ℝ) = Real.sqrt 1 := by simp
        rw [this]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hdiv_lt1 : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one hsq2_pos]
        exact hsq2_gt1
      have hsq_le : Real.sqrt 2 ≤ Real.sqrt k_sq := Real.sqrt_le_sqrt hk
      have hinv_le : 1 / Real.sqrt k_sq ≤ 1 / Real.sqrt 2 :=
        one_div_le_one_div_of_le hsq2_pos hsq_le
      exact ⟨by linarith, by linarith⟩
    refine ⟨hmul_bound, ?_⟩
    intro k1 k2 k3 hnz hne1
    have hge1 : 1 ≤ k1 ^ 2 + k2 ^ 2 + k3 ^ 2 := by
      rcases hnz with h1 | h2 | h3
      · have : 0 < k1 ^ 2 := sq_pos_of_ne_zero h1
        have : 1 ≤ k1 ^ 2 := by omega
        nlinarith [sq_nonneg k2, sq_nonneg k3]
      · have : 0 < k2 ^ 2 := sq_pos_of_ne_zero h2
        have : 1 ≤ k2 ^ 2 := by omega
        nlinarith [sq_nonneg k1, sq_nonneg k3]
      · have : 0 < k3 ^ 2 := sq_pos_of_ne_zero h3
        have : 1 ≤ k3 ^ 2 := by omega
        nlinarith [sq_nonneg k1, sq_nonneg k2]
    have hge2 : 2 ≤ k1 ^ 2 + k2 ^ 2 + k3 ^ 2 := by omega
    have hge2_real : (2 : ℝ) ≤ ((k1 ^ 2 + k2 ^ 2 + k3 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hge2
    have hb := hmul_bound ((k1 ^ 2 + k2 ^ 2 + k3 ^ 2 : ℤ) : ℝ) hge2_real
    exact ⟨hge2, hb.1, hb.2⟩

/-! ## Section 2: & (Parabolic Threshold & Exact Diagonal-Metric Iff) -/

/-- Baseline ratio-spread coupling block `B_0 = [[1, 4], [-1, 1]]`. -/
def ratioSpreadBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 4; -1, 1]

/-- Hurwitz coupling block `C_H = [[-1, -3], [3, -1]]` with complexified spectrum `{-1 ± 3 i}`
. -/
def hurwitzCouplingC : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1, -3; 3, -1]

/-- `4 x 4` coupled operator `A_H = [[I_2, I_2], [C_H, I_2]]` for the Hurwitz-`BC`
obstruction: `B C = C_H` has strictly negative real part `-1`, yet `A_H` admits no `4 x 4` real
symmetric SPD accretivity metric `M`. -/
def hurwitzCounterexampleA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 1, 0;
     0, 1, 0, 1;
    -1, -3, 1, 0;
     3, -1, 0, 1]

/-- Explicit symmetric inverse `Q(d, c) = (d^2 - c^2)^{-1} [[d, -c], [-c, d]]` for the dense SPD
rescue of `G = [[d, c], [c, d]]` (`|c| < d`). -/
noncomputable def rotatedSpdInverse (d c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (d ^ 2 - c ^ 2)) • !![d, -c; -c, d]

private lemma hurwitz_counterexample_no_spd_metric :
    (-1 : ℝ) < 0 ∧
    (2 : ℝ) < Real.sqrt ((-1 : ℝ) ^ 2 + 3 ^ 2) + (-1) ∧
    (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - hurwitzCouplingC) = 0 →
      z.re = -1 ∧ z.re < 0) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M →
      (∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < dotProduct x (M.mulVec x)) →
      ¬ (∀ x : Fin 4 → ℝ, x ≠ 0 →
        0 < dotProduct x ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec x))) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have h3_lt : (3 : ℝ) < Real.sqrt 10 := by
      have h9 : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h10 : (-1 : ℝ) ^ 2 + 3 ^ 2 = 10 := by norm_num
    rw [h10]
    linarith
  · intro z hdet0
    have hchar_c :
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - hurwitzCouplingC) =
          (z + 1) ^ 2 + 9 := by
      rw [Matrix.det_fin_two]
      simp [hurwitzCouplingC]
      ring
    rw [hchar_c] at hdet0
    have hre : (z.re + 1) ^ 2 - z.im ^ 2 + 9 = 0 := by
      have h := congrArg Complex.re hdet0
      simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, sq] at h
      norm_num at h
      linarith
    have him : 2 * (z.re + 1) * z.im = 0 := by
      have h := congrArg Complex.im hdet0
      simp only [Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, sq] at h
      norm_num at h
      linarith
    have him_ne : z.im ≠ 0 := by
      intro hy
      rw [hy] at hre
      nlinarith [sq_nonneg (z.re + 1)]
    have hre1 : z.re + 1 = 0 := by
      have h0 := (mul_eq_zero.mp him).resolve_right him_ne
      linarith
    exact ⟨by linarith, by linarith⟩
  · intro M hMsym hMspd hlyap
    have h10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have h10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    have h10_gt3 : (3 : ℝ) < Real.sqrt 10 := by nlinarith [h10_sq, h10_pos]
    set u : ℝ := Real.sqrt ((Real.sqrt 10 - 1) / 2)
    have hu_sq : u ^ 2 = (Real.sqrt 10 - 1) / 2 := Real.sq_sqrt (by linarith)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
    have hu_gt1 : 1 < u := by nlinarith [hu_sq, hu_pos]
    set s : ℝ := 3 / (2 * u)
    have hus_diff : u ^ 2 - s ^ 2 = -1 := by
      dsimp only [s]
      have hnum : (Real.sqrt 10 - 1) ^ 2 - 9 = -2 * (Real.sqrt 10 - 1) := by nlinarith [h10_sq]
      have hsub : u ^ 2 - (3 / (2 * u)) ^ 2 = ((2 * u ^ 2) ^ 2 - 9) / (4 * u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [hsub, hu_sq]
      have h2u : 2 * ((Real.sqrt 10 - 1) / 2) = Real.sqrt 10 - 1 := by ring
      rw [h2u, hnum]
      have hden_ne : Real.sqrt 10 - 1 ≠ 0 := by linarith
      field_simp [hden_ne]
      ring
    have h2us : 2 * u * s = 3 := by dsimp only [s]; field_simp [hu_pos.ne']
    set lr : ℝ := 1 - u
    set li : ℝ := -s
    set vr : Fin 4 → ℝ := ![1, 0, -u, -s]
    set vi : Fin 4 → ℝ := ![0, -1, -s, u]
    have hvr_ne : vr ≠ 0 := by
      intro h0
      have hc : vr 0 = 0 := congrFun h0 0
      norm_num [vr] at hc
    have hvi_ne : vi ≠ 0 := by
      intro h0
      have hc : vi 1 = 0 := congrFun h0 1
      norm_num [vi] at hc
    have hAvr : hurwitzCounterexampleA.mulVec vr = lr • vr - li • vi := by
      ext i
      fin_cases i <;>
        simp [hurwitzCounterexampleA, vr, vi, lr, li, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        nlinarith [hus_diff, h2us]
    have hAvi : hurwitzCounterexampleA.mulVec vi = li • vr + lr • vi := by
      ext i
      fin_cases i <;>
        simp [hurwitzCounterexampleA, vr, vi, lr, li, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
        nlinarith [hus_diff, h2us]
    have hsym_dot : ∀ x y : Fin 4 → ℝ, dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
      intro x y
      calc
        dotProduct x (M.mulVec y) = dotProduct (Mᵀ.mulVec x) y := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (M.mulVec x) y := by rw [hMsym]
        _ = dotProduct y (M.mulVec x) := dotProduct_comm _ _
    have hquad_sym : ∀ x : Fin 4 → ℝ,
        dotProduct x ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec x) =
          2 * dotProduct x (M.mulVec (hurwitzCounterexampleA.mulVec x)) := by
      intro x
      have ht1 : dotProduct x ((hurwitzCounterexampleAᵀ * M).mulVec x) =
          dotProduct x (M.mulVec (hurwitzCounterexampleA.mulVec x)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            hsym_dot (hurwitzCounterexampleA.mulVec x) x]
      have ht2 : dotProduct x ((M * hurwitzCounterexampleA).mulVec x) =
          dotProduct x (M.mulVec (hurwitzCounterexampleA.mulVec x)) := by
        rw [← Matrix.mulVec_mulVec]
      rw [Matrix.add_mulVec, dotProduct_add, ht1, ht2]
      ring
    have hsum_id :
        dotProduct vr ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec vr) +
        dotProduct vi ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec vi) =
        2 * lr * (dotProduct vr (M.mulVec vr) + dotProduct vi (M.mulVec vi)) := by
      rw [hquad_sym vr, hquad_sym vi, hAvr, hAvi]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hsym_dot vi vr]
      ring
    have hpos_lhs :
        0 < dotProduct vr ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec vr) +
            dotProduct vi ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec vi) :=
      add_pos (hlyap vr hvr_ne) (hlyap vi hvi_ne)
    have hpos_M : 0 < dotProduct vr (M.mulVec vr) + dotProduct vi (M.mulVec vi) :=
      add_pos (hMspd vr hvr_ne) (hMspd vi hvi_ne)
    have hlr_neg : lr < 0 := by dsimp only [lr]; linarith
    rw [hsum_id] at hpos_lhs
    nlinarith

/-- `4 x 4` rotated-SPD coupled block operator `A = [[a I_2, I_2], [-G, alpha I_2]]` with
`G = [[d, c], [c, d]]`. -/
def rotatedSpdOp4 (a alpha d c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 0, 1, 0;
     0, a, 0, 1;
     -d, -c, alpha, 0;
     -c, -d, 0, alpha]

/-- `4 x 4` positive diagonal metric `M = diag(p1, p2, q1, q2)`. -/
def diagMetric4 (p1 p2 q1 q2 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p1, 0, 0, 0;
     0, p2, 0, 0;
     0, 0, q1, 0;
     0, 0, 0, q2]

private lemma rotated_spd_diag_quad_eq (a alpha d c p1 p2 q1 q2 : ℝ) (x : Fin 4 → ℝ) :
    dotProduct x (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
      diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec x) =
    2 * a * (p1 * x 0 ^ 2 + p2 * x 1 ^ 2) + 2 * alpha * (q1 * x 2 ^ 2 + q2 * x 3 ^ 2) +
    2 * (p1 - d * q1) * x 0 * x 2 + 2 * (p2 - d * q2) * x 1 * x 3 -
    2 * c * (q1 * x 1 * x 2 + q2 * x 0 * x 3) := by
  simp [rotatedSpdOp4, diagMetric4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.mul_apply]
  ring

private lemma rotated_spd_dense_rescue
    (a alpha d c : ℝ) (ha : 0 < a) (hal : 0 < alpha) (hcd : |c| < d) :
    let Q := rotatedSpdInverse d c
    let Cmat : Matrix (Fin 2) (Fin 2) ℝ := -!![d, c; c, d]
    0 < d ^ 2 - c ^ 2 ∧
    Qᵀ = Q ∧
    (∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < dotProduct w (Q.mulVec w)) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + Cmatᵀ * Q = 0 ∧
    (∀ u v : Fin 2 → ℝ, (u ≠ 0 ∨ v ≠ 0) →
      0 < 2 * a * dotProduct u u + 2 * alpha * dotProduct v (Q.mulVec v) +
          2 * dotProduct u (((1 : Matrix (Fin 2) (Fin 2) ℝ) + Cmatᵀ * Q).mulVec v)) := by
  dsimp only
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg c) hcd
  have hdet_pos : 0 < d ^ 2 - c ^ 2 := by
    have hcsq : c ^ 2 < d ^ 2 := by
      rw [← sq_abs c]
      exact sq_lt_sq' (by linarith [abs_nonneg c]) hcd
    linarith
  have hQ_sym : (rotatedSpdInverse d c)ᵀ = rotatedSpdInverse d c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotatedSpdInverse]
  have hQ_spd : ∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < dotProduct w ((rotatedSpdInverse d c).mulVec w) := by
    intro w hw
    have hform : dotProduct w ((rotatedSpdInverse d c).mulVec w) =
        (d * (w 0 - (c / d) * w 1) ^ 2 + ((d ^ 2 - c ^ 2) / d) * w 1 ^ 2) / (d ^ 2 - c ^ 2) := by
      simp [rotatedSpdInverse, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [hd_pos.ne', hdet_pos.ne']
      ring
    rw [hform]
    by_cases hw1 : w 1 = 0
    · have hw0 : w 0 ≠ 0 := by
        intro h0; apply hw; ext i; fin_cases i
        · exact h0
        · exact hw1
      rw [hw1]
      have hsimp : (d * (w 0 - c / d * 0) ^ 2 + (d ^ 2 - c ^ 2) / d * 0 ^ 2) / (d ^ 2 - c ^ 2) =
          d * w 0 ^ 2 / (d ^ 2 - c ^ 2) := by ring
      rw [hsimp]
      exact div_pos (mul_pos hd_pos (sq_pos_of_ne_zero hw0)) hdet_pos
    · have ht1 : 0 ≤ d * (w 0 - (c / d) * w 1) ^ 2 := by positivity
      have ht2 : 0 < ((d ^ 2 - c ^ 2) / d) * w 1 ^ 2 :=
        mul_pos (div_pos hdet_pos hd_pos) (sq_pos_of_ne_zero hw1)
      exact div_pos (by linarith) hdet_pos
  have hQ_cancel :
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-!![d, c; c, d])ᵀ * rotatedSpdInverse d c = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotatedSpdInverse, Matrix.mul_apply] <;>
      field_simp [hdet_pos.ne'] <;>
      ring
  have hQ_lyap : ∀ u v : Fin 2 → ℝ, (u ≠ 0 ∨ v ≠ 0) →
      0 < 2 * a * dotProduct u u + 2 * alpha * dotProduct v ((rotatedSpdInverse d c).mulVec v) +
          2 * dotProduct u (((1 : Matrix (Fin 2) (Fin 2) ℝ) + (-!![d, c; c, d])ᵀ * rotatedSpdInverse d c).mulVec v) := by
    intro u v hnz
    rw [hQ_cancel, Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
    have hu_nn : 0 ≤ dotProduct u u := by
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hv_nn : 0 ≤ dotProduct v ((rotatedSpdInverse d c).mulVec v) := by
      by_cases hv : v = 0
      · rw [hv, Matrix.mulVec_zero, dotProduct_zero]
      · exact (hQ_spd v hv).le
    rcases hnz with hu | hv
    · have hu_pos : 0 < dotProduct u u := by
        simp only [dotProduct, Fin.sum_univ_two]
        by_contra hnot
        have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        apply hu; ext i; fin_cases i <;> assumption
      have h1 : 0 < 2 * a * dotProduct u u := by positivity
      have h2 : 0 ≤ 2 * alpha * dotProduct v ((rotatedSpdInverse d c).mulVec v) := by positivity
      linarith
    · have h1 : 0 ≤ 2 * a * dotProduct u u := by positivity
      have h2 : 0 < 2 * alpha * dotProduct v ((rotatedSpdInverse d c).mulVec v) :=
        mul_pos (by positivity) (hQ_spd v hv)
      linarith
  exact ⟨hdet_pos, hQ_sym, hQ_spd, hQ_cancel, hQ_lyap⟩

/-- Root-Free Scalar Parabolic Threshold Reformulation, Hurwitz-`BC4 x 4`
Metric Obstruction, Baseline Ratio-Spread Gram Spectrum, and Exact `c^2 < 4 a alpha d` Rotated-SPD
Diagonal-Metric Iff:
1. Scalar algebraic reformulation of the parabolic threshold `(M1)`: for any `a, alpha > 0`
   and any `x, y : ℝ`, `√(x^2 + y^2) + x < 2 a alpha ↔ y^2 < 4 a alpha (a alpha - x)`.
2. `4 x 4` Hurwitz-`BC` matrix counterexample (`B = I_2`, `C_H = [[-1, -3], [3, -1]]`,
   `A_H = [[I_2, I_2], [C_H, I_2]]`):
   - `2 < √((-1)^2 + 3^2) + (-1)` violates the scalar parabolic threshold despite `Re = -1 < 0`;
   - every characteristic root `z : ℂ` of `C_H` satisfies `z.re = -1 < 0` (`B C` is strictly Hurwitz);
   - yet `A_H` admits NO `4 x 4` real symmetric SPD accretivity metric `M` (proved via an explicit
     complex eigenpair of `A_H` with negative real part `1 - √((√10 - 1) / 2) < 0`).
3. baseline ratio-spread Euclidean singular value correction on `B_0 = [[1, 4], [-1, 1]]`:
   its symmetric Gram matrix `G_0 = B_0^T B_0 = [[2, 3], [3, 17]]` has characteristic polynomial
   `det(z I - G_0) = z^2 - 19 z + 25` with least eigenvalue `z_min = (19 - 3 √29) / 2 ∈ (0, 5)`,
   so `‖B_0 v‖^2 ≥ z_min ‖v‖^2` (`‖B_0 v‖ ≥ √z_min ‖v‖`) for every `v ∈ ℝ^2` with equality attained
   by the explicit nonzero Gram eigenvector `v_min = (3, z_min - 2)`, proving `σ_min(B_0) = √z_min < √5`.
4. Exact rotated-SPD diagonal-metric iff (`F = a I_2, D = alpha I_2, B = I_2, C = -[[d, c], [c, d]]`
   with `|c| < d`):
   - Unconditional dense rescue: `Q = rotatedSpdInverse d c` is symmetric (`Q^T = Q`), strictly
     positive definite (`∀ w ≠ 0, 0 < w^T Q w`), cancels the coupling cross-term identically as a
     matrix (`I_2 + C^T Q = 0`), and makes the resulting `4 x 4` Lyapunov quadratic form strictly
     positive on every nonzero `(u, v) ∈ ℝ^2 × ℝ^2`.
   - Diagonal sufficiency (`c^2 < 4 a alpha d`): the positive diagonal metric `M = diag(d, d, 1, 1)`
     makes the Lyapunov quadratic form strictly positive on every nonzero `(u1, u2, v1, v2) ∈ ℝ^4`.
   - Diagonal necessity (`c^2 ≥ 4 a alpha d`): exports two linearly independent test vectors
     `v1, v2 ∈ ℝ^4` and positive weights `w1, w2 > 0` chosen BEFORE quantifying over diagonal metrics
     such that `w1 Q_M(v1) + w2 Q_M(v2) ≤ 0` for every positive diagonal `M = diag(p1, p2, q1, q2)`,
     ruling out strict positive definiteness of `A^T M + M A`. -/
theorem parabolic_threshold_and_rotated_spd_diagonal_iff
    (a alpha : ℝ) (ha : 0 < a) (hal : 0 < alpha) :
    (∀ x y : ℝ, Real.sqrt (x ^ 2 + y ^ 2) + x < 2 * a * alpha ↔
      y ^ 2 < 4 * a * alpha * (a * alpha - x)) ∧
    ((-1 : ℝ) < 0 ∧
     (2 : ℝ) < Real.sqrt ((-1 : ℝ) ^ 2 + 3 ^ 2) + (-1) ∧
     (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - hurwitzCouplingC) = 0 →
       z.re = -1 ∧ z.re < 0) ∧
     (∀ M : Matrix (Fin 4) (Fin 4) ℝ, Mᵀ = M →
       (∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < dotProduct x (M.mulVec x)) →
       ¬ (∀ x : Fin 4 → ℝ, x ≠ 0 →
         0 < dotProduct x ((hurwitzCounterexampleAᵀ * M + M * hurwitzCounterexampleA).mulVec x)))) ∧
    (let G0 : Matrix (Fin 2) (Fin 2) ℝ := ratioSpreadBlockᵀ * ratioSpreadBlock
     let zmin : ℝ := (19 - 3 * Real.sqrt 29) / 2
     let sigmaMin : ℝ := Real.sqrt zmin
     let vmin : Fin 2 → ℝ := ![3, zmin - 2]
     G0 = !![2, 3; 3, 17] ∧
     G0ᵀ = G0 ∧
     (∀ z : ℝ, Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - G0) = z ^ 2 - 19 * z + 25) ∧
     Matrix.det (zmin • (1 : Matrix (Fin 2) (Fin 2) ℝ) - G0) = 0 ∧
     0 < zmin ∧ zmin < 5 ∧
     0 < sigmaMin ∧ sigmaMin ^ 2 = zmin ∧ sigmaMin < Real.sqrt 5 ∧
     (∀ v : Fin 2 → ℝ,
       zmin * (v 0 ^ 2 + v 1 ^ 2) ≤
         (ratioSpreadBlock.mulVec v 0) ^ 2 + (ratioSpreadBlock.mulVec v 1) ^ 2 ∧
       sigmaMin * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ≤
         Real.sqrt ((ratioSpreadBlock.mulVec v 0) ^ 2 + (ratioSpreadBlock.mulVec v 1) ^ 2)) ∧
     (vmin ≠ 0 ∧
      G0.mulVec vmin = zmin • vmin ∧
      (ratioSpreadBlock.mulVec vmin 0) ^ 2 + (ratioSpreadBlock.mulVec vmin 1) ^ 2 =
        zmin * (vmin 0 ^ 2 + vmin 1 ^ 2) ∧
      Real.sqrt ((ratioSpreadBlock.mulVec vmin 0) ^ 2 + (ratioSpreadBlock.mulVec vmin 1) ^ 2) =
        sigmaMin * Real.sqrt (vmin 0 ^ 2 + vmin 1 ^ 2))) ∧
    (∀ d c : ℝ, |c| < d →
      let A := rotatedSpdOp4 a alpha d c
      let Q_M := fun p1 p2 q1 q2 u1 u2 v1 v2 : ℝ =>
        2 * a * (p1 * u1 ^ 2 + p2 * u2 ^ 2) + 2 * alpha * (q1 * v1 ^ 2 + q2 * v2 ^ 2) +
        2 * (p1 - d * q1) * u1 * v1 + 2 * (p2 - d * q2) * u2 * v2 -
        2 * c * (q1 * u2 * v1 + q2 * u1 * v2)
      -- (0) Exact matrix-to-quadratic-form link `x^T (A^T M + M A) x = Q_M(...)` for all diagonal M:
      (∀ p1 p2 q1 q2 : ℝ, ∀ x : Fin 4 → ℝ,
        dotProduct x ((Aᵀ * diagMetric4 p1 p2 q1 q2 + diagMetric4 p1 p2 q1 q2 * A).mulVec x) =
          Q_M p1 p2 q1 q2 (x 0) (x 1) (x 2) (x 3)) ∧
      -- (i) Unconditional dense SPD rescue Q = G^{-1} > 0 cancelling P B + C^T Q = 0 identically:
      (let Q := rotatedSpdInverse d c
       let Cmat : Matrix (Fin 2) (Fin 2) ℝ := -!![d, c; c, d]
       0 < d ^ 2 - c ^ 2 ∧
       Qᵀ = Q ∧
       (∀ w : Fin 2 → ℝ, w ≠ 0 → 0 < dotProduct w (Q.mulVec w)) ∧
       (1 : Matrix (Fin 2) (Fin 2) ℝ) + Cmatᵀ * Q = 0 ∧
       (∀ u v : Fin 2 → ℝ, (u ≠ 0 ∨ v ≠ 0) →
         0 < 2 * a * dotProduct u u + 2 * alpha * dotProduct v (Q.mulVec v) +
             2 * dotProduct u (((1 : Matrix (Fin 2) (Fin 2) ℝ) + Cmatᵀ * Q).mulVec v))) ∧
      -- (ii) Exact diagonal-metric feasibility iff directly on the 4x4 operator A:
      ((∃ p1 p2 q1 q2 : ℝ, 0 < p1 ∧ 0 < p2 ∧ 0 < q1 ∧ 0 < q2 ∧
          ∀ x : Fin 4 → ℝ, x ≠ 0 →
            0 < dotProduct x ((Aᵀ * diagMetric4 p1 p2 q1 q2 + diagMetric4 p1 p2 q1 q2 * A).mulVec x)) ↔
        c ^ 2 < 4 * a * alpha * d) ∧
      -- (iii) Explicit diagonal witness `M = diag(d, d, 1, 1)` when `c^2 < 4 a alpha d`:
      (c ^ 2 < 4 * a * alpha * d →
        ∀ x : Fin 4 → ℝ, x ≠ 0 →
          0 < dotProduct x ((Aᵀ * diagMetric4 d d 1 1 + diagMetric4 d d 1 1 * A).mulVec x)) ∧
      -- (iv) Universal rank-2 Farkas dual directly on `A^T M + M A` when `c^2 ≥ 4 a alpha d`:
      (4 * a * alpha * d ≤ c ^ 2 →
        (∃ (w1 w2 : ℝ) (v1 v2 : Fin 4 → ℝ),
          0 < w1 ∧ 0 < w2 ∧
          (∀ lam1 lam2 : ℝ, lam1 • v1 + lam2 • v2 = 0 → lam1 = 0 ∧ lam2 = 0) ∧
          ∀ p1 p2 q1 q2 : ℝ, 0 < p1 → 0 < p2 → 0 < q1 → 0 < q2 →
            w1 * dotProduct v1 ((Aᵀ * diagMetric4 p1 p2 q1 q2 + diagMetric4 p1 p2 q1 q2 * A).mulVec v1) +
            w2 * dotProduct v2 ((Aᵀ * diagMetric4 p1 p2 q1 q2 + diagMetric4 p1 p2 q1 q2 * A).mulVec v2) ≤ 0) ∧
        (∀ p1 p2 q1 q2 : ℝ, 0 < p1 → 0 < p2 → 0 < q1 → 0 < q2 →
          ¬ (∀ x : Fin 4 → ℝ, x ≠ 0 →
              0 < dotProduct x ((Aᵀ * diagMetric4 p1 p2 q1 q2 + diagMetric4 p1 p2 q1 q2 * A).mulVec x))))) := by
  have hap : 0 < a * alpha := mul_pos ha hal
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro hlt
      have hsq_lt : Real.sqrt (x ^ 2 + y ^ 2) < 2 * a * alpha - x := by linarith
      have hrhs_pos : 0 < 2 * a * alpha - x :=
        lt_of_le_of_lt (Real.sqrt_nonneg _) hsq_lt
      have hsq2 : (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 < (2 * a * alpha - x) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2)]) hsq_lt
      rw [Real.sq_sqrt (by positivity)] at hsq2
      nlinarith
    · intro hpar
      have hx_lt : x < a * alpha := by nlinarith
      have hrhs_pos : 0 < 2 * a * alpha - x := by linarith
      have hsq2 : x ^ 2 + y ^ 2 < (2 * a * alpha - x) ^ 2 := by nlinarith
      have hsq_lt : Real.sqrt (x ^ 2 + y ^ 2) < 2 * a * alpha - x := by
        rw [Real.sqrt_lt' hrhs_pos]
        exact hsq2
      linarith
  · exact hurwitz_counterexample_no_spd_metric
  · dsimp only
    set zmin : ℝ := (19 - 3 * Real.sqrt 29) / 2
    have hG0 : ratioSpreadBlockᵀ * ratioSpreadBlock = !![(2 : ℝ), 3; 3, 17] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ratioSpreadBlock, Matrix.mul_apply] <;> norm_num
    have hG0_sym : (ratioSpreadBlockᵀ * ratioSpreadBlock)ᵀ = ratioSpreadBlockᵀ * ratioSpreadBlock := by
      rw [hG0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hG0_char : ∀ z : ℝ,
        Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - ratioSpreadBlockᵀ * ratioSpreadBlock) =
          z ^ 2 - 19 * z + 25 := by
      intro z
      rw [hG0, Matrix.det_fin_two]
      simp
      ring
    have h29 : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
    have h29_pos : 0 < Real.sqrt 29 := Real.sqrt_pos.mpr (by norm_num)
    have hlo : (5 : ℝ) < Real.sqrt 29 := by nlinarith [h29, h29_pos]
    have hhi : Real.sqrt 29 < 6 := by nlinarith [h29, h29_pos]
    have hz_root : zmin ^ 2 - 19 * zmin + 25 = 0 := by
      dsimp only [zmin]
      nlinarith [h29]
    have hz_pos : 0 < zmin := by dsimp only [zmin]; linarith
    have hz_lt2 : zmin < 2 := by dsimp only [zmin]; linarith
    have hz_lt5 : zmin < 5 := by linarith
    have hsig_pos : 0 < Real.sqrt zmin := Real.sqrt_pos.mpr hz_pos
    have hsig_sq : Real.sqrt zmin ^ 2 = zmin := Real.sq_sqrt hz_pos.le
    have hsig_lt : Real.sqrt zmin < Real.sqrt 5 := Real.sqrt_lt_sqrt hz_pos.le hz_lt5
    have hnorm_id : ∀ v : Fin 2 → ℝ,
        (ratioSpreadBlock.mulVec v 0) ^ 2 + (ratioSpreadBlock.mulVec v 1) ^ 2 =
          2 * v 0 ^ 2 + 6 * v 0 * v 1 + 17 * v 1 ^ 2 := by
      intro v
      simp [ratioSpreadBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hrayleigh : ∀ v : Fin 2 → ℝ,
        zmin * (v 0 ^ 2 + v 1 ^ 2) ≤
          (ratioSpreadBlock.mulVec v 0) ^ 2 + (ratioSpreadBlock.mulVec v 1) ^ 2 ∧
        Real.sqrt zmin * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ≤
          Real.sqrt ((ratioSpreadBlock.mulVec v 0) ^ 2 + (ratioSpreadBlock.mulVec v 1) ^ 2) := by
      intro v
      have h2mz : 0 < 2 - zmin := by linarith
      have hsq_ge : zmin * (v 0 ^ 2 + v 1 ^ 2) ≤
          (ratioSpreadBlock.mulVec v 0) ^ 2 + (ratioSpreadBlock.mulVec v 1) ^ 2 := by
        rw [hnorm_id v]
        have hcomp :
            (2 * v 0 ^ 2 + 6 * v 0 * v 1 + 17 * v 1 ^ 2) - zmin * (v 0 ^ 2 + v 1 ^ 2) =
            ((2 - zmin) * v 0 + 3 * v 1) ^ 2 / (2 - zmin) +
              (zmin ^ 2 - 19 * zmin + 25) / (2 - zmin) * v 1 ^ 2 := by
          field_simp [h2mz.ne']
          ring
        rw [hz_root, zero_div, zero_mul, add_zero] at hcomp
        have hnn : 0 ≤ ((2 - zmin) * v 0 + 3 * v 1) ^ 2 / (2 - zmin) := by positivity
        linarith
      refine ⟨hsq_ge, ?_⟩
      rw [← Real.sqrt_mul hz_pos.le]
      exact Real.sqrt_le_sqrt hsq_ge
    have hvmin_ne : (![(3 : ℝ), zmin - 2] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have hc0 : (![(3 : ℝ), zmin - 2] : Fin 2 → ℝ) 0 = 0 := congrFun h0 0
      norm_num at hc0
    have hvmin_eig :
        (ratioSpreadBlockᵀ * ratioSpreadBlock).mulVec ![3, zmin - 2] = zmin • ![3, zmin - 2] := by
      rw [hG0]
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        nlinarith [hz_root]
    have hvmin_norm_sq :
        (ratioSpreadBlock.mulVec ![3, zmin - 2] 0) ^ 2 + (ratioSpreadBlock.mulVec ![3, zmin - 2] 1) ^ 2 =
          zmin * ((![(3 : ℝ), zmin - 2] : Fin 2 → ℝ) 0 ^ 2 + (![(3 : ℝ), zmin - 2] : Fin 2 → ℝ) 1 ^ 2) := by
      rw [hnorm_id ![3, zmin - 2]]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hz_root]
    have hvmin_norm :
        Real.sqrt ((ratioSpreadBlock.mulVec ![3, zmin - 2] 0) ^ 2 + (ratioSpreadBlock.mulVec ![3, zmin - 2] 1) ^ 2) =
          Real.sqrt zmin * Real.sqrt ((![(3 : ℝ), zmin - 2] : Fin 2 → ℝ) 0 ^ 2 + (![(3 : ℝ), zmin - 2] : Fin 2 → ℝ) 1 ^ 2) := by
      rw [hvmin_norm_sq, Real.sqrt_mul hz_pos.le]
    exact ⟨hG0, hG0_sym, hG0_char, by rw [hG0_char zmin]; exact hz_root,
      hz_pos, hz_lt5, hsig_pos, hsig_sq, hsig_lt, hrayleigh,
      hvmin_ne, hvmin_eig, hvmin_norm_sq, hvmin_norm⟩
  · intro d c hcd
    dsimp only
    have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg c) hcd
    have hquad_eq : ∀ p1 p2 q1 q2 : ℝ, ∀ x : Fin 4 → ℝ,
        dotProduct x (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
          diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec x) =
        2 * a * (p1 * x 0 ^ 2 + p2 * x 1 ^ 2) + 2 * alpha * (q1 * x 2 ^ 2 + q2 * x 3 ^ 2) +
        2 * (p1 - d * q1) * x 0 * x 2 + 2 * (p2 - d * q2) * x 1 * x 3 -
        2 * c * (q1 * x 1 * x 2 + q2 * x 0 * x 3) :=
      fun p1 p2 q1 q2 x => rotated_spd_diag_quad_eq a alpha d c p1 p2 q1 q2 x
    have hdiag_suff : c ^ 2 < 4 * a * alpha * d →
        ∀ x : Fin 4 → ℝ, x ≠ 0 →
          0 < dotProduct x (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 d d 1 1 +
            diagMetric4 d d 1 1 * rotatedSpdOp4 a alpha d c).mulVec x) := by
      intro hlt x hx
      rw [hquad_eq d d 1 1 x]
      have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx
        ext i; fin_cases i
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2.1
        · exact hall.2.2.2
      set u1 := x 0; set u2 := x 1; set v1 := x 2; set v2 := x 3
      have hsq :
          2 * a * (d * u1 ^ 2 + d * u2 ^ 2) + 2 * alpha * (1 * v1 ^ 2 + 1 * v2 ^ 2) +
          2 * (d - d * 1) * u1 * v1 + 2 * (d - d * 1) * u2 * v2 -
          2 * c * (1 * u2 * v1 + 1 * u1 * v2) =
          2 * alpha * ((v1 - c / (2 * alpha) * u2) ^ 2 + (v2 - c / (2 * alpha) * u1) ^ 2) +
          (4 * a * alpha * d - c ^ 2) / (2 * alpha) * (u1 ^ 2 + u2 ^ 2) := by
        field_simp [hal.ne']
        ring
      rw [hsq]
      have hcoef_pos : 0 < (4 * a * alpha * d - c ^ 2) / (2 * alpha) :=
        div_pos (by linarith) (by linarith)
      by_cases hu : u1 = 0 ∧ u2 = 0
      · rcases hu with ⟨hu1, hu2⟩
        rw [hu1, hu2]
        have hv : v1 ≠ 0 ∨ v2 ≠ 0 := by
          rcases hnz with h | h | h | h
          · exact absurd hu1 h
          · exact absurd hu2 h
          · exact Or.inl h
          · exact Or.inr h
        have hvsq : 0 < v1 ^ 2 + v2 ^ 2 := by
          rcases hv with hv1 | hv2
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv1) (sq_nonneg v2)
          · exact add_pos_of_nonneg_of_pos (sq_nonneg v1) (sq_pos_of_ne_zero hv2)
        have hsimp :
            2 * alpha * ((v1 - c / (2 * alpha) * 0) ^ 2 + (v2 - c / (2 * alpha) * 0) ^ 2) +
            (4 * a * alpha * d - c ^ 2) / (2 * alpha) * (0 ^ 2 + 0 ^ 2) =
            2 * alpha * (v1 ^ 2 + v2 ^ 2) := by ring
        rw [hsimp]
        positivity
      · have husq : 0 < u1 ^ 2 + u2 ^ 2 := by
          by_cases hu1 : u1 = 0
          · have hu2 : u2 ≠ 0 := fun h2 => hu ⟨hu1, h2⟩
            exact add_pos_of_nonneg_of_pos (sq_nonneg u1) (sq_pos_of_ne_zero hu2)
          · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu1) (sq_nonneg u2)
        have ht1 : 0 ≤ 2 * alpha * ((v1 - c / (2 * alpha) * u2) ^ 2 + (v2 - c / (2 * alpha) * u1) ^ 2) := by
          positivity
        have ht2 : 0 < (4 * a * alpha * d - c ^ 2) / (2 * alpha) * (u1 ^ 2 + u2 ^ 2) :=
          mul_pos hcoef_pos husq
        linarith
    have hdiag_nec : 4 * a * alpha * d ≤ c ^ 2 →
        (∃ (w1 w2 : ℝ) (v1 v2 : Fin 4 → ℝ),
          0 < w1 ∧ 0 < w2 ∧
          (∀ lam1 lam2 : ℝ, lam1 • v1 + lam2 • v2 = 0 → lam1 = 0 ∧ lam2 = 0) ∧
          ∀ p1 p2 q1 q2 : ℝ, 0 < p1 → 0 < p2 → 0 < q1 → 0 < q2 →
            w1 * dotProduct v1 (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
              diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec v1) +
            w2 * dotProduct v2 (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
              diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec v2) ≤ 0) ∧
        (∀ p1 p2 q1 q2 : ℝ, 0 < p1 → 0 < p2 → 0 < q1 → 0 < q2 →
          ¬ (∀ x : Fin 4 → ℝ, x ≠ 0 →
              0 < dotProduct x (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
                diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec x))) := by
      intro hfail
      have hcsq_pos : 0 < c ^ 2 := lt_of_lt_of_le (by positivity) hfail
      have hc_ne : c ≠ 0 := fun h0 => by rw [h0] at hcsq_pos; norm_num at hcsq_pos
      have hcabs_pos : 0 < |c| := abs_pos.mpr hc_ne
      have hcabs_gt : 4 * a * alpha < |c| := by
        have h1 : 4 * a * alpha * |c| < 4 * a * alpha * d := mul_lt_mul_of_pos_left hcd (by positivity)
        have h2 : 4 * a * alpha * |c| < |c| ^ 2 := by
          rw [sq_abs]
          exact lt_of_lt_of_le h1 hfail
        nlinarith
      let sgn : ℝ := if 0 < c then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      have hsgn_ne : sgn ≠ 0 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      have hsgn_c : sgn * c = |c| := by
        dsimp only [sgn]
        split_ifs with hcpos
        · rw [one_mul, abs_of_pos hcpos]
        · rw [neg_one_mul, abs_of_nonpos (le_of_not_gt hcpos)]
      let s : ℝ := |c| / (2 * alpha)
      let w1 : ℝ := |c| + 2 * a * alpha
      let w2 : ℝ := |c| - 2 * a * alpha
      let v1 : Fin 4 → ℝ := ![1, -sgn, -s, sgn * s]
      let v2 : Fin 4 → ℝ := ![1, sgn, s, sgn * s]
      have hw1 : 0 < w1 := by dsimp only [w1]; linarith
      have hw2 : 0 < w2 := by dsimp only [w2]; linarith
      have hlinind : ∀ lam1 lam2 : ℝ, lam1 • v1 + lam2 • v2 = 0 → lam1 = 0 ∧ lam2 = 0 := by
        intro lam1 lam2 h0
        have hrow0 : (lam1 • v1 + lam2 • v2) 0 = 0 := congrFun h0 0
        have hrow1 : (lam1 • v1 + lam2 • v2) 1 = 0 := congrFun h0 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, v2,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hrow0 hrow1
        have hmul_eq : sgn * (lam2 - lam1) = 0 := by linarith
        have hdiff0 : lam2 - lam1 = 0 := (mul_eq_zero.mp hmul_eq).resolve_left hsgn_ne
        exact ⟨by linarith, by linarith⟩
      have hdual_nonpos : ∀ p1 p2 q1 q2 : ℝ, 0 < p1 → 0 < p2 → 0 < q1 → 0 < q2 →
          w1 * dotProduct v1 (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
            diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec v1) +
          w2 * dotProduct v2 (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
            diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec v2) ≤ 0 := by
        intro p1 p2 q1 q2 _hp1 _hp2 hq1 hq2
        rw [hquad_eq p1 p2 q1 q2 v1, hquad_eq p1 p2 q1 q2 v2]
        have hv1_0 : v1 0 = 1 := rfl
        have hv1_1 : v1 1 = -sgn := rfl
        have hv1_2 : v1 2 = -s := rfl
        have hv1_3 : v1 3 = sgn * s := rfl
        have hv2_0 : v2 0 = 1 := rfl
        have hv2_1 : v2 1 = sgn := rfl
        have hv2_2 : v2 2 = s := rfl
        have hv2_3 : v2 3 = sgn * s := rfl
        rw [hv1_0, hv1_1, hv1_2, hv1_3, hv2_0, hv2_1, hv2_2, hv2_3]
        have hfarkas :
            w1 * (2 * a * (p1 * 1 ^ 2 + p2 * (-sgn) ^ 2) +
            2 * alpha * (q1 * (-s) ^ 2 + q2 * (sgn * s) ^ 2) +
            2 * (p1 - d * q1) * 1 * (-s) + 2 * (p2 - d * q2) * (-sgn) * (sgn * s) -
            2 * c * (q1 * (-sgn) * (-s) + q2 * 1 * (sgn * s))) +
            w2 * (2 * a * (p1 * 1 ^ 2 + p2 * sgn ^ 2) +
            2 * alpha * (q1 * s ^ 2 + q2 * (sgn * s) ^ 2) +
            2 * (p1 - d * q1) * 1 * s + 2 * (p2 - d * q2) * sgn * (sgn * s) -
            2 * c * (q1 * sgn * s + q2 * 1 * (sgn * s))) =
            -(q1 + q2) * |c| * (|c| ^ 2 - 4 * a * alpha * d) / alpha := by
          have hstep :
              w1 * (2 * a * (p1 * 1 ^ 2 + p2 * (-sgn) ^ 2) +
              2 * alpha * (q1 * (-s) ^ 2 + q2 * (sgn * s) ^ 2) +
              2 * (p1 - d * q1) * 1 * (-s) + 2 * (p2 - d * q2) * (-sgn) * (sgn * s) -
              2 * c * (q1 * (-sgn) * (-s) + q2 * 1 * (sgn * s))) +
              w2 * (2 * a * (p1 * 1 ^ 2 + p2 * sgn ^ 2) +
              2 * alpha * (q1 * s ^ 2 + q2 * (sgn * s) ^ 2) +
              2 * (p1 - d * q1) * 1 * s + 2 * (p2 - d * q2) * sgn * (sgn * s) -
              2 * c * (q1 * sgn * s + q2 * 1 * (sgn * s))) =
              2 * (p1 + p2 * sgn ^ 2) * (w1 * (a - s) + w2 * (a + s)) +
              2 * (q1 + q2 * sgn ^ 2) * s * (w1 * (alpha * s + d) + w2 * (alpha * s - d)) -
              2 * (q1 + q2) * s * (w1 + w2) * (sgn * c) := by ring
          rw [hstep, hsgn_sq, hsgn_c]
          dsimp only [w1, w2, s]
          field_simp [hal.ne']
          ring
        rw [hfarkas, sq_abs]
        have hrew : -(q1 + q2) * |c| * (c ^ 2 - 4 * a * alpha * d) / alpha =
            -((q1 + q2) * |c| * (c ^ 2 - 4 * a * alpha * d) / alpha) := by ring
        have hnn : 0 ≤ (q1 + q2) * |c| * (c ^ 2 - 4 * a * alpha * d) / alpha :=
          div_nonneg (mul_nonneg (mul_nonneg (by linarith) hcabs_pos.le) (by linarith)) hal.le
        linarith
      refine ⟨⟨w1, w2, v1, v2, hw1, hw2, hlinind, hdual_nonpos⟩, ?_⟩
      intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 hall
      have hv1_ne : v1 ≠ 0 := by
        intro h0
        have h := congrFun h0 0
        simp [v1] at h
      have hv2_ne : v2 ≠ 0 := by
        intro h0
        have h := congrFun h0 0
        simp [v2] at h
      have hpos1 := hall v1 hv1_ne
      have hpos2 := hall v2 hv2_ne
      have hcomb_pos := add_pos (mul_pos hw1 hpos1) (mul_pos hw2 hpos2)
      have hcomb_le := hdual_nonpos p1 p2 q1 q2 hp1 hp2 hq1 hq2
      linarith
    have hdiag_iff :
        (∃ p1 p2 q1 q2 : ℝ, 0 < p1 ∧ 0 < p2 ∧ 0 < q1 ∧ 0 < q2 ∧
          ∀ x : Fin 4 → ℝ, x ≠ 0 →
            0 < dotProduct x (((rotatedSpdOp4 a alpha d c)ᵀ * diagMetric4 p1 p2 q1 q2 +
              diagMetric4 p1 p2 q1 q2 * rotatedSpdOp4 a alpha d c).mulVec x)) ↔
        c ^ 2 < 4 * a * alpha * d := by
      constructor
      · rintro ⟨p1, p2, q1, q2, hp1, hp2, hq1, hq2, hall⟩
        by_contra hnot
        exact (hdiag_nec (le_of_not_gt hnot)).2 p1 p2 q1 q2 hp1 hp2 hq1 hq2 hall
      · intro hlt
        exact ⟨d, d, 1, 1, hd_pos, hd_pos, one_pos, one_pos, hdiag_suff hlt⟩
    exact ⟨hquad_eq, rotated_spd_dense_rescue a alpha d c ha hal hcd, hdiag_iff, hdiag_suff, hdiag_nec⟩

/-! ## Section 3: & (Noncommuting KYP Minimax & Commutator Breakdown) -/

private lemma kyp_channel_iSup_strict_convex
    (alpha kappa : ℝ) (hkp : 0 < kappa) (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1)
    {ι : Type} [Nonempty ι] (az bz : ι → ℝ) (m : ℝ) (hm_pos : 0 < m)
    (hAm : ∀ v : ι, 0 ≤ az v + (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz v)
    (hAp : ∀ v : ι, 0 ≤ az v + (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz v)
    (hsum : ∀ v : ι, m ≤
      (az v + (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz v) +
      (az v + (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz v))
    (hbdd : ∃ M : ℝ, ∀ v : ι,
      az v + (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz v ≤ M ∧
      az v + (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz v ≤ M)
    (c1 c2 theta : ℝ)
    (hc1 : 2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) < c1)
    (h12 : c1 < c2)
    (hc2 : c2 < 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1))
    (ht0 : 0 < theta) (ht1 : theta < 1) :
    (⨆ v : ι, (az v + ((1 - theta) * c1 + theta * c2) * bz v) /
      (kappa ^ 2 * (4 * alpha * ((1 - theta) * c1 + theta * c2) - 1) -
        ((1 - theta) * c1 + theta * c2) ^ 2)) <
    (1 - theta) * (⨆ v : ι, (az v + c1 * bz v) / (kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2)) +
    theta * (⨆ v : ι, (az v + c2 * bz v) / (kappa ^ 2 * (4 * alpha * c2 - 1) - c2 ^ 2)) := by
  have hsq : Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 = 4 * alpha ^ 2 * kappa ^ 2 - 1 :=
    Real.sq_sqrt hmu.le
  have hsq_pos : 0 < Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) := Real.sqrt_pos.mpr hmu
  set cm := 2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
  set cp := 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
  have hL_eq : cp - cm = 2 * kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) := by
    dsimp only [cm, cp]; ring
  have hL_pos : 0 < cp - cm := by rw [hL_eq]; positivity
  have hDelta : ∀ c : ℝ, kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 = (c - cm) * (cp - c) := by
    intro c
    dsimp only [cm, cp]
    nlinarith [hsq]
  have hpf : ∀ a0 b0 c : ℝ, cm < c → c < cp →
      (a0 + c * b0) / (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) =
      ((a0 + cm * b0) / (cp - cm)) / (c - cm) + ((a0 + cp * b0) / (cp - cm)) / (cp - c) := by
    intro a0 b0 c hlo hhi
    rw [hDelta c]
    have h1 : c - cm ≠ 0 := by linarith
    have h2 : cp - c ≠ 0 := by linarith
    have h3 : cp - cm ≠ 0 := hL_pos.ne'
    field_simp [h1, h2, h3]
    ring
  set ct := (1 - theta) * c1 + theta * c2
  have hct_lo : cm < ct := by nlinarith
  have hct_hi : ct < cp := by nlinarith
  rcases hbdd with ⟨M, hM⟩
  have hbdd_at : ∀ c : ℝ, cm < c → c < cp →
      BddAbove (Set.range (fun v : ι => (az v + c * bz v) / (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2))) := by
    intro c hlo hhi
    refine ⟨M / (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2), ?_⟩
    rintro y ⟨v, rfl⟩
    have hDc : 0 < kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 := by
      rw [hDelta c]; exact mul_pos (by linarith) (by linarith)
    have hconv_id : az v + c * bz v =
        ((cp - c) / (cp - cm)) * (az v + cm * bz v) +
        ((c - cm) / (cp - cm)) * (az v + cp * bz v) := by
      have hLne : cp - cm ≠ 0 := hL_pos.ne'
      field_simp [hLne]
      ring
    have hle_M : az v + c * bz v ≤ M := by
      rw [hconv_id]
      have h1 : 0 ≤ (cp - c) / (cp - cm) := div_nonneg (by linarith) hL_pos.le
      have h2 : 0 ≤ (c - cm) / (cp - cm) := div_nonneg (by linarith) hL_pos.le
      have hsum_w : (cp - c) / (cp - cm) + (c - cm) / (cp - cm) = 1 := by
        have hLne : cp - cm ≠ 0 := hL_pos.ne'
        field_simp [hLne]
        ring
      have hM1 := mul_le_mul_of_nonneg_left (hM v).1 h1
      have hM2 := mul_le_mul_of_nonneg_left (hM v).2 h2
      calc
        (cp - c) / (cp - cm) * (az v + cm * bz v) + (c - cm) / (cp - cm) * (az v + cp * bz v)
            ≤ (cp - c) / (cp - cm) * M + (c - cm) / (cp - cm) * M := by linarith
        _ = ((cp - c) / (cp - cm) + (c - cm) / (cp - cm)) * M := by ring
        _ = M := by rw [hsum_w, one_mul]
    exact div_le_div_of_nonneg_right hle_M hDc.le
  have hbdd1 := hbdd_at c1 hc1 (lt_trans h12 hc2)
  have hbdd2 := hbdd_at c2 (lt_trans hc1 h12) hc2
  have hinv_gap : ∀ u w : ℝ, 0 < u → 0 < w →
      (1 - theta) * (1 / u) + theta * (1 / w) - 1 / ((1 - theta) * u + theta * w) =
      theta * (1 - theta) * (u - w) ^ 2 / (u * w * ((1 - theta) * u + theta * w)) := by
    intro u w hu hw
    have hcomb : 0 < (1 - theta) * u + theta * w := by nlinarith
    field_simp [hu.ne', hw.ne', hcomb.ne']
    ring
  set g1 : ℝ := theta * (1 - theta) * ((c1 - cm) - (c2 - cm)) ^ 2 /
    ((c1 - cm) * (c2 - cm) * ((1 - theta) * (c1 - cm) + theta * (c2 - cm)))
  set g2 : ℝ := theta * (1 - theta) * ((cp - c1) - (cp - c2)) ^ 2 /
    ((cp - c1) * (cp - c2) * ((1 - theta) * (cp - c1) + theta * (cp - c2)))
  have hg1_pos : 0 < g1 := by
    dsimp only [g1]
    have hsub : (c1 - cm) - (c2 - cm) ≠ 0 := by linarith
    have hcomb : 0 < (1 - theta) * (c1 - cm) + theta * (c2 - cm) := by nlinarith
    exact div_pos (mul_pos (mul_pos ht0 (by linarith)) (sq_pos_of_ne_zero hsub))
      (mul_pos (mul_pos (by linarith) (by linarith)) hcomb)
  have hg2_pos : 0 < g2 := by
    dsimp only [g2]
    have hsub : (cp - c1) - (cp - c2) ≠ 0 := by linarith
    have hcomb : 0 < (1 - theta) * (cp - c1) + theta * (cp - c2) := by nlinarith
    exact div_pos (mul_pos (mul_pos ht0 (by linarith)) (sq_pos_of_ne_zero hsub))
      (mul_pos (mul_pos (by linarith) (by linarith)) hcomb)
  set g_min : ℝ := min g1 g2
  have hgmin_pos : 0 < g_min := lt_min hg1_pos hg2_pos
  set margin : ℝ := (m / (cp - cm)) * g_min
  have hmargin_pos : 0 < margin := mul_pos (div_pos hm_pos hL_pos) hgmin_pos
  have hpointwise : ∀ v : ι,
      (az v + ct * bz v) / (kappa ^ 2 * (4 * alpha * ct - 1) - ct ^ 2) ≤
      (1 - theta) * (⨆ w : ι, (az w + c1 * bz w) / (kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2)) +
      theta * (⨆ w : ι, (az w + c2 * bz w) / (kappa ^ 2 * (4 * alpha * c2 - 1) - c2 ^ 2)) - margin := by
    intro v
    have hle1 : (az v + c1 * bz v) / (kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2) ≤
        ⨆ w : ι, (az w + c1 * bz w) / (kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2) :=
      le_ciSup hbdd1 v
    have hle2 : (az v + c2 * bz v) / (kappa ^ 2 * (4 * alpha * c2 - 1) - c2 ^ 2) ≤
        ⨆ w : ι, (az w + c2 * bz w) / (kappa ^ 2 * (4 * alpha * c2 - 1) - c2 ^ 2) :=
      le_ciSup hbdd2 v
    have hgap1 := hinv_gap (c1 - cm) (c2 - cm) (by linarith) (by linarith)
    have hgap2 := hinv_gap (cp - c1) (cp - c2) (by linarith) (by linarith)
    have hct_m : ct - cm = (1 - theta) * (c1 - cm) + theta * (c2 - cm) := by dsimp only [ct]; ring
    have hct_p : cp - ct = (1 - theta) * (cp - c1) + theta * (cp - c2) := by dsimp only [ct]; ring
    have hv_diff :
        (1 - theta) * ((az v + c1 * bz v) / (kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2)) +
        theta * ((az v + c2 * bz v) / (kappa ^ 2 * (4 * alpha * c2 - 1) - c2 ^ 2)) -
        (az v + ct * bz v) / (kappa ^ 2 * (4 * alpha * ct - 1) - ct ^ 2) =
        ((az v + cm * bz v) / (cp - cm)) * g1 + ((az v + cp * bz v) / (cp - cm)) * g2 := by
      rw [hpf (az v) (bz v) ct hct_lo hct_hi,
          hpf (az v) (bz v) c1 hc1 (lt_trans h12 hc2),
          hpf (az v) (bz v) c2 (lt_trans hc1 h12) hc2,
          hct_m, hct_p]
      have h1 : (az v + cm * bz v) / (cp - cm) *
          ((1 - theta) * (1 / (c1 - cm)) + theta * (1 / (c2 - cm)) -
            1 / ((1 - theta) * (c1 - cm) + theta * (c2 - cm))) =
          (az v + cm * bz v) / (cp - cm) * g1 := by rw [hgap1]
      have h2 : (az v + cp * bz v) / (cp - cm) *
          ((1 - theta) * (1 / (cp - c1)) + theta * (1 / (cp - c2)) -
            1 / ((1 - theta) * (cp - c1) + theta * (cp - c2))) =
          (az v + cp * bz v) / (cp - cm) * g2 := by rw [hgap2]
      have halg :
          (1 - theta) * ((az v + cm * bz v) / (cp - cm) / (c1 - cm) +
            (az v + cp * bz v) / (cp - cm) / (cp - c1)) +
          theta * ((az v + cm * bz v) / (cp - cm) / (c2 - cm) +
            (az v + cp * bz v) / (cp - cm) / (cp - c2)) -
          ((az v + cm * bz v) / (cp - cm) / ((1 - theta) * (c1 - cm) + theta * (c2 - cm)) +
            (az v + cp * bz v) / (cp - cm) / ((1 - theta) * (cp - c1) + theta * (cp - c2))) =
          (az v + cm * bz v) / (cp - cm) *
            ((1 - theta) * (1 / (c1 - cm)) + theta * (1 / (c2 - cm)) -
              1 / ((1 - theta) * (c1 - cm) + theta * (c2 - cm))) +
          (az v + cp * bz v) / (cp - cm) *
            ((1 - theta) * (1 / (cp - c1)) + theta * (1 / (cp - c2)) -
              1 / ((1 - theta) * (cp - c1) + theta * (cp - c2))) := by ring
      rw [halg, h1, h2]
    have hAm_div : 0 ≤ (az v + cm * bz v) / (cp - cm) := div_nonneg (hAm v) hL_pos.le
    have hAp_div : 0 ≤ (az v + cp * bz v) / (cp - cm) := div_nonneg (hAp v) hL_pos.le
    have hge_margin : margin ≤ ((az v + cm * bz v) / (cp - cm)) * g1 +
        ((az v + cp * bz v) / (cp - cm)) * g2 := by
      have hge1 : ((az v + cm * bz v) / (cp - cm)) * g_min ≤
          ((az v + cm * bz v) / (cp - cm)) * g1 :=
        mul_le_mul_of_nonneg_left (min_le_left g1 g2) hAm_div
      have hge2 : ((az v + cp * bz v) / (cp - cm)) * g_min ≤
          ((az v + cp * bz v) / (cp - cm)) * g2 :=
        mul_le_mul_of_nonneg_left (min_le_right g1 g2) hAp_div
      have hsum_div : m / (cp - cm) ≤
          (az v + cm * bz v) / (cp - cm) + (az v + cp * bz v) / (cp - cm) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (hsum v) hL_pos.le
      have hmul := mul_le_mul_of_nonneg_right hsum_div hgmin_pos.le
      dsimp only [margin]
      linarith
    have hsup1 := mul_le_mul_of_nonneg_left hle1 (by linarith : 0 ≤ 1 - theta)
    have hsup2 := mul_le_mul_of_nonneg_left hle2 ht0.le
    linarith
  have hle_sup := ciSup_le hpointwise
  linarith

/-- Unit circle `S^1 = {v ∈ ℝ^2 | v_1^2 + v_2^2 = 1}` for the concrete `2 x 2` KYP minimax witness. -/
abbrev UnitCircle2 : Type := {v : ℝ × ℝ // v.1 ^ 2 + v.2 ^ 2 = 1}

/-- Concrete `2 x 2` primal channel matrix `E_p = [[1, 1/2], [0, 0]]`. -/
noncomputable def kypWitness2Ep : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1 / 2; 0, 0]

/-- Concrete `2 x 2` dual channel matrix `E_d = [[0, -1/2], [1, 0]]`. -/
noncomputable def kypWitness2Ed : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1 / 2; 1, 0]

/-- Concrete `2 x 2` channel matrix `A = E_p^T E_p - E_d^T E_d` derived from `kypWitness2Ep`
and `kypWitness2Ed`. -/
noncomputable def kypWitness2A : Matrix (Fin 2) (Fin 2) ℝ :=
  kypWitness2Epᵀ * kypWitness2Ep - kypWitness2Edᵀ * kypWitness2Ed

/-- Concrete `2 x 2` channel matrix `B = E_p^T E_d + E_d^T E_p + 4 E_d^T E_d` derived from
`kypWitness2Ep` and `kypWitness2Ed`. -/
noncomputable def kypWitness2B : Matrix (Fin 2) (Fin 2) ℝ :=
  kypWitness2Epᵀ * kypWitness2Ed + kypWitness2Edᵀ * kypWitness2Ep +
    (4 : ℝ) • (kypWitness2Edᵀ * kypWitness2Ed)

/-- Concrete `2 x 2` quadratic form `v^T A v` on `S^1`, derived directly from `kypWitness2A`. -/
noncomputable def kypWitness2Aq (v : UnitCircle2) : ℝ :=
  dotProduct ![v.1.1, v.1.2] (kypWitness2A.mulVec ![v.1.1, v.1.2])

/-- Concrete `2 x 2` quadratic form `v^T B v` on `S^1`, derived directly from `kypWitness2B`. -/
noncomputable def kypWitness2Bq (v : UnitCircle2) : ℝ :=
  dotProduct ![v.1.1, v.1.2] (kypWitness2B.mulVec ![v.1.1, v.1.2])

/-- Unit-parameter (`alpha = kappa = 1`) KYP denominator `Δ_1(c) = 4 c - 1 - c^2`. -/
def kypWitness2Delta (c : ℝ) : ℝ := (1 : ℝ) ^ 2 * (4 * 1 * c - 1) - c ^ 2

/-- Concrete `2 x 2` matrix-channel minimax objective `M_E(c) = ⨆ ‖v‖=1, v^T (A + c B) v / Δ_1(c)`. -/
noncomputable def kypWitness2Obj (c : ℝ) : ℝ :=
  ⨆ v : UnitCircle2, (kypWitness2Aq v + c * kypWitness2Bq v) / kypWitness2Delta c

private lemma kyp_witness2_properties :
    kypWitness2Obj 1 = 2 ∧
    (∀ c : ℝ, 2 - Real.sqrt 3 < c → c < 2 + Real.sqrt 3 → 2 ≤ kypWitness2Obj c) ∧
    (∀ c1 c2 theta : ℝ, 2 - Real.sqrt 3 < c1 → c1 < c2 → c2 < 2 + Real.sqrt 3 →
      0 < theta → theta < 1 →
      kypWitness2Obj ((1 - theta) * c1 + theta * c2) <
        (1 - theta) * kypWitness2Obj c1 + theta * kypWitness2Obj c2) := by
  let e1 : UnitCircle2 := ⟨(1, 0), by norm_num⟩
  haveI : Nonempty UnitCircle2 := ⟨e1⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_gt1 : 1 < Real.sqrt 3 := by nlinarith [hsq3, hsq3_pos]
  have hsq3_lt2 : Real.sqrt 3 < 2 := by nlinarith [hsq3, hsq3_pos]
  have hD1_fac : ∀ c : ℝ, kypWitness2Delta c = (c - (2 - Real.sqrt 3)) * ((2 + Real.sqrt 3) - c) := by
    intro c
    unfold kypWitness2Delta
    nlinarith [hsq3]
  have hD1_pos : ∀ c : ℝ, 2 - Real.sqrt 3 < c → c < 2 + Real.sqrt 3 → 0 < kypWitness2Delta c := by
    intro c hlo hhi
    rw [hD1_fac c]
    exact mul_pos (by linarith) (by linarith)
  have hform : ∀ v : UnitCircle2, ∀ c : ℝ,
      kypWitness2Aq v + c * kypWitness2Bq v =
        4 * c * v.1.1 ^ 2 + (1 - c) * v.1.1 * v.1.2 + (c / 2) * v.1.2 ^ 2 := by
    intro v c
    simp [kypWitness2Aq, kypWitness2Bq, kypWitness2A, kypWitness2B, kypWitness2Ep, kypWitness2Ed,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  have hquad_pos : ∀ v : UnitCircle2, ∀ c : ℝ, 0 < c → 0 ≤ 7 * c ^ 2 + 2 * c - 1 →
      0 ≤ kypWitness2Aq v + c * kypWitness2Bq v := by
    intro v c hc hdisc
    rw [hform v c]
    have hcomp : 4 * c * v.1.1 ^ 2 + (1 - c) * v.1.1 * v.1.2 + (c / 2) * v.1.2 ^ 2 =
        4 * c * (v.1.1 + ((1 - c) / (8 * c)) * v.1.2) ^ 2 +
        ((7 * c ^ 2 + 2 * c - 1) / (16 * c)) * v.1.2 ^ 2 := by
      field_simp [hc.ne']
      ring
    rw [hcomp]
    have ht1 : 0 ≤ 4 * c * (v.1.1 + ((1 - c) / (8 * c)) * v.1.2) ^ 2 := by positivity
    have ht2 : 0 ≤ ((7 * c ^ 2 + 2 * c - 1) / (16 * c)) * v.1.2 ^ 2 :=
      mul_nonneg (div_nonneg hdisc (by positivity)) (sq_nonneg _)
    linarith
  have hle20_all : ∀ v : UnitCircle2, ∀ c : ℝ, 0 < c → c < 4 →
      kypWitness2Aq v + c * kypWitness2Bq v ≤ 20 := by
    intro v c hc_lo hc_hi
    rw [hform v c]
    have hv1 : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 := v.2
    have hcross : |v.1.1 * v.1.2| ≤ 1 := by
      have : 2 * |v.1.1 * v.1.2| ≤ v.1.1 ^ 2 + v.1.2 ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v.1.1| - |v.1.2|), sq_abs v.1.1, sq_abs v.1.2]
      linarith
    have hprod_le : (1 - c) * v.1.1 * v.1.2 ≤ 3 := by
      have h1 : (1 - c) * v.1.1 * v.1.2 ≤ |(1 - c) * (v.1.1 * v.1.2)| := by
        calc
          (1 - c) * v.1.1 * v.1.2 = (1 - c) * (v.1.1 * v.1.2) := by ring
          _ ≤ |(1 - c) * (v.1.1 * v.1.2)| := le_abs_self _
      rw [abs_mul] at h1
      have h2 : |1 - c| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (v.1.1 * v.1.2), abs_nonneg (1 - c)]
    nlinarith [sq_nonneg v.1.1, sq_nonneg v.1.2]
  have hAm2 : ∀ v : UnitCircle2, 0 ≤ kypWitness2Aq v + (2 - Real.sqrt 3) * kypWitness2Bq v := by
    intro v
    apply hquad_pos v (2 - Real.sqrt 3) (by linarith)
    have h30 : 30 * Real.sqrt 3 < 52 := by
      have hsq30 : (30 * Real.sqrt 3) ^ 2 = 2700 := by nlinarith [hsq3]
      nlinarith [hsq3_pos]
    nlinarith [hsq3]
  have hAp2 : ∀ v : UnitCircle2, 0 ≤ kypWitness2Aq v + (2 + Real.sqrt 3) * kypWitness2Bq v := by
    intro v
    apply hquad_pos v (2 + Real.sqrt 3) (by linarith)
    nlinarith [hsq3, hsq3_pos]
  have hsum2 : ∀ v : UnitCircle2,
      1 ≤ (kypWitness2Aq v + (2 - Real.sqrt 3) * kypWitness2Bq v) +
        (kypWitness2Aq v + (2 + Real.sqrt 3) * kypWitness2Bq v) := by
    intro v
    rw [hform v (2 - Real.sqrt 3), hform v (2 + Real.sqrt 3)]
    have hv1 : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 := v.2
    nlinarith [sq_nonneg (v.1.2 - v.1.1), sq_nonneg v.1.1]
  have hbdd2 : ∀ c : ℝ, 2 - Real.sqrt 3 < c → c < 2 + Real.sqrt 3 →
      BddAbove (Set.range (fun v : UnitCircle2 =>
        (kypWitness2Aq v + c * kypWitness2Bq v) / kypWitness2Delta c)) := by
    intro c hlo hhi
    have hDc := hD1_pos c hlo hhi
    refine ⟨20 / kypWitness2Delta c, ?_⟩
    rintro y ⟨v, rfl⟩
    exact div_le_div_of_nonneg_right (hle20_all v c (by linarith) (by linarith)) hDc.le
  refine ⟨?_, ?_, ?_⟩
  · unfold kypWitness2Obj
    apply le_antisymm
    · refine ciSup_le (fun v => ?_)
      have hv1 : v.1.1 ^ 2 + v.1.2 ^ 2 = 1 := v.2
      have hnum : kypWitness2Aq v + 1 * kypWitness2Bq v ≤ 4 := by
        rw [hform v 1]
        nlinarith [sq_nonneg v.1.2]
      have hD1 : kypWitness2Delta 1 = 2 := by unfold kypWitness2Delta; norm_num
      rw [hD1]
      linarith
    · have hle : (kypWitness2Aq e1 + 1 * kypWitness2Bq e1) / kypWitness2Delta 1 ≤
          ⨆ v : UnitCircle2, (kypWitness2Aq v + 1 * kypWitness2Bq v) / kypWitness2Delta 1 :=
        le_ciSup (hbdd2 1 (by linarith) (by linarith)) e1
      have he1_val : (kypWitness2Aq e1 + 1 * kypWitness2Bq e1) / kypWitness2Delta 1 = 2 := by
        rw [hform e1 1]
        unfold kypWitness2Delta
        dsimp only [e1]
        norm_num
      linarith
  · intro c hlo hhi
    unfold kypWitness2Obj
    have hDc := hD1_pos c hlo hhi
    have hle : (kypWitness2Aq e1 + c * kypWitness2Bq e1) / kypWitness2Delta c ≤
        ⨆ v : UnitCircle2, (kypWitness2Aq v + c * kypWitness2Bq v) / kypWitness2Delta c :=
      le_ciSup (hbdd2 c hlo hhi) e1
    have he1_ge : 2 ≤ (kypWitness2Aq e1 + c * kypWitness2Bq e1) / kypWitness2Delta c := by
      rw [le_div_iff₀ hDc, hform e1 c]
      unfold kypWitness2Delta
      dsimp only [e1]
      nlinarith [sq_nonneg (c - 1)]
    linarith
  · intro c1 c2 theta hc1 h12 hc2 ht0 ht1
    unfold kypWitness2Obj kypWitness2Delta
    have hcm_eq : (2 * (1 : ℝ) * 1 ^ 2 - 1 * Real.sqrt (4 * 1 ^ 2 * 1 ^ 2 - 1)) = 2 - Real.sqrt 3 := by
      norm_num
    have hcp_eq : (2 * (1 : ℝ) * 1 ^ 2 + 1 * Real.sqrt (4 * 1 ^ 2 * 1 ^ 2 - 1)) = 2 + Real.sqrt 3 := by
      norm_num
    exact kyp_channel_iSup_strict_convex 1 1 one_pos (by norm_num) kypWitness2Aq kypWitness2Bq 1 one_pos
      (fun v => by rw [hcm_eq]; exact hAm2 v)
      (fun v => by rw [hcp_eq]; exact hAp2 v)
      (fun v => by rw [hcm_eq, hcp_eq]; exact hsum2 v)
      ⟨20, fun v => ⟨by rw [hcm_eq]; exact hle20_all v _ (by linarith) (by linarith),
                     by rw [hcp_eq]; exact hle20_all v _ (by linarith) (by linarith)⟩⟩
      c1 c2 theta (by rw [hcm_eq]; exact hc1) h12 (by rw [hcp_eq]; exact hc2) ht0 ht1

/-- Skew-coupled uniformly accretive `2 x 2` dissipation operator `D_ω = α I + ω [[0, -1], [1, 0]]`
. -/
def kypSkewD (alpha omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![alpha, -omega; omega, alpha]

/-- Diagonal operator weight `C = diag(c1, c2)` for weighted KYP lifting. -/
def kypWeightC (c1 c2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c1, 0; 0, c2]

/-- Top-left `2 x 2` block `K_11(C) = 2 (D_ω^T C + C D_ω) - I_2` of the operator-weighted KYP
dissipation matrix `K_D(C) = [[K_11(C), -C], [-C, kappa^2 I_2]]`. -/
def kypWeightedTop (alpha c1 c2 omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • ((kypSkewD alpha omega)ᵀ * kypWeightC c1 c2 + kypWeightC c1 c2 * kypSkewD alpha omega) -
    (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Exact `2 x 2` Schur complement `S_D(C) = K_11(C) - kappa^{-2} C^2` obtained by eliminating the
bottom-right `kappa^2 I_2` block of `K_D(C)`. -/
noncomputable def kypWeightedSchur (alpha kappa c1 c2 omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  kypWeightedTop alpha c1 c2 omega - (1 / kappa ^ 2) • (kypWeightC c1 c2 * kypWeightC c1 c2)

private lemma kyp_rank1_lower_and_gram_soundness
    (alpha kappa : ℝ) (hkp : 0 < kappa) (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1) :
    let cm := 2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    let cp := 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    let Delta := fun c : ℝ => kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2
    (∀ az bz t_lo : ℝ, 0 < t_lo → 0 ≤ az + cm * bz → 0 ≤ az + cp * bz →
      let cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
      (Delta cv ≤ 0 ∨
        (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
      ∀ c : ℝ, cm < c → c < cp → t_lo * Delta c ≤ az + c * bz) ∧
    (∀ np nd ip : ℝ, 0 ≤ np → 0 ≤ nd → ip ^ 2 ≤ np * nd →
      let az := kappa ^ 2 * np - nd
      let bz := 2 * ip + 4 * alpha * nd
      (∀ cb : ℝ, Delta cb = 0 → 0 ≤ az + cb * bz) ∧
      (∀ t_lo : ℝ, 0 < t_lo →
        let cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
        (Delta cv ≤ 0 ∨
          (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
        ∀ c : ℝ, cm < c → c < cp → t_lo * Delta c ≤ az + c * bz)) := by
  dsimp only
  have hsq : Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 = 4 * alpha ^ 2 * kappa ^ 2 - 1 :=
    Real.sq_sqrt hmu.le
  have hDelta : ∀ c : ℝ, kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 =
      (c - (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1))) *
      ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - c) := by
    intro c
    nlinarith [hsq]
  have hrank1_abs : ∀ az bz t_lo : ℝ, 0 < t_lo →
      0 ≤ az + (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz →
      0 ≤ az + (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz →
      ((kappa ^ 2 * (4 * alpha * ((4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)) - 1) -
          ((4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)) ^ 2 ≤ 0) ∨
        (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
      ∀ c : ℝ,
        2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) < c →
        c < 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) →
        t_lo * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) ≤ az + c * bz := by
    intro az bz t_lo ht_pos hAm hAp hcond c hlo hhi
    set cm := 2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    set cp := 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    set cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
    have hq_quad : ∀ x : ℝ,
        az + x * bz - t_lo * (kappa ^ 2 * (4 * alpha * x - 1) - x ^ 2) =
        t_lo * (x - cv) ^ 2 +
        (4 * t_lo * (az + kappa ^ 2 * t_lo) - (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2) / (4 * t_lo) := by
      intro x
      dsimp only [cv]
      field_simp [ht_pos.ne']
      ring
    rcases hcond with hcv_out | hdisc
    · rw [hDelta cv] at hcv_out
      have hcv_cases : cv ≤ cm ∨ cp ≤ cv := by
        by_contra hnot
        have h1 : cm < cv := lt_of_not_ge (fun h => hnot (Or.inl h))
        have h2 : cv < cp := lt_of_not_ge (fun h => hnot (Or.inr h))
        have hpos : 0 < (cv - cm) * (cp - cv) := mul_pos (by linarith) (by linarith)
        linarith
      have hq_cm : az + cm * bz - t_lo * (kappa ^ 2 * (4 * alpha * cm - 1) - cm ^ 2) = az + cm * bz := by
        rw [hDelta cm]; ring
      have hq_cp : az + cp * bz - t_lo * (kappa ^ 2 * (4 * alpha * cp - 1) - cp ^ 2) = az + cp * bz := by
        rw [hDelta cp]; ring
      rcases hcv_cases with hle_cm | hge_cp
      · have hdiff : (az + c * bz - t_lo * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2)) -
            (az + cm * bz - t_lo * (kappa ^ 2 * (4 * alpha * cm - 1) - cm ^ 2)) =
            t_lo * ((c - cv) ^ 2 - (cm - cv) ^ 2) := by
          rw [hq_quad c, hq_quad cm]; ring
        have hsq_ge : (cm - cv) ^ 2 ≤ (c - cv) ^ 2 := by nlinarith
        rw [hq_cm] at hdiff
        nlinarith
      · have hdiff : (az + c * bz - t_lo * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2)) -
            (az + cp * bz - t_lo * (kappa ^ 2 * (4 * alpha * cp - 1) - cp ^ 2)) =
            t_lo * ((c - cv) ^ 2 - (cp - cv) ^ 2) := by
          rw [hq_quad c, hq_quad cp]; ring
        have hsq_ge : (cp - cv) ^ 2 ≤ (c - cv) ^ 2 := by nlinarith
        rw [hq_cp] at hdiff
        nlinarith
    · have hq := hq_quad c
      have h1 : 0 ≤ t_lo * (c - cv) ^ 2 := by positivity
      have h2 : 0 ≤ (4 * t_lo * (az + kappa ^ 2 * t_lo) - (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2) / (4 * t_lo) :=
        div_nonneg (by linarith) (by positivity)
      linarith
  refine ⟨hrank1_abs, ?_⟩
  intro np nd ip hnp hnd hcs
  have hgram_end : ∀ cb : ℝ, kappa ^ 2 * (4 * alpha * cb - 1) - cb ^ 2 = 0 →
      0 ≤ (kappa ^ 2 * np - nd) + cb * (2 * ip + 4 * alpha * nd) := by
    intro cb hcb
    have hkp2_pos : 0 < kappa ^ 2 := by positivity
    have hmul_id : kappa ^ 2 * ((kappa ^ 2 * np - nd) + cb * (2 * ip + 4 * alpha * nd)) =
        kappa ^ 4 * np + 2 * kappa ^ 2 * cb * ip + cb ^ 2 * nd := by
      have h4a : kappa ^ 2 * (4 * alpha * cb - 1) = cb ^ 2 := by linarith
      calc
        kappa ^ 2 * ((kappa ^ 2 * np - nd) + cb * (2 * ip + 4 * alpha * nd))
            = kappa ^ 4 * np + 2 * kappa ^ 2 * cb * ip + kappa ^ 2 * (4 * alpha * cb - 1) * nd := by ring
        _ = kappa ^ 4 * np + 2 * kappa ^ 2 * cb * ip + cb ^ 2 * nd := by rw [h4a]
    have hnn : 0 ≤ kappa ^ 4 * np + 2 * kappa ^ 2 * cb * ip + cb ^ 2 * nd := by
      rcases eq_or_lt_of_le hnp with rfl | hnp_pos
      · have hip0 : ip = 0 := by nlinarith [sq_nonneg ip]
        rw [hip0]
        simp only [mul_zero, zero_add]
        positivity
      · have hfac : np * (kappa ^ 4 * np + 2 * kappa ^ 2 * cb * ip + cb ^ 2 * nd) =
            (kappa ^ 2 * np + cb * ip) ^ 2 + cb ^ 2 * (np * nd - ip ^ 2) := by ring
        have hprod_nn : 0 ≤ np * (kappa ^ 4 * np + 2 * kappa ^ 2 * cb * ip + cb ^ 2 * nd) := by
          rw [hfac]
          exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
        exact nonneg_of_mul_nonneg_right hprod_nn hnp_pos
    have hmul_nn : 0 ≤ kappa ^ 2 * ((kappa ^ 2 * np - nd) + cb * (2 * ip + 4 * alpha * nd)) := by
      rw [hmul_id]; exact hnn
    exact nonneg_of_mul_nonneg_right hmul_nn hkp2_pos
  refine ⟨hgram_end, ?_⟩
  intro t_lo ht_pos hcond c hlo hhi
  have hcm0 : kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - 1) -
      (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) ^ 2 = 0 := by
    rw [hDelta]; ring
  have hcp0 : kappa ^ 2 * (4 * alpha * (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - 1) -
      (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) ^ 2 = 0 := by
    rw [hDelta]; ring
  exact hrank1_abs (kappa ^ 2 * np - nd) (2 * ip + 4 * alpha * nd) t_lo ht_pos
    (hgram_end _ hcm0) (hgram_end _ hcp0) hcond c hlo hhi

private lemma dotProduct_cauchy_schwarz {k : ℕ} (x y : Fin k → ℝ) :
    (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
  have hxx_nn : 0 ≤ dotProduct x x :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have hyy_nn : 0 ≤ dotProduct y y :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))
  have hquad : ∀ t : ℝ, 0 ≤ dotProduct x x + 2 * t * dotProduct x y + t ^ 2 * dotProduct y y := by
    intro t
    have hnn : 0 ≤ dotProduct (x + t • y) (x + t • y) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg ((x + t • y) i))
    have hexp : dotProduct (x + t • y) (x + t • y) =
        dotProduct x x + 2 * t * dotProduct x y + t ^ 2 * dotProduct y y := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin k, (x i + t * y i) * (x i + t * y i)
            = ∑ i : Fin k, (x i * x i + (2 * t * (x i * y i) + t ^ 2 * (y i * y i))) := by
              refine Finset.sum_congr rfl (fun i _ => ?_); ring
        _ = (∑ i : Fin k, x i * x i) +
            ((∑ i : Fin k, 2 * t * (x i * y i)) + ∑ i : Fin k, t ^ 2 * (y i * y i)) := by
              simp only [Finset.sum_add_distrib]
        _ = (∑ i : Fin k, x i * x i) +
            2 * t * (∑ i : Fin k, x i * y i) + t ^ 2 * (∑ i : Fin k, y i * y i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    linarith
  rcases eq_or_lt_of_le hyy_nn with hyy0 | hyy_pos
  · have hxy0 : dotProduct x y = 0 := by
      by_contra hne
      have ht := hquad (-(dotProduct x x + 1) / (2 * dotProduct x y))
      rw [← hyy0, mul_zero, add_zero] at ht
      have hcancel : 2 * (-(dotProduct x x + 1) / (2 * dotProduct x y)) * dotProduct x y =
          -(dotProduct x x + 1) := by
        field_simp [hne]
      linarith
    rw [hxy0, ← hyy0]; norm_num
  · have ht := hquad (-(dotProduct x y) / dotProduct y y)
    have hmul : 0 ≤ dotProduct y y *
        (dotProduct x x + 2 * (-(dotProduct x y) / dotProduct y y) * dotProduct x y +
          (-(dotProduct x y) / dotProduct y y) ^ 2 * dotProduct y y) :=
      mul_nonneg hyy_pos.le ht
    have hsimp : dotProduct y y *
        (dotProduct x x + 2 * (-(dotProduct x y) / dotProduct y y) * dotProduct x y +
          (-(dotProduct x y) / dotProduct y y) ^ 2 * dotProduct y y) =
        dotProduct x x * dotProduct y y - (dotProduct x y) ^ 2 := by
      field_simp [hyy_pos.ne']
      ring
    linarith

private lemma kyp_matrix_channel_rank1_lower_bound
    (alpha kappa : ℝ) (hal : 0 < alpha) (hkp : 0 < kappa)
    (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1)
    {m n : ℕ} (Ep Ed : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (hz : z ≠ 0) (t_lo : ℝ) (ht_pos : 0 < t_lo) :
    let cm := 2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    let cp := 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    let Delta := fun c : ℝ => kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2
    let nz := dotProduct z z
    let np := dotProduct (Ep.mulVec z) (Ep.mulVec z) / nz
    let nd := dotProduct (Ed.mulVec z) (Ed.mulVec z) / nz
    let ip := dotProduct (Ep.mulVec z) (Ed.mulVec z) / nz
    let az := kappa ^ 2 * np - nd
    let bz := 2 * ip + 4 * alpha * nd
    let cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
    (Delta cv ≤ 0 ∨
      (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
    ∀ c : ℝ, cm < c → c < cp →
      t_lo ≤ ⨆ v : {v : Fin n → ℝ // dotProduct v v = 1},
        ((kappa ^ 2 * dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) -
          dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1)) +
         c * (2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) +
          4 * alpha * dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1))) / Delta c := by
  dsimp only
  intro hcond c hlo hhi
  have hnz_pos : 0 < dotProduct z z := by
    have hnn : 0 ≤ dotProduct z z := Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
    rcases eq_or_lt_of_le hnn with heq | hpos
    · exfalso
      apply hz
      ext i
      have hi_le : z i * z i ≤ dotProduct z z :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)
      have hi_sq0 : z i * z i = 0 := le_antisymm (by linarith) (mul_self_nonneg (z i))
      exact mul_self_eq_zero.mp hi_sq0
    · exact hpos
  set nz := dotProduct z z
  set np := dotProduct (Ep.mulVec z) (Ep.mulVec z) / nz
  set nd := dotProduct (Ed.mulVec z) (Ed.mulVec z) / nz
  set ip := dotProduct (Ep.mulVec z) (Ed.mulVec z) / nz
  have hnp_nn : 0 ≤ np := div_nonneg (Finset.sum_nonneg (fun i _ => mul_self_nonneg _)) hnz_pos.le
  have hnd_nn : 0 ≤ nd := div_nonneg (Finset.sum_nonneg (fun i _ => mul_self_nonneg _)) hnz_pos.le
  have hcs_gram : ip ^ 2 ≤ np * nd := by
    dsimp only [ip, np, nd]
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (dotProduct_cauchy_schwarz (Ep.mulVec z) (Ed.mulVec z))
      (sq_nonneg nz)
  have hsound := (kyp_rank1_lower_and_gram_soundness alpha kappa hkp hmu).2 np nd ip
    hnp_nn hnd_nn hcs_gram
  have hmul_le : t_lo * (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) ≤
      (kappa ^ 2 * np - nd) + c * (2 * ip + 4 * alpha * nd) :=
    hsound.2 t_lo ht_pos hcond c hlo hhi
  have hsq : Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 = 4 * alpha ^ 2 * kappa ^ 2 - 1 :=
    Real.sq_sqrt hmu.le
  have hDelta_pos : 0 < kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 := by
    have hfac : kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 =
        (c - (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1))) *
        ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - c) := by
      nlinarith [hsq]
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  have ht_le_u : t_lo ≤ ((kappa ^ 2 * np - nd) + c * (2 * ip + 4 * alpha * nd)) /
      (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) :=
    (le_div_iff₀ hDelta_pos).mpr hmul_le
  set s := (Real.sqrt nz)⁻¹
  have hs_sq : s ^ 2 * nz = 1 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hnz_pos.le]
    field_simp [hnz_pos.ne']
  let u : {v : Fin n → ℝ // dotProduct v v = 1} := ⟨s • z, by
    calc
      dotProduct (s • z) (s • z) = ∑ i : Fin n, (s * z i) * (s * z i) := by
        simp [dotProduct]
      _ = ∑ i : Fin n, s ^ 2 * (z i * z i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_); ring
      _ = s ^ 2 * nz := by rw [← Finset.mul_sum]; rfl
      _ = 1 := hs_sq⟩
  have hscale : ∀ (A B : Matrix (Fin m) (Fin n) ℝ),
      dotProduct (A.mulVec u.1) (B.mulVec u.1) = dotProduct (A.mulVec z) (B.mulVec z) / nz := by
    intro A B
    have hmul_s : ∀ M : Matrix (Fin m) (Fin n) ℝ, M.mulVec (s • z) = s • M.mulVec z :=
      fun M => Matrix.mulVec_smul M s z
    change dotProduct (A.mulVec (s • z)) (B.mulVec (s • z)) = _
    rw [hmul_s A, hmul_s B]
    have h1 : dotProduct (s • A.mulVec z) (s • B.mulVec z) =
        s ^ 2 * dotProduct (A.mulVec z) (B.mulVec z) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
      calc
        ∑ i : Fin m, (s * A.mulVec z i) * (s * B.mulVec z i)
            = ∑ i : Fin m, s ^ 2 * (A.mulVec z i * B.mulVec z i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_); ring
        _ = s ^ 2 * ∑ i : Fin m, A.mulVec z i * B.mulVec z i := by rw [← Finset.mul_sum]
    rw [h1]
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hnz_pos.le, div_eq_inv_mul]
  have hbdd : BddAbove (Set.range (fun v : {v : Fin n → ℝ // dotProduct v v = 1} =>
      ((kappa ^ 2 * dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) -
        dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1)) +
       c * (2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) +
        4 * alpha * dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1))) /
      (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2))) := by
    set Fp : ℝ := ∑ i : Fin m, dotProduct (Ep i) (Ep i)
    set Fd : ℝ := ∑ i : Fin m, dotProduct (Ed i) (Ed i)
    have hmat_le : ∀ (M : Matrix (Fin m) (Fin n) ℝ) (v : {v : Fin n → ℝ // dotProduct v v = 1}),
        dotProduct (M.mulVec v.1) (M.mulVec v.1) ≤ ∑ i : Fin m, dotProduct (M i) (M i) := by
      intro M v
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hcs := dotProduct_cauchy_schwarz (M i) v.1
      rw [v.2, mul_one, sq] at hcs
      exact hcs
    have hc_pos : 0 < c := by
      have hsq_lt : Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) < 2 * alpha * kappa := by
        have hlt2 : Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 < (2 * alpha * kappa) ^ 2 := by
          rw [hsq]; nlinarith
        nlinarith [Real.sqrt_nonneg (4 * alpha ^ 2 * kappa ^ 2 - 1), mul_pos hal hkp]
      nlinarith [hkp]
    refine ⟨(kappa ^ 2 * Fp + c * (Fp + Fd + 4 * alpha * Fd)) /
        (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2), ?_⟩
    rintro y ⟨v, rfl⟩
    refine div_le_div_of_nonneg_right ?_ hDelta_pos.le
    have hpv := hmat_le Ep v
    have hdv := hmat_le Ed v
    have hdv_nn : 0 ≤ dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    have h2ip : 2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) ≤
        dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) + dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1) := by
      have hnn : 0 ≤ dotProduct (Ep.mulVec v.1 - Ed.mulVec v.1) (Ep.mulVec v.1 - Ed.mulVec v.1) :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      have hexp : dotProduct (Ep.mulVec v.1 - Ed.mulVec v.1) (Ep.mulVec v.1 - Ed.mulVec v.1) =
          dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) -
          2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) +
          dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1) := by
        simp only [dotProduct, Pi.sub_apply]
        calc
          ∑ i : Fin m, (Ep.mulVec v.1 i - Ed.mulVec v.1 i) * (Ep.mulVec v.1 i - Ed.mulVec v.1 i)
              = ∑ i : Fin m, (Ep.mulVec v.1 i * Ep.mulVec v.1 i +
                (-(2 * (Ep.mulVec v.1 i * Ed.mulVec v.1 i)) + Ed.mulVec v.1 i * Ed.mulVec v.1 i)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_); ring
          _ = (∑ i : Fin m, Ep.mulVec v.1 i * Ep.mulVec v.1 i) +
              (-(2 * ∑ i : Fin m, Ep.mulVec v.1 i * Ed.mulVec v.1 i) +
                ∑ i : Fin m, Ed.mulVec v.1 i * Ed.mulVec v.1 i) := by
                simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
          _ = _ := by ring
      linarith
    have h1 : kappa ^ 2 * dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) -
        dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1) ≤ kappa ^ 2 * Fp := by
      nlinarith [sq_nonneg kappa]
    have h2 : c * (2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) +
        4 * alpha * dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1)) ≤
        c * (Fp + Fd + 4 * alpha * Fd) := by
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      nlinarith [hal]
    linarith
  have hu_le : ((kappa ^ 2 * dotProduct (Ep.mulVec u.1) (Ep.mulVec u.1) -
        dotProduct (Ed.mulVec u.1) (Ed.mulVec u.1)) +
       c * (2 * dotProduct (Ep.mulVec u.1) (Ed.mulVec u.1) +
        4 * alpha * dotProduct (Ed.mulVec u.1) (Ed.mulVec u.1))) /
      (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) ≤
      ⨆ v : {v : Fin n → ℝ // dotProduct v v = 1},
        ((kappa ^ 2 * dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) -
          dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1)) +
         c * (2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) +
          4 * alpha * dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1))) /
        (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) :=
    le_ciSup hbdd u
  rw [hscale Ep Ep, hscale Ed Ed, hscale Ep Ed] at hu_le
  exact le_trans ht_le_u hu_le

/-- Noncommuting Matrix-Channel KYP Minimax and Skew-Commutator Breakdown:
1. Exact partial-fraction decomposition `(K4)`: for `alpha, kappa > 0`, `μ = 4 alpha^2 kappa^2 - 1 > 0`,
   `c_± = 2 alpha kappa^2 ± kappa √μ`, `L = c_+ - c_-`, and any scalar channel quadratic
   `N(c) = a_z + c b_z`, `Δ(c) = kappa^2 (4 alpha c - 1) - c^2 = (c - c_-)(c_+ - c)` and
   `N(c) / Δ(c) = (N(c_-) / L) / (c - c_-) + (N(c_+) / L) / (c_+ - c)`.
2. Strict convexity on `(c_-, c_+)` of the matrix-channel minimax supremum
   `M(c) = ⨆ v : ι, (a(v) + c b(v)) / Δ(c)` for ANY nonempty bounded channel family `ι` (including
   the unit sphere `S^{n-1}` in finite or infinite dimension) with endpoint nonnegativity
   `a(v) + c_± b(v) ≥ 0` and uniform positivity `a(v) + c_- b(v) + a(v) + c_+ b(v) ≥ m > 0`
   (recovering single-channel strict convexity at `ι = Unit`).
3. Channel-Gram endpoint nonnegativity and unconditional soundness of the root-free rational rank-1
   lower test `(K9)-(K10)`:
   - For ANY channel Gram triple `(n_p, n_d, ip)` (`0 ≤ n_p`, `0 ≤ n_d`, `ip^2 ≤ n_p n_d`, setting
     `a_z = kappa^2 n_p - n_d`, `b_z = 2 ip + 4 alpha n_d`) and ANY root `c_b` with `Δ(c_b) = 0`
     (in particular `c_-` and `c_+`), `0 ≤ a_z + c_b b_z` holds automatically via the squared-norm
     identity `kappa^2 (a_z + c_b b_z) = kappa^4 n_p + 2 kappa^2 c_b ip + c_b^2 n_d ≥ 0`.
   - Hence for any `t_lo > 0` satisfying the root-free rational test
     `Δ(c_v) ≤ 0 ∨ (b_z - 4 alpha kappa^2 t_lo)^2 ≤ 4 t_lo (a_z + kappa^2 t_lo)`,
     `t_lo * Δ(c) ≤ a_z + c b_z` holds for EVERY `c ∈ (c_-, c_+)` without checking endpoint signs
     separately (as well as for any abstract `(a_z, b_z)` whose endpoints are nonnegative).
   - End-to-end matrix-channel minimax lower bound: for ANY dimensions `m, n : ℕ`, ANY channel
     matrices `E_p, E_d : Matrix (Fin m) (Fin n) ℝ`, and ANY nonzero witness `z : Fin n → ℝ`
     whose normalized Gram triple `(‖E_p z‖^2 / ‖z‖^2, ‖E_d z‖^2 / ‖z‖^2, ⟨E_p z, E_d z⟩ / ‖z‖^2)`
     passes the root-free test at `t_lo > 0`, `t_lo` is a certified lower bound on the full
     unit-sphere matrix-channel minimax objective
     `⨆ ‖v‖ = 1, ((kappa^2 ‖E_p v‖^2 - ‖E_d v‖^2) + c (2 ⟨E_p v, E_d v⟩ + 4 alpha ‖E_d v‖^2)) / Δ(c)`
     throughout `(c_-, c_+)`.
4. Exact noncommuting `2 x 2` matrix-channel witness at `alpha = kappa = 1`:
   `E_p = [[1, 1/2], [0, 0]]`, `E_d = [[0, -1/2], [1, 0]]` gives `A = [[0, 1/2], [1/2, 0]]`,
   `B = [[4, -1/2], [-1/2, 1/2]]`, nonzero commutator `(A B - B A)_{01} = -7 / 4 ≠ 0`, exact
   unit-circle minimax value `M_E(1) = 2`, global lower bound `2 ≤ M_E(c)` on `(2 - √3, 2 + √3)`,
   and strict convexity of `M_E(c) = ⨆ ‖v‖=1, v^T (A + c B) v / Δ_1(c)` on `(2 - √3, 2 + √3)`.
5. exact operator-weight skew-commutator breakdown iff: for `Δ(c1) > 0, Δ(c2) > 0`, the
   weighted dissipation Schur complement `K_D(C)` is strictly SPD iff
   `4 kappa^4 (c1 - c2)^2 omega^2 < Δ(c1) Δ(c2)` (specializing to `|omega| < 1/2` at
   `alpha = kappa = 1, c1 = 2, c2 = 1/2`). -/
theorem noncommuting_kyp_and_commutator_breakdown
    (alpha kappa : ℝ) (hal : 0 < alpha) (hkp : 0 < kappa)
    (hmu : 0 < 4 * alpha ^ 2 * kappa ^ 2 - 1) :
    let mu := 4 * alpha ^ 2 * kappa ^ 2 - 1
    let cm := 2 * alpha * kappa ^ 2 - kappa * Real.sqrt mu
    let cp := 2 * alpha * kappa ^ 2 + kappa * Real.sqrt mu
    let L := cp - cm
    let Delta := fun c : ℝ => kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2
    (∀ c : ℝ, Delta c = (c - cm) * (cp - c)) ∧
    (0 < L ∧
     ∀ az bz c : ℝ, cm < c → c < cp →
       (az + c * bz) / Delta c =
       ((az + cm * bz) / L) / (c - cm) + ((az + cp * bz) / L) / (cp - c)) ∧
    (∀ {ι : Type} [Nonempty ι] (az bz : ι → ℝ) (m : ℝ), 0 < m →
      (∀ v : ι, 0 ≤ az v + cm * bz v) →
      (∀ v : ι, 0 ≤ az v + cp * bz v) →
      (∀ v : ι, m ≤ (az v + cm * bz v) + (az v + cp * bz v)) →
      (∃ M : ℝ, ∀ v : ι, az v + cm * bz v ≤ M ∧ az v + cp * bz v ≤ M) →
      ∀ c1 c2 theta : ℝ, cm < c1 → c1 < c2 → c2 < cp → 0 < theta → theta < 1 →
        let ct := (1 - theta) * c1 + theta * c2
        (⨆ v : ι, (az v + ct * bz v) / Delta ct) <
        (1 - theta) * (⨆ v : ι, (az v + c1 * bz v) / Delta c1) +
        theta * (⨆ v : ι, (az v + c2 * bz v) / Delta c2)) ∧
    ((∀ az bz t_lo : ℝ, 0 < t_lo → 0 ≤ az + cm * bz → 0 ≤ az + cp * bz →
        let cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
        (Delta cv ≤ 0 ∨
          (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
        ∀ c : ℝ, cm < c → c < cp → t_lo * Delta c ≤ az + c * bz) ∧
     (∀ np nd ip : ℝ, 0 ≤ np → 0 ≤ nd → ip ^ 2 ≤ np * nd →
        let az := kappa ^ 2 * np - nd
        let bz := 2 * ip + 4 * alpha * nd
        (∀ cb : ℝ, Delta cb = 0 → 0 ≤ az + cb * bz) ∧
        (∀ t_lo : ℝ, 0 < t_lo →
          let cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
          (Delta cv ≤ 0 ∨
            (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
          ∀ c : ℝ, cm < c → c < cp → t_lo * Delta c ≤ az + c * bz)) ∧
      (∀ {m n : ℕ} (Ep Ed : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ), z ≠ 0 →
         ∀ t_lo : ℝ, 0 < t_lo →
           let nz := dotProduct z z
           let np := dotProduct (Ep.mulVec z) (Ep.mulVec z) / nz
           let nd := dotProduct (Ed.mulVec z) (Ed.mulVec z) / nz
           let ip := dotProduct (Ep.mulVec z) (Ed.mulVec z) / nz
           let az := kappa ^ 2 * np - nd
           let bz := 2 * ip + 4 * alpha * nd
           let cv := (4 * alpha * kappa ^ 2 * t_lo - bz) / (2 * t_lo)
           (Delta cv ≤ 0 ∨
             (bz - 4 * alpha * kappa ^ 2 * t_lo) ^ 2 ≤ 4 * t_lo * (az + kappa ^ 2 * t_lo)) →
           ∀ c : ℝ, cm < c → c < cp →
             t_lo ≤ ⨆ v : {v : Fin n → ℝ // dotProduct v v = 1},
               ((kappa ^ 2 * dotProduct (Ep.mulVec v.1) (Ep.mulVec v.1) -
                 dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1)) +
                c * (2 * dotProduct (Ep.mulVec v.1) (Ed.mulVec v.1) +
                 4 * alpha * dotProduct (Ed.mulVec v.1) (Ed.mulVec v.1))) / Delta c)) ∧
    (kypWitness2A = !![(0 : ℝ), 1 / 2; 1 / 2, 0] ∧
     kypWitness2B = !![(4 : ℝ), -1 / 2; -1 / 2, 1 / 2] ∧
     (kypWitness2A * kypWitness2B - kypWitness2B * kypWitness2A) 0 1 = -7 / 4 ∧
     kypWitness2A * kypWitness2B ≠ kypWitness2B * kypWitness2A ∧
     (∀ v : Fin 2 → ℝ,
       dotProduct v ((kypWitness2A + (1 : ℝ) • kypWitness2B).mulVec v) ≤
       2 * kypWitness2Delta 1 * dotProduct v v) ∧
     (∀ c : ℝ,
       dotProduct ![1, 0] ((kypWitness2A + c • kypWitness2B).mulVec ![1, 0]) -
         2 * kypWitness2Delta c = 2 * (c - 1) ^ 2 ∧
       2 * kypWitness2Delta c ≤
         dotProduct ![1, 0] ((kypWitness2A + c • kypWitness2B).mulVec ![1, 0])) ∧
     kypWitness2Obj 1 = 2 ∧
     (∀ c : ℝ, 2 - Real.sqrt 3 < c → c < 2 + Real.sqrt 3 → 2 ≤ kypWitness2Obj c) ∧
     (∀ c1 c2 theta : ℝ, 2 - Real.sqrt 3 < c1 → c1 < c2 → c2 < 2 + Real.sqrt 3 →
       0 < theta → theta < 1 →
       kypWitness2Obj ((1 - theta) * c1 + theta * c2) <
         (1 - theta) * kypWitness2Obj c1 + theta * kypWitness2Obj c2)) ∧
    (∀ c1 c2 omega : ℝ, 0 < Delta c1 → 0 < Delta c2 →
      let K11 := kypWeightedTop alpha c1 c2 omega
      let Cm := kypWeightC c1 c2
      let SD := kypWeightedSchur alpha kappa c1 c2 omega
      let blockForm := fun x y : Fin 2 → ℝ =>
        dotProduct x (K11.mulVec x) - 2 * dotProduct x (Cm.mulVec y) + kappa ^ 2 * dotProduct y y
      -- (i) Exact 4x4 block elimination identity reducing K_D(C) to its 2x2 Schur complement SD:
      (∀ x y : Fin 2 → ℝ,
        blockForm x y = dotProduct x (SD.mulVec x) +
          kappa ^ 2 * dotProduct (y - (1 / kappa ^ 2) • Cm.mulVec x) (y - (1 / kappa ^ 2) • Cm.mulVec x)) ∧
      -- (ii) Exact Schur complement quadratic form exposing the 4 * omega * (c2 - c1) commutator term:
      (∀ x : Fin 2 → ℝ,
        dotProduct x (SD.mulVec x) =
          (Delta c1 / kappa ^ 2) * x 0 ^ 2 + 4 * omega * (c2 - c1) * x 0 * x 1 +
          (Delta c2 / kappa ^ 2) * x 1 ^ 2) ∧
      -- (iii) Three-way SPD equivalence: 4x4 block K_D(C) > 0 <-> Schur SD > 0 <-> 4 kappa^4 (c1 - c2)^2 omega^2 < Delta(c1) Delta(c2):
      ((∀ x y : Fin 2 → ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < blockForm x y) ↔
        (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (SD.mulVec x))) ∧
      ((∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (SD.mulVec x)) ↔
        4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2 < Delta c1 * Delta c2)) := by
  dsimp only
  have hsq : Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 = 4 * alpha ^ 2 * kappa ^ 2 - 1 :=
    Real.sq_sqrt hmu.le
  have hsq_pos : 0 < Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) := Real.sqrt_pos.mpr hmu
  have hL_eq : (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) -
      (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) =
      2 * kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) := by ring
  have hL_pos : 0 < (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) -
      (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) := by
    rw [hL_eq]
    positivity
  have hDelta : ∀ c : ℝ, kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 =
      (c - (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1))) *
      ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - c) := by
    intro c
    calc
      kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2
          = kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2 +
            kappa ^ 2 * (Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) ^ 2 -
              (4 * alpha ^ 2 * kappa ^ 2 - 1)) := by rw [hsq]; ring
      _ = (c - (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1))) *
          ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - c) := by ring
  have hpf : ∀ az bz c : ℝ,
      2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) < c →
      c < 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1) →
      (az + c * bz) / (kappa ^ 2 * (4 * alpha * c - 1) - c ^ 2) =
      ((az + (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz) /
        ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) -
         (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)))) /
        (c - (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1))) +
      ((az + (2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) * bz) /
        ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) -
         (2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)))) /
        ((2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)) - c) := by
    intro az bz c hlo hhi
    rw [hDelta c]
    set cm := 2 * alpha * kappa ^ 2 - kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    set cp := 2 * alpha * kappa ^ 2 + kappa * Real.sqrt (4 * alpha ^ 2 * kappa ^ 2 - 1)
    have h1 : c - cm ≠ 0 := by linarith
    have h2 : cp - c ≠ 0 := by linarith
    have h3 : cp - cm ≠ 0 := hL_pos.ne'
    field_simp [h1, h2, h3]
    ring
  refine ⟨hDelta, ⟨hL_pos, hpf⟩,
    fun az bz m hm hAm hAp hsum hbdd c1 c2 theta hc1 h12 hc2 ht0 ht1 =>
      kyp_channel_iSup_strict_convex alpha kappa hkp hmu az bz m hm hAm hAp hsum hbdd c1 c2 theta hc1 h12 hc2 ht0 ht1,
    ⟨(kyp_rank1_lower_and_gram_soundness alpha kappa hkp hmu).1,
     (kyp_rank1_lower_and_gram_soundness alpha kappa hkp hmu).2,
     fun Ep Ed z hz t_lo ht_pos hcond c hlo hhi =>
       kyp_matrix_channel_rank1_lower_bound alpha kappa hal hkp hmu Ep Ed z hz t_lo ht_pos hcond c hlo hhi⟩, ?_, ?_⟩
  · have hA_eq : kypWitness2A = !![(0 : ℝ), 1 / 2; 1 / 2, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [kypWitness2A, kypWitness2Ep, kypWitness2Ed, Matrix.sub_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; norm_num)
    have hB_eq : kypWitness2B = !![(4 : ℝ), -1 / 2; -1 / 2, 1 / 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [kypWitness2B, kypWitness2Ep, kypWitness2Ed, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.isValue]; norm_num)
    have hcomm_entry : (kypWitness2A * kypWitness2B - kypWitness2B * kypWitness2A) 0 1 = -7 / 4 := by
      rw [hA_eq, hB_eq]
      norm_num
    have hcomm_ne : kypWitness2A * kypWitness2B ≠ kypWitness2B * kypWitness2A := by
      intro heq
      have h0 : (kypWitness2A * kypWitness2B - kypWitness2B * kypWitness2A) 0 1 = 0 := by
        rw [heq, sub_self]; rfl
      linarith
    have hub_at1 : ∀ v : Fin 2 → ℝ,
        dotProduct v ((kypWitness2A + (1 : ℝ) • kypWitness2B).mulVec v) ≤
        2 * kypWitness2Delta 1 * dotProduct v v := by
      intro v
      rw [hA_eq, hB_eq]
      unfold kypWitness2Delta
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 1)]
    have hlb_e1 : ∀ c : ℝ,
        dotProduct ![1, 0] ((kypWitness2A + c • kypWitness2B).mulVec ![1, 0]) -
          2 * kypWitness2Delta c = 2 * (c - 1) ^ 2 ∧
        2 * kypWitness2Delta c ≤
          dotProduct ![1, 0] ((kypWitness2A + c • kypWitness2B).mulVec ![1, 0]) := by
      intro c
      rw [hA_eq, hB_eq]
      unfold kypWitness2Delta
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ⟨by ring, by nlinarith [sq_nonneg (c - 1)]⟩
    exact ⟨hA_eq, hB_eq, hcomm_entry, hcomm_ne, hub_at1, hlb_e1,
      kyp_witness2_properties.1, kyp_witness2_properties.2.1, kyp_witness2_properties.2.2⟩
  · intro c1 c2 omega hD1 hD2
    set D1 := kappa ^ 2 * (4 * alpha * c1 - 1) - c1 ^ 2
    set D2 := kappa ^ 2 * (4 * alpha * c2 - 1) - c2 ^ 2
    have hkp2 : (0 : ℝ) < kappa ^ 2 := by positivity
    have hschur_form : ∀ x : Fin 2 → ℝ,
        dotProduct x ((kypWeightedSchur alpha kappa c1 c2 omega).mulVec x) =
          (D1 / kappa ^ 2) * x 0 ^ 2 + 4 * omega * (c2 - c1) * x 0 * x 1 +
          (D2 / kappa ^ 2) * x 1 ^ 2 := by
      intro x
      dsimp only [D1, D2]
      simp [kypWeightedSchur, kypWeightedTop, kypSkewD, kypWeightC, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.mul_apply]
      field_simp [hkp2.ne']
      ring
    have helim : ∀ x y : Fin 2 → ℝ,
        dotProduct x ((kypWeightedTop alpha c1 c2 omega).mulVec x) -
          2 * dotProduct x ((kypWeightC c1 c2).mulVec y) + kappa ^ 2 * dotProduct y y =
        dotProduct x ((kypWeightedSchur alpha kappa c1 c2 omega).mulVec x) +
          kappa ^ 2 *
            dotProduct (y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x)
              (y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x) := by
      intro x y
      simp [kypWeightedSchur, kypWeightedTop, kypSkewD, kypWeightC, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.mul_apply]
      field_simp [hkp2.ne']
      ring
    have hblock_iff :
        (∀ x y : Fin 2 → ℝ, (x ≠ 0 ∨ y ≠ 0) →
          0 < dotProduct x ((kypWeightedTop alpha c1 c2 omega).mulVec x) -
              2 * dotProduct x ((kypWeightC c1 c2).mulVec y) + kappa ^ 2 * dotProduct y y) ↔
        (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x ((kypWeightedSchur alpha kappa c1 c2 omega).mulVec x)) := by
      constructor
      · intro hblk x hx
        have htest := hblk x ((1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x) (Or.inl hx)
        rw [helim, sub_self, dotProduct_zero, mul_zero, add_zero] at htest
        exact htest
      · intro hsd x y hnz
        rw [helim x y]
        by_cases hx : x = 0
        · subst hx
          have hy : y ≠ 0 := hnz.resolve_left (not_not.mpr rfl)
          have hysq : 0 < dotProduct y y := by
            simp only [dotProduct, Fin.sum_univ_two]
            by_contra hnot
            have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
            have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
            apply hy; ext i; fin_cases i <;> assumption
          simp only [Matrix.mulVec_zero, dotProduct_zero, smul_zero, sub_zero, zero_add]
          exact mul_pos hkp2 hysq
        · have h1 := hsd x hx
          have h2 : 0 ≤ kappa ^ 2 *
              dotProduct (y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x)
                (y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x) := by
            have hnn : 0 ≤ dotProduct (y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x)
                (y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x) := by
              simp only [dotProduct, Fin.sum_univ_two]
              nlinarith [sq_nonneg ((y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x) 0),
                         sq_nonneg ((y - (1 / kappa ^ 2) • (kypWeightC c1 c2).mulVec x) 1)]
            exact mul_nonneg hkp2.le hnn
          linarith
    have hcomp : ∀ x1 x2 : ℝ,
        (D1 / kappa ^ 2) * x1 ^ 2 + 4 * omega * (c2 - c1) * x1 * x2 + (D2 / kappa ^ 2) * x2 ^ 2 =
        (D1 / kappa ^ 2) * (x1 + 2 * kappa ^ 2 * omega * (c2 - c1) / D1 * x2) ^ 2 +
        (D1 * D2 - 4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2) / (kappa ^ 2 * D1) * x2 ^ 2 := by
      intro x1 x2
      field_simp [hkp2.ne', hD1.ne']
      ring
    have hschur_iff :
        (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x ((kypWeightedSchur alpha kappa c1 c2 omega).mulVec x)) ↔
        4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2 < D1 * D2 := by
      constructor
      · intro hspd
        have hvec_ne : (![-2 * kappa ^ 2 * omega * (c2 - c1) / D1, (1 : ℝ)] : Fin 2 → ℝ) ≠ 0 := by
          intro h0
          have hc1 : (![-2 * kappa ^ 2 * omega * (c2 - c1) / D1, (1 : ℝ)] : Fin 2 → ℝ) 1 = 0 :=
            congrFun h0 1
          norm_num at hc1
        have htest := hspd ![-2 * kappa ^ 2 * omega * (c2 - c1) / D1, 1] hvec_ne
        rw [hschur_form] at htest
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htest
        rw [hcomp] at htest
        have hzero : -2 * kappa ^ 2 * omega * (c2 - c1) / D1 +
            2 * kappa ^ 2 * omega * (c2 - c1) / D1 * 1 = 0 := by ring
        rw [hzero] at htest
        have hpos : 0 < (D1 * D2 - 4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2) / (kappa ^ 2 * D1) := by
          linarith
        have hden_pos : 0 < kappa ^ 2 * D1 := mul_pos hkp2 hD1
        have hnum_pos : 0 < D1 * D2 - 4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2 :=
          (div_pos_iff_of_pos_right hden_pos).mp hpos
        linarith
      · intro hdet x hx
        rw [hschur_form x, hcomp (x 0) (x 1)]
        have hc1_pos : 0 < D1 / kappa ^ 2 := div_pos hD1 hkp2
        have hc2_pos : 0 < (D1 * D2 - 4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2) / (kappa ^ 2 * D1) :=
          div_pos (by linarith) (mul_pos hkp2 hD1)
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := by
            intro h0
            apply hx; ext i; fin_cases i
            · exact h0
            · exact hx1
          rw [hx1]
          have hsimp : (D1 / kappa ^ 2) * (x 0 + 2 * kappa ^ 2 * omega * (c2 - c1) / D1 * 0) ^ 2 +
              (D1 * D2 - 4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2) / (kappa ^ 2 * D1) * 0 ^ 2 =
              (D1 / kappa ^ 2) * x 0 ^ 2 := by ring
          rw [hsimp]
          exact mul_pos hc1_pos (sq_pos_of_ne_zero hx0)
        · have ht1 : 0 ≤ (D1 / kappa ^ 2) * (x 0 + 2 * kappa ^ 2 * omega * (c2 - c1) / D1 * x 1) ^ 2 := by
            positivity
          have ht2 : 0 < (D1 * D2 - 4 * kappa ^ 4 * (c1 - c2) ^ 2 * omega ^ 2) / (kappa ^ 2 * D1) * x 1 ^ 2 :=
            mul_pos hc2_pos (sq_pos_of_ne_zero hx1)
          linarith
    exact ⟨helim, hschur_form, hblock_iff, hschur_iff⟩

/-! ## Section 4: & (Periodic Stein Storage & Correlation Floor) -/

/-- Embedded rank-1 nilpotent transition `T_r = (r / 2) [[1, 1], [-1, -1]]` (`T_r^2 = 0`),
specializing at `r = 1` to the unit-norm shift `periodicUnitShift = periodicShift2 1`. -/
noncomputable def periodicShift2 (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r / 2, r / 2; -(r / 2), -(r / 2)]

/-- Unit-norm nilpotent transition `T_unit = (1 / 2) [[1, 1], [-1, -1]]`. -/
noncomputable def periodicUnitShift : Matrix (Fin 2) (Fin 2) ℝ :=
  periodicShift2 1

/-- Constant-phase `T_unit` SPD storage `P_unit = [[3/2, 1/2], [1/2, 3/2]]` (`(PS4)`). -/
noncomputable def periodicUnitStorage : Matrix (Fin 2) (Fin 2) ℝ :=
  !![3 / 2, 1 / 2; 1 / 2, 3 / 2]

/-- Varying 2-phase cycle transition `T_0 = [[0, 2], [0, 0]]`. -/
def periodicVaryingT0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2; 0, 0]

/-- Varying 2-phase cycle transition `T_1 = [[0, 0], [1/4, 0]]`. -/
noncomputable def periodicVaryingT1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 1 / 4, 0]

/-- Varying 2-phase cycle storage `P_0 = diag(1, 25/4)`. -/
noncomputable def periodicVaryingP0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 25 / 4]

/-- Varying 2-phase cycle storage `P_1 = diag(85/64, 1)`. -/
noncomputable def periodicVaryingP1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![85 / 64, 0; 0, 1]

private lemma spd2_spectral_cond_lower_bound
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hdet : c ^ 2 < a * b) :
    let g := Real.sqrt (a * b)
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]
    let lamMin := ((a + b) - Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)) / 2
    let lamMax := ((a + b) + Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)) / 2
    0 < lamMin ∧ lamMin ≤ lamMax ∧
    Matrix.det (lamMin • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P) = 0 ∧
    Matrix.det (lamMax • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P) = 0 ∧
    (g + c) / (g - c) ≤ (g + |c|) / (g - |c|) ∧
    (g + |c|) / (g - |c|) ≤ lamMax / lamMin := by
  dsimp only
  set g := Real.sqrt (a * b)
  set R : ℝ := Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)
  set lamMin : ℝ := ((a + b) - R) / 2
  set lamMax : ℝ := ((a + b) + R) / 2
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hab_pos
  have hg_sq : g ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have hc_abs : |c| < g := by
    have h1 : |c| ^ 2 < g ^ 2 := by rw [sq_abs, hg_sq]; exact hdet
    nlinarith [abs_nonneg c]
  have hgm : 0 < g - c := by linarith [(abs_lt.mp hc_abs).2]
  have hgm_abs : 0 < g - |c| := by linarith
  have hdet_pos : 0 < a * b - c ^ 2 := by linarith
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (a - b) ^ 2 + 4 * c ^ 2 := Real.sq_sqrt (by positivity)
  have hlam_prod : lamMin * lamMax = a * b - c ^ 2 := by
    dsimp only [lamMin, lamMax]
    nlinarith [hR_sq]
  have hlam_max_pos : 0 < lamMax := by dsimp only [lamMax]; linarith
  have hlam_min_pos : 0 < lamMin := by
    have hmul : 0 < lamMin * lamMax := by rw [hlam_prod]; exact hdet_pos
    exact pos_of_mul_pos_left hmul hlam_max_pos.le
  have hlam_le : lamMin ≤ lamMax := by dsimp only [lamMin, lamMax]; linarith
  have hcharP : ∀ z : ℝ,
      Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, c; c, b]) =
        z ^ 2 - (a + b) * z + (a * b - c ^ 2) := by
    intro z
    rw [Matrix.det_fin_two]
    simp
    ring
  have hdet_min : Matrix.det (lamMin • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, c; c, b]) = 0 := by
    rw [hcharP]; dsimp only [lamMin]; nlinarith [hR_sq]
  have hdet_max : Matrix.det (lamMax • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, c; c, b]) = 0 := by
    rw [hcharP]; dsimp only [lamMax]; nlinarith [hR_sq]
  have hsigned_le_abs : (g + c) / (g - c) ≤ (g + |c|) / (g - |c|) := by
    rw [div_le_div_iff₀ hgm hgm_abs]
    have hc_le : c ≤ |c| := le_abs_self c
    nlinarith [hg_pos]
  have hcond_ge_abs : (g + |c|) / (g - |c|) ≤ lamMax / lamMin := by
    have hRg : (a + b) * |c| ≤ R * g := by
      have hsq_diff : (R * g) ^ 2 - ((a + b) * |c|) ^ 2 = (a - b) ^ 2 * (a * b - c ^ 2) := by
        calc
          (R * g) ^ 2 - ((a + b) * |c|) ^ 2 = R ^ 2 * g ^ 2 - (a + b) ^ 2 * |c| ^ 2 := by ring
          _ = ((a - b) ^ 2 + 4 * c ^ 2) * (a * b) - (a + b) ^ 2 * c ^ 2 := by
              rw [hR_sq, hg_sq, sq_abs]
          _ = (a - b) ^ 2 * (a * b - c ^ 2) := by ring
      have hsq_ge : ((a + b) * |c|) ^ 2 ≤ (R * g) ^ 2 := by
        have hnn : 0 ≤ (a - b) ^ 2 * (a * b - c ^ 2) := mul_nonneg (sq_nonneg _) hdet_pos.le
        linarith
      have hRg_nn : 0 ≤ R * g := mul_nonneg hR_nn hg_pos.le
      nlinarith
    rw [div_le_div_iff₀ hgm_abs hlam_min_pos]
    dsimp only [lamMin, lamMax]
    nlinarith
  exact ⟨hlam_min_pos, hlam_le, hdet_min, hdet_max, hsigned_le_abs, hcond_ge_abs⟩

/-- Periodic Stein Storage and Generalized Embedded-Nilpotent Correlation Floor:
1. Concrete matrix-level periodic Stein certificates:
   - Constant-phase `T_unit = periodicUnitShift`: `T_unit^2 = 0`, `P_unit = L D L^T` with
     `L = [[1, 0], [1/3, 1]]`, `D = diag(3/2, 4/3)`, and exact matrix Stein residual
     `P_unit - T_unit^T P_unit T_unit = I_2`.
   - Varying 2-phase cycle `(T_0, T_1)` with `(P_0, P_1)`: exact matrix residuals
     `P_0 - T_0^T P_1 T_0 = diag(1, 15/16)` and `P_1 - T_1^T P_0 T_1 = diag(15/16, 1)`, together
     with strict quadratic-form lower bounds `(7/8) ‖v‖^2 < v^T (P_j - T_j^T P_{j+1} T_j) v` for
     every nonzero `v ∈ ℝ^2` on BOTH phases.
2. generalized inverse-compression correlation & conditioning floor (for shared-storage
   `P - T_r^T P T_r > 0` with `T_r = periodicShift2 r` and symmetric SPD `P = [[a, c], [c, b]]`):
   for ANY `r, a, b > 0` and `c : ℝ` with `c^2 < a b`:
   - Strict positive definiteness of the matrix Stein residual `P - T_r^T P T_r` implies
     `r^2 (a + b - 2 c)^2 < 4 (a b - c^2)`;
   - `(a + b - 2 c)^2 / (4 (a b - c^2)) ≥ (√(a b) - c) / (√(a b) + c)` (with equality iff `a = b`);
   - Strict positive definiteness of `P - T_r^T P T_r` therefore forces BOTH
     `c / √(a b) > (r^2 - 1) / (r^2 + 1)` AND the true spectral condition number lower bound
     `λ_max(P) / λ_min(P) ≥ (√(a b) + |c|) / (√(a b) - |c|) ≥ (√(a b) + c) / (√(a b) - c) > r^2`
     (where `λ_± = ((a + b) ± √((a - b)^2 + 4 c^2)) / 2` are proved to be the exact eigenvalues of `P`);
   - Whenever `1 ≤ r` and `c ≤ 0` (generalizing `(PS5)` from `c = 0` to every nonpositive
     off-diagonal entry), `P - T_r^T P T_r` cannot be strictly positive definite. -/
theorem periodic_storage_and_correlation_floor :
    -- (1) Concrete matrix-level T_unit LDL^T & Stein residual I_2, plus varying 2-phase cycle residuals > (7/8) I_2:
    ((periodicUnitShift * periodicUnitShift = 0 ∧
      periodicUnitStorageᵀ = periodicUnitStorage ∧
      (!![(1 : ℝ), 0; 1 / 3, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![(3 / 2 : ℝ), 0; 0, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![(1 : ℝ), 0; 1 / 3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = periodicUnitStorage ∧
      periodicUnitStorage - periodicUnitShiftᵀ * periodicUnitStorage * periodicUnitShift =
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
     (periodicVaryingP0 - periodicVaryingT0ᵀ * periodicVaryingP1 * periodicVaryingT0 =
        !![(1 : ℝ), 0; 0, 15 / 16] ∧
      periodicVaryingP1 - periodicVaryingT1ᵀ * periodicVaryingP0 * periodicVaryingT1 =
        !![(15 / 16 : ℝ), 0; 0, 1] ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 →
        (7 / 8 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) <
          dotProduct v ((periodicVaryingP0 - periodicVaryingT0ᵀ * periodicVaryingP1 * periodicVaryingT0).mulVec v)) ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 →
        (7 / 8 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) <
          dotProduct v ((periodicVaryingP1 - periodicVaryingT1ᵀ * periodicVaryingP0 * periodicVaryingT1).mulVec v)))) ∧
    -- (2) end-to-end shared-storage matrix Stein residual -> correlation & spectral conditioning floor:
    (∀ r a b c : ℝ, 0 < r → 0 < a → 0 < b → c ^ 2 < a * b →
      let g := Real.sqrt (a * b)
      let P : Matrix (Fin 2) (Fin 2) ℝ := !![a, c; c, b]
      let lamMin := ((a + b) - Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)) / 2
      let lamMax := ((a + b) + Real.sqrt ((a - b) ^ 2 + 4 * c ^ 2)) / 2
      let steinSpd : Prop :=
        ∀ v : Fin 2 → ℝ, v ≠ 0 →
          0 < dotProduct v ((P - (periodicShift2 r)ᵀ * P * periodicShift2 r).mulVec v)
      (0 < g - c ∧ 0 < g + c ∧ 0 < g - |c|) ∧
      (0 < lamMin ∧ lamMin ≤ lamMax ∧
       Matrix.det (lamMin • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P) = 0 ∧
       Matrix.det (lamMax • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P) = 0 ∧
       (g + c) / (g - c) ≤ (g + |c|) / (g - |c|) ∧
       (g + |c|) / (g - |c|) ≤ lamMax / lamMin) ∧
      ((g - c) / (g + c) ≤ (a + b - 2 * c) ^ 2 / (4 * (a * b - c ^ 2)) ∧
       ((g - c) / (g + c) = (a + b - 2 * c) ^ 2 / (4 * (a * b - c ^ 2)) ↔ a = b)) ∧
      (steinSpd →
        r ^ 2 * (a + b - 2 * c) ^ 2 < 4 * (a * b - c ^ 2) ∧
        (r ^ 2 - 1) / (r ^ 2 + 1) < c / g ∧
        r ^ 2 < (g + c) / (g - c) ∧
        r ^ 2 < lamMax / lamMin) ∧
      (1 ≤ r → c ≤ 0 → ¬ steinSpd)) := by
  have hunit_nil : periodicUnitShift * periodicUnitShift = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodicUnitShift, periodicShift2, Matrix.mul_apply]
  have hunit_sym : periodicUnitStorageᵀ = periodicUnitStorage := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [periodicUnitStorage]
  have hunit_ldl :
      (!![(1 : ℝ), 0; 1 / 3, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![(3 / 2 : ℝ), 0; 0, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![(1 : ℝ), 0; 1 / 3, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = periodicUnitStorage := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodicUnitStorage, Matrix.mul_apply] <;> norm_num
  have hunit_stein :
      periodicUnitStorage - periodicUnitShiftᵀ * periodicUnitStorage * periodicUnitShift =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodicUnitStorage, periodicUnitShift, periodicShift2, Matrix.mul_apply] <;> norm_num
  have hvar0 :
      periodicVaryingP0 - periodicVaryingT0ᵀ * periodicVaryingP1 * periodicVaryingT0 =
        !![(1 : ℝ), 0; 0, 15 / 16] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodicVaryingP0, periodicVaryingP1, periodicVaryingT0, Matrix.mul_apply]
    norm_num
  have hvar1 :
      periodicVaryingP1 - periodicVaryingT1ᵀ * periodicVaryingP0 * periodicVaryingT1 =
        !![(15 / 16 : ℝ), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodicVaryingP0, periodicVaryingP1, periodicVaryingT1, Matrix.mul_apply]
    norm_num
  have hvar0_lb : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      (7 / 8 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) <
        dotProduct v ((periodicVaryingP0 - periodicVaryingT0ᵀ * periodicVaryingP1 * periodicVaryingT0).mulVec v) := by
    intro v hne
    rw [hvar0]
    have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hnot
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hne
      ext i; fin_cases i <;> assumption
    have hval : dotProduct v ((!![(1 : ℝ), 0; 0, 15 / 16] : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) =
        v 0 ^ 2 + (15 / 16 : ℝ) * v 1 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hval]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hvar1_lb : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      (7 / 8 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) <
        dotProduct v ((periodicVaryingP1 - periodicVaryingT1ᵀ * periodicVaryingP0 * periodicVaryingT1).mulVec v) := by
    intro v hne
    rw [hvar1]
    have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hnot
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hne
      ext i; fin_cases i <;> assumption
    have hval : dotProduct v ((!![(15 / 16 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) =
        (15 / 16 : ℝ) * v 0 ^ 2 + v 1 ^ 2 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hval]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  refine ⟨⟨⟨hunit_nil, hunit_sym, hunit_ldl, hunit_stein⟩, ⟨hvar0, hvar1, hvar0_lb, hvar1_lb⟩⟩, ?_⟩
  intro r a b c hr ha hb hdet
  dsimp only
  set g := Real.sqrt (a * b)
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hg_pos : 0 < g := Real.sqrt_pos.mpr hab_pos
  have hg_sq : g ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have hc_abs : |c| < g := by
    have h1 : |c| ^ 2 < g ^ 2 := by rw [sq_abs, hg_sq]; exact hdet
    nlinarith [abs_nonneg c]
  have hgm : 0 < g - c := by linarith [(abs_lt.mp hc_abs).2]
  have hgp : 0 < g + c := by linarith [(abs_lt.mp hc_abs).1]
  have hgm_abs : 0 < g - |c| := by linarith
  have hdet_pos : 0 < a * b - c ^ 2 := by linarith
  have hfac_det : a * b - c ^ 2 = (g - c) * (g + c) := by nlinarith [hg_sq]
  have hgap : (a + b - 2 * c) ^ 2 / (4 * (a * b - c ^ 2)) - (g - c) / (g + c) =
      (a + b - 2 * g) * (a + b + 2 * g - 4 * c) / (4 * (a * b - c ^ 2)) := by
    rw [hfac_det]
    field_simp [hgm.ne', hgp.ne']
    nlinarith [hg_sq]
  have hamgm : 0 ≤ a + b - 2 * g := by
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    have hprod : Real.sqrt a * Real.sqrt b = g := (Real.sqrt_mul ha.le b).symm
    have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    nlinarith
  have hpos_sum : 0 < a + b + 2 * g - 4 * c := by linarith
  have hle_ratio : (g - c) / (g + c) ≤ (a + b - 2 * c) ^ 2 / (4 * (a * b - c ^ 2)) := by
    have hnn : 0 ≤ (a + b - 2 * g) * (a + b + 2 * g - 4 * c) / (4 * (a * b - c ^ 2)) :=
      div_nonneg (mul_nonneg hamgm hpos_sum.le) (by positivity)
    linarith
  have hstein_det :
      (∀ v : Fin 2 → ℝ, v ≠ 0 →
        0 < dotProduct v (((!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ) -
          (periodicShift2 r)ᵀ * !![a, c; c, b] * periodicShift2 r).mulVec v)) →
      r ^ 2 * (a + b - 2 * c) ^ 2 < 4 * (a * b - c ^ 2) := by
    intro hspd
    set s : ℝ := (r ^ 2 / 4) * (a + b - 2 * c)
    have hform : ∀ v0 v1 : ℝ,
        dotProduct ![v0, v1] (((!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ) -
          (periodicShift2 r)ᵀ * !![a, c; c, b] * periodicShift2 r).mulVec ![v0, v1]) =
        (a - s) * v0 ^ 2 + 2 * (c - s) * v0 * v1 + (b - s) * v1 ^ 2 := by
      intro v0 v1
      dsimp only [s]
      simp [periodicShift2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
      ring
    have has_pos : 0 < a - s := by
      have hv1_ne : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := by
        intro h0
        have hc0 : (![(1 : ℝ), 0] : Fin 2 → ℝ) 0 = 0 := congrFun h0 0
        norm_num at hc0
      have h1 := hspd ![1, 0] hv1_ne
      rw [hform] at h1
      linarith
    have hv2_ne : (![-(c - s), a - s] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have hc1 : (![-(c - s), a - s] : Fin 2 → ℝ) 1 = 0 := congrFun h0 1
      simp only [Matrix.cons_val_one] at hc1
      exact has_pos.ne' hc1
    have h2 := hspd ![-(c - s), a - s] hv2_ne
    rw [hform] at h2
    have hfac :
        (a - s) * (-(c - s)) ^ 2 + 2 * (c - s) * (-(c - s)) * (a - s) + (b - s) * (a - s) ^ 2 =
        (a - s) * ((4 * (a * b - c ^ 2) - r ^ 2 * (a + b - 2 * c) ^ 2) / 4) := by
      dsimp only [s]; ring
    rw [hfac] at h2
    have hq_pos : 0 < (4 * (a * b - c ^ 2) - r ^ 2 * (a + b - 2 * c) ^ 2) / 4 :=
      pos_of_mul_pos_right h2 has_pos.le
    linarith
  have hspec := spd2_spectral_cond_lower_bound a b c ha hb hdet
  refine ⟨⟨hgm, hgp, hgm_abs⟩, hspec, ⟨hle_ratio, ?_⟩, ?_, ?_⟩
  · constructor
    · intro heq
      have hz : (a + b - 2 * g) * (a + b + 2 * g - 4 * c) / (4 * (a * b - c ^ 2)) = 0 := by
        linarith
      have hnum : (a + b - 2 * g) * (a + b + 2 * g - 4 * c) = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (by positivity)
      have h1 : a + b - 2 * g = 0 := (mul_eq_zero.mp hnum).resolve_right hpos_sum.ne'
      have hsq_ab : (a - b) ^ 2 = 0 := by nlinarith [hg_sq]
      linarith [sq_eq_zero_iff.mp hsq_ab]
    · intro hab_eq
      subst hab_eq
      have hg_a : g = a := by
        dsimp only [g]
        rw [← sq]
        exact Real.sqrt_sq ha.le
      have hz : a + a - 2 * g = 0 := by linarith
      rw [hz, zero_mul, zero_div] at hgap
      linarith
  · intro hspd
    have hstein := hstein_det hspd
    have hlt_rat : r ^ 2 * ((g - c) / (g + c)) < 1 := by
      have h1 : (a + b - 2 * c) ^ 2 / (4 * (a * b - c ^ 2)) < 1 / r ^ 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have h2 : (g - c) / (g + c) < 1 / r ^ 2 := lt_of_le_of_lt hle_ratio h1
      have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < r ^ 2)
      have hcancel : r ^ 2 * (1 / r ^ 2) = 1 := by field_simp [hr.ne']
      linarith
    have hmul_gp : r ^ 2 * (g - c) < g + c := by
      have h1 := mul_lt_mul_of_pos_right hlt_rat hgp
      have hcancel : r ^ 2 * ((g - c) / (g + c)) * (g + c) = r ^ 2 * (g - c) := by
        field_simp [hgp.ne']
      linarith
    have hrat_gt : r ^ 2 < (g + c) / (g - c) := by
      rw [lt_div_iff₀ hgm]
      linarith
    refine ⟨hstein, ?_, hrat_gt, lt_of_lt_of_le hrat_gt (le_trans hspec.2.2.2.2.1 hspec.2.2.2.2.2)⟩
    rw [div_lt_div_iff₀ (by positivity) hg_pos]
    nlinarith
  · intro hr1 hc0 hspd
    have hstein := hstein_det hspd
    have h1 : 4 * (a * b - c ^ 2) ≤ (a + b - 2 * c) ^ 2 := by nlinarith
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a + b - 2 * c)]

end NoncommutingKypStorageFrontiers
end Mhd
