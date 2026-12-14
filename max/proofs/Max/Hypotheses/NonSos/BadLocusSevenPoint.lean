import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Max.Hypotheses.NonSos.HomogeneousParts

/-!
# Bad-Locus Seven-Point Spanning Matrix, Choi Multiplier & Benchmark `J`

Mechanizes the structural building blocks for the 7-variable degree-20 strictly
positive benchmark `J(s, z, r, v) = ∏_{i < 5} C_4(z - s a_i) + r^2 + (r v - 1)^2`:
1. `det_sevenPointMatrix` (`= 576`) and `psd_quad_zero_on_seven_points`:
   ordered-field PSD diagonal-zeroing rigidity forcing `Q = 0` on 7 spanning points.
2. `choi4_degree10_multiplier_identity`: exact 7-square SOS identity for
   `4 q_0 C_4`, yielding a degree-10 multiplier `H = ∏ q_0(z - s a_i)` and a
   degree-30 SOS certificate for `1024 H J`.
3. `jFMv`, `jGMv`, `jPolyMv`, strict positivity `jPolyMv_eval_pos`, degree
   properties `jFMv_totalDeg_eq_20`, `jGMv_totalDeg_le_4`, and off-diagonal
   cross-factor positivity `j_cross_factor_pos`.
-/

namespace Max.Hypotheses.NonSos.BadLocusSevenPoint

open scoped BigOperators Matrix
open Max.Hypotheses.NonSos.HomogeneousParts

set_option autoImplicit false

/-- The 7 explicit spanning points `b_0..b_6 ∈ ℤ^7`:
`b_i = (1, i, i^2, i^3, 2 i^4, 0, 0)` (`0 ≤ i ≤ 4`),
`b_5 = (1, 0, 0, 0, 0, 1, 0)`, `b_6 = (1, 0, 0, 0, 0, 0, 1)`. -/
def sevenPointMatrix : Matrix (Fin 7) (Fin 7) ℤ :=
  !![1, 0, 0, 0, 0, 0, 0;
     1, 1, 1, 1, 2, 0, 0;
     1, 2, 4, 8, 32, 0, 0;
     1, 3, 9, 27, 162, 0, 0;
     1, 4, 16, 64, 512, 0, 0;
     1, 0, 0, 0, 0, 1, 0;
     1, 0, 0, 0, 0, 0, 1]

/-- Exact determinant `det(sevenPointMatrix) = 576 ≠ 0` via explicit unit lower-triangular
forward-difference elimination `L * sevenPointMatrix = U` (`det L = 1`, `det U = 1 * 1 * 2 * 6 * 48 = 576`). -/
theorem det_sevenPointMatrix : sevenPointMatrix.det = 576 := by
  let L : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 0, 0, 0, 0, 0, 0;
       -1, 1, 0, 0, 0, 0, 0;
       1, -2, 1, 0, 0, 0, 0;
       -1, 3, -3, 1, 0, 0, 0;
       1, -4, 6, -4, 1, 0, 0;
       -1, 0, 0, 0, 0, 1, 0;
       -1, 0, 0, 0, 0, 0, 1]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 0, 0, 0, 0, 0, 0;
       0, 1, 1, 1, 2, 0, 0;
       0, 0, 2, 6, 28, 0, 0;
       0, 0, 0, 6, 72, 0, 0;
       0, 0, 0, 0, 48, 0, 0;
       0, 0, 0, 0, 0, 1, 0;
       0, 0, 0, 0, 0, 0, 1]
  have hLU : L * sevenPointMatrix = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hLdet : L.det = 1 := by
    have hLtri : L.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      fin_cases i <;> fin_cases j <;> simp_all [L]
    rw [Matrix.det_of_lowerTriangular L hLtri]
    decide
  have hUdet : U.det = 576 := by
    have hUtri : U.BlockTriangular id := by
      intro i j hij
      have hlt : j < i := hij
      fin_cases i <;> fin_cases j <;> simp_all [U]
    rw [Matrix.det_of_upperTriangular hUtri]
    decide
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, hLdet, one_mul, hUdet] at hdet
  exact hdet

/-- Cast of `sevenPointMatrix` into any ring `K`. -/
def sevenPointMatrixK (K : Type*) [Ring K] : Matrix (Fin 7) (Fin 7) K :=
  sevenPointMatrix.map (Int.cast : ℤ → K)

lemma det_sevenPointMatrixK (K : Type*) [CommRing K] :
    (sevenPointMatrixK K).det = 576 := by
  have hmap : sevenPointMatrixK K = (Int.castRingHom K).mapMatrix sevenPointMatrix := by
    ext i j; rfl
  rw [hmap, ← RingHom.map_det, det_sevenPointMatrix]
  norm_num

/-- **Ordered-Field PSD Quadratic Rigidity on 7 Spanning Points (Zero `Complex`, Zero Eigenvalues):**
Over any linearly ordered field `K`, if a symmetric PSD matrix `Q ∈ K^{7×7}` vanishes
on all 7 rows `b_0..b_6` of `sevenPointMatrix`, then `Q = 0`. -/
theorem psd_quad_zero_on_seven_points
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q : Matrix (Fin 7) (Fin 7) K)
    (hQsym : Q.transpose = Q)
    (hQpsd : ∀ v : Fin 7 → K, 0 ≤ ∑ i : Fin 7, ∑ j : Fin 7, v i * Q i j * v j)
    (hzero : ∀ r : Fin 7,
      ∑ i : Fin 7, ∑ j : Fin 7,
        sevenPointMatrixK K r i * Q i j * sevenPointMatrixK K r j = 0) :
    Q = 0 := by
  have hQB : ∀ r j : Fin 7, ∑ i : Fin 7, Q j i * sevenPointMatrixK K r i = 0 := by
    intro r j
    set b : Fin 7 → K := sevenPointMatrixK K r
    set c : K := ∑ i : Fin 7, Q j i * b i
    by_contra hc_ne
    set t : K := -(Q j j + 1) / (2 * c)
    let v : Fin 7 → K := fun i => t * b i + (if i = j then 1 else 0)
    have hv := hQpsd v
    have hsym_ij : ∀ a d : Fin 7, Q a d = Q d a := fun a d => by
      have := congrFun (congrFun hQsym d) a
      simpa [Matrix.transpose_apply] using this
    have hexpand :
        (∑ a : Fin 7, ∑ d : Fin 7, v a * Q a d * v d) =
          t ^ 2 * (∑ a : Fin 7, ∑ d : Fin 7, b a * Q a d * b d) +
          2 * t * c + Q j j := by
      have hsplit : ∀ a d : Fin 7,
          v a * Q a d * v d =
            t ^ 2 * (b a * Q a d * b d) +
            t * ((if a = j then 1 else 0) * (Q a d * b d)) +
            t * ((if d = j then 1 else 0) * (Q d a * b a)) +
            (if a = j then 1 else 0) * (if d = j then 1 else 0) * Q a d := by
        intro a d
        dsimp only [v]
        rw [hsym_ij a d]
        ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have h0 : (∑ a : Fin 7, ∑ d : Fin 7, t ^ 2 * (b a * Q a d * b d)) =
          t ^ 2 * (∑ a : Fin 7, ∑ d : Fin 7, b a * Q a d * b d) := by
        simp_rw [← Finset.mul_sum]
      have h1 : (∑ a : Fin 7, ∑ d : Fin 7,
          t * ((if a = j then (1 : K) else 0) * (Q a d * b d))) = t * c := by
        simp_rw [← Finset.mul_sum]
        congr 1
        simp [c]
      have h2 : (∑ a : Fin 7, ∑ d : Fin 7,
          t * ((if d = j then (1 : K) else 0) * (Q d a * b a))) = t * c := by
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        simp [c]
      have h3 : (∑ a : Fin 7, ∑ d : Fin 7,
          (if a = j then (1 : K) else 0) * (if d = j then (1 : K) else 0) * Q a d) = Q j j := by
        simp
      rw [h0, h1, h2, h3]
      ring
    rw [hexpand, hzero r, mul_zero, zero_add] at hv
    have h2c : (2 : K) * c ≠ 0 := mul_ne_zero (by norm_num) hc_ne
    have hval : 2 * t * c + Q j j = -1 := by
      dsimp only [t]
      field_simp [h2c]
      ring
    linarith
  have hQmul : Q * (sevenPointMatrixK K).transpose = 0 := by
    ext j r
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using hQB r j
  have h576 : (576 : K) • Q = 0 := by
    have h := congrArg (fun M => M * (sevenPointMatrixK K).transpose.adjugate) hQmul
    simp only [Matrix.zero_mul] at h
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.det_transpose, det_sevenPointMatrixK,
      Matrix.mul_smul, Matrix.mul_one] at h
    exact h
  ext i j
  have hij := congrFun (congrFun h576 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
  exact (mul_eq_zero.mp hij).resolve_left (by norm_num)

/-- **Exact 7-Square SOS Multiplier Identity for Choi `C_4`:**
With `q_0 = x^2 + y^2 + z^2 + 6 w^2`, `4 q_0 C_4` is an exact sum of 7 weighted squares
over any commutative ring. Multiplying across the 5 factors produces a degree-10 SOS
multiplier `H = ∏_{i < 5} q_0(z - s a_i)` and an SOS certificate of total degree 30
for `1024 H J`. -/
theorem choi4_degree10_multiplier_identity {R : Type*} [CommRing R] (x y z w : R) :
    4 * (x ^ 2 + y ^ 2 + z ^ 2 + 6 * w ^ 2) *
      (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 + w ^ 4 - 4 * x * y * z * w) =
    24 * (w ^ 3 - x * y * z) ^ 2 +
    (2 * x * w ^ 2 - 4 * y * z * w + x * (y ^ 2 + z ^ 2)) ^ 2 +
    (2 * y * w ^ 2 - 4 * x * z * w + y * (z ^ 2 + x ^ 2)) ^ 2 +
    (2 * z * w ^ 2 - 4 * x * y * w + z * (x ^ 2 + y ^ 2)) ^ 2 +
    3 * (x * (y ^ 2 - z ^ 2)) ^ 2 +
    3 * (y * (z ^ 2 - x ^ 2)) ^ 2 +
    3 * (z * (x ^ 2 - y ^ 2)) ^ 2 := by
  ring

/-- The 5 bad-locus basepoints `a_i = (i, i^2, i^3, 2 i^4)` (`i = 0..4`) for benchmark `J`. -/
def jPoint (i : Fin 5) : Fin 4 → ℝ :=
  let k : ℝ := (i.val : ℝ)
  ![k, k ^ 2, k ^ 3, 2 * k ^ 4]

/-- Degree-20 homogeneous product `F(s, z) = ∏_{i < 5} C_4(z - s a_i)` in `MvPolynomial (Fin 7) ℝ`
with variables `(s, z_0, z_1, z_2, z_3, r, v)`. -/
noncomputable def jFMv : MvPolynomial (Fin 7) ℝ :=
  ∏ i : Fin 5,
    let x0 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 1 - MvPolynomial.C (jPoint i 0) * MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 2 - MvPolynomial.C (jPoint i 1) * MvPolynomial.X 0
    let x2 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 3 - MvPolynomial.C (jPoint i 2) * MvPolynomial.X 0
    let x3 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 4 - MvPolynomial.C (jPoint i 3) * MvPolynomial.X 0
    x0 ^ 2 * x1 ^ 2 + x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x2 ^ 2 + x3 ^ 4 - 4 * x0 * x1 * x2 * x3

/-- Strictly positive degree-4 remainder `G(r, v) = r^2 + (r v - 1)^2` in `MvPolynomial (Fin 7) ℝ`. -/
noncomputable def jGMv : MvPolynomial (Fin 7) ℝ :=
  MvPolynomial.X 5 ^ 2 + (MvPolynomial.X 5 * MvPolynomial.X 6 - 1) ^ 2

/-- The 7-variable degree-20 benchmark `J(s, z, r, v) = F(s, z) + G(r, v)` in `MvPolynomial (Fin 7) ℝ`. -/
noncomputable def jPolyMv : MvPolynomial (Fin 7) ℝ :=
  jFMv + jGMv

private lemma choi4_eval_nonneg (x0 x1 x2 x3 : ℝ) :
    0 ≤ x0 ^ 2 * x1 ^ 2 + x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x2 ^ 2 + x3 ^ 4 -
      4 * x0 * x1 * x2 * x3 := by
  have hsq : 0 ≤ (|x0 * x1| - |x1 * x2|) ^ 2 + (|x0 * x2| - x3 ^ 2) ^ 2 +
      2 * (Real.sqrt (|x0 * x1| * |x1 * x2|) - Real.sqrt (|x0 * x2| * x3 ^ 2)) ^ 2 := by
    positivity
  have h12 : |x0 * x1| * |x1 * x2| ≥ 0 := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h34 : |x0 * x2| * x3 ^ 2 ≥ 0 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hprod : Real.sqrt (|x0 * x1| * |x1 * x2|) * Real.sqrt (|x0 * x2| * x3 ^ 2) =
      |x0 * x1 * x2 * x3| := by
    rw [← Real.sqrt_mul h12]
    have hmul : (|x0 * x1| * |x1 * x2|) * (|x0 * x2| * x3 ^ 2) = (x0 * x1 * x2 * x3) ^ 2 := by
      have h3 : x3 ^ 2 = |x3| ^ 2 := (sq_abs x3).symm
      rw [h3]
      simp only [abs_mul]
      have s0 : |x0| ^ 2 = x0 ^ 2 := sq_abs x0
      have s1 : |x1| ^ 2 = x1 ^ 2 := sq_abs x1
      have s2 : |x2| ^ 2 = x2 ^ 2 := sq_abs x2
      have s3 : |x3| ^ 2 = x3 ^ 2 := sq_abs x3
      calc |x0| * |x1| * (|x1| * |x2|) * (|x0| * |x2| * |x3| ^ 2)
          = |x0| ^ 2 * |x1| ^ 2 * |x2| ^ 2 * |x3| ^ 2 := by ring
        _ = x0 ^ 2 * x1 ^ 2 * x2 ^ 2 * x3 ^ 2 := by rw [s0, s1, s2, s3]
        _ = (x0 * x1 * x2 * x3) ^ 2 := by ring
    rw [hmul, Real.sqrt_sq_eq_abs]
  have hlin : (Real.sqrt (|x0 * x1| * |x1 * x2|) - Real.sqrt (|x0 * x2| * x3 ^ 2)) ^ 2 =
      |x0 * x1| * |x1 * x2| + |x0 * x2| * x3 ^ 2 - 2 * |x0 * x1 * x2 * x3| := by
    calc
      (Real.sqrt (|x0 * x1| * |x1 * x2|) - Real.sqrt (|x0 * x2| * x3 ^ 2)) ^ 2
          = Real.sqrt (|x0 * x1| * |x1 * x2|) ^ 2 + Real.sqrt (|x0 * x2| * x3 ^ 2) ^ 2 -
            2 * (Real.sqrt (|x0 * x1| * |x1 * x2|) * Real.sqrt (|x0 * x2| * x3 ^ 2)) := by ring
      _ = |x0 * x1| * |x1 * x2| + |x0 * x2| * x3 ^ 2 - 2 * |x0 * x1 * x2 * x3| := by
            rw [Real.sq_sqrt h12, Real.sq_sqrt h34, hprod]
  have hle_abs : x0 * x1 * x2 * x3 ≤ |x0 * x1 * x2 * x3| := le_abs_self _
  have habs_sq1 : |x0 * x1| ^ 2 = x0 ^ 2 * x1 ^ 2 := by rw [sq_abs]; ring
  have habs_sq2 : |x1 * x2| ^ 2 = x1 ^ 2 * x2 ^ 2 := by rw [sq_abs]; ring
  have habs_sq3 : |x0 * x2| ^ 2 = x0 ^ 2 * x2 ^ 2 := by rw [sq_abs]; ring
  rw [hlin] at hsq
  nlinarith

lemma jPolyMv_eval_pos (v : Fin 7 → ℝ) : 0 < MvPolynomial.eval v jPolyMv := by
  have hF : 0 ≤ MvPolynomial.eval v jFMv := by
    unfold jFMv
    rw [map_prod]
    exact Finset.prod_nonneg fun i _ => by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      exact choi4_eval_nonneg _ _ _ _
  have hG : 0 < MvPolynomial.eval v jGMv := by
    unfold jGMv
    simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X]
    by_cases hr : v 5 = 0
    · rw [hr]; norm_num
    · have : 0 < v 5 ^ 2 := sq_pos_of_ne_zero hr
      have : 0 ≤ (v 5 * v 6 - 1) ^ 2 := sq_nonneg _
      linarith
  unfold jPolyMv
  rw [map_add]
  linarith

lemma jFMv_totalDeg_eq_20 :
    ∀ α ∈ jFMv.support, totalDeg α = 20 := by
  have hfactor : ∀ i : Fin 5, ∀ α ∈ (
      let x0 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 1 - MvPolynomial.C (jPoint i 0) * MvPolynomial.X 0
      let x1 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 2 - MvPolynomial.C (jPoint i 1) * MvPolynomial.X 0
      let x2 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 3 - MvPolynomial.C (jPoint i 2) * MvPolynomial.X 0
      let x3 : MvPolynomial (Fin 7) ℝ := MvPolynomial.X 4 - MvPolynomial.C (jPoint i 3) * MvPolynomial.X 0
      x0 ^ 2 * x1 ^ 2 + x1 ^ 2 * x2 ^ 2 + x0 ^ 2 * x2 ^ 2 + x3 ^ 4 - 4 * x0 * x1 * x2 * x3).support,
      totalDeg α = 4 := by
    intro i
    have hlin : ∀ (k : Fin 7) (c : ℝ),
        ∀ α ∈ (MvPolynomial.X k - MvPolynomial.C c * MvPolynomial.X 0 : MvPolynomial (Fin 7) ℝ).support,
          totalDeg α = 1 := by
      intro k c α hα
      rw [sub_eq_add_neg] at hα
      rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
      · exact support_X_totalDeg_le k α h1
      · rw [MvPolynomial.support_neg] at h2
        by_contra hne
        have hc : MvPolynomial.coeff α (MvPolynomial.C c * MvPolynomial.X 0) = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases ha : ab.1 ∈ (MvPolynomial.C c : MvPolynomial (Fin 7) ℝ).support
          · by_cases hb : ab.2 ∈ (MvPolynomial.X 0 : MvPolynomial (Fin 7) ℝ).support
            · exfalso
              apply hne
              rw [← hsum, totalDeg_add, support_C_totalDeg_eq_zero c ab.1 ha,
                support_X_totalDeg_le 0 ab.2 hb]
            · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
          · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
        exact MvPolynomial.mem_support_iff.mp h2 hc
    have hmul_eq : ∀ {d1 d2 : ℕ} {p q : MvPolynomial (Fin 7) ℝ},
        (∀ α ∈ p.support, totalDeg α = d1) → (∀ β ∈ q.support, totalDeg β = d2) →
        ∀ γ ∈ (p * q).support, totalDeg γ = d1 + d2 := by
      intro d1 d2 p q hp hq γ hγ
      by_contra hne
      have hc : MvPolynomial.coeff γ (p * q) = 0 := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum := Finset.mem_antidiagonal.mp hab
        by_cases ha : ab.1 ∈ p.support
        · by_cases hb : ab.2 ∈ q.support
          · exfalso; apply hne
            rw [← hsum, totalDeg_add, hp ab.1 ha, hq ab.2 hb]
          · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
      exact MvPolynomial.mem_support_iff.mp hγ hc
    have hadd_eq : ∀ {d : ℕ} {p q : MvPolynomial (Fin 7) ℝ},
        (∀ α ∈ p.support, totalDeg α = d) → (∀ β ∈ q.support, totalDeg β = d) →
        ∀ γ ∈ (p + q).support, totalDeg γ = d := by
      intro d p q hp hq γ hγ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h1 | h2
      · exact hp γ h1
      · exact hq γ h2
    have hsub_eq : ∀ {d : ℕ} {p q : MvPolynomial (Fin 7) ℝ},
        (∀ α ∈ p.support, totalDeg α = d) → (∀ β ∈ q.support, totalDeg β = d) →
        ∀ γ ∈ (p - q).support, totalDeg γ = d := by
      intro d p q hp hq
      rw [sub_eq_add_neg]
      exact hadd_eq hp fun β hβ => hq β (by rwa [MvPolynomial.support_neg] at hβ)
    have hsq_eq : ∀ {p : MvPolynomial (Fin 7) ℝ},
        (∀ α ∈ p.support, totalDeg α = 1) → ∀ γ ∈ (p ^ 2).support, totalDeg γ = 2 := by
      intro p hp; rw [sq]; exact hmul_eq hp hp
    have hpow4_eq : ∀ {p : MvPolynomial (Fin 7) ℝ},
        (∀ α ∈ p.support, totalDeg α = 1) → ∀ γ ∈ (p ^ 4).support, totalDeg γ = 4 := by
      intro p hp
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact hmul_eq (hsq_eq hp) (hsq_eq hp)
    have hx0 := hlin 1 (jPoint i 0)
    have hx1 := hlin 2 (jPoint i 1)
    have hx2 := hlin 3 (jPoint i 2)
    have hx3 := hlin 4 (jPoint i 3)
    have h4 : ∀ α ∈ (4 : MvPolynomial (Fin 7) ℝ).support, totalDeg α = 0 := fun α hα =>
      support_C_totalDeg_eq_zero (n := 7) 4 α (by rw [map_ofNat]; exact hα)
    exact hsub_eq
      (hadd_eq (hadd_eq (hadd_eq (hmul_eq (hsq_eq hx0) (hsq_eq hx1))
        (hmul_eq (hsq_eq hx1) (hsq_eq hx2)))
        (hmul_eq (hsq_eq hx0) (hsq_eq hx2)))
        (hpow4_eq hx3))
      (hmul_eq (hmul_eq (hmul_eq (hmul_eq h4 hx0) hx1) hx2) hx3)
  have hprod_eq : ∀ (s : Finset (Fin 5)) (f : Fin 5 → MvPolynomial (Fin 7) ℝ),
      (∀ i ∈ s, ∀ α ∈ (f i).support, totalDeg α = 4) →
      ∀ γ ∈ (∏ i ∈ s, f i).support, totalDeg γ = 4 * s.card := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
        intro γ hγ
        simp only [Finset.prod_empty, Finset.card_empty, mul_zero] at hγ ⊢
        exact support_C_totalDeg_eq_zero 1 γ (by simpa using hγ)
    | insert a s hnot ih =>
        rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
        intro γ hγ
        by_contra hne
        have hc : MvPolynomial.coeff γ (f a * ∏ i ∈ s, f i) = 0 := by
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab => ?_
          have hsum := Finset.mem_antidiagonal.mp hab
          by_cases ha : ab.1 ∈ (f a).support
          · by_cases hb : ab.2 ∈ (∏ i ∈ s, f i).support
            · exfalso; apply hne
              have h1 := hf a (Finset.mem_insert_self a s) ab.1 ha
              have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) ab.2 hb
              rw [← hsum, totalDeg_add, h1, h2]; ring
            · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
          · rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]
        exact MvPolynomial.mem_support_iff.mp hγ hc
  unfold jFMv
  exact hprod_eq Finset.univ _ (fun i _ => hfactor i)

lemma jGMv_totalDeg_le_4 : ∀ α ∈ jGMv.support, totalDeg α ≤ 4 := by
  unfold jGMv
  have hx5 : ∀ α ∈ (MvPolynomial.X 5 : MvPolynomial (Fin 7) ℝ).support, totalDeg α ≤ 1 :=
    fun α h => le_of_eq (support_X_totalDeg_le 5 α h)
  have hx6 : ∀ α ∈ (MvPolynomial.X 6 : MvPolynomial (Fin 7) ℝ).support, totalDeg α ≤ 1 :=
    fun α h => le_of_eq (support_X_totalDeg_le 6 α h)
  have h1 : ∀ α ∈ (1 : MvPolynomial (Fin 7) ℝ).support, totalDeg α ≤ 2 := fun α h => by
    have := support_C_totalDeg_eq_zero (n := 7) 1 α (by simpa using h); omega
  refine support_add_totalDeg_le ?_ ?_
  · intro α hα
    have := support_pow_totalDeg_le hx5 2 α hα; omega
  · have h56 := support_sub_totalDeg_le (support_mul_totalDeg_le hx5 hx6) h1
    intro α hα
    have := support_pow_totalDeg_le h56 2 α hα; omega

lemma j_cross_factor_pos (i j : Fin 5) (hne : i ≠ j) :
    let u := fun k : Fin 4 => jPoint i k - jPoint j k
    0 < u 0 ^ 2 * u 1 ^ 2 + u 1 ^ 2 * u 2 ^ 2 + u 0 ^ 2 * u 2 ^ 2 + u 3 ^ 4 -
      4 * u 0 * u 1 * u 2 * u 3 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hne
    | (dsimp only [jPoint]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)

end Max.Hypotheses.NonSos.BadLocusSevenPoint
