import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Algebraic 3x3 Schur `det >= 0`, Proper-Minor Traps, and Congruence Compression

Mechanizes pure-algebraic 3x3 Schur-complement nonnegativity over any ordered
field (`det3_nonneg_of_quad_nonneg`, bridged to `posSemidef_det_fin3_nonneg`
without `Complex` or spectral theory), refutations of 2x2-only and all-proper-minor
PSD criteria (`trap3x3`, `trapBStar = P^T A P`), integer congruence compression
`posSemidef_of_integer_compression`, the rational `-27` minor infeasibility
certificate for `pencilA` (and `congP^T * pencilA * congP`), and the degree-4
single-minor infeasibility proof for depth-2 `pencilA3`.
-/

namespace Max.Hypotheses.Lmi.SchurProperMinorTraps

open scoped BigOperators Matrix

set_option autoImplicit false

noncomputable section

/-- Pure-algebraic 3x3 Schur-complement nonnegativity over any ordered field:
if a symmetric 3x3 quadratic form is nonnegative everywhere, then its determinant
is nonnegative. Uses only `discrim_le_zero` (zero spectral theory or `Complex`). -/
theorem det3_nonneg_of_quad_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d e f : K}
    (h : ∀ x y z : K,
      0 ≤ a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z) :
    0 ≤ a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2 := by
  have ha : 0 ≤ a := by
    have h1 := h 1 0 0
    have heq : a * (1 : K) ^ 2 + d * 0 ^ 2 + f * 0 ^ 2 +
        2 * b * 1 * 0 + 2 * c * 1 * 0 + 2 * e * 0 * 0 = a := by ring
    linarith
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hne
      have hbad := h (-(d + 1) / (2 * b)) 1 0
      have h2b : (2 * b : K) ≠ 0 := mul_ne_zero two_ne_zero hne
      have heq : (0 : K) * (-(d + 1) / (2 * b)) ^ 2 + d * 1 ^ 2 + f * 0 ^ 2 +
          2 * b * (-(d + 1) / (2 * b)) * 1 + 2 * c * (-(d + 1) / (2 * b)) * 0 +
          2 * e * 1 * 0 = -1 := by
        field_simp [h2b]
        ring
      linarith
    have hc0 : c = 0 := by
      by_contra hne
      have hbad := h (-(f + 1) / (2 * c)) 0 1
      have h2c : (2 * c : K) ≠ 0 := mul_ne_zero two_ne_zero hne
      have heq : (0 : K) * (-(f + 1) / (2 * c)) ^ 2 + d * 0 ^ 2 + f * 1 ^ 2 +
          2 * b * (-(f + 1) / (2 * c)) * 0 + 2 * c * (-(f + 1) / (2 * c)) * 1 +
          2 * e * 0 * 1 = -1 := by
        field_simp [h2c]
        ring
      linarith
    rw [hb0, hc0]
    norm_num
  · -- Schur complement: evaluate at `x = -b*Y - c*Z`, `y = a*Y`, `z = a*Z`, yielding
    -- `a * ((a*d - b^2)*Y^2 + 2*(a*e - b*c)*Y*Z + (a*f - c^2)*Z^2) >= 0`.
    have hschur : ∀ Y : K,
        0 ≤ (a * d - b ^ 2) * (Y * Y) + (2 * (a * e - b * c)) * Y + (a * f - c ^ 2) := by
      intro Y
      have hv := h (-b * Y - c) (a * Y) a
      have hid :
          a * (-b * Y - c) ^ 2 + d * (a * Y) ^ 2 + f * a ^ 2 +
          2 * b * (-b * Y - c) * (a * Y) + 2 * c * (-b * Y - c) * a +
          2 * e * (a * Y) * a =
          a * ((a * d - b ^ 2) * (Y * Y) + (2 * (a * e - b * c)) * Y + (a * f - c ^ 2)) := by
        ring
      rw [hid] at hv
      exact nonneg_of_mul_nonneg_right hv ha_pos
    have hdisc := discrim_le_zero hschur
    unfold discrim at hdisc
    have hrel :
        (2 * (a * e - b * c)) ^ 2 - 4 * (a * d - b ^ 2) * (a * f - c ^ 2) =
        -(4 * a) * (a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) := by
      ring
    rw [hrel] at hdisc
    have h4a : (0 : K) < 4 * a := by positivity
    nlinarith

/-- Bridge from `det3_nonneg_of_quad_nonneg` to `Matrix.PosSemidef.det_fin3_nonneg`
on `Matrix (Fin 3) (Fin 3) ℝ`, avoiding `Mathlib.Analysis.Matrix.PosDef` completely. -/
theorem posSemidef_det_fin3_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) :
    0 ≤ A.det := by
  have hsym : A.IsHermitian := hA.isHermitian
  have h01 : A 1 0 = A 0 1 := by simpa using congr_fun (congr_fun hsym 0) 1
  have h02 : A 2 0 = A 0 2 := by simpa using congr_fun (congr_fun hsym 0) 2
  have h12 : A 2 1 = A 1 2 := by simpa using congr_fun (congr_fun hsym 1) 2
  have hquad : ∀ x y z : ℝ,
      0 ≤ A 0 0 * x ^ 2 + A 1 1 * y ^ 2 + A 2 2 * z ^ 2 +
          2 * A 0 1 * x * y + 2 * A 0 2 * x * z + 2 * A 1 2 * y * z := by
    intro x y z
    have hv := hA.dotProduct_mulVec_nonneg ![x, y, z]
    have hexpand :
        dotProduct (star ![x, y, z]) (A.mulVec ![x, y, z]) =
        A 0 0 * x ^ 2 + A 1 1 * y ^ 2 + A 2 2 * z ^ 2 +
        2 * A 0 1 * x * y + 2 * A 0 2 * x * z + 2 * A 1 2 * y * z := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h01, h02, h12]
      ring
    linarith
  have hdet_eq :
      A.det =
      A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 -
      A 0 0 * A 1 2 ^ 2 - A 1 1 * A 0 2 ^ 2 - A 2 2 * A 0 1 ^ 2 := by
    rw [Matrix.det_fin_three, h01, h02, h12]
    ring
  rw [hdet_eq]
  exact det3_nonneg_of_quad_nonneg hquad

/-- H2 counterexample: 3x3 symmetric matrix with all 1x1 minors `= 4 > 0` and all
three 2x2 principal minors `= 7 > 0`, yet `det = -98 < 0` and non-PSD. -/
def trap3x3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, 3, -3; 3, 4, 3; -3, 3, 4]

theorem strict_2x2_minors_not_psd_3x3 :
    (trap3x3 0 0 * trap3x3 1 1 - trap3x3 0 1 ^ 2 = 7) ∧
    (trap3x3 0 0 * trap3x3 2 2 - trap3x3 0 2 ^ 2 = 7) ∧
    (trap3x3 1 1 * trap3x3 2 2 - trap3x3 1 2 ^ 2 = 7) ∧
    trap3x3.det = -98 ∧
    ¬ trap3x3.PosSemidef := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [trap3x3]; norm_num
  · simp [trap3x3]; norm_num
  · simp [trap3x3]; norm_num
  · rw [Matrix.det_fin_three]
    simp [trap3x3]
    norm_num
  · intro hpsd
    have hdet := posSemidef_det_fin3_nonneg hpsd
    rw [Matrix.det_fin_three] at hdet
    simp [trap3x3] at hdet
    norm_num at hdet

/-- Original 4x4 irrational-separator pencil `A(u, v, w, r, a, b, c, d)`. -/
def pencilA (u v w r a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1 - 2 * u - 2 * w, r, a, b;
     r, -1 + u, c, d;
     a, c, -1 + v, w;
     b, d, w, -1 - 4 * r - 2 * v]

/-- Invertible integer congruence matrix `P` (`det P = -3456`) forming the
proper-principal-minor trap `B = P^T A P`. -/
def congP : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
     8, 8, -4, -4;
     6, -6, 6, -6;
     6, -6, -6, 6]

/-- Exact scaled integer inverse `Q = 24 * P^(-1)` satisfying `P * Q = 24 * I`
and `Q^T * B * Q = 576 * A` with zero matrix inversion. -/
def compQ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![4, 1, 1, 1;
     4, 1, -1, -1;
     8, -1, 1, -1;
     8, -1, -1, 1]

/-- H2b trap point `B* = P^T A(2, 2, 0, -2, 0, 0, 0, 0) P`: every proper principal
minor of order 1, 2, and 3 is strictly positive, yet `det B* = -322486272 < 0`. -/
def trapBStar : Matrix (Fin 4) (Fin 4) ℝ :=
  congPᵀ * pencilA 2 2 0 (-2) 0 0 0 0 * congP

theorem trapBStar_explicit_entries :
    trapBStar =
      !![171, -117, -117, 27;
         -117, 171, 27, -117;
         -117, 27, 171, -117;
         27, -117, -117, 171] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trapBStar, congP, pencilA, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem congruent_4x4_proper_minors_pos_det_neg :
    (∀ i : Fin 4, trapBStar i i = 171) ∧
    (trapBStar 0 0 * trapBStar 1 1 - trapBStar 0 1 ^ 2 = 15552) ∧
    (trapBStar 0 0 * trapBStar 2 2 - trapBStar 0 2 ^ 2 = 15552) ∧
    (trapBStar 0 0 * trapBStar 3 3 - trapBStar 0 3 ^ 2 = 28512) ∧
    (trapBStar 1 1 * trapBStar 2 2 - trapBStar 1 2 ^ 2 = 28512) ∧
    (trapBStar 1 1 * trapBStar 3 3 - trapBStar 1 3 ^ 2 = 15552) ∧
    (trapBStar 2 2 * trapBStar 3 3 - trapBStar 2 3 ^ 2 = 15552) ∧
    ((trapBStar.submatrix ![0, 1, 2] ![0, 1, 2]).det = 933120) ∧
    ((trapBStar.submatrix ![0, 1, 3] ![0, 1, 3]).det = 933120) ∧
    ((trapBStar.submatrix ![0, 2, 3] ![0, 2, 3]).det = 933120) ∧
    ((trapBStar.submatrix ![1, 2, 3] ![1, 2, 3]).det = 933120) ∧
    trapBStar.det = -322486272 ∧
    ¬ trapBStar.PosSemidef := by
  have hB := trapBStar_explicit_entries
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hB]
    fin_cases i <;> norm_num
  · rw [hB]; simp; norm_num
  · rw [hB]; simp; norm_num
  · rw [hB]; simp; norm_num
  · rw [hB]; simp; norm_num
  · rw [hB]; simp; norm_num
  · rw [hB]; simp; norm_num
  · rw [hB, Matrix.det_fin_three]; simp [Matrix.submatrix]; norm_num
  · rw [hB, Matrix.det_fin_three]; simp [Matrix.submatrix]; norm_num
  · rw [hB, Matrix.det_fin_three]; simp [Matrix.submatrix]; norm_num
  · rw [hB, Matrix.det_fin_three]; simp [Matrix.submatrix]; norm_num
  · have hdetP : congP.det = -3456 := by
      rw [Matrix.det_succ_row_zero]
      simp [congP, Matrix.submatrix, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
      norm_num
    have hdetA : (pencilA 2 2 0 (-2) 0 0 0 0).det = -27 := by
      rw [Matrix.det_succ_row_zero]
      simp [pencilA, Matrix.submatrix, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
      norm_num
    unfold trapBStar
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP, hdetA]
    norm_num
  · intro hpsd
    -- Witness vector `v = ![1, 1, 1, 1]` gives `v^T B* v = -144 < 0`.
    have hv := hpsd.dotProduct_mulVec_nonneg ![1, 1, 1, 1]
    rw [hB] at hv
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four] at hv
    norm_num at hv

/-- H2a positive repair: integer congruence compression `Q^T * B * Q = s • A` with
strictly positive `s > 0` transfers PSD from `B` to `A` with zero matrix inversion. -/
theorem posSemidef_of_integer_compression {n : ℕ}
    {Q B A : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hs : 0 < s)
    (hcomp : Qᵀ * B * Q = s • A)
    (hB : B.PosSemidef) :
    A.PosSemidef := by
  have hQBQ : (Qᵀ * B * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.conjTranspose_mul_mul_same Q
  rw [hcomp] at hQBQ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · have hsym : (s • A)ᴴ = s • A := hQBQ.isHermitian
    have hsym' : s • Aᴴ = s • A := by simpa using hsym
    exact smul_right_injective _ (ne_of_gt hs) hsym'
  · intro x
    have hx := hQBQ.dotProduct_mulVec_nonneg x
    have hmul : dotProduct (star x) ((s • A).mulVec x) = s * dotProduct (star x) (A.mulVec x) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hmul] at hx
    exact nonneg_of_mul_nonneg_right hx hs

/-- H2a rational minor infeasibility certificate for `pencilA`: the exact `-27`
identity in the 1x1 and 2x2 principal minors proves `pencilA` is never PSD. -/
theorem a4_rational_minor_infeasible (u v w r a b c d : ℝ) :
    ¬ (pencilA u v w r a b c d).PosSemidef := by
  intro hpsd
  have hquad : ∀ x : Fin 4 → ℝ, 0 ≤ dotProduct x ((pencilA u v w r a b c d).mulVec x) := by
    intro x
    simpa using hpsd.dotProduct_mulVec_nonneg x
  set d0 := -1 - 2 * u - 2 * w
  set d1 := -1 + u
  set d2 := -1 + v
  set d3 := -1 - 4 * r - 2 * v
  have hd0 : 0 ≤ d0 := by
    have h := hquad ![1, 0, 0, 0]
    simp [pencilA, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h
    linarith
  have hd1 : 0 ≤ d1 := by
    have h := hquad ![0, 1, 0, 0]
    simp [pencilA, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h
    linarith
  have hd2 : 0 ≤ d2 := by
    have h := hquad ![0, 0, 1, 0]
    simp [pencilA, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h
    linarith
  have hd3 : 0 ≤ d3 := by
    have h := hquad ![0, 0, 0, 1]
    simp [pencilA, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h
    linarith
  have hq12 : 0 ≤ d0 * d1 - r ^ 2 := by
    have h2 : ∀ t : ℝ, 0 ≤ d0 * (t * t) + (2 * r) * t + d1 := by
      intro t
      have h := hquad ![t, 1, 0, 0]
      simp [pencilA, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h
      have heq :
          t * (t * (-1 - 2 * u - 2 * w) + r) + (t * r + (-1 + u)) =
          d0 * (t * t) + (2 * r) * t + d1 := by
        dsimp only [d0, d1]; ring
      linarith
    have hdisc := discrim_le_zero h2
    unfold discrim at hdisc
    nlinarith
  have hq34 : 0 ≤ d2 * d3 - w ^ 2 := by
    have h2 : ∀ t : ℝ, 0 ≤ d2 * (t * t) + (2 * w) * t + d3 := by
      intro t
      have h := hquad ![0, 0, t, 1]
      simp [pencilA, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h
      have heq :
          t * (t * (-1 + v) + w) + (t * w + (-1 - 4 * r - 2 * v)) =
          d2 * (t * t) + (2 * w) * t + d3 := by
        dsimp only [d2, d3]; ring
      linarith
    have hdisc := discrim_le_zero h2
    unfold discrim at hdisc
    nlinarith
  have hid :
      16 * (d0 * d1 - r ^ 2) + 8 * (d2 * d3 - w ^ 2) +
      2 * (d0 - 2 * d1) ^ 2 + (2 * d2 - d3) ^ 2 +
      12 * d0 + 24 * d1 + 12 * d2 + 6 * d3 = -27 := by
    dsimp only [d0, d1, d2, d3]
    ring
  nlinarith [sq_nonneg (d0 - 2 * d1), sq_nonneg (2 * d2 - d3)]

/-- H2b compression escape: `compQ` compresses the congruence trap `P^T A P` back
to `576 • A`, proving `P^T A P` is infeasible everywhere despite all proper minors
being positive at `(2, 2, -2)`. -/
theorem congP_mul_compQ : congP * compQ = (24 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [congP, compQ, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem congruent_pencilB_infeasible (u v w r a b c d : ℝ) :
    ¬ (congPᵀ * pencilA u v w r a b c d * congP).PosSemidef := by
  intro hB
  have hcomp :
      compQᵀ * (congPᵀ * pencilA u v w r a b c d * congP) * compQ =
      (576 : ℝ) • pencilA u v w r a b c d := by
    have hPQ : congP * compQ = (24 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := congP_mul_compQ
    have hQTP : compQᵀ * congPᵀ = (24 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_smul, Matrix.transpose_one]
    calc
      compQᵀ * (congPᵀ * pencilA u v w r a b c d * congP) * compQ
          = (compQᵀ * congPᵀ) * pencilA u v w r a b c d * (congP * compQ) := by
            simp only [Matrix.mul_assoc]
      _ = ((24 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * pencilA u v w r a b c d *
            ((24 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
            rw [hQTP, hPQ]
      _ = (576 : ℝ) • pencilA u v w r a b c d := by
            simp [smul_smul]
            norm_num
  exact a4_rational_minor_infeasible u v w r a b c d
    (posSemidef_of_integer_compression (by norm_num) hcomp hB)

/-- Depth-2 3x3 pencil `A_3(x, y) = !![0, x, 0; x, y, 1; 0, 1, x]`, whose minimum
single-minor infeasibility degree is 4 (`-1 = (x y - 1)^2 + 2(x y - 1) + y^2(-x^2)`). -/
def pencilA3 (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, x, 0; x, y, 1; 0, 1, x]

theorem a3_depth2_minor_infeasible (x y : ℝ) :
    ¬ (pencilA3 x y).PosSemidef := by
  intro hpsd
  have hquad : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((pencilA3 x y).mulVec v) := by
    intro v
    simpa using hpsd.dotProduct_mulVec_nonneg v
  have hg12 : 0 ≤ -x ^ 2 := by
    have h2 : ∀ t : ℝ, 0 ≤ (0 : ℝ) * (t * t) + (2 * x) * t + y := by
      intro t
      have h := hquad ![t, 1, 0]
      simp [pencilA3, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h
      linarith
    have hdisc := discrim_le_zero h2
    unfold discrim at hdisc
    nlinarith
  have hg23 : 0 ≤ x * y - 1 := by
    have h2 : ∀ t : ℝ, 0 ≤ y * (t * t) + 2 * t + x := by
      intro t
      have h := hquad ![0, t, 1]
      simp [pencilA3, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h
      have heq : t * (t * y + 1) + (t + x) = y * (t * t) + 2 * t + x := by ring
      linarith
    have hdisc := discrim_le_zero h2
    unfold discrim at hdisc
    nlinarith
  have hid : (x * y - 1) ^ 2 + 2 * (x * y - 1) + y ^ 2 * (-x ^ 2) = -1 := by ring
  nlinarith [sq_nonneg (x * y - 1), sq_nonneg y]

end

end Max.Hypotheses.Lmi.SchurProperMinorTraps
