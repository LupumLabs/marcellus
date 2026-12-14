import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Residual certificates for represented inverse applications

The matrix in the residual is the operator represented by the stored factors in the
declared coordinates. The estimates apply to the returned vectors, interpreted exactly.
Enclosing the residual arithmetic and transporting it through numerical coordinate maps
are separate obligations. -/

namespace Mhd.AppliedInverseCertificate

open Matrix

variable {velocity current : Type*} [Fintype velocity] [Fintype current]

/-- Squared energy of a vector in a real symmetric positive definite metric. -/
def energySq {n : Type*} [Fintype n] (H : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (H *ᵥ x)

/-- The reconstructed mixed matrix with the negative resistance in the current row. -/
def signedMatrix (A : Matrix velocity velocity ℝ) (R : Matrix current current ℝ)
    (F : Matrix current velocity ℝ) : Matrix (velocity ⊕ current) (velocity ⊕ current) ℝ :=
  fromBlocks A Fᵀ F (-R)

variable [DecidableEq velocity] [DecidableEq current]

/-- The positive Schur operator underlying the signed current extraction. -/
noncomputable def currentSchur (A : Matrix velocity velocity ℝ) (R : Matrix current current ℝ)
    (F : Matrix current velocity ℝ) : Matrix current current ℝ :=
  R + F * A⁻¹ * Fᵀ

omit [DecidableEq current] in
theorem currentSchur_pos {A : Matrix velocity velocity ℝ} {R : Matrix current current ℝ}
    (hA : A.PosDef) (hR : R.PosDef) (F : Matrix current velocity ℝ) :
    (currentSchur A R F).PosDef := by
  refine hR.add_posSemidef ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hA.inv.posSemidef.mul_mul_conjTranspose_same F

private theorem energy_pullback {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m m ℝ)
    (L : Matrix m n ℝ) (x : n → ℝ) :
    energySq H (L *ᵥ x) = energySq (Lᵀ * H * L) x := by
  unfold energySq
  rw [← mulVec_mulVec x (Lᵀ * H) L, ← mulVec_mulVec (L *ᵥ x) Lᵀ H, dotProduct_mulVec x Lᵀ,
    vecMul_transpose]

private theorem energy_neg {n : Type*} [Fintype n] (H : Matrix n n ℝ) (x : n → ℝ) :
    energySq H (-x) = energySq H x := by
  simp only [energySq, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

omit [DecidableEq velocity] [DecidableEq current] in
private theorem energy_blocks (H : Matrix velocity velocity ℝ) (T : Matrix current current ℝ)
    (v : velocity → ℝ) (z : current → ℝ) :
    energySq (fromBlocks H 0 0 T) (Sum.elim v z) = energySq H v + energySq T z := by
  simp [energySq, fromBlocks_mulVec, Function.comp_def, sumElim_dotProduct_sumElim]

private theorem inverse_action {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (positive : H.PosDef) (x : n → ℝ) : H *ᵥ (H⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv H (H.isUnit_iff_isUnit_det.mp positive.isUnit), one_mulVec]

omit [DecidableEq velocity] [DecidableEq current] in
private theorem signed_matrix_action (A : Matrix velocity velocity ℝ) (R : Matrix current current ℝ)
    (F : Matrix current velocity ℝ) (v : velocity → ℝ) (z : current → ℝ) :
    signedMatrix A R F *ᵥ Sum.elim v z =
      Sum.elim (A *ᵥ v + Fᵀ *ᵥ z) (F *ᵥ v - R *ᵥ z) := by
  ext i
  cases i <;> simp [signedMatrix, fromBlocks_mulVec, Function.comp_def, sub_eq_add_neg, neg_mulVec]

/-- The negative current-only load gives the positive Schur inverse action. -/
theorem signed_current_response {A : Matrix velocity velocity ℝ} {R : Matrix current current ℝ}
    (hA : A.PosDef) (hR : R.PosDef) (F : Matrix current velocity ℝ) (f : current → ℝ) :
    let z := (currentSchur A R F)⁻¹ *ᵥ f
    let v := -(A⁻¹ *ᵥ (Fᵀ *ᵥ z))
    signedMatrix A R F *ᵥ Sum.elim v z = Sum.elim (0 : velocity → ℝ) (-f) := by
  dsimp only
  let z := (currentSchur A R F)⁻¹ *ᵥ f
  change signedMatrix A R F *ᵥ Sum.elim (-(A⁻¹ *ᵥ (Fᵀ *ᵥ z))) z = _
  rw [signed_matrix_action, mulVec_neg, inverse_action hA, neg_add_cancel, mulVec_neg]
  congr 1
  have current : currentSchur A R F *ᵥ z = f := inverse_action (currentSchur_pos hA hR F) f
  rw [← current]
  simp only [currentSchur, add_mulVec, ← mulVec_mulVec, neg_add_rev, sub_eq_add_neg]

/-- The residual metric pulls back to the two positive Schur energies. The opposite
signs of the mixed rows cancel the cross terms. -/
private theorem signed_residual_metric {A : Matrix velocity velocity ℝ}
    {R : Matrix current current ℝ} (hA : A.PosDef) (hR : R.PosDef) (F : Matrix current velocity ℝ) :
    (signedMatrix A R F)ᵀ * fromBlocks A⁻¹ 0 0 R⁻¹ * signedMatrix A R F =
      fromBlocks (A + Fᵀ * R⁻¹ * F) 0 0 (currentSchur A R F) := by
  have symA : Aᵀ = A := (isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have symR : Rᵀ = R := (isHermitian_iff_isSymm.mp hR.isHermitian).eq
  have aUnit := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have rUnit := R.isUnit_iff_isUnit_det.mp hR.isUnit
  simp only [signedMatrix, currentSchur, fromBlocks_transpose, transpose_transpose, transpose_neg,
    symA, symR, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, mul_nonsing_inv _ aUnit, mul_nonsing_inv _ rUnit,
    Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ aUnit, nonsing_inv_mul _ rUnit,
    Matrix.mul_one, add_neg_cancel, neg_neg, add_comm R]

/-- The exact residual identity for a rounded application to a signed current load.
The first energy on the right measures the error of the extracted current, and the
second measures the error of the auxiliary velocity. -/
theorem signed_current_residual_energy {A : Matrix velocity velocity ℝ}
    {R : Matrix current current ℝ} (hA : A.PosDef) (hR : R.PosDef) (F : Matrix current velocity ℝ)
    (f : current → ℝ) (v : velocity → ℝ) (z : current → ℝ) :
    let exactCurrent := (currentSchur A R F)⁻¹ *ᵥ f
    let exactVelocity := -(A⁻¹ *ᵥ (Fᵀ *ᵥ exactCurrent))
    let dV := -(A *ᵥ v + Fᵀ *ᵥ z)
    let dI := -f - (F *ᵥ v - R *ᵥ z)
    energySq A⁻¹ dV + energySq R⁻¹ dI =
      energySq (currentSchur A R F) (z - exactCurrent) +
        energySq (A + Fᵀ * R⁻¹ * F) (v - exactVelocity) := by
  dsimp only
  let exactCurrent := (currentSchur A R F)⁻¹ *ᵥ f
  let exactVelocity := -(A⁻¹ *ᵥ (Fᵀ *ᵥ exactCurrent))
  let error := Sum.elim (v - exactVelocity) (z - exactCurrent)
  let K := signedMatrix A R F
  have solve : K *ᵥ Sum.elim exactVelocity exactCurrent = Sum.elim (0 : velocity → ℝ) (-f) :=
    signed_current_response hA hR F f
  have split : error = Sum.elim v z - Sum.elim exactVelocity exactCurrent := by
    ext i
    cases i <;> rfl
  have residual : -(K *ᵥ error) = Sum.elim (-(A *ᵥ v + Fᵀ *ᵥ z)) (-f - (F *ᵥ v - R *ᵥ z)) := by
    rw [split, mulVec_sub, solve, neg_sub]
    rw [show K *ᵥ Sum.elim v z = _ from signed_matrix_action A R F v z]
    ext i
    cases i <;> simp [Pi.sub_apply, Pi.neg_apply]
  rw [← energy_blocks, ← residual, energy_neg, energy_pullback, signed_residual_metric hA hR F]
  exact (energy_blocks _ _ _ _).trans (add_comm _ _)

/-- Any certified upper bound on the two residual energies bounds the squared
application error in the inverse of the represented current map, with constant one. -/
theorem signed_current_residual_bound {A : Matrix velocity velocity ℝ}
    {R : Matrix current current ℝ} (hA : A.PosDef) (hR : R.PosDef) (F : Matrix current velocity ℝ)
    (f : current → ℝ) (v : velocity → ℝ) (z : current → ℝ) :
    energySq (currentSchur A R F) (z - (currentSchur A R F)⁻¹ *ᵥ f) ≤
      energySq A⁻¹ (-(A *ᵥ v + Fᵀ *ᵥ z)) + energySq R⁻¹ (-f - (F *ᵥ v - R *ᵥ z)) := by
  have auxiliary := currentSchur_pos hR hA Fᵀ
  rw [currentSchur, transpose_transpose] at auxiliary
  rw [signed_current_residual_energy hA hR F]
  exact le_add_of_nonneg_right (by
    simpa only [energySq, star_trivial] using auxiliary.posSemidef.dotProduct_mulVec_nonneg _)

/-- Exact quality of the Cholesky representation can coexist with a large application
error. The second load entry is the binary64 word just below `1/3`, whose successor is
`2⁻⁵⁴` away. The midpoint inequality certifies round-to-nearest for the first division.
The rounded forward subtraction then vanishes, so the second returned component is zero.
The lower bound holds for any first returned component. -/
theorem cholesky_rounding_counterexample :
    let rounded : ℝ := 6004799503160661 / 2 ^ 54
    let L : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 1, 1 / 2 ^ 55]
    let H := L * Lᵀ
    let B := H⁻¹
    let f : Fin 2 → ℝ := ![1, rounded]
    rounded < 1 / 3 ∧ 1 / 3 < rounded + 1 / 2 ^ 55 ∧ H.PosDef ∧ B.PosDef ∧
      ∀ q : ℝ, (4 / 5) * energySq B f ≤ energySq H (![q, 0] - B *ᵥ f) := by
  intro rounded L H B f
  let Linv : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, 0; -(2 ^ 55) / 3, 2 ^ 55]
  have inverse : L * Linv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, Linv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have lUnit : IsUnit L := L.isUnit_iff_isUnit_det.mpr (isUnit_det_of_right_inverse inverse)
  have transposeUnit : IsUnit Lᵀ := by rwa [isUnit_transpose]
  have positive : H.PosDef := by
    simpa only [H, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      PosDef.conjTranspose_mul_self Lᵀ (mulVec_injective_of_isUnit transposeUnit)
  let t : Fin 2 → ℝ := ![1 / 3, -2 / 3]
  have forward : L *ᵥ t = f := by
    ext i
    fin_cases i <;> norm_num [L, t, f, rounded, mulVec, dotProduct, Fin.sum_univ_two]
  have back : Lᵀ *ᵥ (B *ᵥ f) = t := by
    apply mulVec_injective_of_isUnit lUnit
    rw [mulVec_mulVec, inverse_action positive, forward]
  have inputEnergy : energySq B f = 5 / 9 := by
    calc
      energySq B f = (L *ᵥ t) ⬝ᵥ (B *ᵥ f) := by rw [forward, energySq]
      _ = t ⬝ᵥ (Lᵀ *ᵥ (B *ᵥ f)) := by rw [dotProduct_mulVec t Lᵀ, vecMul_transpose]
      _ = 5 / 9 := by norm_num [back, t, dotProduct, Fin.sum_univ_two]
  refine ⟨by norm_num [rounded], by norm_num [rounded], positive, positive.inv, ?_⟩
  intro q
  have returned : Lᵀ *ᵥ ![q, 0] = ![3 * q, 0] := by
    ext i
    fin_cases i <;> norm_num [L, mulVec, dotProduct, Fin.sum_univ_two]
  have errorEnergy (e : Fin 2 → ℝ) : energySq H e = energySq 1 (Lᵀ *ᵥ e) := by
    rw [energy_pullback, transpose_transpose, Matrix.mul_one]
  rw [inputEnergy, errorEnergy, mulVec_sub, returned, back]
  simp only [energySq, one_mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
  norm_num [t]
  nlinarith [sq_nonneg (3 * q - 1 / 3)]

/-- info: 'Mhd.AppliedInverseCertificate.signed_current_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_current_residual_bound

/-- info: 'Mhd.AppliedInverseCertificate.cholesky_rounding_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cholesky_rounding_counterexample

end Mhd.AppliedInverseCertificate
