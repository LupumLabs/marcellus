import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Logic.Equiv.Bool
import Navier.Analysis.FiniteInverse

/-!
# Physical compression of the finite cyclic-sine Fourier Jacobian

The archived ambient extension has the diagonal Stokes block `|k|² I` and the
six directed interactions `P_(k+p) C(k,p) P_k`. A symmetric nonzero mode cut
allows real fields to be represented by conjugate pairs. The Leray constraint
removes the longitudinal directions. Both constraints are implemented by real
orthogonal projections in the same Euclidean coordinates as the integer replay.
-/

namespace Navier.FiniteFourierInverseCompression

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

abbrev Wave := Fin 3 → ℤ

/-- The homogeneous Sobolev weight used in the finite arithmetic replay. -/
def waveWeight (k : Wave) : ℤ := ∑ i, k i ^ 2

@[simp] theorem waveWeight_neg (k : Wave) : waveWeight (-k) = waveWeight k := by
  simp [waveWeight]

theorem waveWeight_pos {k : Wave} (hk : k ≠ 0) : 0 < waveWeight k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  exact Finset.sum_pos' (fun j _ => sq_nonneg (k j))
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private def waveVector (R : Type*) [Field R] (k : Wave) : Fin 3 → R :=
  fun i => k i

private theorem waveVector_dot_self (R : Type*) [Field R] (k : Wave) :
    waveVector R k ⬝ᵥ waveVector R k = (waveWeight k : R) := by
  simp [waveVector, waveWeight, dotProduct, pow_two]

/-- `I - kkᵀ/|k|²`, defined over a field so the same formula can be read over
`ℚ` and interpreted in the complex Fourier coordinates. -/
def leray (R : Type*) [Field R] (k : Wave) : Matrix (Fin 3) (Fin 3) R :=
  1 - (waveWeight k : R)⁻¹ • vecMulVec (waveVector R k) (waveVector R k)

theorem leray_apply (R : Type*) [Field R] (k : Wave) (i j : Fin 3) :
    leray R k i j = (if i = j then 1 else 0) - (k i : R) * (k j : R) / (waveWeight k : R) := by
  simp only [leray, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, waveVector, div_eq_mul_inv]
  ring

@[simp] theorem leray_neg (R : Type*) [Field R] (k : Wave) : leray R (-k) = leray R k := by
  ext i j
  simp [leray_apply]

theorem leray_mul_self (R : Type*) [Field R] (k : Wave) :
    leray R k * leray R k = leray R k := by
  by_cases h : (waveWeight k : R) = 0
  · simp [leray, h]
  let v := waveVector R k
  let s : R := waveWeight k
  let L := s⁻¹ • vecMulVec v v
  have hL : L * L = L := by
    change (s⁻¹ • vecMulVec v v) * (s⁻¹ • vecMulVec v v) = s⁻¹ • vecMulVec v v
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, waveVector_dot_self,
      ← show s = (waveWeight k : R) from rfl, vecMulVec_smul, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ (show s ≠ 0 from h), mul_one]
  change (1 - L) * (1 - L) = 1 - L
  rw [sub_mul, one_mul, mul_sub, mul_one, hL, sub_self, sub_zero]

/-- At a nonzero wave, the fixed vectors of Leray are exactly its transverse vectors. -/
theorem leray_mulVec_eq_self_iff (k : Wave) (hk : k ≠ 0) (x : Fin 3 → ℂ) :
    leray ℂ k *ᵥ x = x ↔ ∑ i, (k i : ℂ) * x i = 0 := by
  have hs : (waveWeight k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (waveWeight_pos hk).ne'
  have hv : waveVector ℂ k ≠ 0 := by
    intro h
    apply hk
    funext i
    exact Int.cast_eq_zero.mp (congrFun h i)
  rw [leray, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    smul_smul, sub_eq_self]
  simp [smul_eq_zero, hs, hv, dotProduct, waveVector]

/-- For `(sin z, sin x, sin y)`, component `c` uses the axis `c-1` modulo three. -/
def cyclicAxis (c : Fin 3) : Fin 3 := c + 2

/-- The sign paired with the Fourier shifts in a sine wave. -/
def sineSign (positive : Bool) : ℤ := if positive then 1 else -1

@[simp] theorem sineSign_not (positive : Bool) : sineSign (!positive) = - sineSign positive := by
  cases positive <;> decide

/-- Each base-wave mode is `p = ±e_(c-1)`. -/
def shift (c : Fin 3) (positive : Bool) : Wave :=
  fun i => if i = cyclicAxis c then sineSign positive else 0

@[simp] theorem shift_not (c : Fin 3) (positive : Bool) : shift c (!positive) = - shift c positive := by
  ext i
  by_cases hi : i = cyclicAxis c <;> simp [shift, hi]

/-- The unprojected interaction from linearizing about the cyclic sine field. -/
def coupling (R : Type*) [Field R] (k : Wave) (c : Fin 3) (positive : Bool) :
    Matrix (Fin 3) (Fin 3) R :=
  fun i j => (sineSign positive : R) / 2 *
    ((k c : R) * (if i = j then 1 else 0) + (if i = c then 1 else 0) * (shift c positive j : R))

@[simp] theorem coupling_neg_not (R : Type*) [Field R] (k : Wave) (c : Fin 3) (positive : Bool) :
    coupling R (-k) c (!positive) = coupling R k c positive := by
  ext i j
  change (sineSign (!positive) : R) / 2 *
    (((-k) c : R) * (if i = j then 1 else 0) + (if i = c then 1 else 0) * (shift c (!positive) j : R)) = _
  rw [sineSign_not, shift_not]
  simp only [coupling, Pi.neg_apply, Int.cast_neg, neg_div]
  ring

/-- Ambient finite Jacobian block. Using retained input and output waves implements the
Galerkin cutoff, including omission of the zero wave, at the matrix assembly level. -/
def jacobianBlock (R : Type*) [Field R] (out k : Wave) : Matrix (Fin 3) (Fin 3) R :=
  (if out = k then (waveWeight k : R) • 1 else 0) +
    ∑ c : Fin 3, ∑ positive : Bool,
      if out = k + shift c positive then leray R out * coupling R k c positive * leray R k else 0

/-- Reversing both modes swaps the two signs of each sine interaction. -/
@[simp] theorem jacobianBlock_neg_neg (R : Type*) [Field R] (out k : Wave) :
    jacobianBlock R (-out) (-k) = jacobianBlock R out k := by
  unfold jacobianBlock
  simp only [neg_inj, waveWeight_neg, leray_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  refine Fintype.sum_equiv (Equiv.boolNot) _ _ fun positive => ?_
  change (if -out = -k + shift c positive then
    leray R out * coupling R (-k) c positive * leray R k else 0) =
    if out = k + shift c (!positive) then leray R out * coupling R k c (!positive) * leray R k else 0
  rw [← coupling_neg_not R k c (!positive), Bool.not_not, shift_not]
  have h : (-out = -k + shift c positive) ↔ out = k + -shift c positive := by
    rw [show -k + shift c positive = -(k + -shift c positive) by abel, neg_inj]
  simp only [h]

/-- The Stokes block commutes with Leray, and the nonlinear terms already have Leray
on both the input and output sides. -/
theorem leray_mul_jacobianBlock (R : Type*) [Field R] (out k : Wave) :
    leray R out * jacobianBlock R out k = jacobianBlock R out k * leray R k := by
  unfold jacobianBlock
  rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs with h
    · rw [h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    · rw [mul_zero, zero_mul]
  · apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro positive _
    split_ifs
    · simp only [← mul_assoc, leray_mul_self]
      rw [mul_assoc (leray R out * coupling R k c positive), leray_mul_self]
    · rw [mul_zero, zero_mul]

/-- The archived Jacobian in mode-major, three-component coordinates. -/
def jacobianMatrix (R : Type*) [Field R] {κ : Type*} (wave : κ → Wave) :
    Matrix (κ × Fin 3) (κ × Fin 3) R :=
  fun i j => jacobianBlock R (wave i.1) (wave j.1) i.2 j.2

/-- `J W⁻¹` sends the normalized strong input to the unweighted residual. -/
def normalizedJacobianMatrix (R : Type*) [Field R] {κ : Type*} (wave : κ → Wave)
    (weight : κ → ℤ) : Matrix (κ × Fin 3) (κ × Fin 3) R :=
  fun i j => jacobianMatrix R wave i j / (weight j.1 : R)

private theorem map_leray {R S : Type*} [Field R] [Field S] (f : R →+* S) (k : Wave) :
    f.mapMatrix (leray R k) = leray S k := by
  ext i j
  change f (leray R k i j) = leray S k i j
  simp [leray_apply, apply_ite f]

private theorem map_coupling {R S : Type*} [Field R] [Field S] (f : R →+* S)
    (k : Wave) (c : Fin 3) (positive : Bool) :
    f.mapMatrix (coupling R k c positive) = coupling S k c positive := by
  ext i j
  change f (coupling R k c positive i j) = coupling S k c positive i j
  simp [coupling, apply_ite f, map_ofNat]

theorem map_jacobianBlock {R S : Type*} [Field R] [Field S] (f : R →+* S) (out k : Wave) :
    f.mapMatrix (jacobianBlock R out k) = jacobianBlock S out k := by
  simp only [jacobianBlock, map_add, map_sum, apply_ite (f.mapMatrix), map_zero, map_mul,
    map_leray, map_coupling]
  congr 1
  split_ifs
  · ext i j
    change f (((waveWeight k : R) • (1 : Matrix (Fin 3) (Fin 3) R)) i j) =
      ((waveWeight k : S) • (1 : Matrix (Fin 3) (Fin 3) S)) i j
    simp [Matrix.one_apply, apply_ite f]
  · rfl

private theorem conj_jacobianBlock (out k : Wave) (i j : Fin 3) :
    conj (jacobianBlock ℂ out k i j) = jacobianBlock ℂ out k i j :=
  congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j)
    (map_jacobianBlock (starRingEnd ℂ) out k)

private theorem conj_leray (k : Wave) (i j : Fin 3) :
    conj (leray ℂ k i j) = leray ℂ k i j :=
  congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) (map_leray (starRingEnd ℂ) k)

section ModeMatrices

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A mode-diagonal matrix with arbitrary three-component blocks. -/
private def modeDiagonal {R : Type*} [Zero R] (D : κ → Matrix (Fin 3) (Fin 3) R) :
    Matrix (κ × Fin 3) (κ × Fin 3) R :=
  fun i j => if i.1 = j.1 then D i.1 i.2 j.2 else 0

private theorem modeDiagonal_mul_apply {R : Type*} [Semiring R]
    (D : κ → Matrix (Fin 3) (Fin 3) R) (M : Matrix (κ × Fin 3) (κ × Fin 3) R)
    (i j : κ × Fin 3) :
    (modeDiagonal D * M) i j = ∑ t, D i.1 i.2 t * M (i.1, t) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [modeDiagonal, ite_mul]

private theorem mul_modeDiagonal_apply {R : Type*} [Semiring R]
    (D : κ → Matrix (Fin 3) (Fin 3) R) (M : Matrix (κ × Fin 3) (κ × Fin 3) R)
    (i j : κ × Fin 3) :
    (M * modeDiagonal D) i j = ∑ t, M i (j.1, t) * D j.1 t j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [modeDiagonal, mul_ite]

/-- Mode-wise Leray projection in the ambient coordinates. -/
def lerayMatrix (R : Type*) [Field R] (wave : κ → Wave) :
    Matrix (κ × Fin 3) (κ × Fin 3) R :=
  modeDiagonal (leray R ∘ wave)

theorem lerayMatrix_mul_self (R : Type*) [Field R] (wave : κ → Wave) :
    lerayMatrix R wave * lerayMatrix R wave = lerayMatrix R wave := by
  ext i j
  rw [lerayMatrix, modeDiagonal_mul_apply]
  by_cases h : i.1 = j.1
  · simpa [modeDiagonal, h, Matrix.mul_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M i.2 j.2) (leray_mul_self R (wave j.1))
  · simp [modeDiagonal, h]

omit [Fintype κ] in
theorem lerayMatrix_conjTranspose (wave : κ → Wave) :
    (lerayMatrix ℂ wave)ᴴ = lerayMatrix ℂ wave := by
  ext ⟨k, i⟩ ⟨l, j⟩
  rw [Matrix.conjTranspose_apply]
  by_cases h : k = l
  · subst l
    change conj (if k = k then leray ℂ (wave k) j i else 0) =
      if k = k then leray ℂ (wave k) i j else 0
    simp [leray_apply, eq_comm, mul_comm]
  · simp [lerayMatrix, modeDiagonal, h, Ne.symm h]

theorem lerayMatrix_mul_normalizedJacobianMatrix (R : Type*) [Field R] (wave : κ → Wave)
    (weight : κ → ℤ) :
    lerayMatrix R wave * normalizedJacobianMatrix R wave weight =
      normalizedJacobianMatrix R wave weight * lerayMatrix R wave := by
  ext i j
  rw [lerayMatrix, modeDiagonal_mul_apply, mul_modeDiagonal_apply]
  let s : R := (weight j.1 : R)⁻¹
  have h : ∀ t u : Fin 3,
      normalizedJacobianMatrix R wave weight (i.1, t) (j.1, u) =
        (s • jacobianBlock R (wave i.1) (wave j.1)) t u := by
    intro t u
    simp [normalizedJacobianMatrix, jacobianMatrix, s, div_eq_mul_inv, mul_comm]
  change (∑ t, leray R (wave i.1) i.2 t * normalizedJacobianMatrix R wave weight (i.1, t) j) =
    ∑ t, normalizedJacobianMatrix R wave weight i (j.1, t) * leray R (wave j.1) t j.2
  change (∑ t, leray R (wave i.1) i.2 t *
      normalizedJacobianMatrix R wave weight (i.1, t) (j.1, j.2)) =
    ∑ t, normalizedJacobianMatrix R wave weight (i.1, i.2) (j.1, t) * leray R (wave j.1) t j.2
  simp_rw [h, ← Matrix.mul_apply]
  rw [Matrix.mul_smul, Matrix.smul_mul, leray_mul_jacobianBlock]

/-- The normalized entries act between the correct Sobolev coordinates. -/
theorem normalizedJacobianMatrix_eq (R : Type*) [Field R] (wave : κ → Wave)
    (weight : κ → ℤ) :
    normalizedJacobianMatrix R wave weight =
      jacobianMatrix R wave *
        Matrix.diagonal (fun j : κ × Fin 3 => (weight j.1 : R)⁻¹) := by
  ext i j
  simp [normalizedJacobianMatrix, Matrix.mul_diagonal, div_eq_mul_inv]

theorem normalizedJacobianMatrix_mul_weight (R : Type*) [Field R] (wave : κ → Wave)
    (weight : κ → ℤ) (hweight : ∀ k, (weight k : R) ≠ 0) :
    normalizedJacobianMatrix R wave weight *
      Matrix.diagonal (fun i : κ × Fin 3 => (weight i.1 : R)) = jacobianMatrix R wave := by
  ext i j
  rw [Matrix.mul_diagonal]
  exact div_mul_cancel₀ _ (hweight j.1)

/-- A scalar weight on each three-component fiber commutes with its Leray projection. -/
theorem lerayMatrix_mul_weight (R : Type*) [Field R] (wave : κ → Wave) (weight : κ → ℤ) :
    lerayMatrix R wave * Matrix.diagonal (fun i : κ × Fin 3 => (weight i.1 : R)) =
    Matrix.diagonal (fun i : κ × Fin 3 => (weight i.1 : R)) * lerayMatrix R wave := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i.1 = j.1
  · rw [h, mul_comm]
  · simp [lerayMatrix, modeDiagonal, h]

end ModeMatrices

abbrev Coefficients (κ : Type*) := EuclideanSpace ℂ (κ × Fin 3)

local instance {κ : Type*} [Fintype κ] : InnerProductSpace ℝ (Coefficients κ) :=
  InnerProductSpace.complexToReal

section Projections

open ContinuousLinearMap

variable {κ : Type*} [Fintype κ]

/-- Wave reversal followed by conjugation is an isometry over the real scalars. -/
def conjugateReverse (reverse : κ ≃ κ) : Coefficients κ ≃ₗᵢ[ℝ] Coefficients κ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (reverse.symm.prodCongr (.refl (Fin 3)))).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ => Complex.conjLIE)

@[simp] theorem conjugateReverse_apply (reverse : κ ≃ κ) (x : Coefficients κ)
    (i : κ × Fin 3) : conjugateReverse reverse x i = conj (x (reverse i.1, i.2)) := rfl

theorem conjugateReverse_involutive (reverse : κ ≃ κ) (hreverse : Function.Involutive reverse) :
    Function.Involutive (conjugateReverse reverse) := by
  intro x
  ext ⟨k, i⟩
  simp [hreverse k]

/-- Real orthogonal projection onto the Hermitian coefficient vectors. -/
def hermitianProjection (reverse : κ ≃ κ) : Coefficients κ →L[ℝ] Coefficients κ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Coefficients κ) + (conjugateReverse reverse).toContinuousLinearEquiv.toContinuousLinearMap)

theorem hermitianProjection_apply (reverse : κ ≃ κ) (x : Coefficients κ) :
    hermitianProjection reverse x = (1 / 2 : ℝ) • (x + conjugateReverse reverse x) := rfl

theorem hermitianProjection_eq_self_iff (reverse : κ ≃ κ) (x : Coefficients κ) :
    hermitianProjection reverse x = x ↔ conjugateReverse reverse x = x := by
  rw [hermitianProjection_apply]
  constructor
  · intro h
    have h' := congrArg (fun y : Coefficients κ => (2 : ℝ) • y) h
    simp only [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul] at h'
    exact add_left_cancel h'
  · intro h
    rw [h, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

theorem hermitianProjection_idempotent (reverse : κ ≃ κ) (hreverse : Function.Involutive reverse)
    (x : Coefficients κ) : hermitianProjection reverse (hermitianProjection reverse x) =
      hermitianProjection reverse x := by
  rw [hermitianProjection_eq_self_iff, hermitianProjection_apply, map_smul, map_add,
    conjugateReverse_involutive reverse hreverse, add_comm]

theorem hermitianProjection_symmetric (reverse : κ ≃ κ)
    (hreverse : Function.Involutive reverse) :
    (hermitianProjection reverse).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪hermitianProjection reverse x, y⟫_ℝ = ⟪x, hermitianProjection reverse y⟫_ℝ
  have h := (conjugateReverse reverse).inner_map_map x (conjugateReverse reverse y)
  rw [conjugateReverse_involutive reverse hreverse] at h
  rw [hermitianProjection_apply, hermitianProjection_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, h]

variable [DecidableEq κ]

/-- The finite mode-wise Leray projection in real scalar coordinates. -/
def lerayProjection (wave : κ → Wave) : Coefficients κ →L[ℝ] Coefficients κ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave)).restrictScalars ℝ

theorem lerayProjection_apply (wave : κ → Wave) (x : Coefficients κ) (k : κ) (i : Fin 3) :
    lerayProjection wave x (k, i) = (leray ℂ (wave k) *ᵥ fun t => x (k, t)) i := by
  change (∑ j, lerayMatrix ℂ wave (k, i) j * x j) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [lerayMatrix, modeDiagonal, ite_mul, Matrix.mulVec, dotProduct]

theorem lerayProjection_eq_self_iff (wave : κ → Wave) (hnonzero : ∀ k, wave k ≠ 0)
    (x : Coefficients κ) :
    lerayProjection wave x = x ↔ ∀ k, ∑ i, (wave k i : ℂ) * x (k, i) = 0 := by
  constructor
  · intro h k
    apply (leray_mulVec_eq_self_iff (wave k) (hnonzero k) fun i => x (k, i)).mp
    funext i
    exact (lerayProjection_apply wave x k i).symm.trans (congrArg (fun y : Coefficients κ => y (k, i)) h)
  · intro h
    ext ⟨k, i⟩
    rw [lerayProjection_apply]
    exact congrFun ((leray_mulVec_eq_self_iff (wave k) (hnonzero k) fun j => x (k, j)).mpr (h k)) i

theorem lerayProjection_idempotent (wave : κ → Wave) (x : Coefficients κ) :
    lerayProjection wave (lerayProjection wave x) = lerayProjection wave x := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave) * Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave)) x =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave) x
  rw [← map_mul, lerayMatrix_mul_self]

theorem lerayProjection_symmetric (wave : κ → Wave) :
    (lerayProjection wave).toLinearMap.IsSymmetric := by
  let P := Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave)
  have hP : IsSelfAdjoint P := by
    change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave)) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, lerayMatrix_conjTranspose]
  intro x y
  change (inner ℂ (P x) y).re = (inner ℂ x (P y)).re
  exact congrArg Complex.re (hP.isSymmetric x y)

private theorem conjugateReverse_commutes (reverse : κ ≃ κ)
    (M : Matrix (κ × Fin 3) (κ × Fin 3) ℂ)
    (hM : ∀ i j : κ × Fin 3, conj (M (reverse i.1, i.2) (reverse j.1, j.2)) = M i j)
    (x : Coefficients κ) :
    conjugateReverse reverse (Matrix.toEuclideanCLM (𝕜 := ℂ) M x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) M (conjugateReverse reverse x) := by
  ext i
  change conj (∑ j, M (reverse i.1, i.2) j * x j) =
    ∑ j : κ × Fin 3, M i j * conj (x (reverse j.1, j.2))
  simp only [map_sum, map_mul]
  symm
  refine Fintype.sum_equiv (reverse.prodCongr (.refl (Fin 3))) _ _ fun j => ?_
  change M i j * conj (x (reverse j.1, j.2)) =
    conj (M (reverse i.1, i.2) (reverse j.1, j.2)) * conj (x (reverse j.1, j.2))
  rw [hM]

private theorem hermitianProjection_commutes (reverse : κ ≃ κ)
    (M : Matrix (κ × Fin 3) (κ × Fin 3) ℂ)
    (hM : ∀ i j : κ × Fin 3, conj (M (reverse i.1, i.2) (reverse j.1, j.2)) = M i j)
    (x : Coefficients κ) :
    hermitianProjection reverse (Matrix.toEuclideanCLM (𝕜 := ℂ) M x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) M (hermitianProjection reverse x) := by
  let T := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).restrictScalars ℝ
  change hermitianProjection reverse (T x) = T (hermitianProjection reverse x)
  have h : conjugateReverse reverse (T x) = T (conjugateReverse reverse x) :=
    conjugateReverse_commutes reverse M hM x
  rw [hermitianProjection_apply, hermitianProjection_apply, map_smul, map_add, h]

theorem hermitianProjection_lerayProjection (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (x : Coefficients κ) :
    hermitianProjection reverse (lerayProjection wave x) =
      lerayProjection wave (hermitianProjection reverse x) := by
  apply hermitianProjection_commutes
  intro i j
  simp only [lerayMatrix, modeDiagonal, reverse.injective.eq_iff, Function.comp_apply,
    hwave, leray_neg]
  split_ifs <;> simp [conj_leray]

/-- The normalized Jacobian commutes with Hermitian projection by the real entries,
simultaneous sign reversal of the sine stencil, and evenness of the weights. -/
theorem hermitianProjection_normalizedJacobian (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) (x : Coefficients κ) :
    hermitianProjection reverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) (hermitianProjection reverse x) := by
  apply hermitianProjection_commutes
  intro i j
  simp [normalizedJacobianMatrix, jacobianMatrix, hwave, heven, conj_jacobianBlock]

/-- The two-sided Leray stencil and the diagonal Stokes block give solenoidal invariance. -/
theorem lerayProjection_normalizedJacobian (wave : κ → Wave) (weight : κ → ℤ)
    (x : Coefficients κ) :
    lerayProjection wave (Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) (lerayProjection wave x) := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave) *
    Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight)) x =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave)) x
  rw [← map_mul, ← map_mul, lerayMatrix_mul_normalizedJacobianMatrix]

/-- Multiplication by the Sobolev weights on the ambient coefficients. -/
def weightOperator (weight : κ → ℤ) : Coefficients κ →L[ℂ] Coefficients κ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i : κ × Fin 3 => (weight i.1 : ℂ))

theorem weightOperator_apply (weight : κ → ℤ) (x : Coefficients κ) (i : κ × Fin 3) :
    weightOperator weight x i = (weight i.1 : ℂ) * x i :=
  Matrix.mulVec_diagonal _ _ _

/-- When the weight is `|k|²`, this is the homogeneous \(H^2\) norm squared. -/
theorem weightOperator_norm_sq (weight : κ → ℤ) (x : Coefficients κ) :
    ‖weightOperator weight x‖ ^ 2 = ∑ k, ∑ i : Fin 3, (weight k : ℝ) ^ 2 * ‖x (k, i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [weightOperator_apply, mul_pow, Complex.norm_intCast]

theorem normalizedJacobian_apply_weight (wave : κ → Wave) (weight : κ → ℤ)
    (hweight : ∀ k, weight k ≠ 0) (x : Coefficients κ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) (weightOperator weight x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (jacobianMatrix ℂ wave) x := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) *
    weightOperator weight) x = _
  rw [weightOperator, ← map_mul, normalizedJacobianMatrix_mul_weight]
  exact fun k => Int.cast_ne_zero.mpr (hweight k)

theorem hermitianProjection_weight (reverse : κ ≃ κ) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) (x : Coefficients κ) :
    hermitianProjection reverse (weightOperator weight x) =
      weightOperator weight (hermitianProjection reverse x) := by
  apply hermitianProjection_commutes
  intro i j
  simp [Matrix.diagonal_apply, heven, Prod.ext_iff, reverse.injective.eq_iff, apply_ite conj]

theorem lerayProjection_weight (wave : κ → Wave) (weight : κ → ℤ) (x : Coefficients κ) :
    lerayProjection wave (weightOperator weight x) = weightOperator weight (lerayProjection wave x) := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i : κ × Fin 3 => (weight i.1 : ℂ))) x =
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun i : κ × Fin 3 => (weight i.1 : ℂ)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (lerayMatrix ℂ wave)) x
  rw [← map_mul, ← map_mul, lerayMatrix_mul_weight]

/-- The simultaneous projection onto the real solenoidal modes. -/
def physicalProjection (wave : κ → Wave) (reverse : κ ≃ κ) : Coefficients κ →L[ℝ] Coefficients κ :=
  (lerayProjection wave).comp (hermitianProjection reverse)

/-- The real finite Fourier subspace in unweighted or normalized coordinates. -/
def physicalSubmodule (wave : κ → Wave) (reverse : κ ≃ κ) : Submodule ℝ (Coefficients κ) :=
  LinearMap.range (physicalProjection wave reverse).toLinearMap

theorem mem_physicalSubmodule_iff (wave : κ → Wave) (reverse : κ ≃ κ)
    (hreverse : Function.Involutive reverse) (hwave : ∀ k, wave (reverse k) = -wave k)
    (x : Coefficients κ) :
    x ∈ physicalSubmodule wave reverse ↔
      conjugateReverse reverse x = x ∧ lerayProjection wave x = x := by
  rw [← hermitianProjection_eq_self_iff]
  constructor
  · rintro ⟨y, rfl⟩
    change hermitianProjection reverse (lerayProjection wave (hermitianProjection reverse y)) =
      lerayProjection wave (hermitianProjection reverse y) ∧
      lerayProjection wave (lerayProjection wave (hermitianProjection reverse y)) =
        lerayProjection wave (hermitianProjection reverse y)
    rw [hermitianProjection_lerayProjection wave reverse hwave,
      hermitianProjection_idempotent reverse hreverse, lerayProjection_idempotent]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hhermitian, hleray⟩
    exact ⟨x, by
      change lerayProjection wave (hermitianProjection reverse x) = x
      rw [hhermitian, hleray]⟩

/-- The range of the simultaneous projection consists of Hermitian,
divergence-free coefficients on the retained nonzero modes. -/
theorem mem_physicalSubmodule_iff_coefficients (wave : κ → Wave) (reverse : κ ≃ κ)
    (hreverse : Function.Involutive reverse) (hwave : ∀ k, wave (reverse k) = -wave k)
    (hnonzero : ∀ k, wave k ≠ 0) (x : Coefficients κ) :
    x ∈ physicalSubmodule wave reverse ↔
      (∀ k i, x (reverse k, i) = conj (x (k, i))) ∧
      ∀ k, ∑ i, (wave k i : ℂ) * x (k, i) = 0 := by
  rw [mem_physicalSubmodule_iff wave reverse hreverse hwave,
    lerayProjection_eq_self_iff wave hnonzero]
  constructor
  · rintro ⟨hx, hdiv⟩
    refine ⟨fun k i => ?_, hdiv⟩
    have h := congrArg (fun y : Coefficients κ => y (k, i)) hx
    simpa only [conjugateReverse_apply, starRingEnd_self_apply] using congrArg conj h
  · rintro ⟨hx, hdiv⟩
    refine ⟨?_, hdiv⟩
    ext ⟨k, i⟩
    simp [hx]

theorem physicalProjection_eq_starProjection (wave : κ → Wave) (reverse : κ ≃ κ)
    (hreverse : Function.Involutive reverse) (hwave : ∀ k, wave (reverse k) = -wave k) :
    physicalProjection wave reverse = (physicalSubmodule wave reverse).starProjection := by
  have hP : (physicalProjection wave reverse).toLinearMap.IsSymmetricProjection := by
    constructor
    · apply LinearMap.ext
      intro x
      change lerayProjection wave (hermitianProjection reverse
        (lerayProjection wave (hermitianProjection reverse x))) =
          lerayProjection wave (hermitianProjection reverse x)
      rw [hermitianProjection_lerayProjection wave reverse hwave,
        hermitianProjection_idempotent reverse hreverse, lerayProjection_idempotent]
    · intro x y
      change ⟪lerayProjection wave (hermitianProjection reverse x), y⟫_ℝ =
        ⟪x, lerayProjection wave (hermitianProjection reverse y)⟫_ℝ
      calc
        _ = ⟪hermitianProjection reverse x, lerayProjection wave y⟫_ℝ :=
          lerayProjection_symmetric wave _ _
        _ = ⟪x, hermitianProjection reverse (lerayProjection wave y)⟫_ℝ :=
          hermitianProjection_symmetric reverse hreverse _ _
        _ = _ := by rw [hermitianProjection_lerayProjection wave reverse hwave]
  obtain ⟨_, h⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hP
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x

theorem physicalProjection_normalizedJacobian (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) (x : Coefficients κ) :
    physicalProjection wave reverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) x) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) (physicalProjection wave reverse x) := by
  let J := Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight)
  change lerayProjection wave (hermitianProjection reverse (J x)) =
    J (lerayProjection wave (hermitianProjection reverse x))
  rw [show hermitianProjection reverse (J x) = J (hermitianProjection reverse x) from
    hermitianProjection_normalizedJacobian wave reverse hwave weight heven x,
    show lerayProjection wave (J (hermitianProjection reverse x)) =
        J (lerayProjection wave (hermitianProjection reverse x)) from
      lerayProjection_normalizedJacobian wave weight (hermitianProjection reverse x)]

theorem physicalProjection_weight (wave : κ → Wave) (reverse : κ ≃ κ) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) (x : Coefficients κ) :
    physicalProjection wave reverse (weightOperator weight x) =
      weightOperator weight (physicalProjection wave reverse x) := by
  change lerayProjection wave (hermitianProjection reverse (weightOperator weight x)) =
    weightOperator weight (lerayProjection wave (hermitianProjection reverse x))
  rw [hermitianProjection_weight reverse weight heven, lerayProjection_weight]

/-- Weight transport identifies the same physical constraints in strong and residual coordinates. -/
theorem weightOperator_mem_physicalSubmodule_iff (wave : κ → Wave) (reverse : κ ≃ κ)
    (hreverse : Function.Involutive reverse) (hwave : ∀ k, wave (reverse k) = -wave k)
    (weight : κ → ℤ) (heven : ∀ k, weight (reverse k) = weight k)
    (hweight : ∀ k, weight k ≠ 0) (x : Coefficients κ) :
    weightOperator weight x ∈ physicalSubmodule wave reverse ↔ x ∈ physicalSubmodule wave reverse := by
  let S := physicalSubmodule wave reverse
  let W := weightOperator weight
  have hW : Function.Injective W := by
    intro u v huv
    ext i
    have hi : (weight i.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hweight i.1)
    apply mul_left_cancel₀ hi
    simpa only [W, weightOperator_apply] using congrArg (fun y : Coefficients κ => y i) huv
  have hcomm : S.starProjection (W x) = W (S.starProjection x) := by
    change (physicalSubmodule wave reverse).starProjection (weightOperator weight x) =
      weightOperator weight ((physicalSubmodule wave reverse).starProjection x)
    rw [← physicalProjection_eq_starProjection wave reverse hreverse hwave, physicalProjection_weight
      wave reverse weight heven]
  change W x ∈ S ↔ x ∈ S
  simp only [← S.starProjection_eq_self_iff, hcomm, hW.eq_iff]

theorem normalizedJacobian_mem_physicalSubmodule (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k)
    (x : Coefficients κ) (hx : x ∈ physicalSubmodule wave reverse) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) x ∈
      physicalSubmodule wave reverse := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight) y, ?_⟩
  exact physicalProjection_normalizedJacobian wave reverse hwave weight heven y

/-- The physical strong-to-residual operator, in the coordinates of the ambient replay. -/
def physicalJacobian (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) :
    physicalSubmodule wave reverse →L[ℝ] physicalSubmodule wave reverse :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight)).restrictScalars ℝ).restrict
    (normalizedJacobian_mem_physicalSubmodule wave reverse hwave weight heven)

end Projections

section Compression

open ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Orthogonal compression acts on the output of an ambient approximate inverse.
No invariance of the approximate inverse is needed. -/
def compress (S : Submodule ℝ X) [S.HasOrthogonalProjection] (A : X →L[ℝ] X) : S →L[ℝ] S :=
  (S.orthogonalProjectionOnto.comp A).comp S.subtypeL

theorem norm_compress_le (S : Submodule ℝ X) [S.HasOrthogonalProjection] (A : X →L[ℝ] X) :
    ‖compress S A‖ ≤ ‖A‖ := by
  refine (compress S A).opNorm_le_bound (norm_nonneg _) fun x => ?_
  exact (S.norm_orthogonalProjectionOnto_apply_le (A x)).trans (A.le_opNorm x)

theorem compress_left_defect (S : Submodule ℝ X) [S.HasOrthogonalProjection]
    (J A : X →L[ℝ] X) (hJ : ∀ x ∈ S, J x ∈ S) :
    ContinuousLinearMap.id ℝ S - (compress S A).comp (J.restrict hJ) = compress S (ContinuousLinearMap.id ℝ X - A.comp J) := by
  apply ContinuousLinearMap.ext
  intro x
  change x - S.orthogonalProjectionOnto (A (J x)) = S.orthogonalProjectionOnto ((x : X) - A (J x))
  rw [map_sub, S.orthogonalProjectionOnto_mem_subspace_eq_self]

end Compression

section PhysicalBounds

open ContinuousLinearMap

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Restricting the normalized Jacobian and compressing the approximate inverse preserve
the ambient complex Euclidean bounds in the real physical subspace. -/
theorem physical_compression_bounds (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) (A : Coefficients κ →L[ℂ] Coefficients κ) :
    let S := physicalSubmodule wave reverse
    let J := Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight)
    let Aphys := compress S (A.restrictScalars ℝ)
    ‖ContinuousLinearMap.id ℝ S - Aphys.comp (physicalJacobian wave reverse hwave weight heven)‖ ≤ ‖ContinuousLinearMap.id ℂ _ - A.comp J‖ ∧
      ‖Aphys‖ ≤ ‖A‖ := by
  intro S J Aphys
  constructor
  · change ‖ContinuousLinearMap.id ℝ S - (compress S (A.restrictScalars ℝ)).comp
      ((J.restrictScalars ℝ).restrict (normalizedJacobian_mem_physicalSubmodule wave reverse hwave
        weight heven))‖ ≤ ‖ContinuousLinearMap.id ℂ _ - A.comp J‖
    rw [compress_left_defect]
    have hEq : (ContinuousLinearMap.id ℂ _ - A.comp J).restrictScalars ℝ =
        ContinuousLinearMap.id ℝ (Coefficients κ) - (A.restrictScalars ℝ).comp (J.restrictScalars ℝ) :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [← hEq]
    let E := ContinuousLinearMap.id ℂ (Coefficients κ) - A.comp J
    exact (norm_compress_le S (E.restrictScalars ℝ)).trans_eq
      (norm_restrictScalars (𝕜' := ℝ) E)
  · exact (norm_compress_le S (A.restrictScalars ℝ)).trans_eq (norm_restrictScalars (𝕜' := ℝ) A)

/-- With an ambient left defect below one, the physical Jacobian has an exact inverse
from the residual norm to the normalized strong norm. -/
theorem physical_inverse_of_defect (wave : κ → Wave) (reverse : κ ≃ κ)
    (hwave : ∀ k, wave (reverse k) = -wave k) (weight : κ → ℤ)
    (heven : ∀ k, weight (reverse k) = weight k) (A : Coefficients κ →L[ℂ] Coefficients κ)
    {δ a : ℝ} (hδ : δ < 1)
    (hE : ‖ContinuousLinearMap.id ℂ _ - A.comp (Matrix.toEuclideanCLM (𝕜 := ℂ) (normalizedJacobianMatrix ℂ wave weight))‖ ≤ δ)
    (hA : ‖A‖ ≤ a) :
    ∃ exactJ : physicalSubmodule wave reverse ≃L[ℝ] physicalSubmodule wave reverse,
      exactJ.toContinuousLinearMap = physicalJacobian wave reverse hwave weight heven ∧
      ‖exactJ.symm.toContinuousLinearMap‖ ≤ a / (1 - δ) := by
  obtain ⟨hDefect, hApprox⟩ := physical_compression_bounds wave reverse hwave weight heven A
  exact Analysis.finite_inverse_of_left_defect _ _ hδ
    (hDefect.trans hE) (hApprox.trans hA)

end PhysicalBounds

end

end Navier.FiniteFourierInverseCompression
