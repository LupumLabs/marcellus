import Mhd.Frontiers.RankOneKypRecoveryBounds

/-! A spectral certificate for the two common-slack constraints. The change of basis
simultaneously turns the objective into a trace and the endpoint shift into a
diagonal matrix. A zero diagonal in a positive slack forces the entire column
to vanish, including at a zero eigenvalue. -/

namespace Mhd.RankOneKypStrictTangent

open Matrix RankOneKypRecoveryBounds Unitary
open scoped MatrixOrder

noncomputable section

structure Spectral (L D : Mat4) where
  B : Mat4
  e : Fin 4 → ℝ
  unit : IsUnit B
  gram : Bᴴ * B = L
  shift : B * D * Bᴴ = diagonal e

namespace Spectral

variable {L D : Mat4}

theorem exists_basis (hL : L.PosDef) (hD : D.IsSymm) : Nonempty (Spectral L D) := by
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hL.posSemidef.nonneg
  have hK : (A * D * Aᴴ).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_iff_isSymm.mpr hD).eq, Matrix.mul_assoc]
  let U : Mat4 := hK.eigenvectorUnitary
  have h₁ : Uᴴ * U = 1 := coe_star_mul_self hK.eigenvectorUnitary
  have h₂ : U * Uᴴ = 1 := coe_mul_star_self hK.eigenvectorUnitary
  let e := hK.eigenvalues
  have he : A * D * Aᴴ = U * diagonal e * Uᴴ := by
    simpa [U, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hK.spectral_theorem
  have hg : (Uᴴ * A)ᴴ * (Uᴴ * A) = L := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      h₂, Matrix.one_mul]
    exact hA.symm
  refine ⟨Uᴴ * A, e, isUnit_of_mul_isUnit_right (hg.symm ▸ hL.isUnit), hg, ?_⟩
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc,
    Matrix.mul_assoc Uᴴ, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul,
    Matrix.mul_assoc, h₁, Matrix.mul_one]

variable (s : Spectral L D)

def neg (i : Fin 4) : ℝ := max 0 (-s.e i)

def value : ℝ := ∑ i, s.neg i

def correction : Mat4 := s.B⁻¹ * diagonal s.neg * (s.B⁻¹)ᴴ

private theorem cancel : s.B * s.B⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp s.unit)

private theorem cancel' : s.B⁻¹ * s.B = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp s.unit)

theorem correction_psd : s.correction.PosSemidef :=
  (PosSemidef.diagonal (d := s.neg) fun _ => le_max_left _ _).mul_mul_conjTranspose_same _

theorem shifted_psd : (s.correction + D).PosSemidef := by
  have hp : (diagonal s.neg + diagonal s.e).PosSemidef := by
    rw [diagonal_add]
    apply PosSemidef.diagonal
    intro i
    exact neg_le_iff_add_nonneg.mp (le_max_right _ _)
  have h := hp.mul_mul_conjTranspose_same s.B⁻¹
  rw [Matrix.mul_add, Matrix.add_mul, ← s.shift, ← Matrix.mul_assoc s.B⁻¹ (s.B * D),
    ← Matrix.mul_assoc s.B⁻¹ s.B, s.cancel', Matrix.one_mul, Matrix.mul_assoc D,
    ← conjTranspose_mul, s.cancel', conjTranspose_one, Matrix.mul_one] at h
  exact h

theorem conjugate_correction : s.B * s.correction * s.Bᴴ = diagonal s.neg := by
  rw [correction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s.cancel, Matrix.one_mul,
    Matrix.mul_assoc, ← conjTranspose_mul, s.cancel, conjTranspose_one, Matrix.mul_one]

theorem trace_eq (X : Mat4) : trace (L * X) = trace (s.B * X * s.Bᴴ) := by
  rw [trace_mul_cycle, s.gram]

theorem price : trace (L * s.correction) = s.value := by
  rw [s.trace_eq, s.conjugate_correction, trace_diagonal]
  rfl

private theorem diag_lower {δ : ℝ} (hδ : 0 ≤ δ) {C : Mat4} (hl : C.PosSemidef)
    (hu : (C + δ • diagonal s.e).PosSemidef) (i : Fin 4) :
    δ * s.neg i ≤ C i i := by
  have h : 0 ≤ C i i + δ * s.e i := by
    simpa using (hu.diag_nonneg (i := i))
  rw [neg, mul_max_of_nonneg _ _ hδ, mul_zero, mul_neg]
  exact max_le hl.diag_nonneg (by linarith only [h])

private theorem shifted {δ : ℝ} {X : Mat4} (hu : (X + δ • D).PosSemidef) :
    (s.B * X * s.Bᴴ + δ • diagonal s.e).PosSemidef := by
  have h := hu.mul_mul_conjTranspose_same s.B
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, s.shift] at h
  exact h

theorem lower {δ : ℝ} (hδ : 0 ≤ δ) {X : Mat4}
    (hl : X.PosSemidef) (hu : (X + δ • D).PosSemidef) :
    δ * s.value ≤ trace (L * X) := by
  rw [s.trace_eq, value, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    s.diag_lower hδ (hl.mul_mul_conjTranspose_same s.B) (s.shifted hu) i

private theorem zero_col {C : Mat4} (h : C.PosSemidef) (i : Fin 4)
    (hi : C i i = 0) (j : Fin 4) : C j i = 0 := by
  have hz := (h.dotProduct_mulVec_zero_iff (Pi.single i 1)).mp (by simpa using hi)
  simpa using congrFun hz j

private theorem diag_unique {δ : ℝ} (hδ : 0 ≤ δ) {C : Mat4} (hl : C.PosSemidef)
    (hu : (C + δ • diagonal s.e).PosSemidef) (he : δ * s.value = trace C) :
    C = δ • diagonal s.neg := by
  rw [value, Finset.mul_sum, trace] at he
  have hh (i : Fin 4) : δ * s.neg i = C i i :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => s.diag_lower hδ hl hu j)).mp he i (Finset.mem_univ i)
  ext j i
  by_cases hij : j = i
  · subst j
    simp [hh]
  simp [hij]
  rcases le_total (-s.e i) 0 with h | h
  · exact zero_col hl i (by rw [← hh, neg, max_eq_left h, mul_zero]) j
  · have hi : (C + δ • diagonal s.e) i i = 0 := by
      simp [← hh, neg, max_eq_right h]
    simpa [diagonal_apply, hij] using zero_col hu i hi j

theorem unique {δ : ℝ} (hδ : 0 ≤ δ) {X : Mat4} (hl : X.PosSemidef)
    (hu : (X + δ • D).PosSemidef) (he : δ * s.value = trace (L * X)) :
    X = δ • s.correction := by
  rw [s.trace_eq] at he
  have h := s.diag_unique hδ (hl.mul_mul_conjTranspose_same s.B) (s.shifted hu) he
  rw [← s.conjugate_correction, ← Matrix.smul_mul, ← Matrix.mul_smul] at h
  apply_fun (fun Y => s.B⁻¹ * Y * (s.B⁻¹)ᴴ) at h
  simpa only [← Matrix.mul_assoc, s.cancel', Matrix.one_mul,
    Matrix.mul_assoc X, Matrix.mul_assoc (δ • s.correction), ← conjTranspose_mul,
    conjTranspose_one, Matrix.mul_one] using h

end Spectral
end
end Mhd.RankOneKypStrictTangent
