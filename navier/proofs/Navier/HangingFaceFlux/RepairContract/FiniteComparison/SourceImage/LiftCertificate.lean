import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage.Tail

/-! A lift certificate from supplied Gram matrices. Image Gram `A`, test Gram `H`, cross block `B` and a
submitted map `R` give the lower form `L = Bᵀ R + Rᵀ B - Rᵀ H R`. Domination `κ L - A ≽ 0` with
`κ ≥ 0` gives `‖u‖² ≤ κ ‖P_W u‖²` on the span of the image basis. A strict domination also gives
independence of the image basis. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The lower form of the submitted test map `R`. -/
def liftLower (B R : Matrix m n ℝ) (H : Matrix m m ℝ) : Matrix n n ℝ :=
  Bᵀ * R + Rᵀ * B - Rᵀ * H * R

/-- Exact rows of the lift certificate. Image family `y`, conforming tests `h` and squared
factor `κ ≥ 0`. The rows bind the matrices to `E`, `conforming` puts the tests in `W`, and
`nonneg` and `domination` are the matrix checks. Without `nonneg` domination gives neither
comparison nor rank
(`Controls.AngleLift.negative_factor_domination_control`). -/
structure LiftCertificate (W : Submodule ℝ E) (y : n → E) (h : m → E) (κ : ℝ) where
  A : Matrix n n ℝ
  H : Matrix m m ℝ
  B : Matrix m n ℝ
  R : Matrix m n ℝ
  image : ∀ i l, A i l = inner ℝ (y i) (y l)
  test : ∀ j k, H j k = inner ℝ (h j) (h k)
  cross : ∀ j i, B j i = inner ℝ (h j) (y i)
  conforming : ∀ j, h j ∈ W
  nonneg : 0 ≤ κ
  domination : (κ • liftLower B R H - A).PosSemidef

variable {W : Submodule ℝ E} {y : n → E} {h : m → E} {κ : ℝ}

/-- A checked diagonal factorization supplies the domination. -/
def LiftCertificate.ofDiagonalFactor {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (H : Matrix m m ℝ) (B R : Matrix m n ℝ)
    (image : ∀ i l, A i l = inner ℝ (y i) (y l)) (test : ∀ j k, H j k = inner ℝ (h j) (h k))
    (cross : ∀ j i, B j i = inner ℝ (h j) (y i)) (conforming : ∀ j, h j ∈ W) (nonneg : 0 ≤ κ)
    (F : Matrix k n ℝ) (d : k → ℝ) (hd : ∀ i, 0 ≤ d i)
    (factor : κ • liftLower B R H - A = Fᵀ * Matrix.diagonal d * F) :
    LiftCertificate W y h κ :=
  ⟨A, H, B, R, image, test, cross, conforming, nonneg,
    factor ▸ posSemidef_of_diagonal_factor F d hd⟩

namespace LiftCertificate

/-- The image Gram is the squared physical norm of the synthesized image field. -/
theorem mass_eq (cert : LiftCertificate W y h κ) (z : n → ℝ) :
    z ⬝ᵥ (cert.A *ᵥ z) = ‖synthesis y z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_synthesis y y z z cert.A cert.image]

/-- The lower form is the completed-square score of the test field `h (R z)`. -/
theorem lower_eq_dualLower (cert : LiftCertificate W y h κ) (z : n → ℝ) :
    z ⬝ᵥ (liftLower cert.B cert.R cert.H *ᵥ z) =
      dualLower (synthesis y z) (synthesis h (cert.R *ᵥ z)) := by
  have hpair : inner ℝ (synthesis y z) (synthesis h (cert.R *ᵥ z)) =
      (cert.R *ᵥ z) ⬝ᵥ (cert.B *ᵥ z) := by
    rw [real_inner_comm, inner_synthesis h y _ z cert.B cert.cross]
  have hnorm : ‖synthesis h (cert.R *ᵥ z)‖ ^ 2 =
      (cert.R *ᵥ z) ⬝ᵥ (cert.H *ᵥ (cert.R *ᵥ z)) := by
    rw [← real_inner_self_eq_norm_sq, inner_synthesis h h _ _ cert.H cert.test]
  have hHR : z ⬝ᵥ ((cert.Rᵀ * cert.H * cert.R) *ᵥ z) =
      (cert.R *ᵥ z) ⬝ᵥ (cert.H *ᵥ (cert.R *ᵥ z)) := by
    rw [Matrix.mul_assoc, dotProduct_transpose_mul, ← Matrix.mulVec_mulVec]
  rw [dualLower, hpair, hnorm, liftLower, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_transpose_mul, dotProduct_transpose_mul, hHR,
    dotProduct_comm (cert.B *ᵥ z)]
  ring

/-- Every test field `h (R z)` is conforming. -/
theorem test_mem (cert : LiftCertificate W y h κ) (z : n → ℝ) : synthesis h (cert.R *ᵥ z) ∈ W :=
  Submodule.sum_mem _ fun j _ => W.smul_mem _ (cert.conforming j)

/-- The certificate detects every image field: `‖u‖² ≤ κ ‖P_W u‖²`. -/
theorem detects [W.HasOrthogonalProjection] (cert : LiftCertificate W y h κ) (z : n → ℝ) :
    ‖synthesis y z‖ ^ 2 ≤ κ * ‖W.starProjection (synthesis y z)‖ ^ 2 := by
  have hpsd := cert.domination.dotProduct_mulVec_nonneg z
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    cert.mass_eq, cert.lower_eq_dualLower, smul_eq_mul, sub_nonneg] at hpsd
  exact hpsd.trans
    (mul_le_mul_of_nonneg_left (dualLower_le_weak_sq W (cert.test_mem z)) cert.nonneg)

/-- A strict certificate gives `‖u‖² < κ ‖P_W u‖²` for every nonzero coefficient vector. -/
theorem detects_strict [W.HasOrthogonalProjection] (cert : LiftCertificate W y h κ)
    (strict : (κ • liftLower cert.B cert.R cert.H - cert.A).PosDef) {z : n → ℝ} (hz : z ≠ 0) :
    ‖synthesis y z‖ ^ 2 < κ * ‖W.starProjection (synthesis y z)‖ ^ 2 := by
  have hs := strict.dotProduct_mulVec_pos hz
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    cert.mass_eq, cert.lower_eq_dualLower, smul_eq_mul, sub_pos] at hs
  exact hs.trans_le
    (mul_le_mul_of_nonneg_left (dualLower_le_weak_sq W (cert.test_mem z)) cert.nonneg)

/-- Detection on the whole span of the image basis. -/
theorem detects_span [W.HasOrthogonalProjection] (cert : LiftCertificate W y h κ) {u : E}
    (hu : u ∈ Submodule.span ℝ (Set.range y)) :
    ‖u‖ ^ 2 ≤ κ * ‖W.starProjection u‖ ^ 2 := by
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  exact cert.detects z

/-- A strict certificate forces a positive-definite image Gram, independent image vectors and
image dimension `card n`. A null mass vector has zero image, so its lower score is `-‖h (R z)‖²`. -/
theorem posDef_mass (cert : LiftCertificate W y h κ)
    (strict : (κ • liftLower cert.B cert.R cert.H - cert.A).PosDef) :
    cert.A.PosDef ∧ LinearIndependent ℝ y ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range y)) = Fintype.card n := by
  have hherm : cert.A.IsHermitian := by
    ext i l
    simp only [Matrix.conjTranspose_apply, star_trivial, cert.image, real_inner_comm]
  have hpos : cert.A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz => ?_
    rw [star_trivial, cert.mass_eq]
    refine (sq_nonneg _).lt_of_ne fun hzero => ?_
    have hu : synthesis y z = 0 := by
      rw [eq_comm, sq_eq_zero_iff, norm_eq_zero] at hzero
      exact hzero
    have hs := strict.dotProduct_mulVec_pos hz
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      cert.mass_eq, cert.lower_eq_dualLower, hu, smul_eq_mul, dualLower, inner_zero_left,
      norm_zero] at hs
    nlinarith [sq_nonneg ‖synthesis h (cert.R *ᵥ z)‖, cert.nonneg]
  have hind : LinearIndependent ℝ y := by
    refine Fintype.linearIndependent_iff.mpr fun z hz i => ?_
    have hzero : z ⬝ᵥ (cert.A *ᵥ z) = 0 := by
      rw [cert.mass_eq]
      change ‖∑ i, z i • y i‖ ^ 2 = 0
      rw [hz, norm_zero]
      norm_num
    by_contra hne
    have hz0 : z ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
    have := hpos.dotProduct_mulVec_pos hz0
    rw [star_trivial, hzero] at this
    exact lt_irrefl 0 this
  exact ⟨hpos, hind, finrank_span_eq_card hind⟩

end LiftCertificate

/-- The certificate gives `M_N ≤ √κ M_Z`, and equal vanishing, for every target whose difference
lies in the span of the image basis plus `N`. Hypotheses: the image basis is orthogonal to `N`,
`N ≤ Z`, and `Z` is orthogonal to `W`. -/
theorem finite_comparison_of_lift (N Z : Submodule ℝ E) [W.HasOrthogonalProjection]
    [N.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    (cert : LiftCertificate W y h κ) (hNZ : N ≤ Z) (hZW : Z ≤ Wᗮ)
    (himage : ∀ i, y i ∈ Nᗮ) {a q : E}
    (htarget : q - a ∈ Submodule.span ℝ (Set.range y) ⊔ N) :
    minimumError N a q ≤ Real.sqrt κ * minimumError Z a q ∧
      (minimumError N a q = 0 ↔ minimumError Z a q = 0) := by
  refine finite_comparison _ N Z W le_sup_right hNZ hZW htarget (Real.sqrt_nonneg _) ?_
  rintro r ⟨hr, hrN⟩
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hr
  have hsN : s ∈ Nᗮ := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact himage i) hs
  have htN : t ∈ Nᗮ := by
    have := Nᗮ.sub_mem hrN hsN
    rwa [add_sub_cancel_left] at this
  have ht0 : t = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    exact Submodule.inner_right_of_mem_orthogonal ht htN
  rw [ht0, add_zero, Real.sq_sqrt cert.nonneg]
  exact cert.detects_span hs

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SourceImage
