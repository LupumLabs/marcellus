import Navier.TrialSchurCertificate.TrialCertificate

/-! A reconstruction in physical mass coordinates bounds the inverse energy of
the complete registered scalar residual. -/

namespace Navier.RegisteredFluxResidual.FluxResidual

open Matrix
open Navier.HangingFaceFlux.RepairContract.FiniteComparison (dotProduct_transpose_mul)
open Navier.RegisteredSchur.ProjectionResidual
open Navier.TrialSchurCertificate.TrialCertificate (pairingMatrix pairingMatrix_form)
open Navier.RegisteredSchur.RectangularField (PatchField)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Physical load rows of a field map, in the complete registered scalar order. -/
def loadMatrix (p : ℕ) (V : (ι → ℝ) →ₗ[ℝ] PatchField) : Matrix (ScalarIndex p) ι ℝ :=
  LinearMap.toMatrix' ((load p).comp V)

theorem loadMatrix_mulVec (p : ℕ) (V : (ι → ℝ) →ₗ[ℝ] PatchField) (x : ι → ℝ) :
    loadMatrix p V *ᵥ x = load p (V x) := by
  rw [loadMatrix, LinearMap.toMatrix'_mulVec]
  rfl

/-- The signed residual uses the same complete scalar trial as the physical input. -/
def residualMatrix (p : ℕ) (V : (ι → ℝ) →ₗ[ℝ] PatchField) (L : Matrix (ScalarIndex p) ι ℝ) :
    Matrix (ScalarIndex p) ι ℝ :=
  loadMatrix p V - registeredGram p * L

theorem residualMatrix_mulVec (p : ℕ) (V : (ι → ℝ) →ₗ[ℝ] PatchField)
    (L : Matrix (ScalarIndex p) ι ℝ) (x : ι → ℝ) :
    residualMatrix p V L *ᵥ x = residual p (V x) (L *ᵥ x) := by
  rw [residualMatrix, Matrix.sub_mulVec, loadMatrix_mulVec, ← Matrix.mulVec_mulVec, residual_eq]

variable {p : ℕ} {V σ : (ι → ℝ) →ₗ[ℝ] PatchField} {L : Matrix (ScalarIndex p) ι ℝ}

/-- Matching the complete registered load is equivalent to matching the residual
on the entire registered test span. Green's formula can supply the latter from
matching divergences, oriented normal jumps and exterior normal traces. -/
theorem loadMatrix_eq_iff_agrees :
    loadMatrix p σ = residualMatrix p V L ↔
      ∀ x w, w ∈ registeredGradientSpan p →
        inner ℝ w (σ x) = inner ℝ w (V x - synthesis p (L *ᵥ x)) := by
  rw [Matrix.ext_iff_mulVec]
  simp only [loadMatrix_mulVec, residualMatrix_mulVec, residual_eq_load_sub]
  constructor
  · intro same x w hw
    obtain ⟨c, rfl⟩ := (range_synthesis p).symm ▸ hw
    rw [inner_synthesis_left, inner_synthesis_left, same x]
  · intro agrees x
    funext i
    exact agrees x (registeredGradient p i) (Submodule.subset_span ⟨i, rfl⟩)

/-- The projection of the reconstruction is exactly the error of the scalar trial. -/
theorem projectionError_eq (agrees : loadMatrix p σ = residualMatrix p V L) (x : ι → ℝ) :
    (registeredGradientSpan p).starProjection (V x) - synthesis p (L *ᵥ x) =
      (registeredGradientSpan p).starProjection (σ x) := by
  let G := registeredGradientSpan p
  have orth : V x - synthesis p (L *ᵥ x) - σ x ∈ Gᗮ := by
    intro w hw
    rw [inner_sub_right, loadMatrix_eq_iff_agrees.mp agrees x w hw, sub_self]
  have zero := G.starProjection_apply_eq_zero_iff.mpr orth
  rw [map_sub, map_sub, G.starProjection_eq_self_iff.mpr (synthesis_mem p _)] at zero
  exact sub_eq_zero.mp zero

/-- The physical flux Gram pays the error in every joint direction with constant one. -/
theorem projectionError_sq_le (agrees : loadMatrix p σ = residualMatrix p V L) (x : ι → ℝ) :
    ‖(registeredGradientSpan p).starProjection (V x) - synthesis p (L *ᵥ x)‖ ^ 2 ≤
      x ⬝ᵥ (pairingMatrix σ σ *ᵥ x) := by
  rw [projectionError_eq agrees, pairingMatrix_form, real_inner_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) ((registeredGradientSpan p).norm_starProjection_apply_le _) _

/-- The projected residual attains the row-constrained minimum in every joint
direction at once. -/
theorem exists_fluxGram_eq (V : (ι → ℝ) →ₗ[ℝ] PatchField) (L : Matrix (ScalarIndex p) ι ℝ) :
    ∃ σ : (ι → ℝ) →ₗ[ℝ] PatchField, loadMatrix p σ = residualMatrix p V L ∧
      ∀ x, x ⬝ᵥ (pairingMatrix σ σ *ᵥ x) =
        ‖(registeredGradientSpan p).starProjection (V x) - synthesis p (L *ᵥ x)‖ ^ 2 := by
  let G := registeredGradientSpan p
  let E := V - (synthesis p).comp L.toLin'
  refine ⟨G.starProjection.toLinearMap.comp E, loadMatrix_eq_iff_agrees.mpr ?_, ?_⟩
  · intro x w hw
    change inner ℝ w (G.starProjection (E x)) = inner ℝ w (E x)
    have equal := G.sub_starProjection_mem_orthogonal (E x) w hw
    rw [inner_sub_right, sub_eq_zero] at equal
    exact equal.symm
  · intro x
    rw [pairingMatrix_form, real_inner_self_eq_norm_sq]
    change ‖G.starProjection (V x - synthesis p (L *ᵥ x))‖ ^ 2 = _
    rw [map_sub, G.starProjection_eq_self_iff.mpr (synthesis_mem p _)]

/-- A checked solve gives the exact inverse energy of the same residual. -/
theorem residualGram_form {Y : Matrix (ScalarIndex p) ι ℝ}
    (solves : registeredGram p * Y = residualMatrix p V L) (x : ι → ℝ) :
    x ⬝ᵥ (((residualMatrix p V L)ᵀ * Y) *ᵥ x) =
      ‖(registeredGradientSpan p).starProjection (V x) - synthesis p (L *ᵥ x)‖ ^ 2 := by
  have solve : registeredGram p *ᵥ (Y *ᵥ x) = load p (V x - synthesis p (L *ᵥ x)) := by
    rw [Matrix.mulVec_mulVec, solves, residualMatrix_mulVec, residual_eq_load_sub]
  have projected := projection_eq_synthesis_of_solve p _ _ solve
  rw [map_sub, (registeredGradientSpan p).starProjection_eq_self_iff.mpr (synthesis_mem p _)]
    at projected
  rw [dotProduct_transpose_mul, dotProduct_comm, residualMatrix_mulVec, residual_eq_load_sub,
    ← solve, ← load_synthesis, ← inner_synthesis_left, real_inner_self_eq_norm_sq, ← projected]

private theorem pairingMatrix_isHermitian (A : (ι → ℝ) →ₗ[ℝ] PatchField) :
    (pairingMatrix A A).IsHermitian := by
  have h (i j : ι) : pairingMatrix A A i j = inner ℝ (A (Pi.single i 1)) (A (Pi.single j 1)) := by
    simpa only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using
      pairingMatrix_form A A (Pi.single i 1) (Pi.single j 1)
  ext i j
  change star (pairingMatrix A A j i) = pairingMatrix A A i j
  rw [star_trivial, h, h, real_inner_comm]

/-- The constant-one bound is a positive semidefinite matrix comparison. -/
theorem fluxGram_sub_residualGram_posSemidef {Y : Matrix (ScalarIndex p) ι ℝ}
    (agrees : loadMatrix p σ = residualMatrix p V L)
    (solves : registeredGram p * Y = residualMatrix p V L) :
    (pairingMatrix σ σ - (residualMatrix p V L)ᵀ * Y).PosSemidef := by
  have hG : (registeredGram p).IsHermitian := Matrix.isHermitian_gram ℝ _
  have hG' : (registeredGram p)ᵀ = registeredGram p := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hG
  have hR : ((residualMatrix p V L)ᵀ * Y).IsHermitian := by
    rw [← solves, transpose_mul, hG', ← Matrix.conjTranspose_eq_transpose_of_trivial Y]
    exact Matrix.isHermitian_conjTranspose_mul_mul Y hG
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((pairingMatrix_isHermitian σ).sub hR) ?_
  intro x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, residualGram_form (L := L) solves]
  exact projectionError_sq_le (L := L) agrees x

/-- With the registered Gram invertible, the bound applies to the inverse form. -/
theorem fluxGram_sub_inverseEnergy_posSemidef
    (agrees : loadMatrix p σ = residualMatrix p V L) (invertible : IsUnit (registeredGram p).det) :
    (pairingMatrix σ σ - (residualMatrix p V L)ᵀ *
      ((registeredGram p)⁻¹ * residualMatrix p V L)).PosSemidef :=
  fluxGram_sub_residualGram_posSemidef agrees
    (Matrix.mul_nonsing_inv_cancel_left _ _ invertible)

end
end Navier.RegisteredFluxResidual.FluxResidual

/-- info: 'Navier.RegisteredFluxResidual.FluxResidual.fluxGram_sub_inverseEnergy_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredFluxResidual.FluxResidual.fluxGram_sub_inverseEnergy_posSemidef
