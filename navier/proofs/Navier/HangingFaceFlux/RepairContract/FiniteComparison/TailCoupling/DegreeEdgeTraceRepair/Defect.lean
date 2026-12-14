import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Metric

/-! The fine-minus-coarse jump after three independent top-mode crops. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair

open Polynomial
noncomputable section

/-- The same local polynomial on both fine intervals in their increasing coordinates. -/
def diagonalMode (n : ℕ) : Halves := (mode n, mode n)

def cropFine (n : ℕ) (f : Halves) : Halves := (crop n f.1, crop n f.2)

/-- Fine cropped trace minus the restriction of the cropped intact coarse trace. -/
def defect (n : ℕ) (α : ℝ) : Halves := α • (restrict (mode n) - scale n • diagonalMode n)

/-- Original top component's physical mass. -/
def topMass (n : ℕ) (α : ℝ) : ℝ := α ^ 2 / (2 * (n : ℝ) + 1)

theorem topMass_eq_coarse (n : ℕ) (α : ℝ) : coarsePair (α • mode n) (α • mode n) = topMass n α := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mode_mass, topMass]
  ring

theorem topCoefficient_mode (n : ℕ) : topCoefficient n (mode n) = 1 := by
  rw [topCoefficient, mode_coeff_self, div_self (mode_lc_ne n)]

/-- The mismatch formula holds for every coherent polynomial, including arbitrary lower modes. -/
theorem crop_jump (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    cropFine n (restrict p) - restrict (crop n p) = defect n (topCoefficient n p) := by
  obtain ⟨hl, hu⟩ := restrict_top n hp
  have h : cropFine n (restrict p) = restrict p - (scale n * topCoefficient n p) • diagonalMode n := by
    apply Prod.ext
    · change (restrict p).1 - topCoefficient n (restrict p).1 • mode n = _
      rw [hl]
      rfl
    · change (restrict p).2 - topCoefficient n (restrict p).2 • mode n = _
      rw [hu]
      rfl
  rw [h, crop, map_sub, map_smul, defect]
  module

/-- Both local defects lie in the target space of the crop. -/
theorem defect_local_degree (n : ℕ) (α : ℝ) :
    (defect n α).1 ∈ degreeLT ℝ n ∧ (defect n α).2 ∈ degreeLT ℝ n := by
  obtain ⟨hl, hu⟩ := restrict_top n (mode_degreeLE n)
  rw [topCoefficient_mode, mul_one] at hl hu
  obtain ⟨hdl, hdu⟩ := restrict_mem_degree (mode_degreeLE n)
  constructor
  · change α • ((restrict (mode n)).1 - scale n • mode n) ∈ degreeLT ℝ n
    exact (degreeLT ℝ n).smul_mem α (by simpa only [crop, hl] using crop_mem n hdl)
  · change α • ((restrict (mode n)).2 - scale n • mode n) ∈ degreeLT ℝ n
    exact (degreeLT ℝ n).smul_mem α (by simpa only [crop, hu] using crop_mem n hdu)

theorem mode_pair_coefficient (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    coarsePair (mode n) p = topCoefficient n p * coarsePair (mode n) (mode n) := by
  have h := mode_orthogonal n (crop_mem n hp)
  simp only [crop, map_sub, map_smul, smul_eq_mul] at h
  exact sub_eq_zero.mp h

private theorem diagonal_restrict (n : ℕ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    finePair (diagonalMode n) (restrict p) = scale n * coarsePair (mode n) p := by
  obtain ⟨hl, hu⟩ := restrict_mem_degree hp
  obtain ⟨hcl, hcu⟩ := restrict_top n hp
  rw [finePair_apply]
  change (coarsePair (mode n) (restrict p).1 + coarsePair (mode n) (restrict p).2) / 2 = _
  rw [mode_pair_coefficient n hl, mode_pair_coefficient n hu, mode_pair_coefficient n hp, hcl, hcu]
  ring

/-- The adjoint defect on degree-`≤ n` coarse trials is purely the top direction. -/
theorem defect_pair_restrict (n : ℕ) (α : ℝ) {p : ℝ[X]} (hp : p ∈ degreeLE ℝ n) :
    finePair (defect n α) (restrict p) = α * (1 - scale n ^ 2) * coarsePair (mode n) p := by
  simp only [defect, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    restrict_isometry, diagonal_restrict n hp]
  ring

/-- Every lower coherent correction is orthogonal to the jump, for every real amplitude. -/
theorem defect_orthogonal (n : ℕ) (α : ℝ) {p : ℝ[X]} (hp : p ∈ degreeLT ℝ n) :
    finePair (defect n α) (restrict p) = 0 := by
  rw [defect_pair_restrict n α (mem_degreeLE.mpr (mem_degreeLT.mp hp).le), mode_orthogonal n hp, mul_zero]

private theorem defect_pair_diagonal (n : ℕ) (α : ℝ) : finePair (defect n α) (diagonalMode n) = 0 := by
  rw [finePair_apply]
  obtain ⟨hl, hu⟩ := defect_local_degree n α
  change (coarsePair (defect n α).1 (mode n) + coarsePair (defect n α).2 (mode n)) / 2 = 0
  rw [coarsePair_comm _ (mode n), mode_orthogonal n hl, coarsePair_comm _ (mode n), mode_orthogonal n hu]
  norm_num

/-- With physical half weights the exact squared mismatch is `(1 - 4⁻ⁿ)e`. -/
theorem defect_mass (n : ℕ) (α : ℝ) :
    finePair (defect n α) (defect n α) = (1 - scale n ^ 2) * topMass n α := by
  change finePair (defect n α) (α • (restrict (mode n) - scale n • diagonalMode n)) = _
  rw [map_smul, map_sub, map_smul, defect_pair_diagonal, defect_pair_restrict n α (mode_degreeLE n), mode_mass]
  simp only [smul_eq_mul, mul_zero, sub_zero, topMass]
  ring

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
