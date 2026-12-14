import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Defect
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair.TraceCertificate
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory

/-! Quantitative estimates on a shared admissible data space for exact frozen repair. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair

open scoped Matrix

noncomputable section

variable {D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (old fresh frozen : Submodule ℝ E)
  [old.HasOrthogonalProjection] [fresh.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]

/-- The physical fresh residual for the anchor and target associated with each datum. -/
def freshResidualMap (anchor target : D →ₗ[ℝ] E) : D →ₗ[ℝ] E :=
  (LinearMap.id - fresh.starProjection.toLinearMap).comp (target - anchor)

/-- The frozen field starts at the exact old optimum for the same anchor and target. -/
def frozenGapMap (anchor target : D →ₗ[ℝ] E) : D →ₗ[ℝ] E :=
  (fresh.starProjection.toLinearMap -
    (old.starProjection.toLinearMap + frozen.starProjection.toLinearMap.comp
      (LinearMap.id - old.starProjection.toLinearMap))).comp (target - anchor)

variable {old fresh frozen}

theorem freshResidualMap_apply (anchor target : D →ₗ[ℝ] E) (d : D) :
    freshResidualMap fresh anchor target d = target d - affineMinimizer fresh (anchor d) (target d) := by
  rw [affineMinimizer_residual]
  rfl

theorem frozenGapMap_apply (anchor target : D →ₗ[ℝ] E) (d : D) :
    frozenGapMap old fresh frozen anchor target d =
      affineMinimizer fresh (anchor d) (target d) -
        affineMinimizer frozen (affineMinimizer old (anchor d) (target d)) (target d) := by
  unfold affineMinimizer
  rw [show target d - (anchor d + old.starProjection (target d - anchor d)) =
    target d - anchor d - old.starProjection (target d - anchor d) by abel]
  change fresh.starProjection (target d - anchor d) -
    (old.starProjection (target d - anchor d) +
      frozen.starProjection (target d - anchor d - old.starProjection (target d - anchor d))) = _
  abel

theorem ker_freshResidual_le_ker_frozenGap_iff (anchor target : D →ₗ[ℝ] E) :
    LinearMap.ker (freshResidualMap fresh anchor target) ≤
      LinearMap.ker (frozenGapMap old fresh frozen anchor target) ↔
    ∀ d, minimumError fresh (anchor d) (target d) = 0 →
      affineMinimizer fresh (anchor d) (target d) =
        affineMinimizer frozen (affineMinimizer old (anchor d) (target d)) (target d) := by
  change (∀ d, d ∈ LinearMap.ker _ → d ∈ LinearMap.ker _) ↔ _
  simp only [LinearMap.mem_ker, freshResidualMap_apply, frozenGapMap_apply, minimumError,
    norm_eq_zero, sub_eq_zero]

/-- At fixed finite dimension, reproduction gives a finite bound for that data space. -/
theorem exists_frozen_gap_bound_iff_kernel [FiniteDimensional ℝ D] (anchor target : D →ₗ[ℝ] E) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ d, ‖frozenGapMap old fresh frozen anchor target d‖ ≤
      C * ‖freshResidualMap fresh anchor target d‖) ↔
    LinearMap.ker (freshResidualMap fresh anchor target) ≤
      LinearMap.ker (frozenGapMap old fresh frozen anchor target) :=
  exists_defect_bound_iff _ _

/-- A factor on the image of the fresh residual carries its physical norm. The same bound
on the factor norms across all data spaces gives the same gap constant across them. -/
theorem frozen_gap_le_of_residual_factor (anchor target : D →ₗ[ℝ] E)
    (factor : LinearMap.range (freshResidualMap fresh anchor target) →L[ℝ] E)
    (factors : factor.toLinearMap.comp (freshResidualMap fresh anchor target).rangeRestrict =
      frozenGapMap old fresh frozen anchor target)
    {C : ℝ} (bound : ‖factor‖ ≤ C) (d : D) :
    ‖frozenGapMap old fresh frozen anchor target d‖ ≤ C * minimumError fresh (anchor d) (target d) := by
  have h := factor.le_of_opNorm_le bound ((freshResidualMap fresh anchor target).rangeRestrict d)
  rw [← factors]
  simpa [freshResidualMap_apply, minimumError] using h

/-- The full gap estimate gives the frozen/fresh error estimate by orthogonal projection. -/
theorem frozen_error_sq_le_of_gap_sq (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh)
    (a q : E) {C : ℝ}
    (bound : ‖affineMinimizer fresh a q - affineMinimizer frozen (affineMinimizer old a q) q‖ ^ 2 ≤
      C ^ 2 * minimumError fresh a q ^ 2) :
    minimumError frozen (affineMinimizer old a q) q ^ 2 ≤ (1 + C ^ 2) * minimumError fresh a q ^ 2 := by
  have inherited := hold (affineMinimizer_feasible old a q)
  linarith only [nested_projection_error_sq (q := q) hfrozen inherited, bound]

/-- Combine the physical response identity with the checked fresh residual Gram form. -/
private theorem frozen_gap_sq_le_of_schur_psd {p n : Type*} [Fintype p] [DecidableEq p] [Fintype n]
    (anchor target : (p → ℝ) →ₗ[ℝ] E) (residual : p → E)
    (S : Matrix n n ℝ) (L Y : Matrix n p ℝ) (G : Matrix p p ℝ) (C : ℝ)
    (residual_columns : ∀ j, freshResidualMap fresh anchor target (Pi.single j 1) = residual j)
    (response_energy : ∀ d, ‖frozenGapMap old fresh frozen anchor target d‖ ^ 2 =
      (Y *ᵥ d) ⬝ᵥ (S *ᵥ (Y *ᵥ d)))
    (mass : ∀ i j, G i j = inner ℝ (residual i) (residual j))
    (solves : S * Y = L)
    (comparison : (C ^ 2 • G - Lᵀ * Y).PosSemidef) (d : p → ℝ) :
    ‖frozenGapMap old fresh frozen anchor target d‖ ^ 2 ≤
      C ^ 2 * minimumError fresh (anchor d) (target d) ^ 2 := by
  have heq : d ⬝ᵥ ((Lᵀ * Y) *ᵥ d) = (Y *ᵥ d) ⬝ᵥ (S *ᵥ (Y *ᵥ d)) := by
    rw [dotProduct_transpose_mul, ← solves, ← Matrix.mulVec_mulVec, dotProduct_comm]
  have h := comparison.dotProduct_mulVec_nonneg d
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    heq, sub_nonneg] at h
  have decompose : ∑ j, d j • Pi.single j (1 : ℝ) = d := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, eq_comm (a := i)]
  have fields : synthesis residual d = freshResidualMap fresh anchor target d := by
    simp only [synthesis, ← residual_columns, ← map_smul, ← map_sum, decompose]
  have hres : minimumError fresh (anchor d) (target d) ^ 2 = d ⬝ᵥ (G *ᵥ d) := by
    rw [minimumError, ← freshResidualMap_apply, ← fields, ← real_inner_self_eq_norm_sq,
      inner_synthesis residual residual _ _ G mass]
  simpa only [response_energy, hres, smul_eq_mul] using h


/-- The coupled trace equations and the two sets of data columns fix the physical
response and fresh residual for every datum. The PSD check then bounds the gap. -/
theorem CoupledTraceLifts.frozen_gap_le_of_schur_psd {P O p ι : Type*}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup O] [InnerProductSpace ℝ O]
    [Fintype p] [DecidableEq p] [Fintype ι] {split : PhysicalSplit E P O}
    {L : LocalTraceLifts split old frozen fresh ι} (trace : CoupledTraceLifts L)
    (anchor target : (p → ℝ) →ₗ[ℝ] E) (residual : p → E)
    (F Y : Matrix ι p ℝ) (G : Matrix p p ℝ) {C : ℝ} (hC : 0 ≤ C)
    (residual_columns : ∀ j, freshResidualMap fresh anchor target (Pi.single j 1) = residual j)
    (forcing_columns : ∀ i j, F i j = L.forcing (anchor (Pi.single j 1)) (target (Pi.single j 1)) i)
    (mass : ∀ i j, G i j = inner ℝ (residual i) (residual j))
    (solves : (L.parentGram + trace.exteriorGram) * Y = F)
    (comparison : (C ^ 2 • G - Fᵀ * Y).PosSemidef) (d : p → ℝ) :
    ‖affineMinimizer fresh (anchor d) (target d) -
      exactFrozenMinimizer old frozen (anchor d) (target d)‖ ≤ C * minimumError fresh (anchor d) (target d) := by
  have hforce : F.mulVecLin = L.forcingMap anchor target := by
    apply (Pi.basisFun ℝ p).ext
    intro j
    funext i
    rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, L.forcingMap_apply, forcing_columns]
  have response_energy (coeff : p → ℝ) :
      ‖frozenGapMap old fresh frozen anchor target coeff‖ ^ 2 =
        (Y *ᵥ coeff) ⬝ᵥ ((L.parentGram + trace.exteriorGram) *ᵥ (Y *ᵥ coeff)) := by
    have hsolve : (L.parentGram + trace.exteriorGram) *ᵥ (Y *ᵥ coeff) =
        L.forcing (anchor coeff) (target coeff) := by
      rw [Matrix.mulVec_mulVec, solves, ← Matrix.mulVecLin_apply, hforce, L.forcingMap_apply]
    rw [frozenGapMap_apply, hsolve]
    exact (trace.energies_of_coupled_trace_solve (anchor coeff) (target coeff) hsolve).1
  have bound := frozen_gap_sq_le_of_schur_psd anchor target residual
    (L.parentGram + trace.exteriorGram) F Y G C residual_columns response_energy mass solves comparison d
  have hresidual : 0 ≤ minimumError fresh (anchor d) (target d) := norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hresidual)).mp
  simpa only [frozenGapMap_apply, exactFrozenMinimizer, mul_pow] using bound

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.FrozenRepair
