import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram.Physical
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram.Quotient
import Mathlib.Data.Fintype.Powerset

/-! A rational quotient Gram bound for the physical RT₀ ring correction. -/

open InnerProductSpace
open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open TargetGap (Field Scalar WeakGradient HasH1Gradient scalarField gradientField)
open FiniteComparison (synthesis posSemidef_of_diagonal_factor projection_sq_of_normal_equations)
open FiniteComparison.SplitRT0 (realMatrix realMatrix_mul realMatrix_sub realMatrix_smul
  realMatrix_transpose realMatrix_diagonal)

noncomputable section

namespace RingGram

private def testSpace : Submodule ℝ Field := Submodule.span ℝ (Set.range testField)

private instance : FiniteDimensional ℝ testSpace :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private theorem projection_zero {g : Field} (hg : ∀ i, ⟪testField i, g⟫_ℝ = 0) :
    testSpace.starProjection g = 0 := by
  apply LinearMap.mem_ker.mp
  rw [testSpace.ker_starProjection]
  apply (testSpace.mem_orthogonal' g).2
  have h : testSpace ≤ LinearMap.ker (innerSL ℝ g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪g, testField i⟫_ℝ = 0
    rw [real_inner_comm]
    exact hg i
  exact fun z hz => LinearMap.mem_ker.mp (h hz)

private theorem parent_projection_zero (p : ParentRT0) :
    testSpace.starProjection (fluxField p.restrict) = 0 := by
  obtain ⟨φ, hφ, he⟩ := parent_gradient p
  have h : HasH1Gradient (scalarField φ hφ.continuous) (gradientField φ hφ) :=
    subset_closure ⟨φ, hφ, rfl⟩
  rw [he]
  exact projection_zero (test_orthogonal h.weakGradient)

private theorem comparison_psd :
    ((100 : ℝ) • ((realMatrix J)ᵀ * realMatrix Y) - realMatrix N).PosSemidef := by
  have h := congrArg realMatrix comparison_factor
  simp only [realMatrix_sub, realMatrix_mul, realMatrix_smul, realMatrix_transpose,
    realMatrix_diagonal, comparisonConstant, Rat.cast_ofNat] at h
  rw [h]
  exact posSemidef_of_diagonal_factor (realMatrix F) _ fun i => (Rat.cast_pos.mpr (pivots_positive i)).le

private theorem cost_le_projection (y : Fin 5 → ℝ) :
    y ⬝ᵥ (realMatrix N *ᵥ y) ≤
      100 * ‖testSpace.starProjection (synthesis fluxBasis (realMatrix R *ᵥ y))‖ ^ 2 := by
  have hsol : realMatrix S * realMatrix Y = realMatrix B * realMatrix R := by
    simpa only [J, realMatrix_mul] using congrArg realMatrix normal_equation
  have hnorm : ‖testSpace.starProjection (synthesis fluxBasis (realMatrix R *ᵥ y))‖ ^ 2 =
      y ⬝ᵥ (((realMatrix J)ᵀ * realMatrix Y) *ᵥ y) := by
    letI : (Submodule.span ℝ (Set.range testField)).HasOrthogonalProjection :=
      (inferInstance : testSpace.HasOrthogonalProjection)
    rw [J, realMatrix_mul]
    exact projection_sq_of_normal_equations stiffness_inner coupling_inner hsol y
  have h := comparison_psd.dotProduct_mulVec_nonneg y
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, sub_nonneg] at h
  rw [hnorm]
  exact h

end RingGram

open RingGram

theorem ringLayout_count : Fintype.card (Set Side) = 16 := by
  rw [← Fintype.card_congr (Fintype.finsetEquivSet (α := Side)), Fintype.card_finset]
  decide +kernel

/-- One physical squared-error bound for every subset of the four affected sides. -/
theorem FreshRing.changeSq_le_100_of_weakGradient {fine : Set Side} {r : FreshRing fine}
    {f : ℝ} (h : r.Admissible f) {v : Scalar} {q : Field} (hq : WeakGradient v q) :
    r.changeSq h ≤ 100 * ‖fluxField r.patch - q‖ ^ 2 := by
  obtain ⟨y, hcoeff, hcost⟩ := ring_quotient h
  have hres : synthesis fluxBasis (realMatrix R *ᵥ y) =
      fluxField r.patch - fluxField (r.coarsen h).parent.restrict := by
    rw [← hcoeff, synthesis_fluxBasis, flux_sub]
  have hproj : testSpace.starProjection (synthesis fluxBasis (realMatrix R *ᵥ y)) =
      testSpace.starProjection (fluxField r.patch - q) := by
    rw [hres, map_sub, map_sub, parent_projection_zero, projection_zero (test_orthogonal hq), sub_zero]
  rw [hcost]
  refine (cost_le_projection y).trans ?_
  rw [hproj]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (testSpace.norm_starProjection_apply_le _))
    (by norm_num)

/-- The physical norm of the change on the ring is at most ten times the parent error. -/
theorem FreshRing.changeNorm_le_10_of_weakGradient {fine : Set Side} {r : FreshRing fine}
    {f : ℝ} (h : r.Admissible f) {v : Scalar} {q : Field} (hq : WeakGradient v q) :
    Real.sqrt (r.changeSq h) ≤ 10 * ‖fluxField r.patch - q‖ := by
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  simpa only [mul_pow, show (10 : ℝ)^2 = 100 by norm_num] using
    changeSq_le_100_of_weakGradient h hq

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
