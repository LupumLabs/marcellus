import Navier.HangingFaceFlux.RepairContract.OldOptimum.Patch
import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical.Evaluation

/-! The physical RT₀ coefficients in the common polynomial coordinates. -/

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector

open Polynomial PolynomialCauchy PhysicalRT0
open TargetGap (Child lo hi)
open FiniteComparison.SplitRT0 (coefficientIndex horizontalComponent verticalComponent cellDivergence)
open scoped Polynomial.Bivariate

noncomputable section

/-- Recenter the child polynomial at the split point and keep its physical slopes. -/
def polynomialPatch (u : Coeff) (c : Child) : Flux :=
  ⟨C (C (horizontalComponent u c.1 c.2 (centeredCoordinate c.1 (1/2))) +
        C (4 * u (coefficientIndex c.1 c.2 1)) * X),
   CC (verticalComponent u c.1 c.2 (centeredCoordinate c.2 (1/2))) +
        CC (4 * u (coefficientIndex c.1 c.2 3)) * Y⟩

theorem eval_polynomialPatch (u : Coeff) (c : Child) (z : ℂ) :
    (polynomialPatch u c).eval z = fluxPiece u c z := by
  apply Complex.ext <;>
    simp [Flux.eval, scalarEval, polynomialPatch, evalEval_C, fluxPiece, horizontalComponent,
      verticalComponent, centeredCoordinate, referenceCoordinate] <;> ring

theorem fluxField_polynomialPatch (u : Coeff) :
    PolynomialCauchy.fluxField (polynomialPatch u) = PhysicalRT0.fluxField u := by
  have he : (fun c => (polynomialPatch u c).eval) = fluxPiece u := by
    funext c z
    exact eval_polynomialPatch u c z
  unfold PolynomialCauchy.fluxField PhysicalRT0.fluxField
  congr 1

theorem polynomialPatch_isRT (u : Coeff) (c : Child) : (polynomialPatch u c).IsRT 0 := by
  constructor
  · intro i j h
    by_cases hj : j = 0
    · have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      simp only [polynomialPatch, coeff_add, coeff_C, coeff_C_mul_X, if_pos hj, if_neg hi0,
        if_neg hi1, zero_add]
    · simp [polynomialPatch, coeff_C_of_ne_zero hj]
  · intro i j h
    rcases h with hi | hj
    · have hi0 : i ≠ 0 := Nat.ne_of_gt hi
      simp only [polynomialPatch, coeff_add, coeff_C, coeff_C_mul_X]
      split_ifs <;> simp [coeff_C, hi0]
    · have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      simp only [polynomialPatch, coeff_add, coeff_C, coeff_C_mul_X, if_neg hj0, if_neg hj1,
        zero_add, coeff_zero]

theorem polynomialPatch_divergence {d : Data} {u : Coeff} {f : ℝ}
    (hu : Admits d u) (hf : ∀ c, d.source c = f) (c : Child) :
    (polynomialPatch u c).divergence = CC f := by
  have hx : derivativeX (polynomialPatch u c).x = CC (4 * u (coefficientIndex c.1 c.2 1)) := by
    apply Polynomial.ext
    intro n
    rw [coeff_derivativeX]
    by_cases hn : n = 0
    · subst n
      simp only [polynomialPatch, coeff_C_zero, derivative_add, derivative_C, derivative_C_mul_X,
        zero_add]
    · simp only [polynomialPatch, coeff_C_of_ne_zero hn, derivative_zero]
  rw [Flux.divergence, hx]
  simp only [polynomialPatch, derivative_add, derivative_C, derivative_C_mul_X, zero_add,
    ← map_add, ← mul_add]
  change CC (cellDivergence u c.1 c.2) = CC f
  rw [hu.source, hf]

private theorem middle_coordinates :
    centeredCoordinate 0 (1/2) = 1 ∧ centeredCoordinate 1 (1/2) = -1 := by
  constructor <;> norm_num [centeredCoordinate, referenceCoordinate, lo]

theorem polynomialPatch_vertical {d : Data} {u : Coeff} (hu : Admits d u) (j : Fin 2) :
    (polynomialPatch u (0,j)).verticalTrace.1 = (polynomialPatch u (1,j)).verticalTrace.1 := by
  simp only [Flux.verticalTrace, polynomialPatch, Bivariate.swap_C, coeff_map, coeff_add,
    coeff_C_zero, coeff_mul_X_zero, add_zero, middle_coordinates.1, middle_coordinates.2,
    hu.internalX j]

theorem polynomialPatch_horizontal {d : Data} {u : Coeff} (hu : Admits d u) (i : Fin 2) :
    (polynomialPatch u (i,0)).horizontalTrace.2 = (polynomialPatch u (i,1)).horizontalTrace.2 := by
  simp only [Flux.horizontalTrace, polynomialPatch, coeff_add, coeff_C_zero, coeff_mul_X_zero,
    add_zero, middle_coordinates.1, middle_coordinates.2, hu.internalY i]

/-- A common polynomial piece already has the four face values used by coarsening. -/
theorem averaged_parent_eq_of_polynomialPatch {d : Data} {u : Coeff} {p : Flux}
    (hu : Admits d u) (hp : ∀ c, polynomialPatch u c = p) :
    PhysicalRT0.fluxField ((averagedFaces d).parent.restrict) = PhysicalRT0.fluxField u := by
  let parent : ParentRT0 :=
    ⟨horizontalComponent u 0 0 (centeredCoordinate 0 0), 4 * u (coefficientIndex 0 0 1),
     verticalComponent u 0 0 (centeredCoordinate 0 0), 4 * u (coefficientIndex 0 0 3)⟩
  have lowerLeft (z : ℂ) : fluxPiece u (0,0) z = parent.eval z := by
    apply Complex.ext <;>
      simp [fluxPiece, ParentRT0.eval, parent, horizontalComponent, verticalComponent,
        centeredCoordinate, referenceCoordinate] <;> ring
  have piece (c : Child) (z : ℂ) : fluxPiece u c z = parent.eval z := by
    rw [← eval_polynomialPatch, hp c, ← hp (0,0), eval_polynomialPatch, lowerLeft]
  have west (j : Fin 2) : d.west j = parent.xConst := by
    rw [← hu.west j, ← (x_faces u (0,j) (lo j)).1, piece]
    norm_num [ParentRT0.eval, lo]
  have east (j : Fin 2) : d.east j = parent.xConst + parent.xSlope := by
    rw [← hu.east j, ← (x_faces u (1,j) (lo j)).2, piece]
    norm_num [ParentRT0.eval, hi, lo]
  have south (i : Fin 2) : d.south i = parent.yConst := by
    rw [← hu.south i, ← (y_faces u (i,0) (lo i)).1, piece]
    norm_num [ParentRT0.eval, lo]
  have north (i : Fin 2) : d.north i = parent.yConst + parent.ySlope := by
    rw [← hu.north i, ← (y_faces u (i,1) (lo i)).2, piece]
    norm_num [ParentRT0.eval, hi, lo]
  have faces : averagedFaces d = parentFaces parent := by
    ext <;> simp [averagedFaces, halfMean, parentFaces, west, east, south, north]
  have he : fluxPiece ((averagedFaces d).parent.restrict) = fluxPiece u := by
    funext c z
    rw [faces, parent_parentFaces, ParentRT0.restriction_eq, piece]
  unfold PhysicalRT0.fluxField
  congr 1

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector
