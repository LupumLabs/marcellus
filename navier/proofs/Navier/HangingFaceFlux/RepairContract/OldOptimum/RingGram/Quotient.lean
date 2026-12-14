import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingBound
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram.Arithmetic
import Navier.HangingFaceFlux.RepairContract.PhysicalRT0.MomentBinding

/-! The split RT₀ residual has five coordinates. Its squared one-ring change is
the child mass plus a diagonal contribution from the neighboring pairs. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

open PhysicalRT0 (Admits Coeff Data fluxBasis fluxField flux_mass synthesis_fluxBasis
  x_sub y_sub div_sub flux_sub)
open FiniteComparison (dotProduct_transpose_mul inner_synthesis)
open FiniteComparison.SplitRT0 (G cellDivergence coefficientIndex horizontalComponent
  realMatrix realMatrix_add realMatrix_diagonal realMatrix_mul realMatrix_transpose
  verticalComponent)

noncomputable section

/-- Read the center, symmetric midpoint, even difference, and two odd side
coordinates from the first half of each exterior face and the lower vertical cut.
All traces use the positive physical coordinate normals. -/
def quotientCoordinates (u : Coeff) : Fin 5 → ℝ :=
  let a := horizontalComponent u 0 0 (-1)
  let b := horizontalComponent u 1 0 1
  let c := verticalComponent u 0 0 (-1)
  let d := verticalComponent u 0 1 1
  let e := horizontalComponent u 0 0 1
  ![e - c, (a + b - c - d) / 4, (a + b + c + d) / 4, (b - a) / 2, (c - d) / 2]

private def residualData (d : Data) : Data :=
  ⟨fun _ => 0, fun j => d.west j - (averagedFaces d).west,
    fun j => d.east j - (averagedFaces d).east, fun i => d.south i - (averagedFaces d).south,
    fun i => d.north i - (averagedFaces d).north⟩

private theorem patch_residual_admits {d : Data} {u : Coeff} {f : ℝ}
    (hu : Admits d u) (hf : ∀ c, d.source c = f) :
    Admits (residualData d) (u - (averagedFaces d).parent.restrict) := by
  let v := (averagedFaces d).parent.restrict
  have hv : Admits ((averagedFaces d).data f) v :=
    (averagedFaces d).parent.restriction_admits (mean_parent_admits hu hf)
  change Admits (residualData d) (u - v)
  constructor
  · intro i j
    rw [div_sub, hu.source, hv.source, hf]
    exact sub_self f
  · intro j
    rw [x_sub, x_sub, hu.internalX, hv.internalX]
  · intro i
    rw [y_sub, y_sub, hu.internalY, hv.internalY]
  · intro j
    rw [x_sub, hu.west, hv.west]
    rfl
  · intro j
    rw [x_sub, hu.east, hv.east]
    rfl
  · intro i
    rw [y_sub, hu.south, hv.south]
    rfl
  · intro i
    rw [y_sub, hu.north, hv.north]
    rfl

private theorem residual_coordinates {d : Data} {u : Coeff}
    (hu : Admits (residualData d) u) :
    u = realMatrix R *ᵥ quotientCoordinates u := by
  have hd00 := hu.source 0 0
  have hd01 := hu.source 0 1
  have hd10 := hu.source 1 0
  have hd11 := hu.source 1 1
  have hx0 := hu.internalX 0
  have hx1 := hu.internalX 1
  have hy0 := hu.internalY 0
  have hy1 := hu.internalY 1
  have hw : horizontalComponent u 0 0 (-1) + horizontalComponent u 0 1 (-1) = 0 := by
    rw [hu.west, hu.west]
    dsimp [residualData, averagedFaces, halfMean]
    ring
  have he : horizontalComponent u 1 0 1 + horizontalComponent u 1 1 1 = 0 := by
    rw [hu.east, hu.east]
    dsimp [residualData, averagedFaces, halfMean]
    ring
  have hs : verticalComponent u 0 0 (-1) + verticalComponent u 1 0 (-1) = 0 := by
    rw [hu.south, hu.south]
    dsimp [residualData, averagedFaces, halfMean]
    ring
  have hn : verticalComponent u 0 1 1 + verticalComponent u 1 1 1 = 0 := by
    rw [hu.north, hu.north]
    dsimp [residualData, averagedFaces, halfMean]
    ring
  -- Eliminate the upper exterior traces and the remaining internal normals
  -- using cancellation, common traces and the four cell balances.
  norm_num [cellDivergence, horizontalComponent, verticalComponent, coefficientIndex, residualData]
    at hd00 hd01 hd10 hd11 hx0 hx1 hy0 hy1 hw he hs hn
  funext j
  fin_cases j <;>
    norm_num [realMatrix, R, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      quotientCoordinates, horizontalComponent, verticalComponent, coefficientIndex] <;>
    linarith only [hd00, hd01, hd10, hd11, hx0, hx1, hy0, hy1, hw, he, hs, hn]

/-- The averaging residual of every split patch admitted with a common load is
reconstructed by the five physical coordinates. -/
theorem quotient_coordinates {d : Data} {u : Coeff} {f : ℝ} (hu : Admits d u)
    (hf : ∀ c, d.source c = f) :
    let v := u - (averagedFaces d).parent.restrict
    v = realMatrix R *ᵥ quotientCoordinates v :=
  residual_coordinates (patch_residual_admits hu hf)

private theorem patch_difference_energy (u v : Coeff) :
    ‖fluxField v - fluxField u‖ ^ 2 = (u - v) ⬝ᵥ (realMatrix G *ᵥ (u - v)) := by
  rw [norm_sub_rev, ← flux_sub, ← real_inner_self_eq_norm_sq, ← synthesis_fluxBasis,
    inner_synthesis fluxBasis fluxBasis _ _ (realMatrix G) flux_mass]

private theorem neighbor_energy (u : Coeff) :
    ((horizontalComponent u 0 0 (-1)) ^ 2 + (horizontalComponent u 1 0 1) ^ 2 +
        (verticalComponent u 0 0 (-1)) ^ 2 + (verticalComponent u 0 1 1) ^ 2) / 3 =
      quotientCoordinates u ⬝ᵥ
        (Matrix.diagonal (fun i => (neighborDiagonal i : ℝ)) *ᵥ quotientCoordinates u) := by
  norm_num [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, quotientCoordinates,
    neighborDiagonal]
  ring

private theorem realMatrix_N :
    realMatrix N = (realMatrix R)ᵀ * realMatrix G * realMatrix R +
      Matrix.diagonal (fun i => (neighborDiagonal i : ℝ)) := by
  simp only [N, realMatrix_add, realMatrix_mul, realMatrix_transpose, realMatrix_diagonal]

/-- The coarsening residual and its full physical cost share the same five
coordinates for every template of retained neighbors. -/
theorem ring_quotient {fine : Set Side} {f : ℝ} {r : FreshRing fine} (h : r.Admissible f) :
    ∃ y : Fin 5 → ℝ, r.patch - (r.coarsen h).parent.restrict = realMatrix R *ᵥ y ∧
      r.changeSq h = y ⬝ᵥ (realMatrix N *ᵥ y) := by
  let v := (r.coarsen h).parent.restrict
  let u := r.patch - v
  let y := quotientCoordinates u
  have hu : Admits (residualData r.data) u := patch_residual_admits h.patch h.source
  have hy : u = realMatrix R *ᵥ y := residual_coordinates hu
  refine ⟨y, hy, ?_⟩
  rw [FreshRing.changeSq_eq h]
  change ‖fluxField v - fluxField r.patch‖ ^ 2 +
    (((residualData r.data).west 0) ^ 2 + ((residualData r.data).east 0) ^ 2 +
      ((residualData r.data).south 0) ^ 2 + ((residualData r.data).north 0) ^ 2) / 3 = _
  rw [← hu.west, ← hu.east, ← hu.south, ← hu.north, neighbor_energy, patch_difference_energy]
  change u ⬝ᵥ (realMatrix G *ᵥ u) +
    y ⬝ᵥ (Matrix.diagonal (fun i => (neighborDiagonal i : ℝ)) *ᵥ y) = _
  rw [realMatrix_N, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc,
    dotProduct_transpose_mul, ← Matrix.mulVec_mulVec, ← hy]

end

end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram
