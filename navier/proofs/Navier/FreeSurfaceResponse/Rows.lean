import Navier.FreeSurfaceResponse.Reconstruction
import Navier.FreeSurfaceResponse.Traction

/-! Physical row tests in the finite chart. The native kinematic row is the
unweighted height-rate defect. Its contribution to the energy account carries
the original restoring coefficient; it is not a momentum residual. -/

namespace Navier.FreeSurfaceResponse.Reconstruction

open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open scoped RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem inner_phaseUnit (a : PhaseVector) (phase : Fin 2) :
    inner ℝ a (phaseUnit phase) = a phase := by
  fin_cases phase <;> simp [phaseUnit, PiLp.inner_apply]

theorem fullResidual_height_test (p : Point) (k : Frequency)
    (velocityRate velocity : V p k) (heightRate height : PhaseVector)
    (load : StrongDual ℝ (V p k)) (phase : Fin 2) :
    fullResidual p k (encodeState p k (inclusion p k velocityRate) heightRate)
        (encodeForm p k velocity height) load (encodeForm p k 0 (phaseUnit phase)) =
      restoringWeight p k * kinematicResidual p k velocity heightRate phase := by
  rw [residual_split]
  simp [momentumResidual, inner_phaseUnit]

/-- The height row has the restoring weight in the full form residual. -/
def rowScale (p : Parameters) (k : Frequency) (row : Fin 17) : ℝ :=
  if row.val = 16 then p.restoring k else 1

/-- Original finite-model rows, with the kinematic defect left unweighted. -/
def physicalRow (p : Parameters) (k : Frequency)
    (velocityRate velocity : V p.semanticPoint k) (heightRate height : PhaseVector)
    (load : StrongDual ℝ (V p.semanticPoint k)) (row : Fin 17) (phase : Fin 2) : ℝ :=
  if row.val = 16 then kinematicResidual p.semanticPoint k velocity heightRate phase
  else fullResidual p.semanticPoint k
    (encodeState p.semanticPoint k (inclusion p.semanticPoint k velocityRate) heightRate)
    (encodeForm p.semanticPoint k velocity height) load (basisForm p k row phase)

theorem physicalRow_meaning (p : Parameters) (k : Frequency)
    (velocityRate velocity : V p.semanticPoint k) (heightRate height : PhaseVector)
    (load : StrongDual ℝ (V p.semanticPoint k)) (row : Fin 17) (phase : Fin 2) :
    fullResidual p.semanticPoint k
        (encodeState p.semanticPoint k (inclusion p.semanticPoint k velocityRate) heightRate)
        (encodeForm p.semanticPoint k velocity height) load (basisForm p k row phase) =
      rowScale p k row * physicalRow p k velocityRate velocity heightRate height load row phase := by
  by_cases h : row.val = 16
  · have bound8 : ¬ row.val < 8 := by omega
    have bound16 : ¬ row.val < 16 := by omega
    simp only [basisForm, bound8, bound16, dite_false]
    rw [fullResidual_height_test]
    simp [rowScale, physicalRow, h, (p.coefficient_adapter k).2.2.2.2.2]
  · simp [rowScale, physicalRow, h]

def physicalRowWork (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (coefficients : Coefficients) (velocityRate velocity : V p.semanticPoint k)
    (heightRate height : PhaseVector) (load : StrongDual ℝ (V p.semanticPoint k)) : ℝ :=
  ∑ row, ∑ phase, active poloidalCount transverseCount row * coefficients row phase *
    (rowScale p k row * physicalRow p k velocityRate velocity heightRate height load row phase)

theorem physicalRowWork_meaning (p : Parameters) (k : Frequency) (poloidalCount transverseCount : ℕ)
    (coefficients : Coefficients) (velocityRate velocity : V p.semanticPoint k)
    (heightRate height : PhaseVector) (load : StrongDual ℝ (V p.semanticPoint k)) :
    physicalRowWork p k poloidalCount transverseCount coefficients velocityRate velocity
        heightRate height load =
      fullResidual p.semanticPoint k
        (encodeState p.semanticPoint k (inclusion p.semanticPoint k velocityRate) heightRate)
        (encodeForm p.semanticPoint k velocity height) load
        (value p k poloidalCount transverseCount coefficients) := by
  rw [residual_work]
  simp only [physicalRowWork, rowWork, physicalRow_meaning]

end
end Navier.FreeSurfaceResponse.Reconstruction
