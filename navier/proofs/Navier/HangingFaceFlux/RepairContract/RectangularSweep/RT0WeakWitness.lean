import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Controls

/-! A submitted continuous biquadratic weak witness for the five-cell RT₀ repair budget. -/

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

open FiniteComparison (dualLower minimumError)
open OldOptimum (Faces)
open Reflection (V)
open RT0BudgetGeometry (faceField)
open RT0Weak (weakKernel)

noncomputable section

/-- For every nodal array `c`, the witness is orthogonal to the weak kernel. When the
mismatch `q − a` is the broken RT₀ field of the faces `p`, its score is `(5L − E) / 180` and
the clipped score is at most the squared weak optimum through `a`. -/
theorem submitted_witness (a q : Broken V) (p : Cell → Faces) (mismatch : q - a = faceField p)
    (c : Fin 7 → Fin 5 → ℝ) :
    witnessField c ∈ weakKernelᗮ ∧
      dualLower (q - a) (witnessField c) =
        scoreForm (fun i => (p i).west) (fun i => (p i).east) (fun i => (p i).south)
          (fun i => (p i).north) c / 180 ∧
      max 0 (dualLower (q - a) (witnessField c)) ≤ minimumError weakKernel a q ^ 2 :=
  ⟨witnessField_mem_orthogonal c, by rw [mismatch, witness_dual_eq], witness_lower_bound a q c⟩

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
