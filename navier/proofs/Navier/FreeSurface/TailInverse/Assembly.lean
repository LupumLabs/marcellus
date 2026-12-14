import Navier.FreeSurface.TailInverse.Blocks
import Navier.FreeSurface.TailInverse.PrincipalTransport

/-! Conditional inversion of the assembled derivative from the three-block ledger.

The application supplies the continuous derivative and preconditioner, the constrained norm,
and the continuous bounds for all block actions. The residual, nonlinear remainder, and
geometry bounds enter the subsequent Newton argument. -/

open scoped BigOperators

set_option autoImplicit false

namespace Navier.FreeSurface.TailInverse.BlockLedger

/-- The checked ledger controls the full left defect in the declared state norm.
Injectivity of the whole preconditioner supplies the second inverse identity. -/
theorem exists_inverse_of_preconditioner {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {E : Block → Type*} [∀ block, SeminormedAddCommGroup (E block)]
    (ledger : BlockLedger) (accepted : ledger.check = true) (L : X →L[𝕜] Y) (B : Y →L[𝕜] X)
    (hinjective : Function.Injective B) (split : X → ∀ block, E block)
    (splitNorm : ∀ x, ‖x‖ = ledger.weightedNorm (split x))
    (rows : ∀ x row, ‖split ((1 - B.comp L) x) row‖ ≤
      ∑ column, (ledger.entry row column : ℝ) * ‖split x column‖) :
    ∃ G : Y →L[𝕜] X, G.comp L = ContinuousLinearMap.id 𝕜 X ∧
      L.comp G = ContinuousLinearMap.id 𝕜 Y ∧ ‖G‖ ≤ ‖B‖ / (1 - (ledger.z : ℝ)) := by
  obtain ⟨_, _, _, hz, _⟩ := ledger.check_eq_true.mp accepted
  apply exists_inverse_of_injective_preconditioner L B hinjective
  · exact ledger.opNorm_le accepted (1 - B.comp L) split splitNorm rows
  · simpa only [Rat.cast_one] using
      (Rat.cast_lt.mpr hz : (ledger.z : ℝ) < ((1 : ℚ) : ℝ))

end Navier.FreeSurface.TailInverse.BlockLedger
