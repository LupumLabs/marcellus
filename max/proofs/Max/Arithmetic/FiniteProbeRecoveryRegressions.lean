import Max.Arithmetic.FiniteProbeRecovery
import Max.Fracture.FrozenPatchLifetimeHeat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! Exact controls for shared raw errors and unpaired signed voltages. -/

namespace Max.FiniteProbeRecoveryRegressions

open Matrix FiniteProbeRecovery
open FrozenPatchLifetimeHeat (singleDrive remaining)
open FrozenPatchReachableSummary (read moment)

set_option autoImplicit false

private noncomputable def cumulativeMass : Matrix (Fin 2) (Fin 2) ℝ := !![-1/2, 0; -1/2, -1/2]
private def unitError : Reads 2 := ![1, 1]
private def netChange : Reads 2 := ![-1, 1]

/-- Subtracting two cumulative masses cancels the first raw error. -/
theorem cumulative_debit :
    IsGreatest ((fun η => netChange ⬝ᵥ (cumulativeMass *ᵥ η)) '' errorBox unitError) (1/2) := by
  have nonnegative (i : Fin 2) : 0 ≤ unitError i := by
    fin_cases i <;> norm_num [unitError]
  have exactDebit : debit unitError (cumulativeMassᵀ *ᵥ netChange) = 1/2 := by
    norm_num [debit, unitError, cumulativeMass, netChange, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simpa only [exactDebit] using derived_debit_isGreatest nonnegative cumulativeMass netChange

/-- The marginal bounds admit this vector, which the shared raw errors exclude. -/
theorem cumulative_marginals_are_loose :
    (![1/2, -1] : Reads 2) ∈ errorBox ![1/2, 1] ∧
      (![1/2, -1] : Reads 2) ∉ (fun η => cumulativeMass *ᵥ η) '' errorBox unitError := by
  refine ⟨mem_errorBox.mpr ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · rintro ⟨η, bounded, reaches⟩
    have first := congrFun reaches 0
    have second := congrFun reaches 1
    norm_num [cumulativeMass, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at first second
    have allowed : η 1 ≤ 1 := (abs_le.mp (mem_errorBox.mp bounded 1)).2
    linarith

private def signedDrives : Fin 2 → ℚ := ![1, -1]
private def skewed : Fin 2 → ℚ := ![1/4, 3/4]
private def reflectedAverage : Fin 2 → ℚ := ![1/2, 1/2]

/-- Equal-mass patches match the unpaired probe at voltage one. Averaging
the active patch with its reflection breaks equality of the observation. -/
theorem unpaired_voltage_cancellation :
    moment (singleDrive 0) 1 0 = 1 ∧ moment signedDrives skewed 0 = 1 ∧
    (read (singleDrive 0) 1 1).heat = 1 ∧ (read signedDrives skewed 1).heat = 1 ∧
    (read signedDrives reflectedAverage 1).heat = 2 ∧
    remaining (singleDrive 0) 1 0 = 0 ∧ remaining signedDrives skewed 0 = 2 := by
  decide +kernel

end Max.FiniteProbeRecoveryRegressions
