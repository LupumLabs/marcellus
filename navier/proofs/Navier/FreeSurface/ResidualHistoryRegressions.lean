import Navier.FreeSurface.ResidualHistory

/-! Public zero/MIN controls and finite accounting boundaries. Conditional
successful-call tests do not assert existence or private-fixture reachability. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource

namespace Navier.FreeSurface.ResidualHistoryRegressions

open ResidualHistory ResidualPolynomial ResidualCompletion
open Navier.Semantics.FreeSurfaceModeFamily Navier.Semantics.FreeSurfaceCellCertificate
  Navier.Semantics.FreeSurfaceSourceDual Navier.Semantics.FreeSurfaceWeightedCandidateHistory
  Navier.Semantics.FreeSurfaceWeightedCandidateComparison Navier.Semantics.FreeSurfaceModeIndex
  Navier.Semantics.FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def zeroMode : Mode := Array.make 2#usize [0#i32, 0#i32]

def minimumMode : Mode := Array.make 2#usize [(-2147483648)#i32, (-2147483648)#i32]

theorem public_zero_mode_refuses (receipt : free_surface.CellReceipt) (auxiliary : Auxiliary) :
    free_surface.residual.check_completion receipt zeroMode auxiliary = ok (.Err .ZeroMode) := by
  apply zero_mode_refusal
  norm_num [ResidualContext.modeSquare_formula, zeroMode, arrayEntry, Array.make]

theorem zero_mode_cannot_enter (receipt : free_surface.CellReceipt) (k : Frequency)
    (call : SuccessfulStep receipt k) : call.mode ≠ zeroMode := by
  intro same
  have positive := (call.certificate 0).nonzero
  rw [same] at positive
  norm_num [ResidualContext.modeSquare_formula, zeroMode, arrayEntry, Array.make] at positive

theorem minimum_mode_square : ResidualContext.modeSquare minimumMode = 2 ^ 63 := by
  norm_num [ResidualContext.modeSquare_formula, minimumMode, arrayEntry, Array.make]

/-- Both MIN signed coordinates are an actual source mode_square success. No
whole check_completion success is asserted by this eligibility control. -/
theorem public_minimum_mode_eligible : ∃ squared,
    free_surface.residual.mode_square minimumMode = ok (.Ok squared) ∧ squared.val = 2 ^ 63 := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (ResidualContext.mode_square_spec minimumMode)
  cases reply with
  | Ok squared => exact ⟨squared, called, meaning.1.trans minimum_mode_square⟩
  | Err error =>
    exact False.elim (by
      have empty := meaning.2
      rw [minimum_mode_square] at empty
      norm_num at empty)

theorem minimum_retains_both_signs (receipt : free_surface.CellReceipt) (k : Frequency)
    (call : SuccessfulStep receipt k) (same : call.mode = minimumMode) :
    ∀ i, k.wavevector i = -2147483648 := by
  intro i
  have exactCoordinate := call.mode_coordinates i
  rw [same] at exactCoordinate
  fin_cases i <;> simpa [minimumMode, arrayEntry, Array.make] using exactCoordinate.symm

theorem source_and_physical_frequency_exact (receipt : free_surface.CellReceipt) (k : Frequency)
    (call : SuccessfulStep receipt k) :
    ResidualContext.modeFrequency call.mode (call.certificate 0).nonzero = k :=
  call.frequency_eq _

def emptyCalls (k : Frequency) : Calls (fun j : Fin 0 => Fin.elim0 j) k :=
  fun j => Fin.elim0 j

theorem empty_call_sums (k : Frequency) :
    (emptyCalls k).momentumSum = 0 ∧ (emptyCalls k).kinematicSum = 0 := by
  simp only [Calls.momentumSum, Calls.kinematicSum, Finset.univ_eq_empty, Finset.sum_empty, and_self]

theorem singleton_call_sums (receipt : free_surface.CellReceipt) (k : Frequency)
    (call : SuccessfulStep receipt k) :
    Calls.momentumSum (fun _ : Fin 1 => call) = call.momentumUpper ∧
      Calls.kinematicSum (fun _ : Fin 1 => call) = call.kinematicUpper := by
  simp only [Calls.momentumSum, Calls.kinematicSum, Fin.sum_univ_one, and_self]

/-- These zero consequences require an actual successful return. -/
theorem returned_zero_kinematic (receipt : free_surface.CellReceipt) (k : Frequency)
    (call : SuccessfulStep receipt k) (zero : ResidualRational.value call.out.kinematic_square = 0) :
    ResidualRational.ZeroNormalized call.out.kinematic_square ∧ call.kinematicUpper = 0 := by
  refine ⟨call.zero_kinematic_canonical zero, call.zero_kinematic_upper ?_⟩
  simp only [SuccessfulStep.kinematicSquare, zero, Rat.cast_zero]

theorem zero_kinematic_family {n : ℕ} (receipt : Fin n → free_surface.CellReceipt) (k : Frequency)
    (calls : Calls receipt k) (zero : ∀ j, (calls j).kinematicSquare = 0) : calls.kinematicSum = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact (calls j).zero_kinematic_upper (zero j)

theorem history_preserves_original_receipts {p : Point} {a b : ℝ} (history : ReceiptHistory p a b)
    (mode : Index) (calls : HistoryCalls history mode) (j : Fin history.receipts.length) :
    (calls j).out.receipt = history.view.receipt j ∧
      (calls j).out.mode = (calls j).mode ∧ (calls j).out.auxiliary = (calls j).auxiliary :=
  (calls j).source_custody

theorem history_exact_returned_charges {p : Point} {a b : ℝ} (history : ReceiptHistory p a b)
    (mode : Index) (calls : HistoryCalls history mode) :
    history.completionMomentum mode (calls.auxiliaryPolynomial false) (calls.auxiliaryPolynomial true) =
      (∑ j, (ResidualRational.value (calls j).out.momentum_upper : ℝ)) ∧
    history.completionKinematic mode =
      ∑ j, heightScale (history.view.positivePoint j) (frequency mode) *
        Real.sqrt (step * (ResidualRational.value (calls j).out.kinematic_square : ℝ)) :=
  ⟨calls.completionMomentum_returned, calls.completionKinematic_returned⟩

end
end Navier.FreeSurface.ResidualHistoryRegressions
