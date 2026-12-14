import Navier.FreeSurface.ResidualCompletionIntegral
import Navier.Semantics.FreeSurfaceWeightedCandidateHistory

/-! Finite successful source calls, at their original receipts and signed modes,
denote exactly the completion charges used by an executed physical history.
No finite family supplies countable summability or omitted-mode evidence. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResidualSource

namespace Navier.FreeSurface.ResidualHistory

open Navier.Semantics.FreeSurfaceModeFamily Navier.Semantics.FreeSurfaceModeIndex
  Navier.Semantics.FreeSurfaceCellCertificate Navier.Semantics.FreeSurfaceSourceDual
  Navier.Semantics.FreeSurfaceSourcePrefix Navier.Semantics.FreeSurfaceWeightedCandidateComparison
  Navier.Semantics.FreeSurfaceWeightedCandidateHistory Navier.Semantics.FreeSurfaceWeightedEvolution
  Navier.Semantics.FreeSurfaceWeightedStateSpace Navier.Semantics.FreeSurfaceSourcePolynomialResidualTime
  Navier.Semantics.FreeSurfaceModeStateSpace
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

/-- Only source inputs, the actual successful return, and its signed-frequency
identity are supplied. The physical certificate is derived below. -/
structure SuccessfulStep (receipt : free_surface.CellReceipt) (k : Frequency) where
  mode : ResidualCompletion.Mode
  auxiliary : ResidualCompletion.Auxiliary
  out : ResidualCompletion.Completion
  actual : free_surface.residual.check_completion receipt mode auxiliary = ok (.Ok out)
  mode_coordinates : ∀ i, (ResidualPolynomial.arrayEntry mode i).val = k.wavevector i

private theorem frequency_ext {left right : Frequency}
    (coordinates : left.wavevector = right.wavevector) : left = right := by
  cases left
  cases right
  cases coordinates
  rfl

namespace SuccessfulStep
variable {receipt : free_surface.CellReceipt} {k : Frequency} (call : SuccessfulStep receipt k)

def certificate (start : ℝ) :
    ResidualCompletionIntegral.Certificate receipt call.mode call.auxiliary call.out start :=
  ResidualCompletionIntegral.check_source_certificate receipt call.mode call.auxiliary call.out start call.actual

theorem frequency_eq (positive : 0 < ResidualContext.modeSquare call.mode) :
    ResidualContext.modeFrequency call.mode positive = k := by
  have coordinates : (ResidualContext.modeFrequency call.mode positive).wavevector = k.wavevector :=
    funext call.mode_coordinates
  exact frequency_ext coordinates

theorem source_custody :
    call.out.receipt = receipt ∧ call.out.mode = call.mode ∧ call.out.auxiliary = call.auxiliary :=
  ⟨(call.certificate 0).receipt_exact, (call.certificate 0).mode_exact, (call.certificate 0).auxiliary_exact⟩

def momentumUpper : ℝ := (ResidualRational.value call.out.momentum_upper : ℝ)

def kinematicSquare : ℝ := (ResidualRational.value call.out.kinematic_square : ℝ)

/-- Height scaling and the outer Cauchy--Schwarz time factor belong to history
accounting. The returned kinematic square itself has neither factor. -/
def kinematicUpper : ℝ :=
  heightScale (actualPositivePoint receipt.reconstruction (call.certificate 0).parameters) k *
    Real.sqrt (step * call.kinematicSquare)

theorem momentum_upper_eq (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters)
    (start : ℝ) :
    completionUpper receipt parameters k start
      (ResidualCompletionIntegral.auxiliaryPolynomial call.auxiliary false)
      (ResidualCompletionIntegral.auxiliaryPolynomial call.auxiliary true) = call.momentumUpper := by
  have bound := (call.certificate start).upper_eq
  rw [call.frequency_eq (call.certificate start).nonzero] at bound
  exact bound.symm

theorem momentum_energy_bound (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters)
    (start : ℝ) : residualEnergy receipt.reconstruction parameters k start ≤ call.momentumUpper := by
  have bound := (call.certificate start).momentum_energy_bound
  rw [call.frequency_eq (call.certificate start).nonzero] at bound
  exact bound

theorem kinematic_square_eq (start : ℝ) :
    call.kinematicSquare = squareIntegral
      (Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start)
      (Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start (start + step) -
        Navier.Semantics.FreeSurfaceSourceCharges.kinematicDiscrepancy receipt.reconstruction start start) :=
  (call.certificate start).kinematic_square_eq

theorem kinematic_upper_eq (parameters : Success.ParametersAdmitted receipt.reconstruction.parameters)
    (start : ℝ) : kinematicSquareUpper receipt parameters k start = call.kinematicUpper := by
  unfold kinematicSquareUpper kinematicUpper
  rw [← call.kinematic_square_eq start]

theorem momentumUpper_nonneg : 0 ≤ call.momentumUpper := by
  unfold momentumUpper
  exact_mod_cast ResidualRational.value_nonnegative call.out.momentum_upper

theorem kinematicSquare_nonneg : 0 ≤ call.kinematicSquare := by
  unfold kinematicSquare
  exact_mod_cast ResidualRational.value_nonnegative call.out.kinematic_square

theorem kinematicUpper_nonneg : 0 ≤ call.kinematicUpper :=
  mul_nonneg (heightScale_pos _ k).le (Real.sqrt_nonneg _)

theorem zero_kinematic_canonical (zero : ResidualRational.value call.out.kinematic_square = 0) :
    ResidualRational.ZeroNormalized call.out.kinematic_square :=
  (call.certificate 0).kinematic_result.zero_normalized zero

theorem zero_kinematic_upper (zero : call.kinematicSquare = 0) : call.kinematicUpper = 0 := by
  simp only [kinematicUpper, zero, mul_zero, Real.sqrt_zero]

end SuccessfulStep

/-- Finite call evidence also permits an empty index. It does not assert that an
empty executed history covers any physical interval. -/
abbrev Calls {n : ℕ} (receipt : Fin n → free_surface.CellReceipt) (k : Frequency) :=
  (j : Fin n) → SuccessfulStep (receipt j) k

namespace Calls
variable {n : ℕ} {receipt : Fin n → free_surface.CellReceipt} {k : Frequency}
  (calls : Calls receipt k)

def momentumSum : ℝ := ∑ j, (calls j).momentumUpper

def kinematicSum : ℝ := ∑ j, (calls j).kinematicUpper

def auxiliaryPolynomial (slope : Bool) (j : Fin n) : Fin 2 → Polynomial ℝ :=
  ResidualCompletionIntegral.auxiliaryPolynomial (calls j).auxiliary slope

theorem momentumSum_nonneg : 0 ≤ calls.momentumSum :=
  Finset.sum_nonneg (fun j _ => (calls j).momentumUpper_nonneg)

theorem kinematicSum_nonneg : 0 ≤ calls.kinematicSum :=
  Finset.sum_nonneg (fun j _ => (calls j).kinematicUpper_nonneg)

theorem completion_momentum_sum (parameters : ∀ j, Success.ParametersAdmitted (receipt j).reconstruction.parameters)
    (start : Fin n → ℝ) :
    (∑ j, completionUpper (receipt j) (parameters j) k (start j)
      (calls.auxiliaryPolynomial false j) (calls.auxiliaryPolynomial true j)) = calls.momentumSum := by
  apply Finset.sum_congr rfl
  intro j _
  exact (calls j).momentum_upper_eq (parameters j) (start j)

theorem completion_kinematic_sum (parameters : ∀ j, Success.ParametersAdmitted (receipt j).reconstruction.parameters)
    (start : Fin n → ℝ) :
    (∑ j, kinematicSquareUpper (receipt j) (parameters j) k (start j)) = calls.kinematicSum := by
  apply Finset.sum_congr rfl
  intro j _
  exact (calls j).kinematic_upper_eq (parameters j) (start j)

end Calls

abbrev HistoryCalls {p : Point} {a b : ℝ} (history : ReceiptHistory p a b) (mode : Index) :=
  Calls history.view.receipt (frequency mode)

namespace HistoryCalls
variable {p : Point} {a b : ℝ} {history : ReceiptHistory p a b} {mode : Index}
  (calls : HistoryCalls history mode)

/-- Exactly the returned upper values, in the history's original receipt order. -/
theorem completionMomentum_eq :
    history.completionMomentum mode (calls.auxiliaryPolynomial false) (calls.auxiliaryPolynomial true) =
      calls.momentumSum :=
  calls.completion_momentum_sum history.view.parameters (fun j => cellStart a j.val)

/-- Exactly one height scale and one outer time factor per returned plain square. -/
theorem completionKinematic_eq : history.completionKinematic mode = calls.kinematicSum :=
  calls.completion_kinematic_sum history.view.parameters (fun j => cellStart a j.val)

theorem completionMomentum_returned :
    history.completionMomentum mode (calls.auxiliaryPolynomial false) (calls.auxiliaryPolynomial true) =
      ∑ j, (ResidualRational.value (calls j).out.momentum_upper : ℝ) :=
  calls.completionMomentum_eq

theorem completionKinematic_returned :
    history.completionKinematic mode =
      ∑ j, heightScale (history.view.positivePoint j) (frequency mode) *
        Real.sqrt (step * (ResidualRational.value (calls j).out.kinematic_square : ℝ)) :=
  calls.completionKinematic_eq

theorem momentum_bound : history.momentum mode ≤ calls.momentumSum := by
  rw [← calls.completionMomentum_eq]
  exact history.momentum_le_completion mode (calls.auxiliaryPolynomial false) (calls.auxiliaryPolynomial true)

theorem kinematic_bound : history.kinematic mode ≤ calls.kinematicSum := by
  rw [← calls.completionKinematic_eq]
  exact history.kinematic_le_square mode

/-- Actual executed nonempty coverage and the physical solution remain the
history theorem's hypotheses. Initial, load, momentum, kinematic and jump
contributions retain the existing order and separate accounting. -/
theorem modal_bound {f : Input p a b} {initial : State p} (solution : Solution f initial)
    (mix : Mixing) (j : Fin history.receipts.length) {t : ℝ}
    (inside : t ∈ Set.Icc (cellStart a j.val) (cellStart a j.val + step)) :
    ‖physicalCoordinate p (trace solution t) mode - history.candidate mode j t‖ ≤
      Real.sqrt (‖physicalCoordinate p initial mode - history.before mode‖ ^ 2 +
        combinedEnergy mix calls.momentumSum (history.mismatch f mode)) +
      calls.kinematicSum + history.jumps mode := by
  have bound := receipt_modal_bound history solution mix mode j inside
  have charge := combinedEnergy_mono mix (L := history.mismatch f mode) calls.momentum_bound
  exact bound.trans (add_le_add (add_le_add
    (Real.sqrt_le_sqrt (add_le_add le_rfl charge)) calls.kinematic_bound) le_rfl)

end HistoryCalls

/-- A finite weighted family, including an empty retained head, has only a
finite sum conclusion. There is no countable-state or tail construction here. -/
theorem finite_weighted_error_sq {ι : Type*} [Fintype ι] {p : Point} {a b : ℝ}
    (histories : ι → ReceiptHistory p a b) (modes : ι → Index)
    (calls : ∀ i, HistoryCalls (histories i) (modes i))
    {f : Input p a b} {initial : State p} (solution : Solution f initial) (mix : Mixing)
    (selected : ∀ i, Fin (histories i).receipts.length) {t : ℝ}
    (inside : ∀ i, t ∈ Set.Icc (cellStart a (selected i).val) (cellStart a (selected i).val + step)) :
    (∑ i, weight (modes i) ^ 2 *
      ‖physicalCoordinate p (trace solution t) (modes i) - (histories i).candidate (modes i) (selected i) t‖ ^ 2) ≤
    ∑ i, weight (modes i) ^ 2 *
      (Real.sqrt (‖physicalCoordinate p initial (modes i) - (histories i).before (modes i)‖ ^ 2 +
        combinedEnergy mix (calls i).momentumSum ((histories i).mismatch f (modes i))) +
          (calls i).kinematicSum + (histories i).jumps (modes i)) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((calls i).modal_bound solution mix (selected i) (inside i)) 2)
    (sq_nonneg _)

end
end Navier.FreeSurface.ResidualHistory
