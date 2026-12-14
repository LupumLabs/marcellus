import Navier.PoloidalCompleteWork.CheckerModel
import Navier.PoloidalCompleteWork.BudgetLeaves

/-! Pure composition of the returned fields. The checker proof supplies every
premise from its captured calls, including the complete moment and strict
comparison; this lemma does not assume a correct producer. -/
namespace Navier.PoloidalCompleteWork.CellAssembly
open Aeneas Aeneas.Std NavierPoloidalCompleteWorkSource
open Meaning TensorScalars
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def cell (input : Meaning.Input) (endTime : free_surface.complete_work.RawRatio)
    (rate endpoint : Array free_surface.complete_work.SignedRational 4#usize)
    (numerator denominator : Natural) (accuracy : free_surface.complete_work.WorkAccuracy) : Output :=
  { input,end_time:=endTime,rate,endpoint,budget:={numerator,denominator},accuracy }

theorem denotation (input : Meaning.Input) (valid : ValidInput input)
    (endTime : free_surface.complete_work.RawRatio)
    (end_positive : 0 < endTime.denominator.val)
    (end_value : ratioValue endTime=ratioValue input.start_time+ratioValue input.duration)
    (rates endpoints : Array Signed 4#usize) (R Q : Natural)
    (R_meaning : natValue R=rateDenominator input) (Q_meaning : natValue Q=affineDenominator input)
    (rate_meaning : ∀ i : Fin 4,signedValue (arrayGet rates i)=rateNumerator input i)
    (endpoint_meaning : ∀ i : Fin 4,signedValue (arrayGet endpoints i)=endpointNumerator input i)
    (returnedRate returnedEndpoint : Array free_surface.complete_work.SignedRational 4#usize)
    (returned_rate_meaning : ∀ i : Fin 4,SignedRatios.RatioMeaning (arrayGet rates i) R (arrayGet returnedRate i))
    (returned_endpoint_meaning : ∀ i : Fin 4,SignedRatios.RatioMeaning (arrayGet endpoints i) Q (arrayGet returnedEndpoint i))
    (numerator rawDenominator denominator : Natural)
    (numerator_meaning : (natValue numerator:ℝ)=(input.duration.numerator.val:ℝ)*completeMoment input)
    (raw_denominator_meaning : natValue rawDenominator=4*21621600*(tensorDenominator input)^2*input.duration.denominator.val)
    (denominator_positive : 0 < natValue denominator)
    (denominator_meaning : natValue denominator=BudgetLeaves.denominatorValue numerator rawDenominator)
    (tolerance : free_surface.complete_work.RawRatio)
    (tolerance_positive : 0 < tolerance.denominator.val)
    (tolerance_value : ratioValue tolerance=ratioValue input.work_tolerance)
    (accuracy : free_surface.complete_work.WorkAccuracy)
    (accuracy_meaning : accuracy=if natValue numerator*tolerance.denominator.val <
      natValue rawDenominator*tolerance.numerator.val then .BelowTolerance else .Inconclusive) :
    Denotation input (cell input endTime returnedRate returnedEndpoint numerator denominator accuracy) := by
  have raw_positive : 0 < natValue rawDenominator := by
    rw [raw_denominator_meaning]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Model.tensor_den_positive input valid)))
      valid.duration_den_positive
  have budget_value : (natValue numerator:ℝ)/(natValue denominator:ℝ)=modelBudget input := by
    rw [denominator_meaning,BudgetLeaves.canonical_ratio,numerator_meaning,raw_denominator_meaning]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    rfl
  have comparison : (natValue numerator:ℝ)/(natValue denominator:ℝ) < ratioValue input.work_tolerance ↔
      natValue numerator*tolerance.denominator.val < natValue rawDenominator*tolerance.numerator.val := by
    rw [denominator_meaning,←tolerance_value]
    exact BudgetLeaves.ratio_lt_iff_cross numerator rawDenominator tolerance raw_positive tolerance_positive
  refine ⟨rfl,valid,end_positive,end_value,?_,?_,?_,?_,?_,?_,?_,?_,denominator_positive,?_,budget_value,?_,?_⟩
  · exact fun i => (returned_rate_meaning i).canonical
  · exact fun i => (returned_rate_meaning i).denominator_positive
  · intro i
    change returnedSignedValue (arrayGet returnedRate i)=_
    rw [(returned_rate_meaning i).value,rate_meaning i,R_meaning]
    exact Model.rate_fraction input valid i
  · exact fun i => (returned_rate_meaning i).zero_denominator
  · exact fun i => (returned_endpoint_meaning i).canonical
  · exact fun i => (returned_endpoint_meaning i).denominator_positive
  · intro i
    change returnedSignedValue (arrayGet returnedEndpoint i)=_
    rw [(returned_endpoint_meaning i).value,endpoint_meaning i,Q_meaning]
    exact CheckerModel.endpoint_fraction input valid i
  · exact fun i => (returned_endpoint_meaning i).zero_denominator
  · intro zero
    change natValue numerator=0 at zero
    change natValue denominator=1
    rw [denominator_meaning,BudgetLeaves.denominatorValue,if_pos zero]
  · exact budget_value.trans (Model.model_budget_physical input valid)
  · change accuracy=if (natValue numerator:ℝ)/(natValue denominator:ℝ) < ratioValue input.work_tolerance
      then _ else _
    simpa only [comparison] using accuracy_meaning

end
end Navier.PoloidalCompleteWork.CellAssembly
