import Navier.CompleteWorkWitness.FixtureCandidateBridge
import Navier.CompleteWorkWitness.FixtureScalarBridge

/-! Small exact bridges from source-backed views to bounded closed fixtures. -/
namespace Navier.CompleteWorkWitness.Regressions
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
open Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

theorem shear_action : EndpointModel.action shearInput shearTest=FixtureArithmetic.action := by
  conv_rhs => unfold FixtureArithmetic.action
  conv_lhs => rw [EndpointModel.action,AggregateModel.action_complete]
  apply Finset.sum_congr rfl
  intro m _
  calc
    _=(∑ c,FixtureArithmetic.bilinear
        (FixtureArithmetic.candidate FixtureArithmetic.shear 1 1 8 (TensorMomentIndex.componentChart c).1
          (TensorMomentIndex.componentChart c).2 m)
        (FixtureArithmetic.test (TensorMomentIndex.componentChart c).1 (TensorMomentIndex.componentChart c).2 m)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [shear_candidate]
      change Moments.bilinear _ (TestPolynomial.polynomial (SourceInput.view shearTest) m _ _)=_
      rw [shear_test,bilinear_model]
    _=_ := component_sum (fun i j=>FixtureArithmetic.bilinear
      (FixtureArithmetic.candidate FixtureArithmetic.shear 1 1 8 i j m) (FixtureArithmetic.test i j m))

theorem shear_strain : EndpointModel.strain shearTest=FixtureArithmetic.strain := by
  conv_rhs => unfold FixtureArithmetic.strain
  change AggregateModel.action (RawMoments.testTensor shearTest) (RawMoments.testTensor shearTest) 54=_
  conv_lhs => rw [AggregateModel.action_complete]
  apply Finset.sum_congr rfl
  intro m _
  calc
    _=(∑ c,FixtureArithmetic.bilinear
        (FixtureArithmetic.test (TensorMomentIndex.componentChart c).1 (TensorMomentIndex.componentChart c).2 m)
        (FixtureArithmetic.test (TensorMomentIndex.componentChart c).1 (TensorMomentIndex.componentChart c).2 m)) := by
      apply Finset.sum_congr rfl
      intro c _
      change Moments.bilinear (TestPolynomial.polynomial (SourceInput.view shearTest) m _ _)
        (TestPolynomial.polynomial (SourceInput.view shearTest) m _ _)=_
      rw [shear_test,bilinear_model]
    _=_ := component_sum (fun i j=>FixtureArithmetic.bilinear (FixtureArithmetic.test i j m) (FixtureArithmetic.test i j m))


end
end Navier.CompleteWorkWitness.Regressions
