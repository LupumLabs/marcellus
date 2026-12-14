import Navier.CompleteWorkWitness.FixtureTensorBridge
import Navier.CompleteWorkWitness.FixtureScalarBridge
import Navier.CompleteWorkWitness.FixtureLowerArithmetic

/-! Small exact bridges from source-backed views to bounded closed fixtures. -/
namespace Navier.CompleteWorkWitness.Regressions
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
open Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

open FixtureLowerArithmetic

theorem lower_unit (a e : ℤ) (K : ℕ) : Budgets.lowerNumerator a e K 1=lowerFormula a e K := by
  simp only [Budgets.lowerNumerator,Nat.mul_one,Budgets.minorant,FixtureLowerArithmetic.lowerFormula,Budgets.q48,FixtureArithmetic.h]

theorem shear_tensor_den : CellBudget.tensorDen shearInput=FreeSurfaceTriadScaling.tensorDen 1 8 := by
  unfold CellBudget.tensorDen
  rw [shear_common,show shearInput.duration.denominator.val=8 from rfl]

theorem shear_lower_model : EndpointModel.lower shearInput shearTest=FixtureArithmetic.lower := by
  conv_rhs => rw [FixtureLowerArithmetic.lower_unfold]
  have repr : EndpointModel.lower shearInput shearTest=
      lowerFormula (EndpointModel.action shearInput shearTest) (EndpointModel.strain shearTest) (CellBudget.tensorDen shearInput) := by
    conv_lhs => rw [EndpointModel.lower,show shearInput.duration.numerator.val=1 from rfl,lower_unit]
  have equations :
      (EndpointModel.action shearInput shearTest,EndpointModel.strain shearTest,CellBudget.tensorDen shearInput)=
      (FixtureArithmetic.action,FixtureArithmetic.strain,FreeSurfaceTriadScaling.tensorDen 1 8) :=
    Prod.ext shear_action (Prod.ext shear_strain shear_tensor_den)
  have substituted:=congrArg (fun x : ℤ×ℤ×ℕ=>lowerFormula x.1 x.2.1 x.2.2) equations
  exact repr.trans substituted

end
end Navier.CompleteWorkWitness.Regressions
