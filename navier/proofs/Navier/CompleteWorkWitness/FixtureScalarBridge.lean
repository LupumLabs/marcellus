import Navier.CompleteWorkWitness.FixtureInputs
import Navier.CompleteWorkWitness.FixtureArithmetic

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

theorem bilinear_model (p q : Moments.Polynomial) : Moments.bilinear p q=FixtureArithmetic.bilinear p q :=
  Moments.bilinear_four_sums p q

theorem trace_model (input : free_surface.complete_work.TriadCellInput) : EndpointModel.trace input=
    FixtureArithmetic.trace (CellBudget.coefficients input) (CellBudget.common input)
      input.duration.numerator.val input.duration.denominator.val := by
  rw [EndpointModel.trace,AggregateModel.trace_complete]
  simp only [Moments.bilinear_self]
  rfl

theorem upper_model (input : free_surface.complete_work.TriadCellInput) : EndpointModel.upper input=
    FixtureArithmetic.upper (CellBudget.coefficients input) (CellBudget.common input)
      input.duration.numerator.val input.duration.denominator.val := by
  unfold EndpointModel.upper Budgets.upperNumerator
  rw [trace_model]
  rfl

theorem denominator_model (input : free_surface.complete_work.TriadCellInput) : EndpointModel.denominator input=
    FixtureArithmetic.denominator (CellBudget.common input) input.duration.denominator.val := rfl

theorem component_sum (f : Fin 3 → Fin 3 → ℤ) :
    (∑ c,f (TensorMomentIndex.componentChart c).1 (TensorMomentIndex.componentChart c).2)=∑ i,∑ j,f i j := by
  let g : Fin 3×Fin 3 → ℤ:=fun ij=>f ij.1 ij.2
  change (∑ c,g (TensorMomentIndex.componentChart c))=_
  rw [TensorMomentIndex.componentChart.sum_comp,Fintype.sum_prod_type]

end
end Navier.CompleteWorkWitness.Regressions
