import Navier.CompleteWorkWitness.FixtureLowerBridge
import Navier.CompleteWorkWitness.FixtureScalarBridge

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

theorem shear_upper_exact : (EndpointModel.upper shearInput:ℚ)/(EndpointModel.denominator shearInput:ℚ)=41/720 := by
  conv_lhs => rw [upper_model,denominator_model,shear_coefficients,shear_common,
    show shearInput.duration.numerator.val=1 from rfl,show shearInput.duration.denominator.val=8 from rfl]
  exact FixtureArithmetic.shear_upper

theorem shear_lower_exact : (EndpointModel.lower shearInput shearTest:ℚ)/(EndpointModel.denominator shearInput:ℚ)=1/144 := by
  conv_lhs => rw [shear_lower_model,denominator_model,shear_common,
    show shearInput.duration.denominator.val=8 from rfl]
  exact FixtureArithmetic.shear_lower

theorem nonlinear_upper_exact : (EndpointModel.upper nonlinearInput:ℚ)/(EndpointModel.denominator nonlinearInput:ℚ)=
    3265616527478917/340200000000000000 := by
  conv_lhs => rw [upper_model,denominator_model,interacting_coefficients,interacting_common,
    show nonlinearInput.duration.numerator.val=1 from rfl,show nonlinearInput.duration.denominator.val=10 from rfl]
  exact FixtureArithmetic.nonlinear_upper

theorem nonlinear_trace_improves : (EndpointModel.upper nonlinearInput:ℚ)/(EndpointModel.denominator nonlinearInput:ℚ)<
    1088555910938063/113400000000000000 := by
  rw [nonlinear_upper_exact]
  norm_num

end
end Navier.CompleteWorkWitness.Regressions
