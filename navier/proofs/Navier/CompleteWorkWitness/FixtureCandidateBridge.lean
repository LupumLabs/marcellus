import Navier.CompleteWorkWitness.FixtureTest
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

theorem candidate_model (a : FreeSurfaceTriadScaling.Coeff) (D n d : ℕ) (i j : Fin 3) (m : Fin 6) :
    TensorMomentIndex.tensorPolynomial a D n d i j m=FixtureArithmetic.candidate a D n d i j m := rfl

theorem shear_candidate (m : Fin 6) (c : Fin 9) : RawMoments.candidate shearInput m c=
    FixtureArithmetic.candidate FixtureArithmetic.shear 1 1 8 (TensorMomentIndex.componentChart c).1
      (TensorMomentIndex.componentChart c).2 m := by
  unfold RawMoments.candidate
  rw [candidate_model,shear_coefficients,shear_common,
    show shearInput.duration.numerator.val=1 from rfl,show shearInput.duration.denominator.val=8 from rfl]

end
end Navier.CompleteWorkWitness.Regressions
