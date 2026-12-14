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

def shear_support (i j : Fin 3) (d : Fin 5) : Prop :=
  (((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧ d=1 ∨
      ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∧ d=0)

instance shear_support_decidable (i j : Fin 3) (d : Fin 5) : Decidable (shear_support i j d) :=
  by unfold shear_support; infer_instance

theorem shear_factor (i j : Fin 3) (d : Fin 5) :
    TestPolynomial.transverseFactor 0 i j d=(if shear_support i j d then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases d <;> rfl

theorem shear_half : (FixtureArithmetic.h:ℤ)/2=2^47 := by decide +kernel

theorem shear_test (m : Fin 6) (i j : Fin 3) :
    TestPolynomial.polynomial (SourceInput.view shearTest) m i j=FixtureArithmetic.test i j m := by
  have words : ∀ m : Fin 6,
      (SourceInput.view shearTest m).transverse.constant=0 ∧
      (SourceInput.view shearTest m).transverse.slope=(if m=0 then 2^47 else 0) ∧
      (SourceInput.view shearTest m).poloidal.constant=0 ∧
      (SourceInput.view shearTest m).poloidal.slope=0 := by
    intro m
    fin_cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩
  funext t d
  dsimp only [TestPolynomial.polynomial,TestPolynomial.affineCoefficient]
  rw [(words m).1,(words m).2.1,(words m).2.2.1,(words m).2.2.2]
  by_cases zero_mode : m=0
  · subst m
    rw [shear_factor]
    change _ = if (0:Fin 6)=0 ∧ t=1 ∧ shear_support i j d then _ else _
    simp only [shear_half]
    fin_cases t <;> simp [mul_ite]
  · simp [zero_mode,FixtureArithmetic.test]

end
end Navier.CompleteWorkWitness.Regressions
