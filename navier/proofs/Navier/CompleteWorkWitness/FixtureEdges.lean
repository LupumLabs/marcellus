import Navier.CompleteWorkWitness.EndpointModel
import Navier.CompleteWork.CellRegressions
import Navier.CompleteWorkWitness.FixtureBridge

/-! Exact, observable optional-call edges. Numeric identities are kernel
checked from the same finite integer model used by the actual producer proof. -/
namespace Navier.CompleteWorkWitness.Regressions
open Aeneas Aeneas.Std Result NavierCompleteWorkSource Navier.CompleteWork
open Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
noncomputable section

theorem upper_of_raw_zero (input : free_surface.complete_work.TriadCellInput)
    (raw_zero : CellBudget.numerator input=0) : EndpointModel.upper input=0 := by
  have nonnegative:=EndpointModel.upper_nonnegative input
  have trace_nonnegative:=EndpointModel.trace_nonnegative input
  have nonpositive : EndpointModel.upperSigned input≤0 := by
    unfold EndpointModel.upperSigned Budgets.upperSigned
    rw [raw_zero]
    simp only [Nat.cast_zero,mul_zero,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg trace_nonnegative (by positivity))
  have zero : EndpointModel.upperSigned input=0 := le_antisymm nonpositive nonnegative
  change (EndpointModel.upperSigned input).toNat*Budgets.q48^2=0
  rw [zero]
  rfl

theorem zero_upper : EndpointModel.upper CellRegressions.zeroFixture=0 := by
  obtain ⟨base,actual,_,_,budget,denominator,_⟩:=CellRegressions.actual_negative_zero_success_preserves_raw_input
  have numerator : Kernel.natValue base.budget.numerator=0 := by
    simp only [Meaning.returnedBudgetValue,denominator,Nat.cast_one,div_one] at budget
    exact_mod_cast budget
  exact upper_of_raw_zero CellRegressions.zeroFixture
    ((BaseCall.raw_budget_numerator_value CellRegressions.zeroFixture base actual).symm.trans numerator)

theorem zero_test_tensor : RawMoments.testTensor zeroTest=fun _ _ _ _ => 0 := by
  have words : ∀ m : Fin 6,
      (SourceInput.view zeroTest m).transverse.constant=0 ∧
      (SourceInput.view zeroTest m).transverse.slope=0 ∧
      (SourceInput.view zeroTest m).poloidal.constant=0 ∧
      (SourceInput.view zeroTest m).poloidal.slope=0 := by
    intro m
    fin_cases m <;> exact ⟨rfl,rfl,rfl,rfl⟩
  funext m c t d
  dsimp only [RawMoments.testTensor,TestPolynomial.polynomial,TestPolynomial.affineCoefficient]
  rw [(words m).1,(words m).2.1,(words m).2.2.1,(words m).2.2.2]
  simp

theorem bilinear_zero_right (p : Moments.Polynomial) : Moments.bilinear p (fun _ _=>0)=0 := by
  simp only [Moments.bilinear_four_sums,mul_zero,zero_mul,Finset.sum_const_zero]

theorem action_zero_test (input : free_surface.complete_work.TriadCellInput) :
    EndpointModel.action input zeroTest=0 := by
  conv_lhs => rw [EndpointModel.action,AggregateModel.action_complete,zero_test_tensor]
  simp only [bilinear_zero_right,Finset.sum_const_zero]

theorem strain_zero_test : EndpointModel.strain zeroTest=0 := by
  change AggregateModel.action (RawMoments.testTensor zeroTest) (RawMoments.testTensor zeroTest) 54=0
  conv_lhs => rw [AggregateModel.action_complete,zero_test_tensor]
  simp only [bilinear_zero_right,Finset.sum_const_zero]

theorem lower_zero_test (input : free_surface.complete_work.TriadCellInput) : EndpointModel.lower input zeroTest=0 := by
  conv_lhs => rw [EndpointModel.lower,action_zero_test,strain_zero_test]
  simp only [Budgets.lowerNumerator,Budgets.minorant,mul_zero,add_zero,neg_zero,Int.toNat_zero,zero_mul]

theorem zero_lower : EndpointModel.lower CellRegressions.zeroFixture zeroTest=0 :=
  lower_zero_test CellRegressions.zeroFixture

theorem signed_bilinear_negative : Moments.bilinear (fun _ _ => 1) (fun _ _ => -1)<0 := by decide +kernel

theorem poloidal_normal_factor : TestPolynomial.polynomial (SourceInput.view poloidalTest) 5 2 2 0 1=68*(2^48:ℤ) := by
  decide +kernel

theorem poloidal_top_normal :
    ((TestPolynomial.field (SourceInput.view poloidalTest) 0).component 2).value ((0,0),1)=17 := by
  have constants : ∀ m : Fin 6,(SourceInput.view poloidalTest m).poloidal.constant=
      (if m=5 then 2^48 else 0) := by
    intro m
    fin_cases m <;> rfl
  have amp : ∀ m : Fin 6,TestPolynomial.amplitude (SourceInput.view poloidalTest m).poloidal 0=
      (if m=5 then 1 else 0) := by
    intro m
    unfold TestPolynomial.amplitude
    rw [constants m]
    split_ifs <;> norm_num
  have freq : TestFields.frequencySquared (5:Fin 6)=17 := by
    have kx : FreeSurfaceTriadAlgebra.wave (5:Fin 6) 0=(1:ℤ) := by decide +kernel
    have ky : FreeSurfaceTriadAlgebra.wave (5:Fin 6) 1=(4:ℤ) := by decide +kernel
    simp only [TestFields.frequencySquared,kx,ky]
    norm_num
  change ((TestFields.field _ _).component 2).value ((0,0),1)=17
  rw [TestFields.top_normal]
  simp [amp,mul_ite,freq,FreeSurfaceTriadAlgebra.phase]


end
end Navier.CompleteWorkWitness.Regressions
