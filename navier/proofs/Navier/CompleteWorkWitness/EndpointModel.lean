import Navier.CompleteWorkWitness.RawMoments
import Navier.CompleteWorkWitness.Budgets
import Navier.CompleteWorkWitness.BaseCall

/-! Scalar endpoint model for the actual candidate and test. Its upper sign
follows from complete nonnegative component moments, including canonical zero.
No equality of functionals or physical pressure recovery is assumed. -/
namespace Navier.CompleteWorkWitness.EndpointModel
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

def trace (input : free_surface.complete_work.TriadCellInput) : ℤ :=
  AggregateModel.trace (RawMoments.candidate input) 54

def action (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) : ℤ :=
  AggregateModel.action (RawMoments.candidate input) (RawMoments.testTensor test) 54

def strain (test : SourceInput.SourceTest) : ℤ := AggregateModel.strain (RawMoments.testTensor test) 54

def upperSigned (input : free_surface.complete_work.TriadCellInput) : ℤ :=
  Budgets.upperSigned (CellBudget.numerator input) (trace input) input.duration.numerator.val

def minorant (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) : ℤ :=
  Budgets.minorant (action input test) (strain test) (CellBudget.tensorDen input)

def upper (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  Budgets.upperNumerator (CellBudget.numerator input) (trace input) input.duration.numerator.val

def lower (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) : ℕ :=
  Budgets.lowerNumerator (action input test) (strain test) (CellBudget.tensorDen input) input.duration.numerator.val

def denominator (input : free_surface.complete_work.TriadCellInput) : ℕ :=
  Budgets.sharedDenominator (CellBudget.tensorDen input) input.duration.denominator.val

theorem raw_square_sum (input : free_surface.complete_work.TriadCellInput) :
    (∑ m,∑ c,Moments.bilinear (RawMoments.candidate input m c) (RawMoments.candidate input m c))=
      CellBudget.moment input := by
  let a:=CellBudget.coefficients input
  let D:=CellBudget.common input
  let n:=input.duration.numerator.val
  let d:=input.duration.denominator.val
  calc
    _=∑ m,TensorMomentIndex.componentPrefix a D n d m 9 := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [Moments.bilinear_self]
      exact Finset.sum_fin_eq_sum_range (TensorMomentIndex.componentTerm a D n d m)
    _=TensorMomentIndex.completePrefix a D n d 6 :=
      Finset.sum_fin_eq_sum_range (fun m => TensorMomentIndex.componentPrefix a D n d m 9)
    _=CellBudget.moment input := TensorMomentIndex.completePrefix_complete a D n d

theorem trace_nonnegative (input : free_surface.complete_work.TriadCellInput) : 0≤trace input :=
  AggregateModel.trace_nonneg _ _

theorem trace_le_raw (input : free_surface.complete_work.TriadCellInput) : trace input≤CellBudget.moment input := by
  rw [←raw_square_sum]
  exact AggregateModel.trace_le_raw _ _ (by decide)

theorem upper_nonnegative (input : free_surface.complete_work.TriadCellInput) : 0≤upperSigned input := by
  have less:=trace_le_raw input
  have nonneg:=CellBudget.raw_moment_nonnegative input
  have num : (CellBudget.numerator input:ℤ)=CellBudget.moment input*(input.duration.numerator.val:ℤ) := by
    simp only [CellBudget.numerator,Nat.cast_mul,Int.natCast_natAbs,abs_of_nonneg nonneg]
  unfold upperSigned Budgets.upperSigned
  rw [num]
  have product:=mul_le_mul_of_nonneg_right less (show (0:ℤ)≤ input.duration.numerator.val by positivity)
  have positive:=mul_nonneg nonneg (show (0:ℤ)≤ input.duration.numerator.val by positivity)
  omega

theorem trace_bound (input : free_surface.complete_work.TriadCellInput) : (trace input).natAbs<2^3712 :=
  lt_of_le_of_lt (AggregateModel.trace_prefix_bound _ (2^1840) 54 (by decide)
    (RawMoments.candidate_bound input)) (by norm_num)

theorem action_bound (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    (action input test).natAbs<2^1942 := (RawMoments.prefix_bounds input test 54 (by decide)).2.1

theorem strain_bound (test : SourceInput.SourceTest) : (strain test).natAbs<2^172 := by
  have b:=AggregateModel.action_prefix_bound (RawMoments.testTensor test) (RawMoments.testTensor test)
    (2^70) (2^70) 54 (RawMoments.test_bound test) (RawMoments.test_bound test)
  exact lt_of_le_of_lt b (by norm_num)

end
end Navier.CompleteWorkWitness.EndpointModel
