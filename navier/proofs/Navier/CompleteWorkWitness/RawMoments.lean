import Navier.CompleteWorkWitness.AggregateModel
import Navier.CompleteWorkWitness.SourceTest
import Navier.CompleteWorkWitness.Bilinear
import Navier.CompleteWork.CellBudget

/-! The two tensor families come from the same immutable raw candidate and
caller test. Every signed serial prefix has a proved fixed-register bound. -/
namespace Navier.CompleteWorkWitness.RawMoments
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation Navier.Semantics
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

def candidate (input : free_surface.complete_work.TriadCellInput) : AggregateModel.Family := fun m c =>
  TensorMomentIndex.tensorPolynomial (CellBudget.coefficients input) (CellBudget.common input)
    input.duration.numerator.val input.duration.denominator.val
    (TensorMomentIndex.componentChart c).1 (TensorMomentIndex.componentChart c).2 m

def testTensor (test : SourceInput.SourceTest) : AggregateModel.Family := fun m c =>
  TestPolynomial.polynomial (SourceInput.view test) m
    (TensorMomentIndex.componentChart c).1 (TensorMomentIndex.componentChart c).2

theorem candidate_bound (input : free_surface.complete_work.TriadCellInput)
    (m : Fin 6) (c : Fin 9) (t : Fin 3) (d : Fin 5) : (candidate input m c t d).natAbs≤2^1840 := by
  have phases:=TensorMomentLeaves.tensor_polynomials_bounded (CellBudget.coefficients input)
    (CellBudget.common input) input.duration.numerator.val input.duration.denominator.val
    (fun k t => InputRateBounds.raw_affine_lt_pow457 input t.castSucc k)
    (InputRateBounds.raw_rate_lt_pow393 input) (InputRateBounds.commonDenominator_lt_pow192 input)
    input.duration.denominator.hmax
  exact TensorMomentIndex.tensorPolynomial_natAbs_le _ _ _ _ _ phases _ _ m t d

theorem test_bound (test : SourceInput.SourceTest) (m : Fin 6) (c : Fin 9) (t : Fin 3) (d : Fin 5) :
    (testTensor test m c t d).natAbs≤2^70 := Nat.le_of_lt (SourceInput.coefficient_bound test m _ _ t d)

theorem prefix_bounds (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest)
    (count : ℕ) (inside : count≤54) :
    (AggregateModel.trace (candidate input) count).natAbs<2^3712 ∧
    (AggregateModel.action (candidate input) (testTensor test) count).natAbs<2^1942 ∧
    (AggregateModel.strain (testTensor test) count).natAbs<2^172 := by
  refine ⟨?_,?_,?_⟩
  · exact lt_of_le_of_lt (AggregateModel.trace_prefix_bound _ _ count inside (candidate_bound input)) (by norm_num)
  · have bounded:=AggregateModel.action_prefix_bound _ _ _ _ count (candidate_bound input) (test_bound test)
    exact lt_of_le_of_lt (bounded.trans (Nat.mul_le_mul_right _ inside)) (by norm_num)
  · have bounded:=AggregateModel.action_prefix_bound _ _ _ _ count (test_bound test) (test_bound test)
    exact lt_of_le_of_lt (bounded.trans (Nat.mul_le_mul_right _ inside)) (by norm_num)

def state (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) (count : ℕ) :
    free_surface.complete_work.paired_witness.WitnessMoments :=
  ⟨encodeSigned (AggregateModel.trace (candidate input) count),
   encodeSigned (AggregateModel.action (candidate input) (testTensor test) count),
   encodeSigned (AggregateModel.strain (testTensor test) count)⟩

theorem chart_index (m : Fin 6) (c : Fin 9) :
    AggregateModel.chart ⟨m.val*9+c.val,by omega⟩=(m,c) := by
  apply Prod.ext <;> apply Fin.ext
  · change (m.val*9+c.val)/9=m.val
    omega
  · change (m.val*9+c.val)%9=c.val
    omega

theorem trace_step (P : AggregateModel.Family) (m : Fin 6) (c : Fin 9) :
    AggregateModel.trace P (m.val*9+c.val+1)=AggregateModel.trace P (m.val*9+c.val)+
      (if c=8 then Moments.bilinear (P m c) (P m c) else 0) := by
  rw [AggregateModel.trace,AggregateModel.prefix_succ]
  simp only [AggregateModel.serial,dif_pos (show m.val*9+c.val<54 by omega),
    AggregateModel.traceTerm,chart_index]
  rfl

theorem action_step (P Q : AggregateModel.Family) (m : Fin 6) (c : Fin 9) :
    AggregateModel.action P Q (m.val*9+c.val+1)=AggregateModel.action P Q (m.val*9+c.val)+
      Moments.bilinear (P m c) (Q m c) := by
  rw [AggregateModel.action,AggregateModel.prefix_succ]
  simp only [AggregateModel.serial,dif_pos (show m.val*9+c.val<54 by omega),
    AggregateModel.actionTerm,chart_index]
  rfl

theorem strain_step (Q : AggregateModel.Family) (m : Fin 6) (c : Fin 9) :
    AggregateModel.strain Q (m.val*9+c.val+1)=AggregateModel.strain Q (m.val*9+c.val)+
      Moments.bilinear (Q m c) (Q m c) := action_step Q Q m c

end
end Navier.CompleteWorkWitness.RawMoments
