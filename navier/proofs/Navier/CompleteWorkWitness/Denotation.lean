import Navier.CompleteWorkWitness.Constructor
import Navier.CompleteWorkWitness.Accessors
import Navier.CompleteWork.CellPhysical

/-! Actual-call arithmetic denotation. Both actual source calls are required;
no caller-reported pair or forged base record supplies an endpoint theorem. -/
namespace Navier.CompleteWorkWitness.Denotation
open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation CellSourceLeaves
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
noncomputable section

def value (b : free_surface.complete_work.WorkBudget) : ℚ :=
  (Kernel.natValue b.numerator:ℚ)/(Kernel.natValue b.denominator:ℚ)

theorem budget_value (n d : ℕ) (hn : n<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hd : d<Navier.FreeSurface.ResidualArithmetic.capacity) :
    value (BudgetCalls.budget n d)=(n:ℚ)/(d:ℚ) := by
  change (Kernel.natValue (encodeNat n):ℚ)/
    (Kernel.natValue (encodeNat (BudgetCalls.canonicalDenominator n d)):ℚ)=_
  rw [encodeNat_value n hn]
  by_cases zero : n=0
  · simp only [zero,Nat.cast_zero,zero_div]
  · rw [BudgetCalls.canonicalDenominator,if_neg zero,encodeNat_value d hd]

theorem budget_den_positive (n d : ℕ) (hd : d<Navier.FreeSurface.ResidualArithmetic.capacity) (positive : 0<d) :
    0<Kernel.natValue (BudgetCalls.budget n d).denominator := by
  change 0<Kernel.natValue (encodeNat (BudgetCalls.canonicalDenominator n d))
  by_cases zero : n=0
  · rw [BudgetCalls.canonicalDenominator,if_pos zero,encodeNat_value 1 (Encoded.word_small 1#u64)]
    decide
  · rw [BudgetCalls.canonicalDenominator,if_neg zero,encodeNat_value d hd]
    exact positive

theorem budget_canonical_zero (n d : ℕ) (hn : n<Navier.FreeSurface.ResidualArithmetic.capacity)
    (zero : Kernel.natValue (BudgetCalls.budget n d).numerator=0) :
    Kernel.natValue (BudgetCalls.budget n d).denominator=1 := by
  change Kernel.natValue (encodeNat n)=0 at zero
  rw [encodeNat_value n hn] at zero
  change Kernel.natValue (encodeNat (BudgetCalls.canonicalDenominator n d))=1
  rw [BudgetCalls.canonicalDenominator,if_pos zero,encodeNat_value 1 (Encoded.word_small 1#u64)]

theorem actual_output (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    out=Constructor.output base test := by
  have computed:=Constructor.construct_of_actual_base input base test base_actual
  have same:=witness_actual.symm.trans computed
  injection same with inner
  injection inner

structure Meaning (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness) : Prop where
  base_same : out.base=base
  input_same : out.base.input=input
  test_same : out.test=test
  lower_value : value out.lower=(EndpointModel.lower input test:ℚ)/(EndpointModel.denominator input:ℚ)
  upper_value : value out.upper=(EndpointModel.upper input:ℚ)/(EndpointModel.denominator input:ℚ)
  lower_den_positive : 0<Kernel.natValue out.lower.denominator
  upper_den_positive : 0<Kernel.natValue out.upper.denominator
  lower_zero : Kernel.natValue out.lower.numerator=0 → Kernel.natValue out.lower.denominator=1
  upper_zero : Kernel.natValue out.upper.numerator=0 → Kernel.natValue out.upper.denominator=1
  end_time_same : (Navier.CompleteWork.Meaning.ratioValue out.base.end_time:ℝ)=CellPhysical.startTime input+CellPhysical.duration input
  raw_budget_same : out.base.budget=base.budget
  tolerance_decision_same : out.base.accuracy=base.accuracy

theorem construct_paired_witness_denotation (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    Meaning input base test out := by
  have same_input:=CellCorrectness.accepted_input_exact input base base_actual
  have valid:=BaseCall.valid_input input base base_actual
  have lower_capacity:=Constructor.lower_capacity input test
  have upper_capacity:=below_capacity (EndpointCapacity.upper input) (by decide)
  have denominator_capacity:=below_capacity (EndpointCapacity.denominator input) (by decide)
  have denominator_positive:=Constructor.denominator_positive input valid
  rw [actual_output input base test out base_actual witness_actual]
  refine ⟨rfl,same_input,rfl,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp only [Constructor.output,same_input]
    exact budget_value _ _ lower_capacity denominator_capacity
  · simp only [Constructor.output,same_input]
    exact budget_value _ _ upper_capacity denominator_capacity
  · simp only [Constructor.output,same_input]
    exact budget_den_positive _ _ denominator_capacity denominator_positive
  · simp only [Constructor.output,same_input]
    exact budget_den_positive _ _ denominator_capacity denominator_positive
  · simp only [Constructor.output,same_input]
    exact budget_canonical_zero _ _ lower_capacity
  · simp only [Constructor.output,same_input]
    exact budget_canonical_zero _ _ upper_capacity
  · exact CellPhysical.actual_end_time input base base_actual

theorem actual_getters (input : free_surface.complete_work.TriadCellInput)
    (base : free_surface.complete_work.WorkCell) (test : SourceInput.SourceTest)
    (out : free_surface.complete_work.paired_witness.PairedWitness)
    (base_actual : free_surface.complete_work.check_triad_cell input=ok (.Ok base))
    (witness_actual : free_surface.complete_work.paired_witness.construct_paired_witness base test=ok (.Ok out)) :
    free_surface.complete_work.paired_witness.PairedWitness.impl.base out=ok base ∧
    free_surface.complete_work.paired_witness.PairedWitness.impl.test out=ok test ∧
    free_surface.complete_work.paired_witness.PairedWitness.impl.lower out=ok (BudgetCalls.budget
      (EndpointModel.lower input test) (EndpointModel.denominator input)) ∧
    free_surface.complete_work.paired_witness.PairedWitness.impl.upper out=ok (BudgetCalls.budget
      (EndpointModel.upper input) (EndpointModel.denominator input)) := by
  rw [actual_output input base test out base_actual witness_actual]
  simp only [Accessors.witness_base,Accessors.witness_test,Accessors.witness_lower,Accessors.witness_upper,
    Constructor.output,CellCorrectness.accepted_input_exact input base base_actual,and_self]

end
end Navier.CompleteWorkWitness.Denotation
