import Navier.CompleteWork.CellWeakPhysical
import Navier.Semantics.FreeSurfaceTriadFixture

/-! Named whole-check regressions. Calls are obtained from the proved emitted
computation, rather than evaluating a substitute checker or supplying a budget. -/
namespace Navier.CompleteWork.CellRegressions

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.Semantics CellPhysical
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def fixture (tolerance : free_surface.complete_work.RawRatio) : free_surface.complete_work.TriadCellInput :=
  ⟨⟨7#u64,3#u64⟩,⟨1#u64,10#u64⟩,
    Array.make 3#usize [⟨false,1#u64,10#u64⟩,⟨false,1#u64,10#u64⟩,⟨true,0#u64,10000#u64⟩],tolerance⟩

def zeroFixture : free_surface.complete_work.TriadCellInput :=
  ⟨⟨0#u64,18446744073709551615#u64⟩,⟨1#u64,2#u64⟩,
    Array.make 3#usize [⟨true,0#u64,15#u64⟩,⟨false,0#u64,1#u64⟩,
      ⟨true,0#u64,18446744073709551615#u64⟩],⟨0#u64,17#u64⟩⟩

private theorem fixture_valid (tolerance : free_surface.complete_work.RawRatio)
    (positive : tolerance.denominator≠0#u64) : CellOutput.ValidInput (fixture tolerance) := by
  constructor
  · change (3#u64:Std.U64)≠0#u64
    decide +kernel
  · change (10#u64:Std.U64)≠0#u64
    decide +kernel
  · change (1#u64:Std.U64)≠0#u64
    decide +kernel
  · exact positive
  · intro i
    fin_cases i
    · change (10#u64:Std.U64)≠0#u64
      decide +kernel
    · change (10#u64:Std.U64)≠0#u64
      decide +kernel
    · change (10000#u64:Std.U64)≠0#u64
      decide +kernel

private theorem fixture_clock (tolerance : free_surface.complete_work.RawRatio) :
    InitialLeaves.ClockFits (InitialLeaves.normalizedRatio (fixture tolerance).start_time)
      (fixture tolerance).duration := by
  change InitialLeaves.ClockFits ⟨7#u64,3#u64⟩ ⟨1#u64,10#u64⟩
  norm_num [InitialLeaves.ClockFits,U64.max,UScalar.max,U64.numBits]

private theorem fixture_initial (tolerance : free_surface.complete_work.RawRatio) :
    initialCoefficients (fixture tolerance)=FreeSurfaceTriadFixture.initial := by
  funext i
  fin_cases i
  · change ((1/10:ℚ):ℝ)=1/10
    norm_num
  · change ((1/10:ℚ):ℝ)=1/10
    norm_num
  · change ((-0/10000:ℚ):ℝ)=0
    norm_num

private theorem fixture_duration (tolerance : free_surface.complete_work.RawRatio) :
    duration (fixture tolerance)=1/10 := by
  norm_num [duration,Meaning.ratioValue,fixture]

theorem actual_nonzero_budget (tolerance : free_surface.complete_work.RawRatio)
    (out : free_surface.complete_work.WorkCell)
    (actual : free_surface.complete_work.check_triad_cell (fixture tolerance)=ok (.Ok out)) :
    Meaning.returnedBudgetValue out=(1088555910938063/113400000000000000:ℚ) := by
  have physical := actual_budget_real (fixture tolerance) out actual
  rw [fixture_initial,fixture_duration,FreeSurfaceTriadFixture.exact_cell_budget] at physical
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  exact physical

theorem actual_nonzero_success :
    ∃ out,free_surface.complete_work.check_triad_cell (fixture ⟨96#u64,10000#u64⟩)=ok (.Ok out) ∧
      Meaning.Denotation (fixture ⟨96#u64,10000#u64⟩) out ∧
      out.input=fixture ⟨96#u64,10000#u64⟩ ∧
      out.end_time=⟨73#u64,30#u64⟩ ∧ out.accuracy=.BelowTolerance := by
  let input := fixture ⟨96#u64,10000#u64⟩
  let endTime : free_surface.complete_work.RawRatio := ⟨73#u64,30#u64⟩
  have valid : CellOutput.ValidInput input := fixture_valid _ (by decide +kernel)
  have end_call : free_surface.complete_work.absolute_end (InitialLeaves.normalizedRatio input.start_time)
      input.duration=ok (.Ok endTime) := by rfl
  let out := CellOutput.ofInput input endTime
  have actual := CellForward.check_of_valid_clock input valid endTime end_call
  refine ⟨out,actual,CellCorrectness.check_triad_cell_denotation input out actual,rfl,rfl,?_⟩
  apply (CellCorrectness.below_tolerance_iff input out actual).2
  rw [actual_nonzero_budget _ out actual]
  norm_num [input,fixture,Meaning.ratioValue]

theorem actual_equal_tolerance_inconclusive :
    ∃ out,free_surface.complete_work.check_triad_cell
        (fixture ⟨1088555910938063#u64,113400000000000000#u64⟩)=ok (.Ok out) ∧
      out.accuracy=.Inconclusive := by
  let input := fixture ⟨1088555910938063#u64,113400000000000000#u64⟩
  obtain ⟨out,actual⟩ := (CellCorrectness.success_iff_valid_clock input).2
    ⟨fixture_valid _ (by decide +kernel),fixture_clock _⟩
  refine ⟨out,actual,CellCorrectness.equality_is_inconclusive input out actual ?_⟩
  rw [actual_nonzero_budget _ out actual]
  norm_num [input,fixture,Meaning.ratioValue]

theorem actual_zero_tolerance_inconclusive :
    ∃ out,free_surface.complete_work.check_triad_cell (fixture ⟨0#u64,17#u64⟩)=ok (.Ok out) ∧
      out.accuracy=.Inconclusive := by
  let input := fixture ⟨0#u64,17#u64⟩
  obtain ⟨out,actual⟩ := (CellCorrectness.success_iff_valid_clock input).2
    ⟨fixture_valid _ (by decide +kernel),fixture_clock _⟩
  refine ⟨out,actual,?_⟩
  rw [(CellCorrectness.check_triad_cell_denotation input out actual).accuracy,
    actual_nonzero_budget _ out actual]
  norm_num [input,fixture,Meaning.ratioValue]

private theorem zero_initial : initialCoefficients zeroFixture=0 := by
  funext i
  fin_cases i <;>
    norm_num [initialCoefficients,FreeSurfaceTriadRational.castCoeff,Meaning.initial,Meaning.arrayThree,
      Meaning.signedRatioValue,zeroFixture]

private theorem zero_rate : FreeSurfaceTriadAlgebra.rate 0=0 := by
  funext i
  fin_cases i <;> norm_num [FreeSurfaceTriadAlgebra.rate]

private theorem amplitude_zero (m : Fin 6) (i : Fin 3) :
    FreeSurfaceTriadAlgebra.amplitude 0 m i=0 := by
  fin_cases m <;> fin_cases i <;> norm_num [FreeSurfaceTriadAlgebra.amplitude]

private theorem nonlinear_zero (m : Fin 6) (i : Fin 3) :
    FreeSurfaceTriadAlgebra.nonlinear 0 m i=0 := by
  fin_cases m <;> fin_cases i <;> norm_num [FreeSurfaceTriadAlgebra.nonlinear]

private theorem zero_budget (d : ℝ) : FreeSurfaceTriadPolynomial.cellBudget 0 0 d=0 := by
  have affine_zero (t : Fin 3) : FreeSurfaceTriadPolynomial.affineCoefficient 0 0 d t=0 := by
    funext i
    fin_cases t <;> simp [FreeSurfaceTriadPolynomial.affineCoefficient]
  have nonlinear_coefficient_zero (t : Fin 3) (m : Fin 6) (i : Fin 3) :
      FreeSurfaceTriadPolynomial.nonlinearCoefficient 0 0 d t m i=0 := by
    fin_cases t <;> simp [FreeSurfaceTriadPolynomial.nonlinearCoefficient,nonlinear_zero]
    exact nonlinear_zero m i
  simp [FreeSurfaceTriadPolynomial.cellBudget,FreeSurfaceTriadPolynomial.squareMoment,
    FreeSurfaceTriadPolynomial.cosinePolynomial,FreeSurfaceTriadPolynomial.sinePolynomial,
    affine_zero,nonlinear_coefficient_zero,amplitude_zero]

theorem actual_negative_zero_success_preserves_raw_input :
    ∃ out,free_surface.complete_work.check_triad_cell zeroFixture=ok (.Ok out) ∧
      out.input=zeroFixture ∧ out.end_time=⟨1#u64,2#u64⟩ ∧
      Meaning.returnedBudgetValue out=0 ∧ Kernel.natValue out.budget.denominator=1 ∧
      out.accuracy=.Inconclusive := by
  have valid : CellOutput.ValidInput zeroFixture := by
    constructor
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
  let endTime : free_surface.complete_work.RawRatio := ⟨1#u64,2#u64⟩
  have end_call : free_surface.complete_work.absolute_end
      (InitialLeaves.normalizedRatio zeroFixture.start_time) zeroFixture.duration=ok (.Ok endTime) := by rfl
  let out := CellOutput.ofInput zeroFixture endTime
  have actual := CellForward.check_of_valid_clock zeroFixture valid endTime end_call
  have meaning := CellCorrectness.check_triad_cell_denotation zeroFixture out actual
  have physical := actual_budget_real zeroFixture out actual
  rw [zero_initial,zero_rate,zero_budget] at physical
  have budget : Meaning.returnedBudgetValue out=0 := by exact_mod_cast physical
  have numerator_zero : Kernel.natValue out.budget.numerator=0 := by
    have denominator : (Kernel.natValue out.budget.denominator:ℚ)≠0 := by
      exact_mod_cast (ne_of_gt meaning.budget_den_positive)
    have : (Kernel.natValue out.budget.numerator:ℚ)=0 :=
      (div_eq_zero_iff.mp budget).resolve_right denominator
    exact_mod_cast this
  refine ⟨out,actual,rfl,rfl,budget,meaning.budget_zero_den numerator_zero,?_⟩
  apply CellCorrectness.equality_is_inconclusive zeroFixture out actual
  simpa [zeroFixture,Meaning.ratioValue] using budget

theorem actual_refusal_first_zero_denominator :
    free_surface.complete_work.check_triad_cell
      {zeroFixture with start_time:=⟨0#u64,0#u64⟩,duration:=⟨0#u64,0#u64⟩}=
      ok (.Err (.ZeroDenominator .StartTime)) := by rfl

theorem actual_refusal_zero_duration :
    free_surface.complete_work.check_triad_cell {zeroFixture with duration:=⟨0#u64,10#u64⟩}=
      ok (.Err .ZeroDuration) := by rfl

theorem actual_refusal_absolute_clock_overflow :
    free_surface.complete_work.check_triad_cell
      {zeroFixture with start_time:=⟨18446744073709551615#u64,1#u64⟩,duration:=⟨1#u64,1#u64⟩}=
      ok (.Err (.ArithmeticCapacity .EndTime)) := by rfl

end
end Navier.CompleteWork.CellRegressions
