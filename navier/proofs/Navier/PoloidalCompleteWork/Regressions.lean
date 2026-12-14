import Navier.PoloidalCompleteWork.Correctness

/-! Observable refusal controls, an actual successful zero-ratio call, and
the exact accepted physical pure-poloidal fixture on the checker frontier. -/
namespace Navier.PoloidalCompleteWork.Regressions
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem zero_start_denominator_refused (input : Meaning.Input)
    (zero : input.start_time.denominator=0#u64) :
    free_surface.complete_work.poloidal.check_poloidal_cell input=
      ok (.Err (.ZeroDenominator .StartTime)) := by
  unfold free_surface.complete_work.poloidal.check_poloidal_cell
  rw [Clock.validate_ratio_exact,if_pos zero,bind_tc_ok]
  rfl

theorem zero_duration_denominator_refused (input : Meaning.Input)
    (start_nonzero : input.start_time.denominator≠0#u64) (zero : input.duration.denominator=0#u64) :
    free_surface.complete_work.poloidal.check_poloidal_cell input=
      ok (.Err (.ZeroDenominator .Duration)) := by
  unfold free_surface.complete_work.poloidal.check_poloidal_cell
  rw [Clock.validate_ratio_exact,if_neg start_nonzero,bind_tc_ok]
  dsimp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [Clock.validate_ratio_exact,if_pos zero,bind_tc_ok]
  rfl

theorem zero_duration_refused (input : Meaning.Input)
    (start_nonzero : input.start_time.denominator≠0#u64)
    (duration_nonzero : input.duration.denominator≠0#u64) (zero : input.duration.numerator=0#u64) :
    free_surface.complete_work.poloidal.check_poloidal_cell input=ok (.Err .ZeroDuration) := by
  unfold free_surface.complete_work.poloidal.check_poloidal_cell
  rw [Clock.validate_ratio_exact,if_neg start_nonzero,bind_tc_ok]
  dsimp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw [Clock.validate_ratio_exact,if_neg duration_nonzero,bind_tc_ok]
  simp only [Clock.normalizedRatio,zero,↓reduceIte,bind_tc_ok]

private theorem positive_call (denominator : Natural) (stage : Stage) (positive : 0 < natValue denominator) :
    free_surface.complete_work.poloidal.positive denominator stage=ok (.Ok denominator) := by
  obtain ⟨checked,called,meaning⟩ := spec_imp_exists (Navier.SourceProofs.Arithmetic.nonzero_new_spec denominator)
  change checked=(if natValue denominator=0 then none else some denominator) at meaning
  rw [if_neg (Nat.ne_of_gt positive)] at meaning
  subst checked
  unfold free_surface.complete_work.poloidal.positive
  rw [Arithmetic.nonzero_register_new_eq,called,bind_tc_ok]

theorem zero_ratio_actual_success (denominator : Natural) (stage : Stage) :
    ∃ out : free_surface.complete_work.SignedRational,
      free_surface.complete_work.poloidal.signed_ratio free_surface.complete_work.arithmetic.Signed.ZERO denominator stage=ok (.Ok out) ∧
      signedValue out.numerator=0 ∧ natValue out.denominator=1 := by
  let zero := free_surface.complete_work.arithmetic.Signed.ZERO
  have zero_value : signedValue zero=0 := TensorArrays.signed_zero_value
  have zero_magnitude : natValue zero.magnitude=0 := (SignedRatios.signed_zero_iff zero).mp zero_value
  obtain ⟨isZero,zero_call,zero_meaning⟩ := spec_imp_exists (Kernel.is_zero_spec zero.magnitude)
  have actual_zero : isZero=true := zero_meaning.mpr zero_magnitude
  subst isZero
  obtain ⟨one,one_call,one_meaning⟩ := spec_imp_exists (Kernel.natural_spec 1#u64)
  have one_value : natValue one=1 := one_meaning
  have positive := positive_call one stage (by rw [one_value]; decide)
  refine ⟨{numerator:=zero,denominator:=one},?_,zero_value,one_value⟩
  unfold free_surface.complete_work.poloidal.signed_ratio
  rw [Kernel.signed_magnitude,bind_tc_ok,zero_call,bind_tc_ok]
  simp only [↓reduceIte]
  rw [one_call,bind_tc_ok,positive,bind_tc_ok]
  rfl

def purePInput : Meaning.Input :=
  { start_time:=⟨0#u64,1#u64⟩,duration:=⟨1#u64,60#u64⟩,
    initial:=Array.make 4#usize [⟨false,0#u64,1#u64⟩,⟨false,0#u64,1#u64⟩,
      ⟨false,0#u64,1#u64⟩,⟨false,1#u64,1#u64⟩],work_tolerance:=⟨1#u64,1#u64⟩ }

theorem pure_initial : initial purePInput=FreeSurfacePoloidalTriadDiscriminator.pure 1 := by
  funext i
  fin_cases i <;> norm_num [initial,initialWords,signedRatioValue,rawSigned,arrayGet,Array.make,purePInput,
    FreeSurfacePoloidalTriadDiscriminator.pure] <;> decide

theorem pure_poloidal_actual_fixture (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell purePInput=ok (.Ok out)) :
    returnedBudgetValue out=56723325509461579853/638366929200000000000 := by
  have sound := Correctness.actual_call purePInput out actual
  have start : ratioValue purePInput.start_time=0 := by norm_num [purePInput,ratioValue]
  have duration : ratioValue purePInput.duration=1/60 := by norm_num [purePInput,ratioValue]
  have history : physicalMajorant purePInput=FreeSurfacePoloidalTriadUpperFixture.fixtureUpper 0 := by
    funext t
    simp only [physicalMajorant,physicalHistory,pure_initial,start,
      FreeSurfacePoloidalTriadUpperFixture.fixtureUpper,FreeSurfacePoloidalTriadAlgebra.coefficients]
  rw [sound.budget_physical,history,start,duration]
  exact FreeSurfacePoloidalTriadUpperFixture.fixture_upper_integral 0

theorem pure_poloidal_fixture_below (out : Output)
    (actual : free_surface.complete_work.poloidal.check_poloidal_cell purePInput=ok (.Ok out)) :
    out.accuracy=.BelowTolerance := by
  have sound := Correctness.actual_call purePInput out actual
  rw [sound.accuracy,pure_poloidal_actual_fixture out actual]
  norm_num [purePInput,ratioValue]

end
end Navier.PoloidalCompleteWork.Regressions
