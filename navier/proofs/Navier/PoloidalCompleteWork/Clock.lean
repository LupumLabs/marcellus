import Navier.PoloidalCompleteWorkSource.Funs
import Navier.PoloidalCompleteWork.Control

/-! Exact local ratio validation and the four actual checked U64 clock operations.
Capacity refusal remains an explicit permitted source outcome. -/
namespace Navier.PoloidalCompleteWork.Clock
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

def normalizedRatio (raw : free_surface.complete_work.RawRatio) : free_surface.complete_work.RawRatio :=
  if raw.numerator=0#u64 then ⟨0#u64,1#u64⟩ else raw

theorem validate_ratio_exact (raw : free_surface.complete_work.RawRatio)
    (field : free_surface.complete_work.poloidal.PoloidalField) :
    free_surface.complete_work.poloidal.validate raw field=
      ok (if raw.denominator=0#u64 then .Err (.ZeroDenominator field) else .Ok (normalizedRatio raw)) := by
  unfold free_surface.complete_work.poloidal.validate normalizedRatio
  split_ifs <;> rfl

theorem normalized_ratio_value (raw : free_surface.complete_work.RawRatio) :
    ratioValue (normalizedRatio raw)=ratioValue raw := by
  unfold normalizedRatio
  split_ifs with zero
  · norm_num [ratioValue,zero]
  · rfl

theorem validate_success (raw : free_surface.complete_work.RawRatio)
    (field : free_surface.complete_work.poloidal.PoloidalField) (out : free_surface.complete_work.RawRatio)
    (actual : free_surface.complete_work.poloidal.validate raw field=ok (.Ok out)) :
    raw.denominator≠0#u64 ∧ out=normalizedRatio raw := by
  rw [validate_ratio_exact] at actual
  by_cases zero : raw.denominator=0#u64
  · simp only [if_pos zero] at actual
    cases actual
  · simp only [if_neg zero] at actual
    cases actual
    exact ⟨zero,rfl⟩

/-- Exactly the four checked U64 operations in the emitted clock, in order. -/
def ClockFits (start duration : free_surface.complete_work.RawRatio) : Prop :=
  start.numerator.val*duration.denominator.val≤U64.max ∧
  duration.numerator.val*start.denominator.val≤U64.max ∧
  start.numerator.val*duration.denominator.val+duration.numerator.val*start.denominator.val≤U64.max ∧
  start.denominator.val*duration.denominator.val≤U64.max

theorem absolute_end_spec (start duration : free_surface.complete_work.RawRatio) :
    free_surface.complete_work.poloidal.absolute_end start duration ⦃ reply =>
      match reply with
      | .Ok out =>
        out.numerator.val=start.numerator.val*duration.denominator.val+
          duration.numerator.val*start.denominator.val ∧
        out.denominator.val=start.denominator.val*duration.denominator.val ∧ ClockFits start duration
      | .Err error => error=.ArithmeticCapacity .EndTime ∧ ¬ClockFits start duration ⦄ := by
  have first_spec := U64.checked_mul_bv_spec start.numerator duration.denominator
  cases first_call : U64.checked_mul start.numerator duration.denominator with
  | none =>
    rw [first_call] at first_spec
    have refused : ¬ClockFits start duration := by
      intro fits
      exact Nat.not_lt_of_ge fits.1 first_spec
    simpa only [free_surface.complete_work.poloidal.absolute_end,first_call,lift,bind_tc_ok,
      free_surface.complete_work.poloidal.end_word,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.poloidal.PoloidalRefusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
  | some first =>
    rw [first_call] at first_spec
    have second_spec := U64.checked_mul_bv_spec duration.numerator start.denominator
    cases second_call : U64.checked_mul duration.numerator start.denominator with
    | none =>
      rw [second_call] at second_spec
      have refused : ¬ClockFits start duration := by
        intro fits
        exact Nat.not_lt_of_ge fits.2.1 second_spec
      simpa only [free_surface.complete_work.poloidal.absolute_end,first_call,second_call,lift,bind_tc_ok,
        free_surface.complete_work.poloidal.end_word,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.poloidal.PoloidalRefusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
    | some second =>
      rw [second_call] at second_spec
      have sum_spec := U64.checked_add_bv_spec first second
      cases sum_call : U64.checked_add first second with
      | none =>
        rw [sum_call,first_spec.2.1,second_spec.2.1] at sum_spec
        have refused : ¬ClockFits start duration := by
          intro fits
          exact Nat.not_lt_of_ge fits.2.2.1 sum_spec
        simpa only [free_surface.complete_work.poloidal.absolute_end,first_call,second_call,sum_call,lift,bind_tc_ok,
          free_surface.complete_work.poloidal.end_word,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.poloidal.PoloidalRefusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
      | some total =>
        rw [sum_call] at sum_spec
        have denominator_spec := U64.checked_mul_bv_spec start.denominator duration.denominator
        cases denominator_call : U64.checked_mul start.denominator duration.denominator with
        | none =>
          rw [denominator_call] at denominator_spec
          have refused : ¬ClockFits start duration := by
            intro fits
            exact Nat.not_lt_of_ge fits.2.2.2 denominator_spec
          simpa only [free_surface.complete_work.poloidal.absolute_end,first_call,second_call,sum_call,
            denominator_call,lift,bind_tc_ok,free_surface.complete_work.poloidal.end_word,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from,spec_ok] using And.intro (show (free_surface.complete_work.poloidal.PoloidalRefusal.ArithmeticCapacity .EndTime)=.ArithmeticCapacity .EndTime from rfl) refused
        | some denominator =>
          rw [denominator_call] at denominator_spec
          have numerator_value : total.val=start.numerator.val*duration.denominator.val+
              duration.numerator.val*start.denominator.val := by
            rw [sum_spec.2.1,first_spec.2.1,second_spec.2.1]
          have sum_fits : start.numerator.val*duration.denominator.val+
              duration.numerator.val*start.denominator.val≤U64.max := by
            rw [←first_spec.2.1,←second_spec.2.1]
            exact sum_spec.1
          have fits : ClockFits start duration :=
            ⟨first_spec.1,second_spec.1,sum_fits,denominator_spec.1⟩
          simpa only [free_surface.complete_work.poloidal.absolute_end,first_call,second_call,sum_call,
            denominator_call,lift,bind_tc_ok,free_surface.complete_work.poloidal.end_word,
            core.result.Result.Insts.CoreOpsTry.branch,spec_ok] using
            And.intro numerator_value (And.intro denominator_spec.2.1 fits)

theorem absolute_end_checked (start duration : free_surface.complete_work.RawRatio)
    (fits : ClockFits start duration) :
    ∃ out, free_surface.complete_work.poloidal.absolute_end start duration=ok (.Ok out) ∧
      out.numerator.val=start.numerator.val*duration.denominator.val+
        duration.numerator.val*start.denominator.val ∧
      out.denominator.val=start.denominator.val*duration.denominator.val := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists (absolute_end_spec start duration)
  cases reply with
  | Ok out => exact ⟨out,called,meaning.1,meaning.2.1⟩
  | Err error => exact False.elim (meaning.2 fits)

theorem absolute_end_refuses_overflow (start duration : free_surface.complete_work.RawRatio)
    (overflow : ¬ClockFits start duration) :
    free_surface.complete_work.poloidal.absolute_end start duration=ok (.Err (.ArithmeticCapacity .EndTime)) := by
  obtain ⟨reply,called,meaning⟩ := spec_imp_exists (absolute_end_spec start duration)
  cases reply with
  | Ok out => exact False.elim (overflow meaning.2.2)
  | Err error => simpa only [meaning.1] using called

theorem absolute_end_ratio_identity (start duration out : free_surface.complete_work.RawRatio)
    (called : free_surface.complete_work.poloidal.absolute_end start duration=ok (.Ok out))
    (start_positive : start.denominator≠0#u64) (duration_positive : duration.denominator≠0#u64) :
    (out.numerator.val:ℝ)/(out.denominator.val:ℝ)=
      (start.numerator.val:ℝ)/(start.denominator.val:ℝ)+
      (duration.numerator.val:ℝ)/(duration.denominator.val:ℝ) := by
  have meaning := absolute_end_spec start duration
  rw [called,spec_ok] at meaning
  have start_nonzero : (start.denominator.val:ℝ)≠0 := by
    have : start.denominator.val≠0 := by
      intro equal
      apply start_positive
      apply UScalar.eq_of_val_eq
      exact equal
    exact_mod_cast this
  have duration_nonzero : (duration.denominator.val:ℝ)≠0 := by
    have : duration.denominator.val≠0 := by
      intro equal
      apply duration_positive
      apply UScalar.eq_of_val_eq
      exact equal
    exact_mod_cast this
  rw [meaning.1,meaning.2.1]
  push_cast
  field_simp [start_nonzero,duration_nonzero]


end
end Navier.PoloidalCompleteWork.Clock
