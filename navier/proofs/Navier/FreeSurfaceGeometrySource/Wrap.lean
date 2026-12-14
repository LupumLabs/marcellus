import Navier.FreeSurfaceGeometrySource.Machine
import Navier.FreeSurfaceGeometrySource.Flow
import Navier.FreeSurfaceGeometrySource.BridgeMath

/-! The actual signed remainder, checked adjustment, range admission and cast
preserve the original unwrapped turn integer modulo exactly one turn. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Wrap

open free_surface.geometry Arithmetic Flow BridgeMath

theorem period_call : kernel.TURN_PERIOD = ok 18446744073709551616#i128 := by
  unfold kernel.TURN_PERIOD
  rfl

theorem maximum_word : (UScalar.hcast .I128 core.num.U64.MAX).val = 18446744073709551615 := by
  rw [Machine.u64_to_i128]
  norm_num [core.num.U64.MAX, U64.max, U64.numBits, U64.rMax]

theorem admitted_cast (word : I128) (lower : 0 ≤ word.val)
    (upper : word.val ≤ 18446744073709551615) :
    ((IScalar.hcast .U64 word).val : ℤ) = word.val := by
  have specification := IScalar.hcast_inBounds_spec .U64 word ⟨lower, by scalar_tac⟩
  simpa only [lift, spec_ok] using specification

def Congruent (lower : I128) (returned : free_surface.phase.TurnCoordinate) : Prop :=
  ∃ turns : ℤ, lower.val = (returned.word.val : ℤ) + period*turns

theorem wrap_congruent {lower : I128} {returned : free_surface.phase.TurnCoordinate}
    (called : kernel.wrap_turn lower = ok (.Ok returned)) : Congruent lower returned := by
  obtain ⟨remainder, remainderCall, remainderValue⟩ := spec_imp_exists
    (I128.rem_spec lower (y := 18446744073709551616#i128) (by decide))
  have identity := Int.tdiv_mul_add_tmod lower.val period
  have remainderMeaning : remainder.val = Int.tmod lower.val period := by
    simpa only [period, show (18446744073709551616#i128).val = 18446744073709551616 from rfl]
      using remainderValue
  rw [← remainderMeaning] at identity
  simp only [kernel.wrap_turn, period_call, remainderCall, bind_tc_ok] at called
  by_cases negative : remainder < 0#i128
  · rw [if_pos negative] at called
    simp only [lift, bind_tc_ok] at called
    obtain ⟨wrapped, wrappedCall, tail⟩ := continued called (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
    have wrappedValue := checked_add_value (checked_success wrappedCall)
    norm_num at wrappedValue
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
    by_cases below : wrapped < 0#i128
    · simp [below] at tail
    · have nonnegative : 0 ≤ wrapped.val := by scalar_tac
      by_cases above : wrapped > UScalar.hcast .I128 core.num.U64.MAX
      · simp [below, above] at tail
      · have bounded : wrapped.val ≤ 18446744073709551615 := by
          have maximum := maximum_word
          scalar_tac
        have castValue := admitted_cast wrapped nonnegative bounded
        simp only [if_neg below, if_neg above, bind_tc_ok,
          free_surface.phase.TurnCoordinate.from_word, Result.ok.injEq,
          core.result.Result.Ok.injEq] at tail
        cases tail
        refine ⟨lower.val.tdiv period-1, ?_⟩
        dsimp only
        rw [castValue]
        norm_num [period] at identity ⊢
        omega
  · have nonnegative : 0 ≤ remainder.val := by scalar_tac
    rw [if_neg negative] at called
    by_cases above : remainder > UScalar.hcast .I128 core.num.U64.MAX
    · simp only [if_neg negative, lift, bind_tc_ok, if_pos above] at called
      cases called
    · have bounded : remainder.val ≤ 18446744073709551615 := by
        have maximum := maximum_word
        scalar_tac
      have castValue := admitted_cast remainder nonnegative bounded
      simp only [if_neg negative, if_neg above, lift, bind_tc_ok,
        free_surface.phase.TurnCoordinate.from_word, Result.ok.injEq,
        core.result.Result.Ok.injEq] at called
      cases called
      refine ⟨lower.val.tdiv period, ?_⟩
      dsimp only
      rw [castValue]
      nlinarith [identity]

#print axioms period_call
#print axioms wrap_congruent

end Navier.FreeSurfaceGeometrySource.Wrap
