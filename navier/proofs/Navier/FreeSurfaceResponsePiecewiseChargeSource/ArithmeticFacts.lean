import Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticCalls
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Successful emitted arithmetic calls retain their actual operand values.
Resource/statistics checks may refuse; they cannot change a returned value.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts

open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem mapped_success {T E F O : Type} (mapper : core.ops.function.FnOnce O E F)
    (value : core.result.Result T E) (closure : O) (output : T)
    (actual : core.result.Result.map_err mapper value closure = ok (.Ok output)) :
    value = .Ok output := by
  exact map_err_success mapper value closure output actual

theorem unsigned_abs_successful (word : I64) (output : U64)
    (actual : core.num.I64.unsigned_abs word = ok output) : output.val = word.val.natAbs := by
  have lower := word.hmin
  have upper := word.hmax
  norm_num at lower upper
  have bound : word.val.natAbs ≤ 2^63 := by
    have absolute : |word.val| ≤ (2^63 : ℤ) := abs_le.mpr ⟨lower,by omega⟩
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
    exact absolute
  simp only [core.num.I64.unsigned_abs,Result.ok.injEq] at actual
  subst output
  change word.val.natAbs % 2^64 = word.val.natAbs
  apply Nat.mod_eq_of_lt
  omega

theorem natural_successful (N : Usize) (ctx : Context) (word : U64) (output : Register N) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.natural N ctx word =
      ok (.Ok output,next)) : natDenote output = word.val := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.natural at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have inner := mapped_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      rw [ArithmeticCalls.natural_call] at called
      exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.natural_successful N word value called

theorem add_successful {N : Usize} (ctx : Context) (left right output : Integer N) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.add ctx left right =
      ok (.Ok output,next)) : intDenote output = intDenote left + intDenote right := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.add at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have inner := mapped_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      rw [ArithmeticCalls.add_call] at called
      exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.signed_add_successful left right value called

theorem subtract_successful {N : Usize} (ctx : Context) (left right output : Integer N) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract ctx left right =
      ok (.Ok output,next)) : intDenote output = intDenote left - intDenote right := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have inner := mapped_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      rw [ArithmeticCalls.subtract_call] at called
      exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.signed_subtract_successful left right value called

theorem scale_successful {N : Usize} (ctx : Context) (input output : Integer N) (word : U64) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.scale ctx input word =
      ok (.Ok output,next)) : intDenote output = intDenote input * (word.val : ℤ) := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.scale at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have inner := mapped_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      rw [ArithmeticCalls.scale_call] at called
      exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.scale_word_successful input value word called

theorem word_nat_successful {N : Usize} (ctx : Context) (input output : Register N) (word : U64) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat ctx input word =
      ok (.Ok output,next)) : natDenote output = natDenote input * word.val := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have inner := mapped_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      rw [ArithmeticCalls.word_nat_call] at called
      exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.mul_word_successful input value word called

theorem widen_successful {N : Usize} (ctx : Context) (input : Integer N) (output : Integer 160#usize) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.widen ctx input =
      ok (.Ok output,next)) : intDenote output = intDenote input := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.widen at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have inner := mapped_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      rw [ArithmeticCalls.widen_call] at called
      exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.signed_widen_successful 160#usize input value called

theorem mul_successful {L R : Usize} (O : Usize) (ctx : Context)
    (left : Integer L) (right : Integer R) (output : Integer O) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.mul O ctx left right =
      ok (.Ok output,next)) : intDenote output = intDenote left * intDenote right := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.mul at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨cost0,_,tail⟩ := bind_success _ _ _ tail
    obtain ⟨cost1,_,tail⟩ := bind_success _ _ _ tail
    obtain ⟨cost,_,tail⟩ := bind_success _ _ _ tail
    obtain ⟨⟨charged,_⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases charged with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases noted with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok _ =>
        simp only [bind_tc_ok] at tail
        have same : value = output ∧ after = next := by
          simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
        rw [← same.1]
        have inner := mapped_success _ returned ctx.stage value mappedCall
        rw [inner] at called
        rw [ArithmeticCalls.mul_call] at called
        exact Navier.FreeSurfaceResponseDetailBoundSource.SharedArithmetic.signed_multiply_successful O left right value called

theorem mul_nat_successful {L R : Usize} (O : Usize) (ctx : Context)
    (left : Register L) (right : Register R) (output : Register O) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat O ctx left right =
      ok (.Ok output,next)) : natDenote output = natDenote left * natDenote right := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨cost0,_,tail⟩ := bind_success _ _ _ tail
    obtain ⟨cost1,_,tail⟩ := bind_success _ _ _ tail
    obtain ⟨cost,_,tail⟩ := bind_success _ _ _ tail
    obtain ⟨⟨charged,_⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases charged with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases noted with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok _ =>
        simp only [bind_tc_ok] at tail
        have same : value = output ∧ after = next := by
          simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
        rw [← same.1]
        have inner := mapped_success _ returned ctx.stage value mappedCall
        rw [inner] at called
        rw [ArithmeticCalls.mul_nat_call] at called
        exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.multiply_successful O left right value called

theorem signed_scale_successful {N : Usize} (ctx : Context) (input : Integer N) (word : I64)
    (output : Integer N) (next : Context)
    (actual : free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale ctx input word =
      ok (.Ok output,next)) : intDenote output = intDenote input * word.val := by
  unfold free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale at actual
  obtain ⟨magnitude,absCall,tail⟩ := bind_success _ _ _ actual
  have absolute := unsigned_abs_successful word magnitude absCall
  obtain ⟨⟨returned,after⟩,scaled,tail⟩ := bind_success _ _ _ tail
  simp only [uncurry_apply_pair] at tail
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    have valueMeaning := scale_successful ctx input value magnitude after scaled
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    by_cases negative : word < 0#i64
    · rw [if_pos negative] at tail
      obtain ⟨negated,negatedCall,tail⟩ := bind_success _ _ _ tail
      have same : negated = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      rw [ArithmeticCalls.negate_call] at negatedCall
      have opposite : intDenote negated = -intDenote value :=
        Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.negate_successful value negated negatedCall
      have negativeValue : word.val < 0 := by scalar_tac
      have magnitudeValue : (magnitude.val : ℤ) = -word.val := by
        rw [absolute,Int.natCast_natAbs,abs_of_neg negativeValue]
      rw [valueMeaning,magnitudeValue] at opposite
      nlinarith
    · rw [if_neg negative] at tail
      have same : value = output ∧ after = next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [← same.1]
      have nonnegative : 0 ≤ word.val := by scalar_tac
      simpa only [absolute,Int.natCast_natAbs,abs_of_nonneg nonnegative] using valueMeaning

theorem signed_successful {N : Usize} (magnitude : Register N) (negative : Bool) (output : Integer N)
    (actual : free_surface.response.residual.arithmetic.Integer.signed magnitude negative = ok output) :
    intDenote output = if negative then -(natDenote magnitude : ℤ) else (natDenote magnitude : ℤ) := by
  rw [ArithmeticCalls.signed_call] at actual
  exact (Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.signed_successful magnitude negative output actual).1

theorem zero_value (N : Usize) :
    intDenote (free_surface.response.residual.arithmetic.Integer.ZERO N) = 0 := by
  rw [ArithmeticCalls.zero_call]
  exact Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic.zero_value N

theorem register_zero_value (N : Usize) : natDenote (reference.Register.ZERO N) = 0 := by
  rw [ArithmeticCalls.register_zero_call]
  have zero := Navier.SourceProofs.Tolerance.value_repeat_zero (N := N) N.val (Nat.le_refl _)
  simpa only [natDenote,Navier.SourceProofs.Arithmetic.denote,
    NavierArithmeticSource.reference.Register.ZERO] using zero

theorem is_zero_successful {N : Usize} (value : Register N) (empty : Bool)
    (actual : reference.Register.is_zero value = ok empty) : empty = true ↔ natDenote value = 0 := by
  rw [ArithmeticCalls.is_zero_call] at actual
  have result := Navier.FreeSurfaceResponseResidualSource.RegisterOps.is_zero_spec value
  simpa only [actual,WP.spec_ok] using result

/-- A proved interface for the actual emitted arithmetic, with no fit or
caller-supplied arithmetic certificate premise. -/
theorem verified : SharedArithmetic.Semantics := {
  natural := natural_successful
  add := add_successful
  subtract := subtract_successful
  scale := fun ctx input word output next called => scale_successful ctx input output word next called
  signed_scale := signed_scale_successful
  mul := mul_successful
  mul_nat := mul_nat_successful
  word_nat := fun ctx input word output next called => word_nat_successful ctx input output word next called
  widen := widen_successful
  signed := signed_successful
  zero := zero_value
  register_zero := register_zero_value
  is_zero := is_zero_successful
}

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts
