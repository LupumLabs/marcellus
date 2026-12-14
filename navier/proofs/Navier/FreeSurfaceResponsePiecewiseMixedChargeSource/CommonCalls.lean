import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.MomentResults

/-! Complete common emitted-body transport. Each equality unfolds one actual emitted body
and rewrites only already-proved common callees. Both Funs remain verbatim.
Textual body matching is a generation check; these Lean proofs are authority.
-/

open Aeneas Aeneas.Std Result
open Navier.FreeSurfaceResponsePiecewiseChargeSource
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls

open WordMeaning
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

#eval IO.println "PIECEWISE_MIXED_COMMON_IMPORT_COMPLETE"

private theorem emitted_call_000 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.from_limbs =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.from_limbs := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.from_limbs NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.from_limbs
  rfl

private theorem emitted_call_001 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.natural =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.natural := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.natural NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.natural
  conv_lhs => simp only [emitted_call_000]

private theorem emitted_call_002 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.core.result.Result.map_err =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err := by
  rfl

private theorem emitted_call_003 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_004 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  conv_lhs => simp only [emitted_call_003]

private theorem emitted_call_005 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.core.option.Option.ok_or =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or := by
  rfl

theorem arithmetic_charge_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge
  conv_lhs => simp only [emitted_call_005]
  rfl

private theorem emitted_call_007 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.highest_bit_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.highest_bit_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop.body
  rfl

private theorem emitted_call_008 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.highest_bit_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.highest_bit_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop
  conv_lhs => simp only [emitted_call_007]

private theorem emitted_call_009 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.highest_bit =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.highest_bit NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit
  conv_lhs => simp only [emitted_call_008]

private theorem emitted_call_010 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.BitPosition.impl.limb =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.limb := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.BitPosition.impl.limb NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.limb
  rfl

private theorem emitted_call_011 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.BitPosition.impl.bit =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.bit := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.BitPosition.impl.bit NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.bit
  rfl

theorem arithmetic_note_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note
  conv_lhs => simp only [arithmetic_charge_call, emitted_call_009, emitted_call_010, emitted_call_011]
  rfl

theorem natural_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural
  conv_lhs => simp only [emitted_call_001, emitted_call_002, emitted_call_004, arithmetic_note_call]
  rfl

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_014_COMPLETE"

private theorem emitted_call_014 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TIME =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TIME := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TIME NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TIME
  rfl

private theorem emitted_call_015 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.mul_word_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.mul_word_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop.body
  rfl

private theorem emitted_call_016 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.mul_word_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.mul_word_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop
  conv_lhs => simp only [emitted_call_015]

private theorem emitted_call_017 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.mul_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.mul_word NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word
  conv_lhs => simp only [emitted_call_016]

private theorem emitted_call_018 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.mul_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.mul_word := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.mul_word NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.mul_word
  conv_lhs => simp only [emitted_call_017]

private theorem emitted_call_019 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.is_zero_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.is_zero_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop.body
  rfl

private theorem emitted_call_020 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.is_zero_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.is_zero_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop
  conv_lhs => simp only [emitted_call_019]

private theorem emitted_call_021 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.is_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.is_zero NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero
  conv_lhs => simp only [emitted_call_020]

private theorem emitted_call_022 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.signed =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.signed := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.signed NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.signed
  conv_lhs => simp only [emitted_call_021]

private theorem emitted_call_023 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.scale_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.scale_word := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.scale_word NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.scale_word
  conv_lhs => simp only [emitted_call_018, emitted_call_022]
  rfl

private theorem emitted_call_024 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_025 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  conv_lhs => simp only [emitted_call_024]

theorem arithmetic_scale_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale
  conv_lhs => simp only [emitted_call_023, emitted_call_002, emitted_call_025, arithmetic_note_call]
  rfl

private theorem emitted_call_027 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.Insts.CoreCloneClone.clone =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.Insts.CoreCloneClone.clone NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone
  rfl

private theorem emitted_call_028 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.overflowing_add_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.overflowing_add_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop.body
  rfl

private theorem emitted_call_029 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.overflowing_add_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.overflowing_add_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop
  conv_lhs => simp only [emitted_call_028]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_030_COMPLETE"

private theorem emitted_call_030 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.overflowing_add =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.overflowing_add NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add
  conv_lhs => simp only [emitted_call_029]

private theorem emitted_call_031 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.add =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.add := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.add
  conv_lhs => simp only [emitted_call_027, emitted_call_030]

private theorem emitted_call_032 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.impl.limbs =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.impl.limbs := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.impl.limbs NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.impl.limbs
  rfl

private theorem emitted_call_033 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.compare_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.compare_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop.body
  conv_lhs => simp only [emitted_call_032]

private theorem emitted_call_034 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.compare_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.compare_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop
  conv_lhs => simp only [emitted_call_033]

private theorem emitted_call_035 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.compare =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.compare NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare
  conv_lhs => simp only [emitted_call_034]

private theorem emitted_call_036 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq := by
  rfl

private theorem emitted_call_037 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering NavierFreeSurfaceResponsePiecewiseChargeSource.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering
  conv_lhs => simp only [emitted_call_036]

private theorem emitted_call_038 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.subtract_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.subtract_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop.body
  conv_lhs => simp only [emitted_call_032]

private theorem emitted_call_039 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.subtract_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.subtract_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop
  conv_lhs => simp only [emitted_call_038]

private theorem emitted_call_040 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.subtract =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.subtract NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract
  conv_lhs => simp only [emitted_call_039, emitted_call_000]

private theorem emitted_call_041 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.add =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.add := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.add
  conv_lhs => simp only [emitted_call_031, emitted_call_022, emitted_call_035, emitted_call_037, emitted_call_040]
  rfl

private theorem emitted_call_042 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_043 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  conv_lhs => simp only [emitted_call_042]

theorem arithmetic_add_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add
  conv_lhs => simp only [emitted_call_041, emitted_call_002, emitted_call_043, arithmetic_note_call]
  rfl

private theorem emitted_call_045 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop.body
  conv_lhs => simp only [emitted_call_014, arithmetic_scale_call, arithmetic_add_call]
  rfl

private theorem emitted_call_046 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop
  conv_lhs => simp only [emitted_call_045]

private theorem emitted_call_047 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.ZERO =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.ZERO NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO
  rfl

private theorem emitted_call_048 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.ZERO =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.ZERO := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.ZERO NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.ZERO
  conv_lhs => simp only [emitted_call_047]

private theorem emitted_call_049 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient
  conv_lhs => simp only [emitted_call_046, emitted_call_048]

private theorem emitted_call_050 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0.body
  conv_lhs => simp only [emitted_call_032]

private theorem emitted_call_051 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0
  conv_lhs => simp only [emitted_call_050]

private theorem emitted_call_052 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop1.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop1.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1.body
  conv_lhs => simp only [emitted_call_032]

private theorem emitted_call_053 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop1 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop1 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1
  conv_lhs => simp only [emitted_call_052]

private theorem emitted_call_054 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body
  conv_lhs => simp only [emitted_call_032]

private theorem emitted_call_055 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0
  conv_lhs => simp only [emitted_call_054]

private theorem emitted_call_056 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2.body
  conv_lhs => simp only [emitted_call_055]

private theorem emitted_call_057 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop2 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2
  conv_lhs => simp only [emitted_call_056]

private theorem emitted_call_058 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop3.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop3.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3.body
  conv_lhs => simp only [emitted_call_000]

private theorem emitted_call_059 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop3 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply_loop3 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3
  conv_lhs => simp only [emitted_call_058]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_060_COMPLETE"

private theorem emitted_call_060 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.multiply NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply
  conv_lhs => simp only [emitted_call_051, emitted_call_053, emitted_call_047, emitted_call_057, emitted_call_059]

private theorem emitted_call_061 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_062 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  conv_lhs => simp only [emitted_call_061]

theorem arithmetic_mul_nat_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat
  conv_lhs => simp only [emitted_call_060, emitted_call_002, emitted_call_062, arithmetic_charge_call, arithmetic_note_call]
  rfl

private theorem emitted_call_064 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_065 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  conv_lhs => simp only [emitted_call_064]

theorem arithmetic_word_nat_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat
  conv_lhs => simp only [emitted_call_018, emitted_call_002, emitted_call_065, arithmetic_note_call]
  rfl

private theorem emitted_call_067 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop.body
  conv_lhs => simp only [emitted_call_049, arithmetic_mul_nat_call, arithmetic_word_nat_call, emitted_call_022, arithmetic_add_call]
  rfl

private theorem emitted_call_068 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop
  conv_lhs => simp only [emitted_call_067]

theorem time_square_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square
  conv_lhs => simp only [emitted_call_068, emitted_call_048]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_070_COMPLETE"

private theorem emitted_call_070 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_coefficient_nonzero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_coefficient_nonzero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_coefficient_nonzero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_coefficient_nonzero
  conv_lhs => simp only [emitted_call_021]

private theorem emitted_call_071 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0.body
  conv_lhs => simp only [emitted_call_070]

private theorem emitted_call_072 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0
  conv_lhs => simp only [emitted_call_071]

private theorem emitted_call_073 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0.body
  conv_lhs => simp only [emitted_call_072]

private theorem emitted_call_074 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0
  conv_lhs => simp only [emitted_call_073]

private theorem emitted_call_075 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero
  conv_lhs => simp only [emitted_call_074]

private theorem emitted_call_076 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.flux_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.flux_zero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.flux_zero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.flux_zero
  rfl

private theorem emitted_call_077 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE
  rfl

private theorem emitted_call_078 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop.body
  conv_lhs => simp only [emitted_call_077, arithmetic_scale_call, arithmetic_add_call]
  rfl

private theorem emitted_call_079 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop
  conv_lhs => simp only [emitted_call_078]

private theorem emitted_call_080 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient
  conv_lhs => simp only [emitted_call_079]

private theorem emitted_call_081 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop.body
  conv_lhs => simp only [emitted_call_080]
  rfl

private theorem emitted_call_082 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop
  conv_lhs => simp only [emitted_call_081]

private theorem emitted_call_083 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row
  conv_lhs => simp only [emitted_call_082]

private theorem emitted_call_084 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop.body
  conv_lhs => simp only [emitted_call_083]
  rfl

private theorem emitted_call_085 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop
  conv_lhs => simp only [emitted_call_084]

private theorem emitted_call_086 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial
  conv_lhs => simp only [emitted_call_076, emitted_call_085]

private theorem emitted_call_087 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop.body
  conv_lhs => simp only [emitted_call_014, arithmetic_scale_call, arithmetic_add_call]
  rfl

private theorem emitted_call_088 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop
  conv_lhs => simp only [emitted_call_087]

private theorem emitted_call_089 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient
  conv_lhs => simp only [emitted_call_088, emitted_call_048]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_090_COMPLETE"

private theorem emitted_call_090 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.DepthDescriptorV1.NODES_Q32 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.DepthDescriptorV1.NODES_Q32 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.DepthDescriptorV1.NODES_Q32 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.DepthDescriptorV1.NODES_Q32
  rfl

private theorem emitted_call_091 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.width =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.width := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.width NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.width
  conv_lhs => simp only [emitted_call_090]

private theorem emitted_call_092 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.ODD_SCALE =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.ODD_SCALE := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.ODD_SCALE NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.ODD_SCALE
  rfl

private theorem emitted_call_093 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop.body
  conv_lhs => simp only [emitted_call_089, arithmetic_mul_nat_call, emitted_call_091, emitted_call_092, arithmetic_word_nat_call, emitted_call_022, arithmetic_add_call]
  rfl

private theorem emitted_call_094 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop
  conv_lhs => simp only [emitted_call_093]

private theorem emitted_call_095 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row
  conv_lhs => simp only [emitted_call_094]

private theorem emitted_call_096 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop.body
  conv_lhs => simp only [emitted_call_095]
  rfl

private theorem emitted_call_097 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop
  conv_lhs => simp only [emitted_call_096]

theorem square_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square
  conv_lhs => simp only [emitted_call_075, emitted_call_086, emitted_call_097, emitted_call_048, emitted_call_047]
  rfl

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_099_COMPLETE"

private theorem emitted_call_099 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.selection =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.selection := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.selection NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.selection
  rfl

private theorem emitted_call_100 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.raw_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.raw_zero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.raw_zero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.raw_zero
  rfl

private theorem emitted_call_101 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_word := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_word NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_word
  rfl

private theorem emitted_call_102 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.row_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.row_zero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.row_zero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.row_zero
  rfl

private theorem emitted_call_103 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body
  rfl

private theorem emitted_call_104 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop
  conv_lhs => simp only [emitted_call_103]

private theorem emitted_call_105 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.parts
  conv_lhs => simp only [emitted_call_104]

private theorem emitted_call_106 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.shifted_limb =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.shifted_limb := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.shifted_limb NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.shifted_limb
  rfl

private theorem emitted_call_107 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body
  conv_lhs => simp only [emitted_call_106]

theorem arithmetic_shift_loop0_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0
  conv_lhs => simp only [emitted_call_107]

private theorem emitted_call_109 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body
  conv_lhs => simp only [emitted_call_106]

theorem arithmetic_shift_loop1_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1
  conv_lhs => simp only [emitted_call_109]

theorem arithmetic_shift_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift
  conv_lhs => simp only [emitted_call_009, arithmetic_shift_loop0_call, emitted_call_000, arithmetic_note_call, emitted_call_010, emitted_call_011, arithmetic_shift_loop1_call]
  rfl

private theorem emitted_call_112 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.decoded =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.decoded := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.decoded NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.decoded
  conv_lhs => simp only [emitted_call_105, emitted_call_048, natural_call, arithmetic_shift_call, emitted_call_022]
  rfl

private theorem emitted_call_113 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TEMPORAL =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TEMPORAL := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TEMPORAL NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TEMPORAL
  rfl

private theorem emitted_call_114 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.core.num.I64.unsigned_abs =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.core.num.I64.unsigned_abs := by
  rfl

private theorem emitted_call_115 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.negate =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.negate := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.negate NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.negate
  conv_lhs => simp only [emitted_call_027, emitted_call_022]

theorem arithmetic_signed_scale_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.signed_scale
  conv_lhs => simp only [emitted_call_114, arithmetic_scale_call, emitted_call_115]
  rfl

private theorem emitted_call_117 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop.body
  conv_lhs => simp only [emitted_call_113, arithmetic_signed_scale_call, arithmetic_add_call]
  rfl

private theorem emitted_call_118 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop
  conv_lhs => simp only [emitted_call_117]

private theorem emitted_call_119 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms
  conv_lhs => simp only [emitted_call_118]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_120_COMPLETE"

private theorem emitted_call_120 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_node =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_node := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_node NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_node
  conv_lhs => simp only [emitted_call_112, emitted_call_119]
  rfl

private theorem emitted_call_121 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop.body
  conv_lhs => simp only [emitted_call_120]
  rfl

private theorem emitted_call_122 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop
  conv_lhs => simp only [emitted_call_121]

private theorem emitted_call_123 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes
  conv_lhs => simp only [emitted_call_102, emitted_call_122]

private theorem emitted_call_124 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_ODD =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_ODD := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_ODD NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_ODD
  rfl

private theorem emitted_call_125 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_SHIFT =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_SHIFT := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_SHIFT NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_SHIFT
  rfl

private theorem emitted_call_126 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop.body
  conv_lhs => simp only [emitted_call_124, arithmetic_scale_call, arithmetic_shift_call, emitted_call_125, emitted_call_022]
  rfl

private theorem emitted_call_127 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop
  conv_lhs => simp only [emitted_call_126]

private theorem emitted_call_128 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale
  conv_lhs => simp only [emitted_call_127]

private theorem emitted_call_129 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal
  conv_lhs => simp only [emitted_call_123, emitted_call_128]
  rfl

private theorem emitted_call_130 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.subtract =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.subtract := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.subtract NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.subtract
  conv_lhs => simp only [emitted_call_115, emitted_call_041]

private theorem emitted_call_131 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_132 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  conv_lhs => simp only [emitted_call_131]

theorem arithmetic_subtract_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract
  conv_lhs => simp only [emitted_call_130, emitted_call_002, emitted_call_132, arithmetic_note_call]
  rfl

private theorem emitted_call_134 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop.body
  conv_lhs => simp only [arithmetic_add_call, arithmetic_subtract_call]
  rfl

private theorem emitted_call_135 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop
  conv_lhs => simp only [emitted_call_134]

private theorem emitted_call_136 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side
  conv_lhs => simp only [emitted_call_101, emitted_call_129, emitted_call_135]
  rfl

private theorem emitted_call_137 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop.body
  conv_lhs => simp only [emitted_call_136]
  rfl

private theorem emitted_call_138 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop
  conv_lhs => simp only [emitted_call_137]

private theorem emitted_call_139 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides
  conv_lhs => simp only [emitted_call_138]

private theorem emitted_call_140 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.BUBBLES =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.BUBBLES := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.BUBBLES NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.BUBBLES
  rfl

private theorem emitted_call_141 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop.body
  conv_lhs => simp only [emitted_call_140, arithmetic_signed_scale_call, arithmetic_add_call]
  rfl

private theorem emitted_call_142 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop
  conv_lhs => simp only [emitted_call_141]

private theorem emitted_call_143 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row
  conv_lhs => simp only [emitted_call_142]

private theorem emitted_call_144 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop.body
  conv_lhs => simp only [emitted_call_143]
  rfl

private theorem emitted_call_145 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop
  conv_lhs => simp only [emitted_call_144]

private theorem emitted_call_146 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble
  conv_lhs => simp only [emitted_call_101, emitted_call_129, emitted_call_145]
  rfl

private theorem emitted_call_147 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop.body
  conv_lhs => simp only [emitted_call_146]
  rfl

private theorem emitted_call_148 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop
  conv_lhs => simp only [emitted_call_147]

private theorem emitted_call_149 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field
  conv_lhs => simp only [emitted_call_100, emitted_call_139, emitted_call_148]
  rfl

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_150_COMPLETE"

private theorem emitted_call_150 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone
  conv_lhs => simp only [emitted_call_027]

private theorem emitted_call_151 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop.body
  conv_lhs => simp only [emitted_call_032]

theorem arithmetic_divide_word_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word_loop
  conv_lhs => simp only [emitted_call_151]

theorem arithmetic_divide_word_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.divide_word
  conv_lhs => simp only [arithmetic_divide_word_loop_call, emitted_call_000, emitted_call_022, arithmetic_note_call]
  rfl

private theorem emitted_call_154 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop.body
  conv_lhs => simp only [arithmetic_divide_word_call, emitted_call_091, arithmetic_scale_call]
  rfl

private theorem emitted_call_155 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop
  conv_lhs => simp only [emitted_call_154]

private theorem emitted_call_156 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row
  conv_lhs => simp only [emitted_call_021, emitted_call_150, emitted_call_155]

private theorem emitted_call_157 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop.body
  conv_lhs => simp only [emitted_call_156]
  rfl

private theorem emitted_call_158 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop
  conv_lhs => simp only [emitted_call_157]

private theorem emitted_call_159 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive
  conv_lhs => simp only [emitted_call_100, emitted_call_158]

private theorem emitted_call_160 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop.body
  conv_lhs => simp only [arithmetic_add_call]
  rfl

private theorem emitted_call_161 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop
  conv_lhs => simp only [emitted_call_160]

private theorem emitted_call_162 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row
  conv_lhs => simp only [emitted_call_161]

private theorem emitted_call_163 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop.body
  conv_lhs => simp only [emitted_call_162]
  rfl

private theorem emitted_call_164 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop
  conv_lhs => simp only [emitted_call_163]

private theorem emitted_call_165 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top
  conv_lhs => simp only [emitted_call_102, emitted_call_164]

private theorem emitted_call_166 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0.body
  conv_lhs => simp only [emitted_call_115]

private theorem emitted_call_167 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0
  conv_lhs => simp only [emitted_call_166]

private theorem emitted_call_168 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0.body
  conv_lhs => simp only [arithmetic_subtract_call, emitted_call_167]
  rfl

private theorem emitted_call_169 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0 := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0
  conv_lhs => simp only [emitted_call_168]

private theorem emitted_call_170 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail
  conv_lhs => simp only [emitted_call_100, emitted_call_169]

theorem reconstruct_element_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.reconstruct_element =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.reconstruct_element := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.reconstruct_element NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.reconstruct_element
  conv_lhs => simp only [emitted_call_099, emitted_call_149, emitted_call_159, emitted_call_165, emitted_call_170]
  rfl

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_172_COMPLETE"

private theorem emitted_call_172 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default
  rfl

theorem arithmetic_new_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.new =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.new := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.new NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.new
  simp only [emitted_call_172, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Admission, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_174 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.multiply =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.multiply := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.multiply NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.multiply
  simp only [emitted_call_060, emitted_call_022, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer]
  rfl

private theorem emitted_call_175 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_176 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [emitted_call_175, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure]

theorem arithmetic_mul_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul
  simp only [emitted_call_174, emitted_call_002, emitted_call_176, arithmetic_charge_call, arithmetic_note_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_178 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.widen_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.widen_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.widen_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.widen_loop.body
  simp only [emitted_call_032, emitted_call_000, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity]

private theorem emitted_call_179 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.widen_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.widen_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.widen_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.widen_loop
  simp only [emitted_call_178, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_180_COMPLETE"

private theorem emitted_call_180 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.widen =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.widen := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.widen NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.widen
  simp only [emitted_call_179, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity]

private theorem emitted_call_181 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.widen =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.widen := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.widen NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.widen
  simp only [emitted_call_180, emitted_call_022, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer]
  rfl

private theorem emitted_call_182 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_183 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [emitted_call_182, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure]

theorem arithmetic_widen_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen
  simp only [emitted_call_181, emitted_call_002, emitted_call_183, arithmetic_note_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_185 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem emitted_call_186 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [emitted_call_185, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Capacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

theorem arithmetic_small_register_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register
  simp only [emitted_call_180, emitted_call_002, emitted_call_186, arithmetic_note_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_188 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.NonZeroRegister.new =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.NonZeroRegister.new := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.NonZeroRegister.new NavierFreeSurfaceResponsePiecewiseChargeSource.reference.NonZeroRegister.new
  simp only [emitted_call_021, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.NonZeroRegister]

theorem arithmetic_positive_ratio_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.positive_ratio =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.positive_ratio := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.positive_ratio NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.positive_ratio
  simp only [arithmetic_note_call, emitted_call_188, emitted_call_005, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.mk]
  rfl

private theorem emitted_call_190 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop.body
  rfl

private theorem emitted_call_191 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit_loop
  simp only [emitted_call_190]

private theorem emitted_call_192 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.visit
  simp only [emitted_call_105, emitted_call_191, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity]
  rfl

private theorem emitted_call_193 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.WAVES =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.WAVES := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.WAVES NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.WAVES
  rfl

private theorem emitted_call_194 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop.body
  simp only [arithmetic_mul_nat_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_195 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop
  simp only [emitted_call_194, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_196 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power
  simp only [emitted_call_195, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_197 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop.body
  simp only [emitted_call_196, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_198 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop
  simp only [emitted_call_197, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_199 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors
  simp only [emitted_call_198, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_200 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial
  simp only [natural_call, emitted_call_199, arithmetic_shift_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_201 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.restoring_numerator =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.restoring_numerator := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.restoring_numerator NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.restoring_numerator
  simp only [emitted_call_200, emitted_call_022, arithmetic_add_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_202 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.energy_weight =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.energy_weight := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.energy_weight NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.energy_weight
  simp only [emitted_call_200, emitted_call_201, arithmetic_mul_nat_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Factors, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_203 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop.body
  simp only [emitted_call_202, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_204 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop
  simp only [emitted_call_203, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_205 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights
  simp only [emitted_call_204, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_206 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.weight =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.weight := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.weight NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.weight
  simp only [emitted_call_200, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Factors, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_207 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop.body
  simp only [emitted_call_206, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_208 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop
  simp only [emitted_call_207, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_209 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights
  simp only [emitted_call_208, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_210_COMPLETE"

private theorem emitted_call_210 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.factor =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.factor := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.factor NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.factor
  simp only [emitted_call_200, emitted_call_201, arithmetic_mul_nat_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Factors, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_211 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop.body
  simp only [emitted_call_210, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_212 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop
  simp only [emitted_call_211, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_213 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors
  simp only [emitted_call_212, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_214 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop.body
  simp only [arithmetic_mul_call, arithmetic_scale_call, arithmetic_small_register_call, emitted_call_022, arithmetic_subtract_call, emitted_call_048, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]
  rfl

private theorem emitted_call_215 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop
  simp only [emitted_call_214, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_216 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial
  simp only [emitted_call_102, emitted_call_215, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk]

private theorem emitted_call_217 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.add_positive =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.add_positive := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.add_positive NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.add_positive
  simp only [emitted_call_027, emitted_call_022, arithmetic_add_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_218 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop.body
  simp only [emitted_call_099, emitted_call_149, emitted_call_159, emitted_call_165, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Totals, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Totals.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

private theorem emitted_call_219 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop
  simp only [emitted_call_218, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Totals, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Totals.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_220 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals
  simp only [emitted_call_102, emitted_call_219, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Totals, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Totals.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_221 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop.body
  simp only [arithmetic_signed_scale_call, arithmetic_add_call, emitted_call_115, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_222 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop
  simp only [emitted_call_221, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_223 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms
  simp only [emitted_call_102, emitted_call_222, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_224 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop.body
  simp only [emitted_call_124, arithmetic_scale_call, arithmetic_shift_call, emitted_call_125, emitted_call_022, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_225 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop
  simp only [emitted_call_224, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_226 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale
  simp only [emitted_call_225, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_227 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load
  simp only [emitted_call_112, emitted_call_102, arithmetic_scale_call, arithmetic_subtract_call, emitted_call_226, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_228 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load
  simp only [emitted_call_227, emitted_call_193, emitted_call_223, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_229 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.height =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.height := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.height NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.height
  simp only [emitted_call_129, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_230 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop.body
  simp only [arithmetic_widen_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_231 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop
  simp only [emitted_call_230, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_232 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row
  simp only [emitted_call_231, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_233 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop.body
  simp only [emitted_call_232, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_234 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop
  simp only [emitted_call_233, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_235 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote
  simp only [emitted_call_076, emitted_call_234, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_236 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop.body
  simp only [arithmetic_add_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_237 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop
  simp only [emitted_call_236, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_238 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient
  simp only [emitted_call_237, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_239 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop.body
  simp only [emitted_call_238, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_240_COMPLETE"

private theorem emitted_call_240 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop
  simp only [emitted_call_239, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_241 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint
  simp only [emitted_call_100, emitted_call_240, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_242 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_endpoint_energy =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_endpoint_energy := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_endpoint_energy NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_endpoint_energy
  simp only [emitted_call_241, emitted_call_235, square_call, arithmetic_mul_nat_call, emitted_call_217, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Energy, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes.mk]
  rfl

private theorem emitted_call_243 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop.body
  simp only [arithmetic_mul_nat_call, emitted_call_022, arithmetic_add_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_244 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop
  simp only [emitted_call_243, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_245 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row
  simp only [emitted_call_244, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_246 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop.body
  simp only [emitted_call_245, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_247 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop
  simp only [emitted_call_246, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_248 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux
  simp only [emitted_call_247, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_249 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop.body
  simp only [arithmetic_scale_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_250 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop
  simp only [emitted_call_249, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_251 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row
  simp only [emitted_call_250, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_252 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop.body
  simp only [emitted_call_251, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_253 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop
  simp only [emitted_call_252, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_254 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative
  simp only [emitted_call_100, emitted_call_253, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_255 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop.body
  simp only [emitted_call_091, arithmetic_divide_word_call, arithmetic_scale_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_256 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop
  simp only [emitted_call_255, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_257 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row
  simp only [emitted_call_256, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_258 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop.body
  simp only [emitted_call_257, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_259 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop
  simp only [emitted_call_258, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_260 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative
  simp only [emitted_call_100, emitted_call_259, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_261 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_b =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_b := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_b NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_b
  simp only [emitted_call_076, emitted_call_254, emitted_call_248, emitted_call_260, square_call, arithmetic_mul_nat_call, emitted_call_217, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Flux, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Moments, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes.mk]
  rfl

private theorem emitted_call_262 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop.body
  simp only [emitted_call_150, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer]

private theorem emitted_call_263 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop
  simp only [emitted_call_262, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer]

private theorem emitted_call_264 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial
  simp only [emitted_call_100, emitted_call_263, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer]

private theorem emitted_call_265 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_a =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_a := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_a NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_a
  simp only [emitted_call_076, emitted_call_264, emitted_call_248, emitted_call_260, square_call, arithmetic_mul_nat_call, emitted_call_217, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Flux, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Moments, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes.mk]
  rfl

private theorem emitted_call_266 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_beta =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_beta := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_beta NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_beta
  simp only [emitted_call_076, emitted_call_264, emitted_call_248, emitted_call_260, square_call, arithmetic_mul_nat_call, emitted_call_217, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Flux, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeStage.Moments, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Accumulated.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.BlockValues.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ModeData.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.ElementShapes.mk]
  rfl

private theorem emitted_call_267 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop.body
  simp only [arithmetic_divide_word_call, emitted_call_090, arithmetic_scale_call, emitted_call_091, emitted_call_115, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_268 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop
  simp only [emitted_call_267, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

private theorem emitted_call_269 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r
  simp only [emitted_call_100, emitted_call_268, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_270_COMPLETE"

private theorem emitted_call_270 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE_SCALE =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE_SCALE := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE_SCALE NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE_SCALE
  rfl

private theorem emitted_call_271 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.norm_denominator =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.norm_denominator := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.norm_denominator NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.norm_denominator
  simp only [natural_call, emitted_call_270, arithmetic_word_nat_call, emitted_call_092, arithmetic_shift_call, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure]
  rfl

private theorem emitted_call_272 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop.body
  simp only [emitted_call_112, natural_call, arithmetic_shift_call, emitted_call_124, emitted_call_125, arithmetic_mul_nat_call, arithmetic_word_nat_call, emitted_call_200, emitted_call_271, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_273 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop
  simp only [emitted_call_272, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_274 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart
  simp only [emitted_call_273, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.Chart.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_275 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_INTEGER_BITS =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_INTEGER_BITS := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_INTEGER_BITS NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_INTEGER_BITS
  rfl

private theorem emitted_call_276 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_FRACTIONAL_BITS =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_FRACTIONAL_BITS := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_FRACTIONAL_BITS NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.CHARGE_INPUT_FRACTIONAL_BITS
  rfl

private theorem emitted_call_277 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop.body
  simp only [emitted_call_192, emitted_call_105, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_278 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop
  simp only [emitted_call_277, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_279 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load
  simp only [emitted_call_278, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_280 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop.body
  simp only [emitted_call_279, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_281 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop
  simp only [emitted_call_280, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_282 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint
  simp only [emitted_call_281, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_283 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop.body
  simp only [emitted_call_192, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity]
  rfl

private theorem emitted_call_284 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop
  simp only [emitted_call_283, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity]

private theorem emitted_call_285 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate
  simp only [emitted_call_284, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity]

private theorem emitted_call_286 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop.body
  simp only [emitted_call_285, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

private theorem emitted_call_287 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop
  simp only [emitted_call_286, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_288 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual
  simp only [emitted_call_287, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_289 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop.body
  simp only [emitted_call_285, emitted_call_192, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseModeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseModeWords.mk]
  rfl

private theorem emitted_call_290 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop
  simp only [emitted_call_289, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseModeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseModeWords.mk]

private theorem emitted_call_291 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal
  simp only [emitted_call_290, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_292 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_node =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_node := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_node NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_node
  simp only [emitted_call_291, emitted_call_288, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

private theorem emitted_call_293 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop.body
  simp only [emitted_call_292, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

private theorem emitted_call_294 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop
  simp only [emitted_call_293, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_295 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes
  simp only [emitted_call_294, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_296 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop.body
  simp only [emitted_call_282, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_297 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop
  simp only [emitted_call_296, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_298 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode
  simp only [emitted_call_295, emitted_call_297, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

private theorem emitted_call_299 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop.body
  simp only [emitted_call_298, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_300_COMPLETE"

private theorem emitted_call_300 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop
  simp only [emitted_call_299, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_301 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes
  simp only [emitted_call_300, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]

private theorem emitted_call_302 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.positive_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.positive_word := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.positive_word NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.positive_word
  simp only [emitted_call_105, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity]
  rfl

private theorem emitted_call_303 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop.body
  simp only [emitted_call_302, emitted_call_192, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_304 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop
  simp only [emitted_call_303, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_305 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters
  simp only [emitted_call_304, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_306 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop.body
  simp only [emitted_call_193, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_307 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop
  simp only [emitted_call_306, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_308 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave
  simp only [emitted_call_307, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_309 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop.body =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop.body := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop.body
  simp only [emitted_call_308, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]
  rfl

private theorem emitted_call_310 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop
  simp only [emitted_call_309, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_311 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves
  simp only [emitted_call_310, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk]

private theorem emitted_call_312 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission
  simp only [emitted_call_311, emitted_call_305, emitted_call_302, emitted_call_192, emitted_call_105, emitted_call_301, emitted_call_276, emitted_call_275, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.words.PiecewiseCellWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.DualNodeWords.mk]
  rfl

private theorem emitted_call_313 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from
  rfl

private theorem emitted_call_314 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal
  simp only [emitted_call_313, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]

private theorem emitted_call_315 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.divided =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.divided := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.divided NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.divided
  simp only [arithmetic_word_nat_call, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_316 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product
  simp only [arithmetic_mul_nat_call, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_317 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add
  simp only [arithmetic_mul_nat_call, emitted_call_022, arithmetic_add_call, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_318 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square
  simp only [arithmetic_mul_nat_call, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_319 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal.call_once =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal.call_once := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal.call_once
  rfl

private theorem emitted_call_320 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalRadiusRefusal
  simp only [emitted_call_319, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Descriptor, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonfinite, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.Nonpositive, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.InputCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.ArithmeticInvariant, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ChargeRefusal.WorkCapacity, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure]

private theorem emitted_call_321 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration
  simp only [emitted_call_105, emitted_call_002, emitted_call_320, natural_call, arithmetic_shift_call, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration.closure]
  rfl

private theorem emitted_call_322 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT
  rfl

private theorem emitted_call_323 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT
  rfl

private theorem emitted_call_324 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.validate =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.validate NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate
  simp only [emitted_call_323, emitted_call_322, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]

private theorem emitted_call_325 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented
  simp only [emitted_call_324, natural_call, arithmetic_shift_call, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_326 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.NonZeroRegister.register =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.NonZeroRegister.register := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.NonZeroRegister.register NavierFreeSurfaceResponsePiecewiseChargeSource.reference.NonZeroRegister.register
  rfl

private theorem emitted_call_327 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.denominator =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.denominator := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.denominator NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.denominator
  rfl

private theorem emitted_call_328 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.numerator =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.numerator := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.numerator NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.impl.numerator
  rfl

private theorem emitted_call_329 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.denominator_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.denominator_zero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.denominator_zero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.denominator_zero
  simp only [emitted_call_327, emitted_call_326, emitted_call_021, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.mk]

#eval IO.println "PIECEWISE_MIXED_COMMON_BODY_330_COMPLETE"

private theorem emitted_call_330 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.original_ratio =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.original_ratio := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.original_ratio NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.original_ratio
  simp only [emitted_call_329, emitted_call_328, arithmetic_note_call, emitted_call_327, emitted_call_326, emitted_call_027, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.ExactChargeRatio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_331 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least
  simp only [arithmetic_mul_nat_call, emitted_call_035, emitted_call_314, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_332 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.zero := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.zero NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.zero
  simp only [emitted_call_021, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk]

private theorem emitted_call_333 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.sum_check =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.sum_check := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.sum_check NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.sum_check
  simp only [emitted_call_317, emitted_call_332, emitted_call_325, emitted_call_331, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

private theorem emitted_call_334 :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.root_check =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.root_check := by
  unfold NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.root_check NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.root_check
  simp only [emitted_call_332, emitted_call_325, emitted_call_318, emitted_call_331, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.subtract.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.scale.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.widen.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.small_register.closure, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusWordsV1.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.Ratio.mk, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Noncanonical, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Range, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonfiniteDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonpositiveDuration, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.ZeroDenominator, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.NonzeroForZero, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientRoot, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.InsufficientSum, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Proposal, NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Arithmetic]
  rfl

theorem TIME_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TIME =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TIME := emitted_call_014

theorem register_clone_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.reference.Register.Insts.CoreCloneClone.clone =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone := emitted_call_027

theorem time_square_coefficient_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient_loop := emitted_call_046

theorem time_square_coefficient_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_coefficient := emitted_call_049

theorem time_square_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square_loop := emitted_call_068

theorem square_coefficient_nonzero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_coefficient_nonzero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_coefficient_nonzero := emitted_call_070

theorem square_nonzero_loop0_loop0_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0_loop0 := emitted_call_072

theorem square_nonzero_loop0_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero_loop0 := emitted_call_074

theorem square_nonzero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_nonzero := emitted_call_075

theorem flux_zero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.flux_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.flux_zero := emitted_call_076

theorem SPACE_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE := emitted_call_077

theorem spatial_coefficient_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient_loop := emitted_call_079

theorem spatial_coefficient_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_coefficient := emitted_call_080

theorem spatial_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row_loop := emitted_call_082

theorem spatial_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.spatial_row := emitted_call_083

theorem square_spatial_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial_loop := emitted_call_085

theorem square_spatial_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_spatial := emitted_call_086

theorem square_time_coefficient_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient_loop := emitted_call_088

theorem square_time_coefficient_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_coefficient := emitted_call_089

theorem width_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.width =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.width := emitted_call_091

theorem ODD_SCALE_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.ODD_SCALE =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.ODD_SCALE := emitted_call_092

theorem square_time_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row_loop := emitted_call_094

theorem square_time_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_time_row := emitted_call_095

theorem square_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square_loop := emitted_call_097

theorem selection_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.selection =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.selection := emitted_call_099

theorem raw_zero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.raw_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.raw_zero := emitted_call_100

theorem field_word_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_word := emitted_call_101

theorem row_zero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.row_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.row_zero := emitted_call_102

theorem TEMPORAL_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TEMPORAL =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.TEMPORAL := emitted_call_113

theorem temporal_terms_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms_loop := emitted_call_118

theorem temporal_terms_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_terms := emitted_call_119

theorem temporal_node_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_node =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_node := emitted_call_120

theorem temporal_nodes_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes_loop := emitted_call_122

theorem temporal_nodes_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_nodes := emitted_call_123

theorem SHAPE_ODD_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_ODD =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_ODD := emitted_call_124

theorem SHAPE_SHIFT_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_SHIFT =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SHAPE_SHIFT := emitted_call_125

theorem temporal_scale_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale_loop := emitted_call_127

theorem temporal_scale_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal_scale := emitted_call_128

theorem temporal_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.temporal := emitted_call_129

theorem field_side_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side_loop := emitted_call_135

theorem field_side_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_side := emitted_call_136

theorem field_sides_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides_loop := emitted_call_138

theorem field_sides_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_sides := emitted_call_139

theorem BUBBLES_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.BUBBLES =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.BUBBLES := emitted_call_140

theorem field_bubble_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row_loop := emitted_call_142

theorem field_bubble_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_row := emitted_call_143

theorem field_bubble_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble_loop := emitted_call_145

theorem field_bubble_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_bubble := emitted_call_146

theorem field_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field_loop := emitted_call_148

theorem field_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.field := emitted_call_149

theorem integer_clone_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone := emitted_call_150

theorem primitive_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row_loop := emitted_call_155

theorem primitive_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_row := emitted_call_156

theorem primitive_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive_loop := emitted_call_158

theorem primitive_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.primitive := emitted_call_159

theorem top_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row_loop := emitted_call_161

theorem top_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_row := emitted_call_162

theorem top_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top_loop := emitted_call_164

theorem top_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.top := emitted_call_165

theorem tail_loop0_loop0_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0_loop0 := emitted_call_167

theorem tail_loop0_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0 =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail_loop0 := emitted_call_169

theorem tail_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.tail := emitted_call_170

theorem monomial_power_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power_loop := emitted_call_195

theorem monomial_power_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_power := emitted_call_196

theorem monomial_factors_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors_loop := emitted_call_198

theorem monomial_factors_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial_factors := emitted_call_199

theorem monomial_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.monomial := emitted_call_200

theorem restoring_numerator_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.restoring_numerator =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.restoring_numerator := emitted_call_201

theorem energy_weight_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.energy_weight =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.energy_weight := emitted_call_202

theorem mode_energy_weights_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights_loop := emitted_call_204

theorem mode_energy_weights_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_energy_weights := emitted_call_205

theorem weight_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.weight =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.weight := emitted_call_206

theorem mode_weights_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights_loop := emitted_call_208

theorem mode_weights_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_weights := emitted_call_209

theorem factor_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.factor =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.factor := emitted_call_210

theorem mode_factors_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors_loop := emitted_call_212

theorem mode_factors_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.mode_factors := emitted_call_213

theorem kinematic_polynomial_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial_loop := emitted_call_215

theorem kinematic_polynomial_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.kinematic_polynomial := emitted_call_216

theorem add_positive_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.add_positive =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.add_positive := emitted_call_217

theorem totals_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals_loop := emitted_call_219

theorem totals_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.totals := emitted_call_220

theorem vector_load_terms_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms_loop := emitted_call_222

theorem vector_load_terms_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load_terms := emitted_call_223

theorem load_scale_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale_loop := emitted_call_225

theorem load_scale_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load_scale := emitted_call_226

theorem load_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.load =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.load := emitted_call_227

theorem vector_load_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.vector_load := emitted_call_228

theorem height_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.height =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.height := emitted_call_229

theorem promote_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row_loop := emitted_call_231

theorem promote_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_row := emitted_call_232

theorem promote_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote_loop := emitted_call_234

theorem promote_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.promote := emitted_call_235

theorem endpoint_coefficient_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient_loop := emitted_call_237

theorem endpoint_coefficient_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_coefficient := emitted_call_238

theorem endpoint_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint_loop := emitted_call_240

theorem endpoint_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.endpoint := emitted_call_241

theorem charge_endpoint_energy_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_endpoint_energy =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_endpoint_energy := emitted_call_242

theorem add_flux_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row_loop := emitted_call_244

theorem add_flux_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_row := emitted_call_245

theorem add_flux_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux_loop := emitted_call_247

theorem add_flux_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.add_flux := emitted_call_248

theorem theta_derivative_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row_loop := emitted_call_250

theorem theta_derivative_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_row := emitted_call_251

theorem theta_derivative_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative_loop := emitted_call_253

theorem theta_derivative_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.theta_derivative := emitted_call_254

theorem derivative_row_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row_loop := emitted_call_256

theorem derivative_row_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_row := emitted_call_257

theorem derivative_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative_loop := emitted_call_259

theorem derivative_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.derivative := emitted_call_260

theorem charge_transverse_b_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_b =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_b := emitted_call_261

theorem surface_polynomial_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial_loop := emitted_call_263

theorem surface_polynomial_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.surface_polynomial := emitted_call_264

theorem charge_transverse_a_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_a =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_transverse_a := emitted_call_265

theorem charge_beta_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_beta =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.charge_beta := emitted_call_266

theorem times_one_minus_r_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r_loop := emitted_call_268

theorem times_one_minus_r_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.times_one_minus_r := emitted_call_269

theorem SPACE_SCALE_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE_SCALE =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.SPACE_SCALE := emitted_call_270

theorem norm_denominator_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.norm_denominator =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.polynomial.norm_denominator := emitted_call_271

theorem chart_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart_loop := emitted_call_273

theorem chart_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.chart := emitted_call_274

theorem admission_load_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load_loop := emitted_call_278

theorem admission_load_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_load := emitted_call_279

theorem admission_endpoint_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint_loop := emitted_call_281

theorem admission_endpoint_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_endpoint := emitted_call_282

theorem admission_coordinate_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate_loop := emitted_call_284

theorem admission_coordinate_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_coordinate := emitted_call_285

theorem admission_dual_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual_loop := emitted_call_287

theorem admission_dual_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_dual := emitted_call_288

theorem admission_primal_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal_loop := emitted_call_290

theorem admission_primal_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_primal := emitted_call_291

theorem admission_node_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_node =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_node := emitted_call_292

theorem admission_nodes_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes_loop := emitted_call_294

theorem admission_nodes_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_nodes := emitted_call_295

theorem admission_mode_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode_loop := emitted_call_297

theorem admission_mode_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_mode := emitted_call_298

theorem admission_modes_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes_loop := emitted_call_300

theorem admission_modes_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_modes := emitted_call_301

theorem positive_word_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.positive_word =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.positive_word := emitted_call_302

theorem admission_parameters_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop := emitted_call_304

theorem admission_parameters_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_parameters := emitted_call_305

theorem admission_wave_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave_loop := emitted_call_307

theorem admission_wave_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_wave := emitted_call_308

theorem admission_waves_loop_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves_loop := emitted_call_310

theorem admission_waves_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission_waves := emitted_call_311

theorem admission_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.kernel.admission := emitted_call_312

theorem radius_divided_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.divided =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.divided := emitted_call_315

theorem radius_product_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product := emitted_call_316

theorem radius_add_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add := emitted_call_317

theorem radius_square_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square := emitted_call_318

theorem radius_duration_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.duration := emitted_call_321

theorem radius_validate_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.validate =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate := emitted_call_324

theorem radius_represented_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented := emitted_call_325

theorem radius_denominator_zero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.denominator_zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.denominator_zero := emitted_call_329

theorem radius_original_ratio_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.original_ratio =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.original_ratio := emitted_call_330

theorem radius_at_least_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least := emitted_call_331

theorem radius_zero_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.zero =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.zero := emitted_call_332

theorem radius_sum_check_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.sum_check =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.sum_check := emitted_call_333

theorem radius_root_check_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.root_check =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.root_check := emitted_call_334

theorem arithmetic_natural_call :
    @NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural =
      @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural := natural_call

theorem natural_successful (N : Usize) (ctx : Context) (word : U64)
    (value : Register N) (next : Context)
    (actual : NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural N ctx word =
      ok (.Ok value,next)) : natDenote value=word.val := by
  rw [natural_call] at actual
  exact ArithmeticFacts.verified.natural N ctx word value next actual

theorem time_square_successful (ctx : Context) (input : TimeValues)
    (output : Register 160#usize) (next : Context)
    (actual : NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.time_square ctx input =
      ok (.Ok output,next)) :
    (natDenote output : ℚ)=ChartMoments.timeSquare (timeRational input) := by
  rw [time_square_call] at actual
  exact MomentResults.time_square_successful ctx input output next actual

theorem square_successful (ctx : Context) (input : Flux) (element : Usize)
    (inside : element.val<9) (output : Register 160#usize) (next : Context)
    (actual : NavierFreeSurfaceResponsePiecewiseMixedChargeSource.free_surface.response.piecewise_flow.charge.polynomial.square ctx input element =
      ok (.Ok output,next)) :
    (natDenote output : ℚ)=(ChartMoments.widthWord ⟨element.val,inside⟩ : ℚ)*
      ChartMoments.nativeSquare (tensorRational input) := by
  rw [square_call] at actual
  exact MomentResults.square_successful ctx input element inside output next actual


end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls.natural_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls.natural_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls.time_square_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls.time_square_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls.square_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls.square_successful
