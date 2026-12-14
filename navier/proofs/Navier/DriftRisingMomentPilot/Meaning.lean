import Navier.DriftRisingMomentPilot.Funs
import Navier.DriftBaseWindowPilot.Meaning
import Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls

/-! The successful-call contract of the emitted rising-ramp moment evaluator. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.DriftRisingMomentPilot

open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.rising
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
open Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning (natDenote)
open Navier.DriftBaseWindowPilot (stressWord stressValue durationValue densityValue momentValue)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem same_0_0 : @NavierDriftRisingMomentPilot.reference.Register.from_limbs =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.from_limbs := by
  unfold NavierDriftRisingMomentPilot.reference.Register.from_limbs NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.from_limbs
  rfl

private theorem same_0_1 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.natural =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.natural := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.natural NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.natural
  simp only [same_0_0]

private theorem same_0_2 : @NavierDriftRisingMomentPilot.core.result.Result.map_err =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err := by
  rfl

private theorem same_0_3 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem same_0_4 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [same_0_3]

private theorem same_0_5 : @NavierDriftRisingMomentPilot.core.option.Option.ok_or =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.core.option.Option.ok_or := by
  rfl

private theorem same_0_6 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge
  simp only [same_0_5]
  rfl

private theorem same_0_7 : @NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop.body := by
  unfold NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop.body
  rfl

private theorem same_0_8 : @NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop := by
  unfold NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit_loop
  simp only [same_0_7]

private theorem same_0_9 : @NavierDriftRisingMomentPilot.reference.Register.highest_bit =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit := by
  unfold NavierDriftRisingMomentPilot.reference.Register.highest_bit NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.highest_bit
  simp only [same_0_8]

private theorem same_0_10 : @NavierDriftRisingMomentPilot.reference.BitPosition.impl.limb =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.limb := by
  unfold NavierDriftRisingMomentPilot.reference.BitPosition.impl.limb NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.limb
  rfl

private theorem same_0_11 : @NavierDriftRisingMomentPilot.reference.BitPosition.impl.bit =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.bit := by
  unfold NavierDriftRisingMomentPilot.reference.BitPosition.impl.bit NavierFreeSurfaceResponsePiecewiseChargeSource.reference.BitPosition.impl.bit
  rfl

private theorem same_0_12 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note
  simp only [same_0_6, same_0_9, same_0_10, same_0_11]
  rfl

private theorem natural_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural
  simp only [same_0_1, same_0_2, same_0_4, same_0_12]
  rfl

private theorem same_0_14 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT
  rfl

private theorem same_0_15 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT
  rfl

private theorem same_0_16 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.validate =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.validate NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate
  simp only [same_0_14, same_0_15]

private theorem same_0_17 : @NavierDriftRisingMomentPilot.reference.Register.shifted_limb =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.shifted_limb := by
  unfold NavierDriftRisingMomentPilot.reference.Register.shifted_limb NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.shifted_limb
  rfl

private theorem same_0_18 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body
  simp only [same_0_17]

private theorem same_0_19 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0
  simp only [same_0_18]

private theorem same_0_20 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body
  simp only [same_0_17]

private theorem same_0_21 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1
  simp only [same_0_20]

private theorem same_0_22 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift
  simp only [same_0_9, same_0_19, same_0_0, same_0_12, same_0_10, same_0_11, same_0_21]
  rfl

private theorem same_0_23 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from
  rfl

private theorem same_0_24 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal
  simp only [same_0_23]

private theorem represented_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.represented =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.represented NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented
  simp only [same_0_16, natural_eq, same_0_22, same_0_24]
  rfl

private theorem same_0_26 : @NavierDriftRisingMomentPilot.reference.Register.impl.limbs =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.impl.limbs := by
  unfold NavierDriftRisingMomentPilot.reference.Register.impl.limbs NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.impl.limbs
  rfl

private theorem same_0_27 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0.body
  simp only [same_0_26]

private theorem same_0_28 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop0
  simp only [same_0_27]

private theorem same_0_29 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1.body
  simp only [same_0_26]

private theorem same_0_30 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop1
  simp only [same_0_29]

private theorem same_0_31 : @NavierDriftRisingMomentPilot.reference.Register.ZERO =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO := by
  unfold NavierDriftRisingMomentPilot.reference.Register.ZERO NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO
  rfl

private theorem same_0_32 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body
  simp only [same_0_26]

private theorem same_0_33 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2_loop0
  simp only [same_0_32]

private theorem same_0_34 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2.body
  simp only [same_0_33]

private theorem same_0_35 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop2
  simp only [same_0_34]

private theorem same_0_36 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3.body
  simp only [same_0_0]

private theorem same_0_37 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3 =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3 NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply_loop3
  simp only [same_0_36]

private theorem same_0_38 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.multiply NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply
  simp only [same_0_28, same_0_30, same_0_31, same_0_35, same_0_37]

private theorem same_0_39 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem same_0_40 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [same_0_39]

/-- The emitted natural product uses the same checked arithmetic provider. -/
theorem mul_nat_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat
  simp only [same_0_38, same_0_2, same_0_40, same_0_6, same_0_12]
  rfl

/-- The emitted ratio product shares the checked ratio arithmetic provider. -/
theorem product_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.product =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.product NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product
  simp only [mul_nat_eq, same_0_24]
  rfl

/-- The emitted ratio square shares the checked ratio arithmetic provider. -/
theorem square_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.square =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.square NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square
  simp only [mul_nat_eq, same_0_24]
  rfl

private theorem same_0_44 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.compare_loop.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.compare_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop.body
  simp only [same_0_26]

private theorem same_0_45 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.compare_loop =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.compare_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare_loop
  simp only [same_0_44]

private theorem same_0_46 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.compare =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.compare NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare
  simp only [same_0_45]

/-- The emitted ratio comparison shares the checked ratio arithmetic provider. -/
theorem at_least_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.at_least =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.at_least NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least
  simp only [mul_nat_eq, same_0_46, same_0_24]
  rfl

private theorem same_0_48 : @NavierDriftRisingMomentPilot.reference.Register.mul_word_loop.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop.body := by
  unfold NavierDriftRisingMomentPilot.reference.Register.mul_word_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop.body
  rfl

private theorem same_0_49 : @NavierDriftRisingMomentPilot.reference.Register.mul_word_loop =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop := by
  unfold NavierDriftRisingMomentPilot.reference.Register.mul_word_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word_loop
  simp only [same_0_48]

private theorem same_0_50 : @NavierDriftRisingMomentPilot.reference.Register.mul_word =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word := by
  unfold NavierDriftRisingMomentPilot.reference.Register.mul_word NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.mul_word
  simp only [same_0_49]

private theorem same_0_51 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.mul_word =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.mul_word := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.mul_word NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.mul_word
  simp only [same_0_50]

private theorem same_0_52 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem same_0_53 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [same_0_52]

/-- The emitted natural word multiply uses the same checked arithmetic provider. -/
theorem word_nat_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.word_nat
  simp only [same_0_51, same_0_2, same_0_53, same_0_12]
  rfl

private theorem same_1_0 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body
  rfl

private theorem same_1_1 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop
  simp only [same_1_0]

private theorem same_1_2 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts
  simp only [same_1_1]

private theorem same_1_3 : @NavierDriftRisingMomentPilot.core.result.Result.map_err =
    @NavierFreeSurfaceResponsePiecewisePortSource.core.result.Result.map_err := by
  rfl

private theorem same_1_4 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once
  rfl

private theorem same_1_5 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal
  simp only [same_1_4]

private theorem same_1_6 : @NavierDriftRisingMomentPilot.reference.Register.from_limbs =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.from_limbs := by
  unfold NavierDriftRisingMomentPilot.reference.Register.from_limbs NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.from_limbs
  rfl

private theorem same_1_7 : @NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.natural =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.residual.arithmetic.natural := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.residual.arithmetic.natural NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.residual.arithmetic.natural
  simp only [same_1_6]

private theorem same_1_8 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem same_1_9 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [same_1_8]

private theorem same_1_10 : @NavierDriftRisingMomentPilot.core.option.Option.ok_or =
    @NavierFreeSurfaceResponsePiecewisePortSource.core.option.Option.ok_or := by
  rfl

private theorem same_1_11 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge
  simp only [same_1_10]
  rfl

private theorem same_1_12 : @NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop.body =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.highest_bit_loop.body := by
  unfold NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop.body NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.highest_bit_loop.body
  rfl

private theorem same_1_13 : @NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.highest_bit_loop := by
  unfold NavierDriftRisingMomentPilot.reference.Register.highest_bit_loop NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.highest_bit_loop
  simp only [same_1_12]

private theorem same_1_14 : @NavierDriftRisingMomentPilot.reference.Register.highest_bit =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.highest_bit := by
  unfold NavierDriftRisingMomentPilot.reference.Register.highest_bit NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.highest_bit
  simp only [same_1_13]

private theorem same_1_15 : @NavierDriftRisingMomentPilot.reference.BitPosition.impl.limb =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.BitPosition.impl.limb := by
  unfold NavierDriftRisingMomentPilot.reference.BitPosition.impl.limb NavierFreeSurfaceResponsePiecewisePortSource.reference.BitPosition.impl.limb
  rfl

private theorem same_1_16 : @NavierDriftRisingMomentPilot.reference.BitPosition.impl.bit =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.BitPosition.impl.bit := by
  unfold NavierDriftRisingMomentPilot.reference.BitPosition.impl.bit NavierFreeSurfaceResponsePiecewisePortSource.reference.BitPosition.impl.bit
  rfl

private theorem same_1_17 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note
  simp only [same_1_11, same_1_14, same_1_15, same_1_16]
  rfl

private theorem same_1_18 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural
  simp only [same_1_7, same_1_3, same_1_9, same_1_17]
  rfl

private theorem same_1_19 : @NavierDriftRisingMomentPilot.reference.Register.shifted_limb =
    @NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.shifted_limb := by
  unfold NavierDriftRisingMomentPilot.reference.Register.shifted_limb NavierFreeSurfaceResponsePiecewisePortSource.reference.Register.shifted_limb
  rfl

private theorem same_1_20 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body
  simp only [same_1_19]

private theorem same_1_21 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0
  simp only [same_1_20]

private theorem same_1_22 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body
  simp only [same_1_19]

private theorem same_1_23 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1
  simp only [same_1_22]

private theorem same_1_24 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift
  simp only [same_1_14, same_1_21, same_1_6, same_1_17, same_1_15, same_1_16, same_1_23]
  rfl

private theorem same_1_25 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from
  rfl

private theorem same_1_26 : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal
  simp only [same_1_25]

private theorem parameter_eq : @NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter := by
  unfold NavierDriftRisingMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter
  simp only [same_1_2, same_1_3, same_1_5, same_1_18, same_1_24, same_1_26]
  rfl

private abbrev wordValue := Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.wordRational
private abbrev exponent := Navier.SourceProofs.Word.exponent

/-- Successful positive input admission returns the exact original physical word. -/
theorem positive_parameter_successful (ctx : arithmetic.Context) (word : U64)
    (role : RisingRampWord) (output : Ratio) (next : arithmetic.Context)
    (actual : positive_parameter ctx word role = ok (.Ok output, next)) :
    exponent word < 2047 ∧ 0 < wordValue word ∧
      PositiveDenominator output ∧ ratioValue output = wordValue word := by
  unfold positive_parameter at actual
  obtain ⟨⟨returned, after⟩, called, tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases returned with
  | Err refusal => cases refusal <;> simp at tail
  | Ok value =>
    have same := Result.ok.inj tail
    cases same
    rw [parameter_eq] at called
    exact Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls.parameter_successful
      ctx word output next called

/-- Both original IEEE binary64 encodings of zero are accepted as stresses. -/
abbrev SignedZero (word : U64) : Prop := word = 0#u64 ∨ word = 9223372036854775808#u64

private def zeroWordTest (word : U64) : Result Bool :=
  match word with
  | 0#uscalar => ok true
  | 9223372036854775808#uscalar => ok true
  | _ => ok false

private theorem signed_zero_test (word : U64) :
    zeroWordTest word = ok (decide (SignedZero word)) := by
  unfold zeroWordTest
  split
  next => rfl
  next => rfl
  next _ notZero notNegZero =>
    apply congrArg ok
    symm
    apply decide_eq_false
    exact not_or_intro notZero notNegZero

/-- Both signed-zero inputs decode to the exact zero stress. -/
theorem signed_zero_value (word : U64) (zero : SignedZero word) :
    exponent word < 2047 ∧ wordValue word = 0 := by
  have decodeZero : Navier.Semantics.BinaryEncoding.decode .binary64 0 = some 0 := rfl
  rcases zero with rfl | rfl
  · refine ⟨by decide, ?_⟩
    change (match Navier.Semantics.BinaryEncoding.decode .binary64 0 with
      | none => (0 : ℚ)
      | some n => (n : ℚ) / 2 ^ 1074) = 0
    rw [decodeZero]
    exact zero_div _
  · refine ⟨by decide, ?_⟩
    change (match Navier.Semantics.BinaryEncoding.decode .binary64 0 with
      | none => (0 : ℚ)
      | some n => -(n : ℚ) / 2 ^ 1074) = 0
    rw [decodeZero]
    simp

/-- The checked zero-start stress has one of the two signed-zero words. -/
theorem initial_stress_successful (ctx : arithmetic.Context) (word : U64)
    (value : Unit) (next : arithmetic.Context)
    (actual : initial_stress ctx word = ok (.Ok value, next)) : SignedZero word := by
  change (do
    let zero ← zeroWordTest word
    if zero then ok (core.result.Result.Ok (), ctx) else
      let (returned, after) ← positive_parameter ctx word .StressAtStart
      let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
      match branch with
      | .Continue _ => ok (core.result.Result.Err RisingMomentRefusal.NonzeroInitialStress, after)
      | .Break residual =>
        let failed ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame RisingMomentRefusal) residual
        ok (failed, after)) = ok (.Ok value, next) at actual
  rw [signed_zero_test, bind_tc_ok] at actual
  by_cases zero : SignedZero word
  · exact zero
  · rw [decide_eq_false zero, if_neg Bool.false_ne_true] at actual
    obtain ⟨⟨returned, after⟩, _, tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Ok value => simp [core.result.Result.Insts.CoreOpsTry.branch] at tail
    | Err cause =>
      rw [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
      dsimp only at tail
      exact False.elim (converted_error_impossible _ _ _ _ _ tail)

private def terminalZeroPath (ctx : arithmetic.Context) :
    Result (core.result.Result Ratio RisingMomentRefusal × arithmetic.Context) := do
  let (r, afterZero) ← arithmetic.Context.natural 160#usize ctx 0#u64
  let branch ← core.result.Result.Insts.CoreOpsTry.branch r
  match branch with
  | .Continue numerator =>
    let (s, afterOne) ← arithmetic.Context.natural 160#usize afterZero 1#u64
    let branch ← core.result.Result.Insts.CoreOpsTry.branch s
    match branch with
    | .Continue denominator => ok (.Ok ⟨numerator, denominator⟩, afterOne)
    | .Break residual =>
      let failed ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Ratio RisingMomentRefusal.Insts.CoreConvertFromChargeRefusal residual
      ok (failed, afterOne)
  | .Break residual =>
    let failed ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Ratio RisingMomentRefusal.Insts.CoreConvertFromChargeRefusal residual
    ok (failed, afterZero)

/-- Terminal stress admission returns the exact nonnegative original stress. -/
theorem terminal_stress_successful (ctx : arithmetic.Context) (word : U64)
    (output : Ratio) (next : arithmetic.Context)
    (actual : terminal_stress ctx word = ok (.Ok output, next)) :
    exponent word < 2047 ∧ 0 ≤ wordValue word ∧
      PositiveDenominator output ∧ ratioValue output = wordValue word := by
  change (do
    let zero ← zeroWordTest word
    if zero then terminalZeroPath ctx else positive_parameter ctx word .StressAtEnd) =
      ok (.Ok output, next) at actual
  rw [signed_zero_test, bind_tc_ok] at actual
  by_cases zero : SignedZero word
  · rw [decide_eq_true zero, if_pos rfl, terminalZeroPath] at actual
    radius_context_step numerator afterZero zeroCall tail at actual
    radius_context_step denominator afterOne oneCall tail at tail
    have same : (⟨numerator, denominator⟩ : Ratio) = output :=
      core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
    subst output
    rw [natural_eq] at zeroCall oneCall
    have zeroVal := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.natural_successful
      160#usize ctx 0#u64 numerator afterZero zeroCall
    have oneVal := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.natural_successful
      160#usize afterZero 1#u64 denominator afterOne oneCall
    have wordData := signed_zero_value word zero
    refine ⟨wordData.1, by rw [wordData.2], ?_, ?_⟩
    · unfold PositiveDenominator
      rw [oneVal]
      decide
    · rw [ratioValue, zeroVal, oneVal, wordData.2]
      exact zero_div _
  · rw [decide_eq_false zero, if_neg Bool.false_ne_true] at actual
    have data := positive_parameter_successful ctx word .StressAtEnd output next actual
    exact ⟨data.1, data.2.1.le, data.2.2⟩

/-- The emitted stress lookup reads the original word at the selected endpoint. -/
theorem stress_read (window :
    NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.affine.AffineBaseStressWords)
    (i : Usize) (j : Fin 2) (same : i.val = j.val) :
    Array.index_usize window.stress i = ok (stressWord window j) := by
  have inside : i.val < window.stress.length := by
    change i.val < window.stress.val.length
    rw [window.stress.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec window.stress i inside)
  refine called.trans (congrArg ok ?_)
  unfold stressWord
  rw [value]
  congr

/-- Successful proposed-bound admission checks canonicality and exact dyadic value. -/
theorem decode_successful (ctx : arithmetic.Context) (s : U64) (e : I32)
    (output : Ratio) (next : arithmetic.Context)
    (actual : decode_word ctx s e = ok (.Ok output, next)) :
    Canonical ⟨s, e⟩ ∧ PositiveDenominator output ∧ ratioValue output = radiusValue ⟨s, e⟩ := by
  rw [decode_word, represented_eq] at actual
  exact represented_successful ctx ⟨s, e⟩ output next actual

private theorem doubled_successful (ctx : arithmetic.Context) (bound : Ratio)
    (numerator : NavierArithmeticSource.reference.Register 160#usize) (next : arithmetic.Context)
    (actual : arithmetic.Context.word_nat ctx bound.numerator 2#u64 = ok (.Ok numerator, next)) :
    ratioValue { bound with numerator } = 2 * ratioValue bound := by
  rw [word_nat_eq] at actual
  have exactWord := Navier.FreeSurfaceResponsePiecewiseChargeSource.ArithmeticFacts.word_nat_successful
    ctx bound.numerator numerator 2#u64 next actual
  simp only [ratioValue, exactWord, Nat.cast_mul]
  change (natDenote bound.numerator : ℚ) * 2 / (natDenote bound.denominator : ℚ) =
    2 * ((natDenote bound.numerator : ℚ) / (natDenote bound.denominator : ℚ))
  rw [mul_comm (natDenote bound.numerator : ℚ) 2, mul_div_assoc]

def depthValue (ramp : RisingRampWords) : ℚ := wordValue ramp.depth
def viscosityValue (ramp : RisingRampWords) : ℚ := wordValue ramp.dynamic_viscosity
def survivingValue (word : SurvivingUpperWords) : ℚ := radiusValue ⟨word.significand, word.exponent⟩

/-- Valid original input words and exact inequalities for the returned tuple. -/
structure RisingMeaning (ramp : RisingRampWords) (surviving : SurvivingUpperWords)
    (moment : MomentUpperWords) : Prop where
  duration_finite : exponent ramp.stress_window.duration < 2047
  density_finite : exponent ramp.stress_window.density < 2047
  first_zero : SignedZero (stressWord ramp.stress_window 0)
  first_value : stressValue ramp.stress_window 0 = 0
  last_finite : exponent (stressWord ramp.stress_window 1) < 2047
  depth_finite : exponent ramp.depth < 2047
  viscosity_finite : exponent ramp.dynamic_viscosity < 2047
  duration_pos : 0 < durationValue ramp.stress_window
  density_pos : 0 < densityValue ramp.stress_window
  last_nonneg : 0 ≤ stressValue ramp.stress_window 1
  depth_pos : 0 < depthValue ramp
  viscosity_pos : 0 < viscosityValue ramp
  surviving_canonical : Canonical ⟨surviving.significand, surviving.exponent⟩
  moment_canonical : Canonical ⟨moment.significand, moment.exponent⟩
  surviving_le : stressValue ramp.stress_window 1 * depthValue ramp ^ 2 ≤
    viscosityValue ramp * survivingValue surviving
  moment_le : survivingValue surviving ^ 2 ≤ 2 * momentValue moment

/-- The actual emitted success retains every original word and proves both exact rows. -/
theorem evaluate_rising_moment_successful (ramp : RisingRampWords) (surviving : SurvivingUpperWords)
    (moment : MomentUpperWords) (out : RisingMomentAssessment)
    (actual : evaluate_rising_moment ramp surviving moment = ok (.Ok out)) :
    out = ⟨ramp, surviving, moment⟩ ∧ RisingMeaning ramp surviving moment := by
  unfold evaluate_rising_moment at actual
  obtain ⟨ctx, _, tail⟩ := bind_success _ _ _ actual
  radius_context_result_step duration ctx₁ durationCall tail at tail
  radius_context_result_step density ctx₂ densityCall tail at tail
  rw [stress_read ramp.stress_window 0#usize 0 rfl, bind_tc_ok] at tail
  radius_context_result_step first ctx₃ firstCall tail at tail
  rw [stress_read ramp.stress_window 1#usize 1 rfl, bind_tc_ok] at tail
  radius_context_result_step last ctx₄ lastCall tail at tail
  radius_context_result_step depth ctx₅ depthCall tail at tail
  radius_context_result_step viscosity ctx₆ viscosityCall tail at tail
  obtain ⟨⟨decoded, ctx₇⟩, survivingCall, tail⟩ := bind_success _ _ _ tail
  simp only [uncurry_apply_pair] at tail
  cases decoded with
  | Err error => simp at tail
  | Ok upper =>
    radius_context_result_step depthSquared ctx₈ depthSquaredCall tail at tail
    radius_context_result_step target ctx₉ targetCall tail at tail
    radius_context_result_step limit ctx₁₀ limitCall tail at tail
    radius_context_result_step enough ctx₁₁ survivingCmp tail at tail
    cases enough with
    | false => simp at tail
    | true =>
      simp only [↓reduceIte] at tail
      obtain ⟨⟨decoded, ctx₁₂⟩, momentCall, tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases decoded with
      | Err error => simp at tail
      | Ok bound =>
        radius_context_result_step upperSquared ctx₁₃ upperSquaredCall tail at tail
        radius_context_result_step numerator ctx₁₄ doubledCall tail at tail
        radius_context_result_step admitted ctx₁₅ momentCmp tail at tail
        cases admitted with
        | false => simp at tail
        | true =>
          have returned : (⟨ramp, surviving, moment⟩ : RisingMomentAssessment) = out :=
            core.result.Result.Ok.inj (Result.ok.inj tail)
          have durationData := positive_parameter_successful ctx _ .Duration duration ctx₁ durationCall
          have densityData := positive_parameter_successful ctx₁ _ .Density density ctx₂ densityCall
          have firstData := initial_stress_successful ctx₂ _ first ctx₃ firstCall
          have lastData := terminal_stress_successful ctx₃ _ last ctx₄ lastCall
          have depthData := positive_parameter_successful ctx₄ _ .Depth depth ctx₅ depthCall
          have viscosityData := positive_parameter_successful ctx₅ _ .DynamicViscosity viscosity ctx₆ viscosityCall
          have survivingData := decode_successful ctx₆ _ _ upper ctx₇ survivingCall
          have momentData := decode_successful ctx₁₁ _ _ bound ctx₁₂ momentCall
          rw [square_eq] at depthSquaredCall upperSquaredCall
          rw [product_eq] at targetCall limitCall
          rw [at_least_eq] at survivingCmp momentCmp
          have depthSquaredData := square_successful ctx₇ depth depthSquared depthData.2.2.1 ctx₈ depthSquaredCall
          have targetData := product_successful ctx₈ last depthSquared target lastData.2.2.1 depthSquaredData.1 ctx₉ targetCall
          have limitData := product_successful ctx₉ viscosity upper limit viscosityData.2.2.1 survivingData.2.1 ctx₁₀ limitCall
          have upperSquaredData := square_successful ctx₁₂ upper upperSquared survivingData.2.1 ctx₁₃ upperSquaredCall
          have survivingChecked := at_least_successful ctx₁₀ limit target limitData.1 targetData.1 ctx₁₁ survivingCmp
          have momentChecked := at_least_successful ctx₁₄ { bound with numerator } upperSquared
            momentData.2.1 upperSquaredData.1 ctx₁₅ momentCmp
          rw [targetData.2, limitData.2, lastData.2.2.2, depthSquaredData.2, depthData.2.2.2,
            viscosityData.2.2.2, survivingData.2.2] at survivingChecked
          rw [upperSquaredData.2, doubled_successful ctx₁₃ bound numerator ctx₁₄ doubledCall,
            survivingData.2.2, momentData.2.2] at momentChecked
          exact ⟨returned.symm, ⟨durationData.1, densityData.1, firstData, (signed_zero_value _ firstData).2,
            lastData.1, depthData.1, viscosityData.1, durationData.2.1, densityData.2.1,
            lastData.2.1, depthData.2.1, viscosityData.2.1, survivingData.1, momentData.1,
            survivingChecked, momentChecked⟩⟩

end

end Navier.DriftRisingMomentPilot

/-- info: 'Navier.DriftRisingMomentPilot.evaluate_rising_moment_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftRisingMomentPilot.evaluate_rising_moment_successful
