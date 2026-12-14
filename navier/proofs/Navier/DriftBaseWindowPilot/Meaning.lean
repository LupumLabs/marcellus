import Navier.DriftBaseWindowPilot.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
import Navier.Semantics.DriftDepthMonotoneNative
import Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls
import Navier.DriftMomentPilot.Meaning
import Navier.Semantics.DriftAffineFlux

/-! The exact original-word affine base-window assessment. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.DriftBaseWindowPilot

open NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge
open NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
open NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.affine
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem charge_eq : arithmetic.Context.charge =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge := by
  funext ctx limbs
  rfl

private theorem note_eq : @arithmetic.Context.note =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.note := by
  funext N ctx word
  rfl

private theorem natural_eq : arithmetic.Context.natural =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural := by
  funext N ctx word
  rfl

private theorem shift_eq : @arithmetic.Context.shift =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift := by
  funext N ctx word power
  rfl

private theorem register_zero_eq : NavierDriftBaseWindowPilot.reference.Register.ZERO =
    NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO := by
  funext N
  rw [NavierDriftBaseWindowPilot.reference.Register.ZERO,
    NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO]

private theorem multiply_eq : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply := by
  funext L R O x y
  simp only [NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply, register_zero_eq]
  rfl

private theorem compare_eq : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.compare := by
  funext N x y
  rfl

private theorem radius_from_eq : radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal := by
  rfl

private theorem mul_nat_eq : @arithmetic.Context.mul_nat =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat := by
  funext L R O ctx x y
  simp only [arithmetic.Context.mul_nat,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat,
    charge_eq, note_eq, multiply_eq]
  rfl

private theorem validate_eq : radius.validate =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate := by
  funext word
  simp only [radius.validate,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.validate,
    radius.RADIUS_MIN_EXPONENT, radius.RADIUS_MAX_EXPONENT,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT]

private theorem represented_eq : radius.kernel.represented =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented := by
  funext ctx word
  simp only [radius.kernel.represented,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.represented,
    validate_eq, natural_eq, shift_eq]
  rfl

private theorem square_eq : radius.kernel.square =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square :=
  by funext ctx x; simp only [radius.kernel.square,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.square,
    mul_nat_eq]; rfl

private theorem product_eq : radius.kernel.product =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product :=
  by funext ctx x y; simp only [radius.kernel.product,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.product,
    mul_nat_eq]; rfl

private theorem at_least_eq : radius.kernel.at_least =
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least :=
  by funext ctx x y; simp only [radius.kernel.at_least,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.at_least,
    mul_nat_eq, compare_eq]; rfl

private theorem decode_successful (ctx : arithmetic.Context) (s : U64) (e : I32)
    (output : Ratio) (next : arithmetic.Context)
    (actual : decode_word ctx s e = ok (.Ok output, next)) :
    Canonical ⟨s, e⟩ ∧ PositiveDenominator output ∧ ratioValue output = radiusValue ⟨s, e⟩ := by
  rw [decode_word, represented_eq] at actual
  exact represented_successful ctx ⟨s, e⟩ output next actual


set_option linter.unusedSimpArgs false

private theorem natural_port_eq : @arithmetic.Context.natural =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural :=
  natural_eq.trans Navier.FreeSurfaceResponsePiecewisePortSource.CommonCalls.natural_call.symm

private theorem shift_port_eq : @arithmetic.Context.shift =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift :=
  shift_eq.trans Navier.FreeSurfaceResponsePiecewisePortSource.CommonCalls.shift_call.symm

private theorem cf_0_0 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop.body
  rfl

private theorem cf_0_1 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts_loop
  simp only [cf_0_0]

private theorem cf_0_2 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.parts NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.arithmetic.parts
  simp only [cf_0_1]

private theorem cf_0_3 : @NavierDriftBaseWindowPilot.core.result.Result.map_err =
    @NavierFreeSurfaceResponsePiecewisePortSource.core.result.Result.map_err := by
  rfl

private theorem cf_0_4 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal.call_once
  rfl

private theorem cf_0_5 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter.closure.Insts.CoreOpsFunctionFnOnceTupleChargeRefusalPortRefusal
  simp only [cf_0_4]

private theorem cf_0_6 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal.from
  rfl

private theorem cf_0_7 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.PortRefusal.Insts.CoreConvertFromChargeRefusal
  simp only [cf_0_6]

private theorem parameter_eq : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter =
    @NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter NavierFreeSurfaceResponsePiecewisePortSource.free_surface.response.piecewise_flow.charge.radius.kernel.port.parameter
  simp only [cf_0_2, cf_0_3, cf_0_5, natural_port_eq, shift_port_eq, cf_0_7]
  rfl

private theorem cf_1_0 : @NavierDriftBaseWindowPilot.reference.Register.is_zero_loop.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop.body := by
  unfold NavierDriftBaseWindowPilot.reference.Register.is_zero_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop.body
  rfl

private theorem cf_1_1 : @NavierDriftBaseWindowPilot.reference.Register.is_zero_loop =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop := by
  unfold NavierDriftBaseWindowPilot.reference.Register.is_zero_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero_loop
  simp only [cf_1_0]

private theorem cf_1_2 : @NavierDriftBaseWindowPilot.reference.Register.is_zero =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero := by
  unfold NavierDriftBaseWindowPilot.reference.Register.is_zero NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.is_zero
  simp only [cf_1_1]

private theorem cf_1_3 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.Integer.signed =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.signed := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.Integer.signed NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.signed
  simp only [cf_1_2]

private theorem cf_1_4 : @NavierDriftBaseWindowPilot.reference.Register.Insts.CoreCloneClone.clone =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone := by
  unfold NavierDriftBaseWindowPilot.reference.Register.Insts.CoreCloneClone.clone NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.Insts.CoreCloneClone.clone
  rfl

private theorem cf_1_5 : @NavierDriftBaseWindowPilot.reference.Register.overflowing_add_loop.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop.body := by
  unfold NavierDriftBaseWindowPilot.reference.Register.overflowing_add_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop.body
  rfl

private theorem cf_1_6 : @NavierDriftBaseWindowPilot.reference.Register.overflowing_add_loop =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop := by
  unfold NavierDriftBaseWindowPilot.reference.Register.overflowing_add_loop NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add_loop
  simp only [cf_1_5]

private theorem cf_1_7 : @NavierDriftBaseWindowPilot.reference.Register.overflowing_add =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add := by
  unfold NavierDriftBaseWindowPilot.reference.Register.overflowing_add NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.overflowing_add
  simp only [cf_1_6]

private theorem cf_1_8 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.add =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.add := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.add
  simp only [cf_1_4, cf_1_7]

private theorem cf_1_9 : @NavierDriftBaseWindowPilot.reference.Register.impl.limbs =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.impl.limbs := by
  unfold NavierDriftBaseWindowPilot.reference.Register.impl.limbs NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.impl.limbs
  rfl

private theorem cf_1_10 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.subtract_loop.body =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.subtract_loop.body NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop.body
  simp only [cf_1_9]

private theorem cf_1_11 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.subtract_loop =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.subtract_loop NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract_loop
  simp only [cf_1_10]

private theorem cf_1_12 : @NavierDriftBaseWindowPilot.reference.Register.from_limbs =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.from_limbs := by
  unfold NavierDriftBaseWindowPilot.reference.Register.from_limbs NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.from_limbs
  rfl

private theorem cf_1_13 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.subtract =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.subtract NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.subtract
  simp only [cf_1_11, cf_1_12]

private theorem cf_1_14 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.Integer.add =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.add := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.Integer.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.Integer.add
  simp only [cf_1_8, cf_1_3, compare_eq, cf_1_13]
  rfl

private theorem cf_1_15 : @NavierDriftBaseWindowPilot.core.result.Result.map_err =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.core.result.Result.map_err := by
  rfl

private theorem cf_1_16 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem cf_1_17 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [cf_1_16]

private theorem cf_1_18 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.add =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.arithmetic.Context.add
  simp only [cf_1_14, cf_1_15, cf_1_17, note_eq]
  rfl

private theorem add_eq : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.add =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.add NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.piecewise_flow.charge.radius.kernel.add
  simp only [mul_nat_eq, cf_1_3, cf_1_18, radius_from_eq]
  rfl

private theorem cf_2_0 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.ChargeStatistics.Insts.CoreDefaultDefault.default
  rfl

private theorem cf_2_1 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.new =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.new := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.new NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.new
  simp only [cf_2_0]

private theorem cf_2_2 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MIN_EXPONENT
  rfl

private theorem cf_2_3 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RADIUS_MAX_EXPONENT
  rfl

private theorem cf_2_4 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.validate =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.validate := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.validate NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.validate
  simp only [cf_2_2, cf_2_3]

private theorem cf_2_5 : @NavierDriftBaseWindowPilot.reference.Register.from_limbs =
    @NavierDriftMomentPilot.reference.Register.from_limbs := by
  unfold NavierDriftBaseWindowPilot.reference.Register.from_limbs NavierDriftMomentPilot.reference.Register.from_limbs
  rfl

private theorem cf_2_6 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.natural =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.natural := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.natural NavierDriftMomentPilot.free_surface.response.residual.arithmetic.natural
  simp only [cf_2_5]

private theorem cf_2_7 : @NavierDriftBaseWindowPilot.core.result.Result.map_err =
    @NavierDriftMomentPilot.core.result.Result.map_err := by
  rfl

private theorem cf_2_8 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem cf_2_9 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [cf_2_8]

private theorem cf_2_10 : @NavierDriftBaseWindowPilot.core.option.Option.ok_or =
    @NavierDriftMomentPilot.core.option.Option.ok_or := by
  rfl

private theorem cf_2_11 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.charge
  simp only [cf_2_10]
  rfl

private theorem cf_2_12 : @NavierDriftBaseWindowPilot.reference.Register.highest_bit_loop.body =
    @NavierDriftMomentPilot.reference.Register.highest_bit_loop.body := by
  unfold NavierDriftBaseWindowPilot.reference.Register.highest_bit_loop.body NavierDriftMomentPilot.reference.Register.highest_bit_loop.body
  rfl

private theorem cf_2_13 : @NavierDriftBaseWindowPilot.reference.Register.highest_bit_loop =
    @NavierDriftMomentPilot.reference.Register.highest_bit_loop := by
  unfold NavierDriftBaseWindowPilot.reference.Register.highest_bit_loop NavierDriftMomentPilot.reference.Register.highest_bit_loop
  simp only [cf_2_12]

private theorem cf_2_14 : @NavierDriftBaseWindowPilot.reference.Register.highest_bit =
    @NavierDriftMomentPilot.reference.Register.highest_bit := by
  unfold NavierDriftBaseWindowPilot.reference.Register.highest_bit NavierDriftMomentPilot.reference.Register.highest_bit
  simp only [cf_2_13]

private theorem cf_2_15 : @NavierDriftBaseWindowPilot.reference.BitPosition.impl.limb =
    @NavierDriftMomentPilot.reference.BitPosition.impl.limb := by
  unfold NavierDriftBaseWindowPilot.reference.BitPosition.impl.limb NavierDriftMomentPilot.reference.BitPosition.impl.limb
  rfl

private theorem cf_2_16 : @NavierDriftBaseWindowPilot.reference.BitPosition.impl.bit =
    @NavierDriftMomentPilot.reference.BitPosition.impl.bit := by
  unfold NavierDriftBaseWindowPilot.reference.BitPosition.impl.bit NavierDriftMomentPilot.reference.BitPosition.impl.bit
  rfl

private theorem cf_2_17 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.note
  simp only [cf_2_11, cf_2_14, cf_2_15, cf_2_16]
  rfl

private theorem cf_2_18 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.natural
  simp only [cf_2_6, cf_2_7, cf_2_9, cf_2_17]
  rfl

private theorem cf_2_19 : @NavierDriftBaseWindowPilot.reference.Register.shifted_limb =
    @NavierDriftMomentPilot.reference.Register.shifted_limb := by
  unfold NavierDriftBaseWindowPilot.reference.Register.shifted_limb NavierDriftMomentPilot.reference.Register.shifted_limb
  rfl

private theorem cf_2_20 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0.body
  simp only [cf_2_19]

private theorem cf_2_21 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0 NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop0
  simp only [cf_2_20]

private theorem cf_2_22 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1.body
  simp only [cf_2_19]

private theorem cf_2_23 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1 NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift_loop1
  simp only [cf_2_22]

private theorem cf_2_24 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.shift
  simp only [cf_2_14, cf_2_21, cf_2_5, cf_2_17, cf_2_15, cf_2_16, cf_2_23]
  rfl

private theorem cf_2_25 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal.from
  rfl

private theorem cf_2_26 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.RadiusRefusal.Insts.CoreConvertFromChargeRefusal
  simp only [cf_2_25]

private theorem cf_2_27 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.represented =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.represented := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.represented NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.represented
  simp only [cf_2_4, cf_2_18, cf_2_24, cf_2_26]
  rfl

private theorem cf_2_28 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.decode_word =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.decode_word := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.decode_word NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.decode_word
  simp only [cf_2_27]

private theorem cf_2_29 : @NavierDriftBaseWindowPilot.reference.Register.impl.limbs =
    @NavierDriftMomentPilot.reference.Register.impl.limbs := by
  unfold NavierDriftBaseWindowPilot.reference.Register.impl.limbs NavierDriftMomentPilot.reference.Register.impl.limbs
  rfl

private theorem cf_2_30 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop0.body =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop0.body NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0.body
  simp only [cf_2_29]

private theorem cf_2_31 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop0 =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop0 NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop0
  simp only [cf_2_30]

private theorem cf_2_32 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop1.body =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop1.body NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1.body
  simp only [cf_2_29]

private theorem cf_2_33 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop1 =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop1 NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop1
  simp only [cf_2_32]

private theorem cf_2_34 : @NavierDriftBaseWindowPilot.reference.Register.ZERO =
    @NavierDriftMomentPilot.reference.Register.ZERO := by
  unfold NavierDriftBaseWindowPilot.reference.Register.ZERO NavierDriftMomentPilot.reference.Register.ZERO
  rfl

private theorem cf_2_35 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0.body
  simp only [cf_2_29]

private theorem cf_2_36 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0 =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0 NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2_loop0
  simp only [cf_2_35]

private theorem cf_2_37 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2.body =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2.body NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2.body
  simp only [cf_2_36]

private theorem cf_2_38 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2 =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop2 NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop2
  simp only [cf_2_37]

private theorem cf_2_39 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop3.body =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop3.body NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3.body
  simp only [cf_2_5]

private theorem cf_2_40 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop3 =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3 := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply_loop3 NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply_loop3
  simp only [cf_2_39]

private theorem cf_2_41 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.multiply NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply
  simp only [cf_2_31, cf_2_33, cf_2_34, cf_2_38, cf_2_40]

private theorem cf_2_42 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal.call_once
  rfl

private theorem cf_2_43 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat.closure.Insts.CoreOpsFunctionFnOnceTupleCapacityChargeRefusal
  simp only [cf_2_42]

private theorem cf_2_44 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.arithmetic.Context.mul_nat
  simp only [cf_2_41, cf_2_7, cf_2_43, cf_2_11, cf_2_17]
  rfl

private theorem cf_2_45 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.square =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.square := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.square NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.square
  simp only [cf_2_44, cf_2_26]
  rfl

private theorem cf_2_46 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.product =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.product := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.product NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.product
  simp only [cf_2_44, cf_2_26]
  rfl

private theorem cf_2_47 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare_loop.body =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare_loop.body := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare_loop.body NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare_loop.body
  simp only [cf_2_29]

private theorem cf_2_48 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare_loop =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare_loop := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare_loop NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare_loop
  simp only [cf_2_47]

private theorem cf_2_49 : @NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare =
    @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.residual.arithmetic.compare NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare
  simp only [cf_2_48]

private theorem cf_2_50 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.at_least =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.at_least := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.at_least NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.at_least
  simp only [cf_2_44, cf_2_49, cf_2_26]
  rfl

private theorem cf_2_51 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal.from =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal.from := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal.from NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal.from
  rfl

private theorem cf_2_52 : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.MomentRefusal.Insts.CoreConvertFromRadiusRefusal
  simp only [cf_2_51]

private theorem moment_eq : @NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.evaluate_moment =
    @NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.evaluate_moment := by
  unfold NavierDriftBaseWindowPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.evaluate_moment NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment.evaluate_moment
  simp only [cf_2_1, cf_2_28, cf_2_45, cf_2_46, cf_2_50, cf_2_52]
  rfl

set_option linter.unusedSimpArgs true

private abbrev wordValue := Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords.wordRational

private def nonzeroPath (ctx : arithmetic.Context) (word : U64) (role : BaseStressWord) :
    Result (core.result.Result Ratio AffineMomentRefusal × arithmetic.Context) := do
  let (returned, after) ← radius.kernel.port.parameter ctx word
  match returned with
  | .Ok out => ok (.Ok out, after)
  | .Err error => match error with
    | .NonfiniteParameter => ok (.Err (.Input role), after)
    | .NonpositiveParameter => ok (.Err (.Input role), after)
    | .InsufficientWaveNumber _ => ok (.Err (.Input role), after)
    | .InsufficientRate _ => ok (.Err (.Input role), after)
    | .GrowthRange => ok (.Err (.Input role), after)
    | .InsufficientGrowth => ok (.Err (.Input role), after)
    | .InsufficientNext => ok (.Err (.Input role), after)
    | .Radius cause => ok (.Err (.Arithmetic cause), after)

private def zeroPath (ctx : arithmetic.Context) :
    Result (core.result.Result Ratio AffineMomentRefusal × arithmetic.Context) := do
  let (r, afterZero) ← arithmetic.Context.natural 160#usize ctx 0#u64
  let branch ← core.result.Result.Insts.CoreOpsTry.branch r
  match branch with
  | .Continue numerator =>
    let (s, afterOne) ← arithmetic.Context.natural 160#usize afterZero 1#u64
    let branch' ← core.result.Result.Insts.CoreOpsTry.branch s
    match branch' with
    | .Continue denominator => ok (.Ok ⟨numerator, denominator⟩, afterOne)
    | .Break residual =>
      let converted ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Ratio AffineMomentRefusal.Insts.CoreConvertFromChargeRefusal residual
      ok (converted, afterOne)
  | .Break residual =>
    let converted ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Ratio AffineMomentRefusal.Insts.CoreConvertFromChargeRefusal residual
    ok (converted, afterZero)

private def zeroWordTest (word : U64) : Result Bool :=
  match word with
  | 0#uscalar => ok true
  | 9223372036854775808#uscalar => ok true
  | _ => ok false

private theorem zeroWordTest_spec (word : U64) :
    zeroWordTest word = ok (decide (word = 0#u64 ∨ word = 9223372036854775808#u64)) := by
  unfold zeroWordTest
  split
  next => rfl
  next => rfl
  next _ notZero notNegZero =>
    apply congrArg ok
    symm
    apply decide_eq_false
    exact not_or_intro notZero notNegZero

private theorem stress_path (ctx : arithmetic.Context) (word : U64) (role : BaseStressWord)
    (isStress : role = .StressAtStart ∨ role = .StressAtEnd) :
    physical ctx word role = (do
      let isZero ← zeroWordTest word
      if isZero then zeroPath ctx else nonzeroPath ctx word role) := by
  rcases isStress with rfl | rfl <;> rfl

private theorem nonzero_successful (ctx : arithmetic.Context) (word : U64) (role : BaseStressWord)
    (output : Ratio) (next : arithmetic.Context) (actual : nonzeroPath ctx word role = ok (.Ok output, next)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧ 0 < wordValue word ∧
      PositiveDenominator output ∧ ratioValue output = wordValue word := by
  unfold nonzeroPath at actual
  obtain ⟨⟨returned, after⟩, called, tail⟩ := bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at tail
  cases returned with
  | Ok value =>
    have same := Result.ok.inj tail
    cases same
    rw [parameter_eq] at called
    exact Navier.FreeSurfaceResponsePiecewisePortSource.PortCalls.parameter_successful ctx word output next called
  | Err error => cases error <;> simp at tail

private theorem zero_successful (ctx : arithmetic.Context) (output : Ratio) (next : arithmetic.Context)
    (actual : zeroPath ctx = ok (.Ok output, next)) : PositiveDenominator output ∧ ratioValue output = 0 := by
  unfold zeroPath at actual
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
  refine ⟨?_, ?_⟩
  · unfold PositiveDenominator
    rw [oneVal]
    decide
  · rw [ratioValue, zeroVal, oneVal]
    change (0 : ℚ) / (1 : ℚ) = 0
    exact zero_div _

private theorem stress_successful (ctx : arithmetic.Context) (word : U64) (role : BaseStressWord)
    (isStress : role = .StressAtStart ∨ role = .StressAtEnd) (output : Ratio) (next : arithmetic.Context)
    (actual : physical ctx word role = ok (.Ok output, next)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧ 0 ≤ wordValue word ∧
      PositiveDenominator output ∧ ratioValue output = wordValue word := by
  rw [stress_path ctx word role isStress, zeroWordTest_spec, bind_tc_ok] at actual
  by_cases zero : word = 0#u64 ∨ word = 9223372036854775808#u64
  · rw [decide_eq_true zero, if_pos rfl] at actual
    have result := zero_successful ctx output next actual
    have finiteAndZero (word : U64) (h : word = 0#u64 ∨ word = 9223372036854775808#u64) :
        Navier.SourceProofs.Word.exponent word < 2047 ∧ wordValue word = 0 := by
      have decodeZero : Navier.Semantics.BinaryEncoding.decode .binary64 0 = some 0 := rfl
      rcases h with rfl | rfl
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
    have wordData := finiteAndZero word zero
    exact ⟨wordData.1, by rw [wordData.2], result.1, result.2.trans wordData.2.symm⟩
  · rw [decide_eq_false zero, if_neg Bool.false_ne_true] at actual
    have result := nonzero_successful ctx word role output next actual
    exact ⟨result.1, result.2.1.le, result.2.2⟩

private def admissibleSign (word : U64) : BaseStressWord → Prop
  | .Duration | .Density => 0 < wordValue word
  | .StressAtStart | .StressAtEnd => 0 ≤ wordValue word

private theorem physical_successful (ctx : arithmetic.Context) (word : U64) (role : BaseStressWord)
    (output : Ratio) (next : arithmetic.Context) (actual : physical ctx word role = ok (.Ok output, next)) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧ admissibleSign word role ∧
      PositiveDenominator output ∧ ratioValue output = wordValue word := by
  cases role with
  | Duration =>
    have same : physical ctx word .Duration = nonzeroPath ctx word .Duration := rfl
    rw [same] at actual
    exact nonzero_successful ctx word .Duration output next actual
  | Density =>
    have same : physical ctx word .Density = nonzeroPath ctx word .Density := rfl
    rw [same] at actual
    exact nonzero_successful ctx word .Density output next actual
  | StressAtStart => exact stress_successful ctx word .StressAtStart (Or.inl rfl) output next actual
  | StressAtEnd => exact stress_successful ctx word .StressAtEnd (Or.inr rfl) output next actual

/-- The original start or end base-stress word. -/
def stressWord (window : AffineBaseStressWords) (i : Fin 2) : U64 :=
  window.stress.val[i.val]'(by rw [window.stress.length_eq]; exact i.isLt)

private theorem stress_read (window : AffineBaseStressWords) (i : Usize) (j : Fin 2)
    (same : i.val = j.val) : Array.index_usize window.stress i = ok (stressWord window j) := by
  have inside : i.val < window.stress.length := by
    change i.val < window.stress.val.length
    rw [window.stress.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec window.stress i inside)
  refine called.trans (congrArg ok ?_)
  unfold stressWord
  rw [value]
  congr

def durationValue (window : AffineBaseStressWords) : ℚ := wordValue window.duration
def densityValue (window : AffineBaseStressWords) : ℚ := wordValue window.density
def stressValue (window : AffineBaseStressWords) (i : Fin 2) : ℚ := wordValue (stressWord window i)
def impulseValue (word : ImpulseUpperWords) : ℚ := radiusValue ⟨word.significand, word.exponent⟩
def momentValue (word : MomentUpperWords) : ℚ := radiusValue ⟨word.significand, word.exponent⟩

/-- Exact validity and impulse comparison supplied by the original words. -/
structure ImpulseMeaning (window : AffineBaseStressWords) (impulse : ImpulseUpperWords) : Prop where
  duration_finite : Navier.SourceProofs.Word.exponent window.duration < 2047
  density_finite : Navier.SourceProofs.Word.exponent window.density < 2047
  stress_finite : ∀ i : Fin 2, Navier.SourceProofs.Word.exponent (stressWord window i) < 2047
  duration_pos : 0 < durationValue window
  density_pos : 0 < densityValue window
  stress_nonneg : ∀ i : Fin 2, 0 ≤ stressValue window i
  impulse_canonical : Canonical ⟨impulse.significand, impulse.exponent⟩
  impulse_le : durationValue window * (stressValue window 0 + stressValue window 1) /
    (2 * densityValue window) ≤ impulseValue impulse

/-- The emitted impulse check bounds the affine-history impulse exactly. -/
theorem impulse_check_successful (window : AffineBaseStressWords) (impulse : ImpulseUpperWords)
    (actual : impulse_check window impulse = ok (.Ok ())) : ImpulseMeaning window impulse := by
  unfold impulse_check at actual
  obtain ⟨ctx, _, tail⟩ := bind_success _ _ _ actual
  radius_context_result_step duration ctx₁ durationCall tail at tail
  radius_context_result_step density ctx₂ densityCall tail at tail
  rw [stress_read window 0#usize 0 rfl, bind_tc_ok] at tail
  radius_context_result_step first ctx₃ firstCall tail at tail
  rw [stress_read window 1#usize 1 rfl, bind_tc_ok] at tail
  radius_context_result_step last ctx₄ lastCall tail at tail
  obtain ⟨⟨decoded, ctx₅⟩, impulseCall, tail⟩ := bind_success _ _ _ tail
  simp only [uncurry_apply_pair] at tail
  cases decoded with
  | Err error => simp at tail
  | Ok q =>
    radius_context_result_step total ctx₆ totalCall tail at tail
    radius_context_result_step applied ctx₇ appliedCall tail at tail
    radius_context_result_step twice ctx₈ twiceCall tail at tail
    radius_context_result_step limit ctx₉ limitCall tail at tail
    radius_context_result_step enough ctx₁₀ cmpCall tail at tail
    cases enough with
    | false => simp at tail
    | true =>
      have durationData := physical_successful ctx window.duration .Duration duration ctx₁ durationCall
      have densityData := physical_successful ctx₁ window.density .Density density ctx₂ densityCall
      have firstData := physical_successful ctx₂ (stressWord window 0) .StressAtStart first ctx₃ firstCall
      have lastData := physical_successful ctx₃ (stressWord window 1) .StressAtEnd last ctx₄ lastCall
      have impulseData := decode_successful ctx₄ _ _ q ctx₅ impulseCall
      rw [add_eq] at totalCall twiceCall
      rw [product_eq] at appliedCall limitCall
      rw [at_least_eq] at cmpCall
      have totalData := add_successful ctx₅ first last total firstData.2.2.1 lastData.2.2.1 ctx₆ totalCall
      have appliedData := product_successful ctx₆ duration total applied durationData.2.2.1 totalData.1 ctx₇ appliedCall
      have twiceData := add_successful ctx₇ density density twice densityData.2.2.1 densityData.2.2.1 ctx₈ twiceCall
      have limitData := product_successful ctx₈ twice q limit twiceData.1 impulseData.2.1 ctx₉ limitCall
      have checked := at_least_successful ctx₉ limit applied limitData.1 appliedData.1 ctx₁₀ cmpCall
      rw [appliedData.2, limitData.2, totalData.2, twiceData.2, durationData.2.2.2,
        densityData.2.2.2, firstData.2.2.2, lastData.2.2.2, impulseData.2.2, ← two_mul] at checked
      have densityPos : 0 < densityValue window := densityData.2.1
      refine ⟨durationData.1, densityData.1, ?_, durationData.2.1, densityPos, ?_, impulseData.1, ?_⟩
      · intro i
        fin_cases i
        · exact firstData.1
        · exact lastData.1
      · intro i
        fin_cases i
        · exact firstData.2.1
        · exact lastData.2.1
      · apply (div_le_iff₀ (by positivity : (0 : ℚ) < 2 * densityValue window)).2
        rw [mul_comm (impulseValue impulse)]
        exact checked

/-- An emitted success retains all original words and establishes both comparisons. -/
theorem evaluate_affine_moment_successful (window : AffineBaseStressWords) (impulse : ImpulseUpperWords)
    (moment : MomentUpperWords) (out : AffineMomentAssessment)
    (actual : evaluate_affine_moment window impulse moment = ok (.Ok out)) :
    out = ⟨window, impulse, moment⟩ ∧ ImpulseMeaning window impulse ∧
      Canonical ⟨moment.significand, moment.exponent⟩ ∧
      impulseValue impulse ^ 2 ≤ Navier.DriftMomentPilot.piLower * momentValue moment := by
  unfold evaluate_affine_moment at actual
  radius_pure_step admitted impulseCall tail at actual
  cases admitted
  obtain ⟨returned, momentCall, tail⟩ := bind_success _ _ _ tail
  cases returned with
  | Err error => simp at tail
  | Ok value =>
    change (do
      let w ← CheckedMoment.impl.words value
      ok (core.result.Result.Ok (E := AffineMomentRefusal) (⟨window, impulse, w⟩ : AffineMomentAssessment))) = ok (.Ok out) at tail
    rw [CheckedMoment.impl.words, bind_tc_ok] at tail
    have returned : (⟨window, impulse, value.words⟩ : AffineMomentAssessment) = out :=
      core.result.Result.Ok.inj (Result.ok.inj tail)
    rw [moment_eq] at momentCall
    have momentData := Navier.DriftMomentPilot.evaluate_moment_successful impulse moment value momentCall
    rw [momentData.1] at returned
    refine ⟨returned.symm, impulse_check_successful window impulse impulseCall, momentData.2.2.1, ?_⟩
    simpa only [momentData.1, impulseValue, momentValue] using momentData.2.2.2

open MeasureTheory intervalIntegral

/-- The exact bound on all affine impulse prefixes, derived from assessment success. -/
theorem injected_bound_of_evaluate_affine_moment (window : AffineBaseStressWords)
    (impulse : ImpulseUpperWords) (moment : MomentUpperWords) (out : AffineMomentAssessment)
    (actual : evaluate_affine_moment window impulse moment = ok (.Ok out)) :
    ∀ t ∈ Set.Icc 0 (durationValue window : ℝ),
      0 ≤ (∫ s in 0..t, Navier.Semantics.DriftAffineFlux.affineStress
        (durationValue window) (stressValue window 0) (stressValue window 1) s / densityValue window) ∧
      (∫ s in 0..t, Navier.Semantics.DriftAffineFlux.affineStress
        (durationValue window) (stressValue window 0) (stressValue window 1) s / densityValue window) ≤
        (impulseValue out.impulse : ℝ) := by
  obtain ⟨rfl, data, _⟩ := evaluate_affine_moment_successful window impulse moment out actual
  exact Navier.Semantics.DriftAffineFlux.affine_impulse_bounded
    (by exact_mod_cast data.duration_pos) (by exact_mod_cast data.density_pos)
    (by exact_mod_cast data.stress_nonneg 0) (by exact_mod_cast data.stress_nonneg 1)
    (by exact_mod_cast data.impulse_le)

/-- The same admitted word bounds the normalized moment of a matching slab profile. -/
theorem nativeMoment_le_of_evaluate_affine_moment {h : ℝ} {Q : ℝ → ℝ} {u U : ℝ → ℝ → ℝ}
    (window : AffineBaseStressWords) (impulse : ImpulseUpperWords) (moment : MomentUpperWords)
    (out : AffineMomentAssessment) (actual : evaluate_affine_moment window impulse moment = ok (.Ok out))
    (depth : 0 ≤ h)
    (same : ∀ t ∈ Set.Icc 0 (durationValue window : ℝ), ∀ y ∈ Set.Icc 0 h, u t (1 - y / h) = U t y)
    (bound : ∀ t ∈ Set.Icc 0 (durationValue window : ℝ),
      Navier.Semantics.DriftShearBound.profileMoment h (U t) ≤ (Q t) ^ 2 / Real.pi)
    (agrees : ∀ t ∈ Set.Icc 0 (durationValue window : ℝ), Q t =
      ∫ s in 0..t, Navier.Semantics.DriftAffineFlux.affineStress
        (durationValue window) (stressValue window 0) (stressValue window 1) s / densityValue window) :
    ∀ t ∈ Set.Icc 0 (durationValue window : ℝ),
      Navier.Semantics.DriftShearNative.nativeMoment h (u t) ≤ (momentValue out.moment : ℝ) := by
  have injected := injected_bound_of_evaluate_affine_moment window impulse moment out actual
  obtain ⟨rfl, _, _, checked⟩ := evaluate_affine_moment_successful window impulse moment out actual
  have piPos : (0 : ℝ) < (Navier.DriftMomentPilot.piLower : ℝ) := by norm_num [Navier.DriftMomentPilot.piLower]
  have piBound : (Navier.DriftMomentPilot.piLower : ℝ) ≤ Real.pi := by
    have lower := Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds.1.le
    norm_num [Navier.DriftMomentPilot.piLower, Navier.Semantics.FreeSurfacePhaseTaylor.scale] at lower ⊢
    exact lower
  exact Navier.Semantics.DriftDepthMonotone.nativeMoment_le_moment_word depth same bound
    (fun t ht => by simpa only [← agrees t ht] using injected t ht) piPos piBound (by exact_mod_cast checked)

end

end Navier.DriftBaseWindowPilot

/-- info: 'Navier.DriftBaseWindowPilot.impulse_check_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.impulse_check_successful

/-- info: 'Navier.DriftBaseWindowPilot.evaluate_affine_moment_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.evaluate_affine_moment_successful

/-- info: 'Navier.DriftBaseWindowPilot.injected_bound_of_evaluate_affine_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.injected_bound_of_evaluate_affine_moment

/-- info: 'Navier.DriftBaseWindowPilot.nativeMoment_le_of_evaluate_affine_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftBaseWindowPilot.nativeMoment_le_of_evaluate_affine_moment
