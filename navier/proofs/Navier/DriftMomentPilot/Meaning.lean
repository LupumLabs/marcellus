import Navier.DriftMomentPilot.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusCalls
import Navier.Semantics.DriftDepthMonotoneNative
import Navier.Semantics.FreeSurfacePhaseTaylor

/-! The exact emitted moment comparison and its conditional absorbing-slab meaning. -/

open Aeneas Aeneas.Std Result WP

namespace Navier.DriftMomentPilot

open NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge
open NavierDriftMomentPilot.free_surface.response.piecewise_flow.charge.radius.kernel.drift.moment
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

private theorem register_zero_eq : NavierDriftMomentPilot.reference.Register.ZERO =
    NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO := by
  funext N
  rw [NavierDriftMomentPilot.reference.Register.ZERO,
    NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO]

private theorem multiply_eq : @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply =
    @NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply := by
  funext L R O x y
  simp only [NavierDriftMomentPilot.free_surface.response.residual.arithmetic.multiply,
    NavierFreeSurfaceResponsePiecewiseChargeSource.free_surface.response.residual.arithmetic.multiply, register_zero_eq]
  rfl

private theorem compare_eq : @NavierDriftMomentPilot.free_surface.response.residual.arithmetic.compare =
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

/-- The exact Q48 lower endpoint of pi used by the emitted comparison. -/
def piLower : ℚ := 884279719003555 / 2 ^ 48

/-- Successful evaluation returns the original moment and proves the exact rational row. -/
theorem evaluate_moment_successful (impulse : ImpulseUpperWords) (moment : MomentUpperWords) (out : CheckedMoment)
    (actual : evaluate_moment impulse moment = ok (.Ok out)) :
    out.words = moment ∧
      Canonical ⟨impulse.significand, impulse.exponent⟩ ∧
      Canonical ⟨moment.significand, moment.exponent⟩ ∧
      radiusValue ⟨impulse.significand, impulse.exponent⟩ ^ 2 ≤
        piLower * radiusValue ⟨out.words.significand, out.words.exponent⟩ := by
  unfold evaluate_moment at actual
  obtain ⟨ctx, _, tail⟩ := bind_success _ _ _ actual
  obtain ⟨⟨r, ctx₁⟩, qCall, tail⟩ := bind_success _ _ _ tail
  simp only [uncurry_apply_pair] at tail
  cases r with
  | Err cause => simp at tail
  | Ok q =>
    obtain ⟨⟨r, ctx₂⟩, mCall, tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases r with
    | Err cause => simp at tail
    | Ok m =>
      dsimp only at tail
      have shifted : (884279719003555#u64 <<< 14#i32 : Result U64) = ok 14488038916154245120#u64 := rfl
      rw [shifted, bind_tc_ok] at tail
      radius_context_result_step pi ctx₃ piCall tail at tail
      radius_context_result_step lhs ctx₄ lhsCall tail at tail
      radius_context_result_step rhs ctx₅ rhsCall tail at tail
      radius_context_result_step enough ctx₆ cmpCall tail at tail
      cases enough with
      | false => simp at tail
      | true =>
        have returned : (⟨moment⟩ : CheckedMoment) = out := core.result.Result.Ok.inj (Result.ok.inj tail)
        subst out
        have qValue := decode_successful ctx _ _ q ctx₁ qCall
        have mValue := decode_successful ctx₁ _ _ m ctx₂ mCall
        have piValue := decode_successful ctx₂ _ _ pi ctx₃ piCall
        rw [square_eq] at lhsCall
        rw [product_eq] at rhsCall
        rw [at_least_eq] at cmpCall
        have lhsValue := square_successful ctx₃ q lhs qValue.2.1 ctx₄ lhsCall
        have rhsValue := product_successful ctx₄ pi m rhs piValue.2.1 mValue.2.1 ctx₅ rhsCall
        have checked := at_least_successful ctx₅ rhs lhs rhsValue.1 lhsValue.1 ctx₆ cmpCall
        have piExact : radiusValue ⟨14488038916154245120#u64, (-62)#i32⟩ = piLower := by
          change (14488038916154245120 : ℚ) * (2 : ℚ) ^ (-62 : ℤ) = piLower
          norm_num [piLower]
        rw [lhsValue.2, rhsValue.2, qValue.2.2, mValue.2.2, piValue.2.2, piExact] at checked
        exact ⟨rfl, qValue.1, mValue.1, checked⟩

/-- An admitted comparison supplies the moment word for the same physical
profile once the outward impulse and analytic premises are supplied. -/
theorem nativeMoment_le_of_evaluate_moment {h T : ℝ} {Q : ℝ → ℝ} {u U : ℝ → ℝ → ℝ}
    (impulse : ImpulseUpperWords) (moment : MomentUpperWords) (out : CheckedMoment)
    (actual : evaluate_moment impulse moment = ok (.Ok out))
    (depth : 0 ≤ h) (same : ∀ t ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc 0 h, u t (1 - y / h) = U t y)
    (bound : ∀ t ∈ Set.Icc 0 T, Navier.Semantics.DriftShearBound.profileMoment h (U t) ≤ (Q t) ^ 2 / Real.pi)
    (injected : ∀ t ∈ Set.Icc 0 T, 0 ≤ Q t ∧ Q t ≤ (radiusValue ⟨impulse.significand, impulse.exponent⟩ : ℝ)) :
    ∀ t ∈ Set.Icc 0 T, Navier.Semantics.DriftShearNative.nativeMoment h (u t) ≤
      (radiusValue ⟨out.words.significand, out.words.exponent⟩ : ℝ) := by
  have checked := (evaluate_moment_successful impulse moment out actual).2.2.2
  have piPos : (0 : ℝ) < (piLower : ℝ) := by norm_num [piLower]
  have piBound : (piLower : ℝ) ≤ Real.pi := by
    have lower := Navier.Semantics.FreeSurfacePhaseTaylor.pi_q48_bounds.1.le
    norm_num [piLower, Navier.Semantics.FreeSurfacePhaseTaylor.scale] at lower ⊢
    exact lower
  exact Navier.Semantics.DriftDepthMonotone.nativeMoment_le_moment_word depth same bound injected
    piPos piBound (by exact_mod_cast checked)

end

end Navier.DriftMomentPilot

/-- info: 'Navier.DriftMomentPilot.evaluate_moment_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftMomentPilot.evaluate_moment_successful

/-- info: 'Navier.DriftMomentPilot.nativeMoment_le_of_evaluate_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.DriftMomentPilot.nativeMoment_le_of_evaluate_moment
