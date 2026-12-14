import Navier.Stokes3MixedCoreCapture.Term

/-! Width bound for adding actual successful emitted near pressure term words. -/

open Aeneas Aeneas.Std Result

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

private theorem bind_ok_result {α β : Type} {source : Result α} {next : α → Result β} {out : β}
    (call : (source >>= next) = ok out) :
    ∃ a, source = ok a ∧ next a = ok out := by
  cases source with
  | ok a => exact ⟨a, rfl, call⟩
  | fail e => cases call
  | div => cases call

private abbrev Native (α : Type) := core.result.Result α mixed_core.Refusal

private theorem branch_ok {α : Type} (item : α) :
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch (.Ok item : Native α) =
      ok (.Continue item) := rfl

private theorem mul_meaning (x y z : I128)
    (call : mixed_core.mul x y = ok (.Ok z)) : z.val = x.val * y.val := by
  have spec := I128.checked_mul_bv_spec x y
  rw [mixed_core.mul, I128.checked_mul] at call
  cases h : Aeneas.Std.core.num.checked_mul_IScalar x y with
  | none =>
    rw [h] at call
    cases call
  | some t =>
    rw [h] at call spec
    change ok (.Ok t : Native I128) = ok (.Ok z) at call
    rw [ok.injEq, core.result.Result.Ok.injEq] at call
    subst t
    exact spec.2.2.1

/-- On its actual successful nonzero-output path the emitted term denominator has the full
fixed Q16 factor. Failures and the zero-output skip cannot reach this denominator. -/
theorem term_ratio_denominator_dvd (input : mixed_core.Input) (c : mixed_core.Core)
    (r : mixed_core.Ratio) (call : mixed_core.term_ratio input c = ok (.Ok (some r))) :
    (65536 : ℤ) ∣ r.denominator.val := by
  unfold mixed_core.term_ratio at call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨packet, squareCall, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok square => simp only [branch_ok, bind_tc_ok] at call
  split at call
  · cases call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨_, _, call⟩ := bind_ok_result call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, _, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok _ => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, prefixCall, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok prefixWord => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨scale, scaleCall, call⟩ := bind_ok_result call
  obtain ⟨packet, scaleMul, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok scaled => simp only [branch_ok, bind_tc_ok] at call
  obtain ⟨packet, finalMul, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok den => simp only [branch_ok, bind_tc_ok] at call
  have expected : mixed_core.Q16 = ok 65536#i128 := by
    unfold mixed_core.Q16
    with_unfolding_all rfl
  rw [expected, ok.injEq] at scaleCall
  rw [← scaleCall] at scaleMul
  have exactScale := mul_meaning square 65536#i128 scaled scaleMul
  have exactDen := mul_meaning prefixWord scaled den finalMul
  rw [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at call
  rw [← call]
  refine ⟨prefixWord.val * square.val, ?_⟩
  change den.val = _
  rw [exactDen, exactScale]
  change prefixWord.val * (square.val * 65536) = _
  ring

/-- Every actual successful emitted term is nonnegative and at most 2^111 Q40 units.
This cap covers zero-output skips and leaves room for all six terms in a signed I128. -/
theorem term_q40_width (input : mixed_core.Input) (c : mixed_core.Core) (out : I128)
    (call : mixed_core.term_q40 input c = ok (.Ok out)) :
    0 ≤ out.val ∧ out.val ≤ 2 ^ 111 := by
  unfold mixed_core.term_q40 at call
  obtain ⟨packet, ratioCall, call⟩ := bind_ok_result call
  cases packet
  case Err => cases call
  case' Ok choice => simp only [branch_ok, bind_tc_ok] at call
  cases choice with
  | none =>
    change ok (.Ok (0#i128 : I128) : Native I128) = ok (.Ok out) at call
    rw [ok.injEq, core.result.Result.Ok.injEq] at call
    subst out
    decide
  | some ratio =>
    change ratio.ceil = ok (.Ok out) at call
    have domain : 0 ≤ ratio.numerator.val ∧ 0 < ratio.denominator.val := by
      by_contra! bad
      rw [ratio_ceil_domain_refusal ratio (by omega)] at call
      cases call
    have fit : ratio.numerator.val + ratio.denominator.val - 1 ≤ I128.max := by
      by_contra! overflow
      rw [ratio_ceil_capacity_refusal ratio domain.1 domain.2 overflow] at call
      cases call
    obtain ⟨q, price, nonneg, _, least, _⟩ := ratio_ceil_returns ratio domain.1 domain.2 fit
    rw [call, ok.injEq, core.result.Result.Ok.injEq] at price
    subst q
    obtain ⟨k, hk⟩ := term_ratio_denominator_dvd input c ratio ratioCall
    have minDen : 65536 ≤ ratio.denominator.val := by omega
    refine ⟨nonneg, ?_⟩
    by_contra! above
    have lower := mul_le_mul_of_nonneg_left minDen (show 0 ≤ out.val - 1 by omega)
    have tooBig := lower.trans_lt least
    norm_num [I128.max_eq] at fit
    omega

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.term_ratio_denominator_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.term_ratio_denominator_dvd

/-- info: 'NavierStokes3MixedCoreCapture.term_q40_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.term_q40_width
