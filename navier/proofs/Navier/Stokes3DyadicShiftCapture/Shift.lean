import Navier.Stokes3DyadicShiftCapture.Funs
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.GroupWithZero.Basic

open Aeneas Aeneas.Std Result

namespace NavierStokes3DyadicShiftCapture

open cartesian.stokes3.certificate
open cartesian.stokes3.certificate.dyadic

def fits (x : dyadic.Dyadic) (s : I32) : Prop :=
  I32.min ≤ x.exponent.val + s.val ∧ x.exponent.val + s.val ≤ I32.max

def shiftMeaning (x : dyadic.Dyadic) (s : I32) : core.result.Result dyadic.Dyadic CertificateRefusal → Prop
  | .Ok y => y.mantissa = x.mantissa ∧
      (x.mantissa = 0#i128 ∧ y.exponent = x.exponent ∨
        x.mantissa ≠ 0#i128 ∧ fits x s ∧ y.exponent.val = x.exponent.val + s.val)
  | .Err e => e = .Capacity ∧ x.mantissa ≠ 0#i128 ∧ ¬ fits x s

theorem shift_dyadic_spec (x : dyadic.Dyadic) (s : I32) :
    ∃ result, capture_roots.shift_dyadic x s = ok result ∧ shiftMeaning x s result := by
  unfold capture_roots.shift_dyadic dyadic.Dyadic.shifted dyadic.Dyadic.is_zero
  by_cases zero : x.mantissa = 0#i128
  · exact ⟨.Ok x, by simp [zero], rfl, Or.inl ⟨zero, rfl⟩⟩
  · have addSpec := I32.checked_add_bv_spec x.exponent s
    generalize h : core.num.checked_add_IScalar x.exponent s = result at addSpec
    cases result with
    | none =>
      refine ⟨.Err .Capacity, ?_, rfl, zero, addSpec⟩
      have checked : x.exponent.checked_add s = none := h
      simp only [zero, decide_false, bind_tc_ok, checked]
      rfl
    | some y =>
      refine ⟨.Ok { x with exponent := y }, ?_, rfl, Or.inr ⟨zero, ⟨addSpec.1, addSpec.2.1⟩, addSpec.2.2.1⟩⟩
      have checked : x.exponent.checked_add s = some y := h
      simp only [zero, decide_false, bind_tc_ok, checked]
      rfl

def value (x : dyadic.Dyadic) : ℚ := (x.mantissa.val : ℚ) * (2 : ℚ) ^ x.exponent.val

theorem value_of_shift {x y : dyadic.Dyadic} {s : I32} (meaning : shiftMeaning x s (.Ok y)) :
    value y = value x * (2 : ℚ) ^ s.val := by
  obtain ⟨same, ⟨zero, _⟩ | ⟨_, _, exponent⟩⟩ := meaning
  · simp [value, same, zero]
  · rw [value, value, same, exponent, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), mul_assoc]

/-- Successful signed negation retains the endpoint exponent. -/
theorem negate_dyadic (x : dyadic.Dyadic) (safe : x.mantissa ≠ IScalar.min .I128) :
    ∃ y, dyadic.Dyadic.negate x = ok y ∧ y.exponent = x.exponent ∧ y.mantissa.val = -x.mantissa.val := by
  obtain ⟨n, called, meaning⟩ := WP.spec_imp_exists (IScalar.neg_step x.mantissa safe)
  refine ⟨{ x with mantissa := n }, ?_, rfl, meaning⟩
  change (do
    let i ← IScalar.neg x.mantissa
    ok { x with mantissa := i }) = _
  rw [called, bind_tc_ok]

theorem negate_enclosure_spec (x : Enclosure)
    (safeLo : x.lo.mantissa ≠ IScalar.min .I128)
    (safeHi : x.hi.mantissa ≠ IScalar.min .I128) :
    ∃ y, capture_roots.negate_enclosure x = ok y ∧ value y.lo = -value x.hi ∧ value y.hi = -value x.lo := by
  obtain ⟨lo, loCall, loExponent, loMantissa⟩ := negate_dyadic x.hi safeHi
  obtain ⟨hi, hiCall, hiExponent, hiMantissa⟩ := negate_dyadic x.lo safeLo
  refine ⟨⟨lo, hi⟩, ?_, ?_, ?_⟩
  · simp [capture_roots.negate_enclosure, Enclosure.negate, loCall, hiCall]
  · simp [value, loExponent, loMantissa]
  · simp [value, hiExponent, hiMantissa]

theorem shift_enclosure_spec (x : Enclosure) (s : I32) :
    ∃ result, capture_roots.shift_enclosure x s = ok result ∧
      match result with
      | .Ok y => shiftMeaning x.lo s (.Ok y.lo) ∧ shiftMeaning x.hi s (.Ok y.hi)
      | .Err e => shiftMeaning x.lo s (.Err e) ∨ shiftMeaning x.hi s (.Err e) := by
  obtain ⟨lo, low, lowMeaning⟩ := shift_dyadic_spec x.lo s
  have low : dyadic.Dyadic.shifted x.lo s = ok lo := low
  cases lo with
  | Err e =>
    refine ⟨.Err e, ?_, Or.inl lowMeaning⟩
    simp [capture_roots.shift_enclosure, Enclosure.shifted, low,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok lo =>
    obtain ⟨hi, high, highMeaning⟩ := shift_dyadic_spec x.hi s
    have high : dyadic.Dyadic.shifted x.hi s = ok hi := high
    cases hi with
    | Err e =>
      refine ⟨.Err e, ?_, Or.inr highMeaning⟩
      simp [capture_roots.shift_enclosure, Enclosure.shifted, low, high,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok hi =>
      refine ⟨.Ok ⟨lo, hi⟩, ?_, lowMeaning, highMeaning⟩
      simp [capture_roots.shift_enclosure, Enclosure.shifted, low, high,
        core.result.Result.Insts.CoreOpsTry.branch]

/-- info: 'NavierStokes3DyadicShiftCapture.shift_dyadic_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_dyadic_spec

/-- info: 'NavierStokes3DyadicShiftCapture.value_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms value_of_shift

/-- info: 'NavierStokes3DyadicShiftCapture.negate_enclosure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms negate_enclosure_spec

/-- info: 'NavierStokes3DyadicShiftCapture.shift_enclosure_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shift_enclosure_spec

end NavierStokes3DyadicShiftCapture
