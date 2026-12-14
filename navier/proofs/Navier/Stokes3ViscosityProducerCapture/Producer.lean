import Navier.Stokes3ViscosityProducerCapture.ProducerTrace
import Navier.Stokes3ViscosityProducerCapture.PinnedPi

/-! The source viscosity producer encloses the physical real-pi coefficient. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

/-- Exact input rationals retain their mathematical viscosity; no float interpretation is used. -/
theorem viscosity_fixed_encloses (viscosity : Exact) (period : I64) (out : Array I64 2#usize)
    (denominatorPositive : 0 < viscosity.d.val) (viscosityNonnegative : 0 ≤ viscosity.n.val)
    (periodPositive : 0 < period.val)
    (called : row.viscosity_fixed viscosity period = ok (.Ok out)) :
    (out.val[0]!.val : ℝ) ≤ (2 ^ 48 : ℝ) * ((viscosity.n.val : ℝ) / viscosity.d.val) *
        (2 * Real.pi / period.val) ∧
      (2 ^ 48 : ℝ) * ((viscosity.n.val : ℝ) / viscosity.d.val) *
        (2 * Real.pi / period.val) ≤ (out.val[1]!.val : ℝ) := by
  obtain ⟨trace⟩ := ProducerTrace.successful viscosity period out called
  have nuMeaning := exact_spec viscosity denominatorPositive
  rw [trace.exactCall, spec_ok] at nuMeaning
  have periodMeaning := new_successful (core.convert.num.FromI128I64.from period) 1#u128 trace.p
    (by decide) trace.periodCall
  have oneValue : (1#u128).val = 1 := by decide
  have periodValue : rationalValue trace.p = (period.val : ℚ) := by
    simpa only [core.convert.num.FromI128I64.from_val_eq, oneValue, Nat.cast_one, div_one] using periodMeaning.2
  have periodNonzero : rationalValue trace.p ≠ 0 := by
    rw [periodValue]
    exact_mod_cast periodPositive.ne'
  have inverseMeaning := reciprocal_spec trace.p periodMeaning.1 periodNonzero
  rw [trace.reciprocalCall, spec_ok] at inverseMeaning
  obtain ⟨actualInverse, sameInverse, inverseValid, inverseValue⟩ := inverseMeaning
  have same : trace.inverse = actualInverse := Option.some.inj sameInverse
  rw [← same] at inverseValid inverseValue
  have twoMeaning := new_successful 2#i128 1#u128 trace.two (by decide) trace.twoCall
  have twoInput : (2#i128).val = 2 := by decide
  have twoValue : rationalValue trace.two = 2 := by
    simpa only [twoInput, oneValue, Nat.cast_one, Int.cast_ofNat, div_one] using twoMeaning.2
  have twoOverMeaning := rational_multiply_successful trace.inverse trace.two trace.twoOver
    inverseValid twoMeaning.1 trace.twoOverCall
  have twoOverValue : rationalValue trace.twoOver = 2 / (period.val : ℚ) := by
    rw [twoOverMeaning.2, inverseValue, periodValue, twoValue]
    ring
  have lowPiMeaning := pinned_pi_lower_spec
  rw [trace.piLowCall, spec_ok] at lowPiMeaning
  have highPiMeaning := pinned_pi_upper_spec
  rw [trace.piHighCall, spec_ok] at highPiMeaning
  have lowProductMeaning := rational_multiply_successful trace.nu trace.piLow trace.lowProduct
    nuMeaning.1 lowPiMeaning.1 trace.lowProductCall
  have lowMeaning := rational_multiply_successful trace.lowProduct trace.twoOver trace.low
    lowProductMeaning.1 twoOverMeaning.1 trace.lowCall
  have highProductMeaning := rational_multiply_successful trace.nu trace.piHigh trace.highProduct
    nuMeaning.1 highPiMeaning.1 trace.highProductCall
  have highMeaning := rational_multiply_successful trace.highProduct trace.twoOver trace.high
    highProductMeaning.1 twoOverMeaning.1 trace.highCall
  have lowValue : rationalValue trace.low = ((viscosity.n.val : ℚ) / viscosity.d.val) *
      rationalValue trace.piLow * (2 / period.val) := by
    rw [lowMeaning.2, lowProductMeaning.2, nuMeaning.2, twoOverValue]
  have highValue : rationalValue trace.high = ((viscosity.n.val : ℚ) / viscosity.d.val) *
      rationalValue trace.piHigh * (2 / period.val) := by
    rw [highMeaning.2, highProductMeaning.2, nuMeaning.2, twoOverValue]
  have lowReal : (rationalValue trace.low : ℝ) = ((viscosity.n.val : ℝ) / viscosity.d.val) *
      (rationalValue trace.piLow : ℝ) * (2 / period.val) := by exact_mod_cast lowValue
  have highReal : (rationalValue trace.high : ℝ) = ((viscosity.n.val : ℝ) / viscosity.d.val) *
      (rationalValue trace.piHigh : ℝ) * (2 / period.val) := by exact_mod_cast highValue
  have lowFixed := (fixed_encloses trace.low trace.lowFixed lowMeaning.1 trace.lowFixedCall).1
  have highFixed := (fixed_encloses trace.high trace.highFixed highMeaning.1 trace.highFixedCall).2
  have endpoints := narrow_successful _ out trace.narrowCall
  simp only [Array.make, List.getElem!_cons_zero, List.getElem!_cons_succ] at endpoints
  have lowBound : (out.val[0]!.val : ℝ) ≤ (2 ^ 48 : ℝ) * (rationalValue trace.low : ℝ) := by
    rw [endpoints.1]
    exact_mod_cast lowFixed
  have highBound : (2 ^ 48 : ℝ) * (rationalValue trace.high : ℝ) ≤ (out.val[1]!.val : ℝ) := by
    rw [endpoints.2]
    exact_mod_cast highFixed
  let coefficient : ℝ := (2 ^ 48 : ℝ) * ((viscosity.n.val : ℝ) / viscosity.d.val) * (2 / period.val)
  have coefficientNonnegative : 0 ≤ coefficient := by
    have nNonnegative : (0 : ℝ) ≤ viscosity.n.val := by exact_mod_cast viscosityNonnegative
    have dPositive : (0 : ℝ) < viscosity.d.val := by exact_mod_cast denominatorPositive
    have pPositive : (0 : ℝ) < period.val := by exact_mod_cast periodPositive
    dsimp only [coefficient]
    positivity
  have lowCompare := mul_le_mul_of_nonneg_left lowPiMeaning.2.2.2.2.le coefficientNonnegative
  have highCompare := mul_le_mul_of_nonneg_left highPiMeaning.2.2.2.2.le coefficientNonnegative
  constructor
  · calc
      (out.val[0]!.val : ℝ) ≤ (2 ^ 48 : ℝ) * (rationalValue trace.low : ℝ) := lowBound
      _ = coefficient * (rationalValue trace.piLow : ℝ) := by rw [lowReal]; dsimp only [coefficient]; ring
      _ ≤ coefficient * Real.pi := lowCompare
      _ = (2 ^ 48 : ℝ) * ((viscosity.n.val : ℝ) / viscosity.d.val) * (2 * Real.pi / period.val) := by
        dsimp only [coefficient]; ring
  · calc
      (2 ^ 48 : ℝ) * ((viscosity.n.val : ℝ) / viscosity.d.val) * (2 * Real.pi / period.val) =
          coefficient * Real.pi := by dsimp only [coefficient]; ring
      _ ≤ coefficient * (rationalValue trace.piHigh : ℝ) := highCompare
      _ = (2 ^ 48 : ℝ) * (rationalValue trace.high : ℝ) := by rw [highReal]; dsimp only [coefficient]; ring
      _ ≤ (out.val[1]!.val : ℝ) := highBound

end Navier.Stokes3ViscosityProducerCapture

/-- info: 'Navier.Stokes3ViscosityProducerCapture.viscosity_fixed_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.viscosity_fixed_encloses
