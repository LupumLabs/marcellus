import Navier.Stokes3ViscosityProducerCapture.Producer

/-! Successful-call controls retain exact physical units and signed conversion. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3ViscosityProducerCapture.ProducerRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

def twentieth : Exact := ⟨1#i128, 20#i128⟩
def zeroViscosity : Exact := ⟨0#i128, 1#i128⟩

/-- This is exact rational 1/20 and the common period 30, with physical coefficient pi/300. -/
theorem physical_period_thirty (out : Array I64 2#usize)
    (called : row.viscosity_fixed twentieth 30#i64 = ok (.Ok out)) :
    (out.val[0]!.val : ℝ) ≤ (2 ^ 48 : ℝ) * Real.pi / 300 ∧
      (2 ^ 48 : ℝ) * Real.pi / 300 ≤ (out.val[1]!.val : ℝ) := by
  have bound := viscosity_fixed_encloses twentieth 30#i64 out (by decide) (by decide) (by decide) called
  norm_num [twentieth] at bound ⊢
  ring_nf at bound ⊢
  exact bound

/-- Nonnegative viscosity includes zero without changing the source refusal contract. -/
theorem zero_contains_zero (period : I64) (out : Array I64 2#usize) (positive : 0 < period.val)
    (called : row.viscosity_fixed zeroViscosity period = ok (.Ok out)) :
    (out.val[0]!.val : ℝ) ≤ 0 ∧ 0 ≤ (out.val[1]!.val : ℝ) := by
  have bound := viscosity_fixed_encloses zeroViscosity period out (by decide) (by decide) positive called
  norm_num [zeroViscosity] at bound ⊢
  exact bound

/-- A real negative source constructor return feeds the signed rounding theorem. -/
theorem negative_fixed_source : ∃ input,
    CertificateRational.new (-3)#i128 5#u128 = ok (.Ok input) ∧ Valid input ∧
      rationalValue input = -3 / 5 ∧
      ∀ out : Array I128 2#usize, row.fixed input = ok (.Ok out) →
        (out.val[0]!.val : ℚ) ≤ -(3 * (2 ^ 48 : ℚ)) / 5 ∧
          -(3 * (2 ^ 48 : ℚ)) / 5 ≤ (out.val[1]!.val : ℚ) := by
  obtain ⟨reply, call, input, same, valid, value, _⟩ :=
    spec_imp_exists (new_spec (-3)#i128 5#u128 (by decide))
  rw [same] at call
  have numeratorValue : ((-3)#i128).val = -3 := by decide
  have denominatorValue : (5#u128).val = 5 := by decide
  have exactValue : rationalValue input = -3 / 5 := by
    simpa only [numeratorValue, denominatorValue, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using value
  refine ⟨input, call, valid, exactValue, ?_⟩
  intro out fixedCall
  have bound := fixed_encloses input out valid fixedCall
  have units : (2 ^ 48 : ℚ) * rationalValue input = -(3 * (2 ^ 48 : ℚ)) / 5 := by
    rw [exactValue]
    ring
  rw [units] at bound
  norm_num at bound ⊢
  exact bound

end Navier.Stokes3ViscosityProducerCapture.ProducerRegressions

/-- info: 'Navier.Stokes3ViscosityProducerCapture.ProducerRegressions.physical_period_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.ProducerRegressions.physical_period_thirty

/-- info: 'Navier.Stokes3ViscosityProducerCapture.ProducerRegressions.zero_contains_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.ProducerRegressions.zero_contains_zero

/-- info: 'Navier.Stokes3ViscosityProducerCapture.ProducerRegressions.negative_fixed_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3ViscosityProducerCapture.ProducerRegressions.negative_fixed_source
