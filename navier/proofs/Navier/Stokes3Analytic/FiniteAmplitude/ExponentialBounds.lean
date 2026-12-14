import Navier.Stokes3Analytic.Continuation
import Mathlib.Tactic.NormNum

/-! Outward exponential bounds for the benchmark endpoint. Range reduction keeps each Taylor
argument in `[0, 1]`. The Taylor upper bound includes the remainder, and the final power
is compared with a rational upper endpoint in the kernel. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

def endpointSlopeExpUpper : ℕ := 9229890733 * 10 ^ 21

def endpointStrainExpUpper : ℕ := 6713592235

private theorem exp_nat_mul_lt_of_taylorUpper {n m : ℕ} {x upper bound : ℚ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hn : 0 < n)
    (hTaylor : Continuation.taylorUpperQ n x ≤ upper) (hPower : upper ^ m < bound) :
    Real.exp ((m : ℝ) * (x : ℝ)) < (bound : ℝ) := by
  have hTaylorReal : Real.exp (x : ℝ) ≤ (upper : ℝ) := by
    apply (Continuation.exp_le_taylorUpper (by exact_mod_cast hx₀) (by exact_mod_cast hx₁) hn).trans
    rw [← Continuation.taylorUpperQ_cast]
    exact_mod_cast hTaylor
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) hTaylorReal m).trans_lt (by exact_mod_cast hPower)

/-- Upper endpoint for `exp (λ T)` at `λ = 31/4`, `T = 46/5`. -/
theorem exp_endpoint_slope_lt :
    Real.exp ((31 / 4 : ℝ) * (46 / 5)) < (endpointSlopeExpUpper : ℝ) := by
  have h := exp_nat_mul_lt_of_taylorUpper (n := 14) (m := 128)
    (x := 713 / 1280) (upper := 174548289843765 / 10 ^ 14)
    (bound := (endpointSlopeExpUpper : ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Upper endpoint for `exp (S T)` at `S = 4919/2000`, `T = 46/5`. -/
theorem exp_endpoint_strain_lt :
    Real.exp ((4919 / 2000 : ℝ) * (46 / 5)) < (endpointStrainExpUpper : ℝ) := by
  have h := exp_nat_mul_lt_of_taylorUpper (n := 14) (m := 32)
    (x := 113137 / 160000) (upper := 202811390434037 / 10 ^ 14)
    (bound := (endpointStrainExpUpper : ℚ))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Navier.Stokes3Analytic.FiniteAmplitude

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.exp_endpoint_slope_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.exp_endpoint_slope_lt

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.exp_endpoint_strain_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.exp_endpoint_strain_lt
