import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! The finite endpoint decision uses normalized RMS units on a common grid.
The energy threshold uses the square of that grid. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude

structure EndpointUnits where
  linearNormLower : ℕ
  oddRMSErrorUpper : ℕ
  gainThreshold : ℕ

namespace EndpointUnits

def scale : ℕ := 10 ^ 9

noncomputable def normLower (c : EndpointUnits) : ℝ := c.linearNormLower / (scale : ℝ)

noncomputable def errorUpper (c : EndpointUnits) : ℝ := c.oddRMSErrorUpper / (scale : ℝ)

noncomputable def threshold (c : EndpointUnits) : ℝ := c.gainThreshold / (scale : ℝ) ^ 2

def accepts (c : EndpointUnits) : Bool :=
  let delta := Nat.sub c.linearNormLower c.oddRMSErrorUpper
  Nat.blt c.oddRMSErrorUpper c.linearNormLower && Nat.blt c.gainThreshold (Nat.mul delta delta)

theorem accepts_iff (c : EndpointUnits) : c.accepts = true ↔
    c.oddRMSErrorUpper < c.linearNormLower ∧
      c.gainThreshold < (c.linearNormLower - c.oddRMSErrorUpper) ^ 2 := by
  simp only [accepts, Bool.and_eq_true, Nat.blt_eq, pow_two, Nat.sub_eq, Nat.mul_eq]

/-- Soundness for outward enclosures and a reverse-triangle lower bound on the RMS norm. -/
theorem gain_lower {c : EndpointUnits} (hcheck : c.accepts = true) {x error endpointNorm : ℝ}
    (hlinear : c.normLower ≤ x) (herror : error ≤ c.errorUpper)
    (htriangle : x - error ≤ endpointNorm) : c.threshold < endpointNorm ^ 2 := by
  obtain ⟨hslack, hsquare⟩ := (c.accepts_iff).mp hcheck
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hnat : (c.gainThreshold : ℝ) < ((c.linearNormLower - c.oddRMSErrorUpper : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hsquare
  have hdelta : ((c.linearNormLower - c.oddRMSErrorUpper : ℕ) : ℝ) / (scale : ℝ) =
      c.normLower - c.errorUpper := by
    rw [Nat.cast_sub hslack.le, sub_div]
    rfl
  have hlower : c.normLower - c.errorUpper ≤ endpointNorm :=
    (sub_le_sub hlinear herror).trans htriangle
  calc
    c.threshold < (((c.linearNormLower - c.oddRMSErrorUpper : ℕ) : ℝ) / (scale : ℝ)) ^ 2 := by
      rw [threshold, div_pow]
      exact div_lt_div_of_pos_right hnat (pow_pos hscale _)
    _ ≤ endpointNorm ^ 2 := by
      apply pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hscale.le)
      exact hdelta.trans_le hlower

end EndpointUnits

def endpointCertificate : EndpointUnits := ⟨1353121126, 6957771, 1812150000000000000⟩

theorem endpointCertificate_accepts : endpointCertificate.accepts = true := rfl

theorem endpointCertificate_threshold : endpointCertificate.threshold = (181215 / 100000 : ℝ) := by
  norm_num [EndpointUnits.threshold, EndpointUnits.scale, endpointCertificate]

end Navier.Stokes3Analytic.FiniteAmplitude

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.EndpointUnits.gain_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.EndpointUnits.gain_lower

/-- info: 'Navier.Stokes3Analytic.FiniteAmplitude.endpointCertificate_accepts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.FiniteAmplitude.endpointCertificate_accepts
