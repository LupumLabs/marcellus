import Max.Hypotheses.Electrostatics.PolarResidualSupport
import Max.Hypotheses.Electrostatics.PolarWeight

/-! # Uniform row tolerances at the captured integer boundary -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

open Aeneas Aeneas.Std Result MaxStripSource.strip Polynomial

set_option autoImplicit false

variable {D m : U32} {w : U64} {ε : ℝ} {L : ℝ[X] →ₗ[ℝ] ℝ}

theorem uniform_budget (run : spectral_residual_weight D m = ok (some w))
    (rows : ∀ d, m.val < d → d ≤ D.val → |L (normalized d)| ≤ ε) :
    residual L m.val D.val ≤ w.val * ε := by
  have h := residual_le (ε := fun _ => ε) rows
  rw [← Finset.sum_mul, (residual_weight_sum run).2] at h
  exact h

/-- The same word controls both absolute errors. The localized test
spends one additional degree and retains the dependence on the cutoff. -/
theorem captured_errors (run : spectral_residual_weight D m = ok (some w))
    (rows : ∀ d, m.val < d → d ≤ D.val → |L (normalized d)| ≤ ε) (b : ℝ) :
    (∀ f : ℝ[X], 2*f.natDegree ≤ D.val →
      |L (f^2) - mean (f^2*density L m.val)| ≤ w.val * ε * mean (f^2)) ∧
    (∀ f : ℝ[X], 2*f.natDegree+1 ≤ D.val →
      |L ((C b-X)*f^2) - mean ((C b-X)*f^2*density L m.val)| ≤
        (1+|b|) * (w.val * ε) * mean (f^2)) := by
  have band := (residual_weight_sum run).1.le
  have budget := uniform_budget run rows
  exact ⟨square_error band budget, localized_error band budget b⟩

/-- info: 'Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap.captured_errors'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms captured_errors

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
