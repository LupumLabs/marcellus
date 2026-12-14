import Navier.Analysis.ShearAnchorPrice
import Navier.Analysis.ShearAnchorTrial

/-!
#. Conditional retiming from one forward and one adjoint solution

At the linear peak, the weak comparison bounds all competitors using the
same feasible launch whose real reading improves at the earlier time.
This comparison of two values makes no claim about a maximizing time.
-/

namespace Navier.Shear.Nonlinear.Fourier

open Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

/-- The second pair allows eight times the original tangent defect. -/
theorem trial_margins :
    (0 < (1.1817e-10 : ℝ) ∧ 1.1817e-10 + anchorLoss 1e-6 < 1.2e-10) ∧
    (0 < (2.895e-12 : ℝ) ∧ 2.895e-12 + anchorLoss 8e-6 < 1.2e-10) := by
  norm_num [anchorLoss]

/-- Section 12.2 at the exact linear peak. The gain in physical energy
is the normalized gain multiplied by the squared radius. -/
theorem one_percent_earlier {T r δ : ℝ} {W ψ : ℝ → FullEnergy} {h : FullEnergy} {D : ℝ → ℝ}
    (peak : LinearPeak T) (pair : AnchorPair forms W ψ T)
    (terminal : ∀ x, ⟪ψ T, x⟫_ℝ = (sensor x).re)
    (data : AnchorLaunch W T h (ψ 0) r) (trial : TrialDerivatives (trialReading W) D T)
    (margin : 0 < δ ∧ δ + anchorLoss r < 1.2e-10) :
    normalized (T, 0.01) + δ < normalized (T - 0.000004, 0.01) ∧
    optimum T 0.01 + 0.01^2 * δ < optimum (T - 0.000004) 0.01 := by
  have time : T ∈ Ioc (0 : ℝ) 0.648295 :=
    ⟨by linarith only [peak.time.1], by linarith only [peak.time.2]⟩
  have sat : ‖W 0‖ = 0.01 := by
    rw [data.launch, norm_smul, data.unit, mul_one, Real.norm_of_nonneg (by norm_num)]
  have feasible : W ∈ competitors forms T 0.01 :=
    ⟨sat.le, pair.w, pair.competitor time.1.le⟩
  have gain := data.earlier (by linarith only [peak.time.1]) feasible
    (anchor_reading_le pair time terminal feasible) trial
  refine ⟨by linarith only [gain, margin.2], ?_⟩
  have radius : (0 : ℝ) < 0.01 := by norm_num
  rw [← normalized_physical _ radius, ← normalized_physical _ radius]
  linarith only [gain, margin.2]

/-- At nine micro-units the quadratic comparison alone allows a larger
gain at the anchor than the trial guarantees. This is a model of the
inequality, with no assertion that the PDE realizes the competitor. -/
theorem tangent_obstruction :
    ∃ h p k : EuclideanSpace ℝ (Fin 2), ‖h‖^2 = 1 ∧ ‖k‖^2 = 1 ∧
      ⟪p, h⟫_ℝ = 1.5 ∧ ‖defect p h‖^2 = (9e-6)^2 ∧
      1.5^2 + 1.2e-10 < (1.5 + ⟪p, k - h⟫_ℝ + 0.01 * 33 * ‖k - h‖^2)^2 := by
  -- Rational unit circle parameter t = 1/200000.
  refine ⟨!₂[1, 0], !₂[1.5, 9e-6], !₂[39999999999/40000000001, 400000/40000000001], ?_⟩
  norm_num [defect, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply,
    Real.inner_apply]

end
end Navier.Shear.Nonlinear.Fourier

/-- info: 'Navier.Shear.Nonlinear.Fourier.one_percent_earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.one_percent_earlier

/-- info: 'Navier.Shear.Nonlinear.Fourier.trial_margins' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.trial_margins

/-- info: 'Navier.Shear.Nonlinear.Fourier.tangent_obstruction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.tangent_obstruction
