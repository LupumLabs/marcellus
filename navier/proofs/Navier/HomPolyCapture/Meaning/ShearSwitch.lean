import Navier.Analysis.ShearEqualWeightLoss
import Navier.HomPolyCapture.Meaning.ShearAnchored

/-! #. Transfer the one-percent finite margins to a common tangent -/

namespace Navier.HomPolyCapture.Meaning.ShearAnchored

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Crossover
open Navier.Shear.Nonlinear.Crossover.Support Set

set_option autoImplicit false
noncomputable section

/-- Replace the finite intercept and slope with the exact ones. Only the
remaining radial error is measured in units of ε³ u². -/
def corrected (T V b : ℝ) (R : ℝ → ℝ) (u q : ℝ) : ℝ :=
  score T 0.01 u q + (V - anchor T 0.01) + (b - tilt T 0.01)*u + 0.01^3 * R u * u^2

/-- No derivative of a maximizing phase is required. Every normal in the
chart pays for its adverse squared coordinate q. The single favorable
trial per u may itself be a supremum. -/
theorem switch_certificate {P : Set (ℂ × ℂ)} {T V b δ β : ℝ} {R : ℝ → ℝ}
    (p : LinearPeak T) (bounds : Bounds P 1) (pure : (0,V) ∈ pairs P) (hv : 0 < V)
    (budget : δ ∈ Ico (0 : ℝ) 0.6176) (margin : 0 < β)
    (radial : ∀ u ∈ Icc (0 : ℝ) (3/4), |R u| ≤ δ)
    (localUpper : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → ‖A‖^2 ≤ 3/4 → ∃ q : ℝ, 0 ≤ q ∧
      squared P 1 A D ≤ corrected T V b R (‖A‖^2) q + 1.1762 * 0.01^3 * q)
    (trial : ∀ u ∈ Ioc (0 : ℝ) (3/4), ∃ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 ∧
      ‖A‖^2 = u ∧ corrected T V b R u 0 ≤ squared P 1 A D)
    (away : ∀ A D : ℂ, ‖A‖^2 + ‖D‖^2 = 1 → 3/4 < ‖A‖^2 →
      squared P 1 A D + β*(‖A‖^2)^2 ≤ V+b*‖A‖^2) :
    EqualWeight P V b (min (0.01^3 * (0.6176-δ)) β) (0.01^3 * (1.1992+δ)) (3/4) := by
  refine EqualWeight.of_factored (F := fun u => corrected T V b R u 0)
    (Λ := fun u => 0.01^3 * (loss T 0.01 u - R u))
    bounds pure hv (by linarith only [budget.2]) (by linarith only [budget.1])
    margin (by norm_num) ?_ ?_ ?_ away trial
  · intro u hu
    unfold corrected
    rw [factored T 0.01 (by linarith only [hu.2] : u ≤ 1)]
    ring
  · intro u hu
    obtain ⟨lo, hi⟩ := loss_bounds p ⟨hu.1, by linarith only [hu.2]⟩
    obtain ⟨neg, pos⟩ := abs_le.mp (radial u hu)
    exact ⟨by linarith only [lo, pos], by linarith only [hi, neg]⟩
  · intro A D unit inside
    obtain ⟨q, hq, cap⟩ := localUpper A D unit inside
    apply cap.trans
    unfold corrected
    linarith only [phase_bound p ⟨sq_nonneg _, inside⟩ hq]

end
end Navier.HomPolyCapture.Meaning.ShearAnchored

/-- info: 'Navier.HomPolyCapture.Meaning.ShearAnchored.switch_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearAnchored.switch_certificate
