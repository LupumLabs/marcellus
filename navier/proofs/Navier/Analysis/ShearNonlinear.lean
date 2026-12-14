import Navier.Analysis.ShearCalibration
import Navier.Analysis.ShearQuartic

/-!
# From a stationary reference to the nonlinear supremum

The set of admissible paths may contain several solutions with one
initial datum. A different reference and backward test may be constructed
for every terminal time. Only the reference needs a series expansion.
-/

namespace Navier.Shear.Nonlinear

open Real Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Set (ℝ → H)} {C : H → ℂ} {W ψ : ℝ → H} {ε t : ℝ}

/-- Translation in the second coordinate should supply phase alignment.
The comparison must hold in the full space, including transverse competitors. -/
structure Stationary (S : Set (ℝ → H)) (C : H → ℂ) (ε t : ℝ) (W ψ : ℝ → H) : Prop where
  witness : W ∈ S
  terminal : ∀ x, ⟪ψ t, x⟫_ℝ = (C x).re
  align : ∀ v ∈ S, ∃ u ∈ S, ‖C (v t)‖ = ⟪ψ t, u t⟫_ℝ
  radial : ∃ (h : H) (μ : ℝ), W 0 = ε • h ∧ ‖h‖ = 1 ∧ ψ 0 = μ • h ∧ 1 / 16 ≤ μ
  ball : ∀ v ∈ S, ∃ k : H, v 0 = ε • k ∧ ‖k‖ ≤ 1
  compare : ∀ v ∈ S, AdjointComparison v W ψ t (fun _ => 250) (fun s => exp (11 * s))

def energies (S : Set (ℝ → H)) (C : H → ℂ) (t : ℝ) : Set ℝ :=
  (fun v : ℝ → H => ‖C (v t)‖ ^ 2) '' S

theorem Stationary.sharp (r : Stationary S C ε t W ψ)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 10^9)) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsGreatest (energies S C t) (⟪ψ t, W t⟫_ℝ ^ 2) := by
  obtain ⟨h, μ, ref, unit, radial, hμ⟩ := r.radial
  have bound : ∀ v ∈ S, ‖C (v t)‖ ≤ ⟪ψ t, W t⟫_ℝ := by
    intro v hv
    obtain ⟨u, hu, phase⟩ := r.align v hv
    obtain ⟨k, init, ball⟩ := r.ball u hu
    have gap := (r.compare u hu).input_gap ht hε init ball ref unit radial hμ
    rw [inner_sub_right] at gap
    have := hε.1
    have slack := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg k) ball (n := 2))
    rw [phase]
    exact sub_nonneg.mp (le_trans (by positivity) gap)
  constructor
  · have eq := (bound W r.witness).antisymm (by rw [r.terminal]; exact Complex.re_le_norm _)
    exact ⟨W, r.witness, congrArg (· ^ 2) eq⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (bound v hv) 2

/-- A Taylor estimate for one calibrated real branch per time suffices
for the whole energy ball and every solution selection. -/
theorem timewise_of_stationary (hε : ε ∈ Ioc (0 : ℝ) (1 / 10^9))
    (branch : ∀ t ∈ Icc (0 : ℝ) 1, ∃ W ψ, Stationary S C ε t W ψ ∧
      |⟪ψ t, W t⟫_ℝ ^ 2 - ε^2 * G t - ε^4 * quartic t| ≤ (16 / 3 * 10^36) * ε^6) :
    Timewise (fun t => sSup (energies S C t)) ε := by
  intro t ht
  obtain ⟨W, ψ, r, err⟩ := branch t ht
  simpa only [(r.sharp hε ht).csSup_eq] using err

end
end Navier.Shear.Nonlinear

/-- info: 'Navier.Shear.Nonlinear.Stationary.sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Stationary.sharp

/-- info: 'Navier.Shear.Nonlinear.timewise_of_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.timewise_of_stationary
