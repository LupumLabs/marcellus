import Navier.Analysis.ShearJetIdentification
import Navier.ShearJetCapture.Replay
import Navier.HomPolyCapture.Meaning.ShearBranch

/-! #. Timing the reoptimized Fourier reading -/

namespace Navier.ShearJetCapture

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Fourier
open Navier.HomPolyCapture.Meaning Set Filter Topology

set_option autoImplicit false

variable {T ε : ℝ}

theorem coefficient (ht : T ∈ Ioo (0.598 : ℝ) 0.7) : correction T = quartic T :=
  witness.identify (replay_sound accepted) ShearBranch.valid_margins ht

theorem time_derivatives (ht : T ∈ Ioo (0.598 : ℝ) 0.7) (i : ℕ) :
    iteratedDeriv i correction T = iteratedDeriv i quartic T := by
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t h
  exact coefficient h

theorem slope (peak : LinearPeak T) :
    -deriv correction T ∈ Icc (0.74845239 : ℝ) 0.74845241 := by
  have ht : T ∈ Ioo (0.598 : ℝ) 0.7 := ⟨by linarith [peak.time.1], by linarith [peak.time.2]⟩
  have eq := time_derivatives ht 1
  rw [iteratedDeriv_one, iteratedDeriv_one] at eq
  rw [eq]
  exact ShearRetiming.slope peak

/-- The unique maximum of the physical weak optimum on the closed window
precedes the exact linear peak. -/
theorem earlier (peak : LinearPeak T) (he : ε ∈ Ioc (0 : ℝ) (1 / 10^25)) :
    ∃ p, WindowPeak T ε p ∧ (∀ t ∈ Icc (0.598 : ℝ) 0.7, t ≠ p → optimum t ε < optimum p ε) ∧
      T-p ∈ Icc (0.0746 * ε^2) (0.094 * ε^2) := by
  obtain ⟨p, win⟩ := window_peak ShearBranch.valid_margins peak
    ((abs_of_pos he.1).le.trans (he.2.trans (by norm_num)))
  exact ⟨p, win, fun _ ht => win.physical he.1 ht,
    win.earlier ShearBranch.valid_margins peak he (slope peak)⟩

end Navier.ShearJetCapture

/-- info: 'Navier.ShearJetCapture.coefficient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.coefficient

/-- info: 'Navier.ShearJetCapture.time_derivatives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.time_derivatives

/-- info: 'Navier.ShearJetCapture.slope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.slope

/-- info: 'Navier.ShearJetCapture.earlier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ShearJetCapture.earlier
