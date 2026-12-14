import Navier.CyclicTail.PeakDerivatives
import Navier.CyclicTail.PeakPadding
import Navier.CyclicTail.PeakTimes

/-!
# Center evidence on the deleted sector

The two measured vectors and the cap normal live in the fixed sector,
extended by zero on the deleted cube. The derivative actions are those of
the unprojected Gramian. They include every outgoing mode.
-/

namespace Navier.CyclicTail.Lattice.Relaxation.Transient

open ContinuousLinearMap Symmetry Navier.Analysis.MeasuredOrbit
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

variable {u z : Lattice}

def flowGram (t : ℝ) := adjoint (weightedFlow t) * weightedFlow t

def deletedFixed (x : Lattice) : Prop := exterior 2 x = x ∧ candidate x = x

/-- The normal of the hyperplane can differ from both measured vectors. -/
def CenterCount : Prop :=
  ∃ w : Lattice, deletedFixed w ∧ ∀ x : Lattice, deletedFixed x → ⟪w, x⟫_ℝ = 0 →
    ‖weightedFlow center x‖ ^ 2 ≤ 0.966 * ‖x‖ ^ 2

private theorem same_derivative {A B : ℝ → Lattice →L[ℝ] Lattice}
    (da : Differentiable ℝ A) (db : Differentiable ℝ B)
    (eq : ∀ t, A t u = B t u) (t : ℝ) : deriv A t u = deriv B t u := by
  have du := hasDerivAt_const (𝕜 := ℝ) t u
  have h := (da t).hasDerivAt.clm_apply du
  rw [show (fun s => A s u) = (fun s => B s u) from funext eq] at h
  simpa using h.unique ((db t).hasDerivAt.clm_apply du)

theorem deleted_derivatives (input : deletedFixed u) :
    (∀ t, deriv candidateGram t u = deriv flowGram t u) ∧
    (∀ t, deriv (deriv candidateGram) t u = deriv (deriv flowGram) t u) := by
  have eq (t : ℝ) : candidateGram t u = flowGram t u :=
    (candidate_gram_of_deleted t input.1 input.2).1
  have analytic (t : ℝ) : AnalyticAt ℝ flowGram t := gram_analytic t
  have first := same_derivative candidateGram_family.diff
    (fun t => (analytic t).differentiableAt) eq
  have second := same_derivative candidateGram_family.diff₂
    (fun t => (analytic t).deriv.differentiableAt) first
  exact ⟨first, second⟩

/-- Projection preserves the entire measured orbit, hence also the two
derivative actions. Only the value is needed for the correction. -/
theorem measurements_of_deleted (input : deletedFixed u) (correction : deletedFixed z)
    (actions : CenterActions flowGram u z) (count : CenterCount) :
    Measurements candidateGram u z := by
  have eq (t : ℝ) : candidateGram t u = flowGram t u :=
    (candidate_gram_of_deleted t input.1 input.2).1
  have corr : candidateGram center z = flowGram center z :=
    (candidate_gram_of_deleted center correction.1 correction.2).1
  obtain ⟨first, second⟩ := deleted_derivatives input
  refine ⟨?_, ?_, fun t ht => (candidateGram_caps t ht).1,
    fun t ht => (candidateGram_caps t ht).2.1, fun t ht => (candidateGram_caps t ht).2.2⟩
  · refine ⟨actions.unit, ?_, ?_, ?_, ?_, ?_, ?_, actions.size, ?_, ?_⟩ <;>
      simp only [ray, Navier.Analysis.ReducedCurvature.forcing,
        Navier.Analysis.ReducedCurvature.shift_apply, eq, first, second, corr]
    · exact actions.value
    · exact actions.residual
    · exact actions.slope
    · exact actions.first
    · exact actions.second
    · exact actions.fixed
    · exact actions.energy
    · exact actions.solve
  · obtain ⟨w, hw, cap⟩ := count
    refine ⟨w, fun x hx => ?_⟩
    rw [candidateGram_form]
    exact candidate_cap_of_deleted (by norm_num [center]) hw.1 hw.2
      (fun y hy fy => cap y ⟨hy, fy⟩) x hx

end
end Navier.CyclicTail.Lattice.Relaxation.Transient

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.measurements_of_deleted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.measurements_of_deleted

/-- info: 'Navier.CyclicTail.Lattice.Relaxation.Transient.deleted_derivatives' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.Relaxation.Transient.deleted_derivatives
