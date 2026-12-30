import Navier.RK3Capture.RateReduction

/-! Finite wall and dissipation fields relative to the physical grid sums. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted

namespace EnergyWord

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] {m : Mesh A C}
  {w : Walls m} {ends : Ends A} {v : A → Step C} {f : Stage → A → C → ℝ}
  {nu volume dt : Sample} {t : Reduction nu volume} {r : EnergyWord}

private theorem channel {result : Sample} {x : Stage → Wide} {ideal cost : Stage → ℝ}
    (run : ∃ buf, Wide.read x dt buf = ok result.bits)
    (stages : ∀ s, |Wide.values x s - volume.value * ideal s| ≤ cost s) :
    |result.value - volume.value * integrate dt.value ideal| ≤
      errorBound (integrate dt.value (Wide.values x)) + integrate |dt.value| cost := by
  obtain ⟨_, read⟩ := run
  have rounding := (Wide.observed x dt read).error result.finite
  have accumulated := Reduction.weighted_bound dt.value _ _ stages
  rw [show integrate dt.value (fun s => Wide.values x s - volume.value * ideal s) =
    integrate dt.value (Wide.values x) - volume.value * integrate dt.value ideal by
      simp only [integrate]; ring] at accumulated
  exact (abs_sub_le _ _ _).trans (add_le_add rounding accumulated)

theorem Recorded.loss_estimate (h : Recorded v f dt volume t.rates r)
    (obs : t.Observed w ends v) :
    |r.dissipated.value - volume.value *
      integrate dt.value (fun s => w.dissipation ends nu.value (velocity v s))| ≤
        errorBound (integrate dt.value t.rates.loss) +
          integrate |dt.value| (fun s => (t.loss s).allowance) :=
  channel h.dissipated obs.loss

theorem Recorded.wall_estimate (h : Recorded v f dt volume t.rates r)
    (obs : t.Observed w ends v) :
    |r.wall.value - volume.value *
      integrate dt.value (fun s => w.wallPower ends nu.value (velocity v s))| ≤
        errorBound (integrate dt.value t.rates.wall) +
          integrate |dt.value| (fun s => (t.wall s).allowance) :=
  channel h.wall obs.wall

omit [DecidableEq A] in
/-- No sign hypothesis on any measured row, layer or stage is needed. -/
theorem Recorded.loss_nonneg (h : Recorded v f dt volume t.rates r)
    (time : 0 ≤ dt.value) (viscosity : 0 ≤ nu.value) (vol : 0 ≤ volume.value) :
    0 ≤ r.dissipated.value :=
  Recorded.dissipated_nonneg v f dt volume t.rates r h time (t.loss_nonneg viscosity vol)

/-- Compare the two reported channels directly to the work of the
discrete viscous operator on the stage velocities. -/
theorem Recorded.viscous_work (h : Recorded v f dt volume t.rates r)
    (obs : t.Observed w ends v) :
    |(r.wall.value - r.dissipated.value) - volume.value *
      integrate dt.value (fun s =>
        StaggeredCapture.work (velocity v s) (w.viscosity ends nu.value (velocity v s)))| ≤
        errorBound (integrate dt.value t.rates.wall) +
        errorBound (integrate dt.value t.rates.loss) + integrate |dt.value| t.charge := by
  have split : ∀ s, StaggeredCapture.work (velocity v s) (w.viscosity ends nu.value (velocity v s)) =
      w.wallPower ends nu.value (velocity v s) - w.dissipation ends nu.value (velocity v s) :=
    fun s => w.viscous_work ends nu.value _ (obs.closed s)
  have linear : ∀ a b : Stage → ℝ, integrate dt.value (fun s => a s - b s) =
      integrate dt.value a - integrate dt.value b := by
    intros
    simp only [integrate]
    ring
  simp_rw [split]
  rw [linear, mul_sub, sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  apply (add_le_add (h.wall_estimate obs) (h.loss_estimate obs)).trans
  apply le_of_eq
  simp only [Reduction.charge, integrate]
  ring

end EnergyWord

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.loss_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.loss_estimate

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.wall_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.wall_estimate

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.loss_nonneg

/-- info: 'Navier.RK3Capture.EnergyWord.Recorded.viscous_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Recorded.viscous_work

end
end Navier.RK3Capture
