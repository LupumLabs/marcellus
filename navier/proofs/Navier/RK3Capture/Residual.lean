import Navier.RK3Capture.Source

/-! Measure the gap between a completed scalar step and the real
discretization. These identities apply to any finite stage samples and
rates, without exact projection or exact evaluation of the update. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3 Navier.StaggeredCapture
set_option autoImplicit false
noncomputable section

variable {C : Type} (c : Step C) (dt : ℝ)

/-- A state write comes after the stage blend. Its error propagates
only through subsequent blends. -/
def writes (q : Stage → ℝ) := q .First / 6 + 2 * q .Second / 3 + q .Third

namespace Step

/-- The new stage value minus the real result of applying the captured
formula to the same inputs, including its rounded rate. -/
def updateError (i : C) : Stage → ℝ
  | .First => c.sample .Second i - advance .First (c.sample .First i) 0 dt (c.rate .First i)
  | .Second => c.sample .Third i -
      advance .Second (c.sample .First i) (c.sample .Second i) dt (c.rate .Second i)
  | .Third => c.after i -
      advance .Third (c.sample .First i) (c.sample .Third i) dt (c.rate .Third i)

/-- State errors propagate through the remaining convex combinations.
These coefficients differ from the weights on rate errors. -/
def updateDrift (i : C) : ℝ :=
  writes (c.updateError dt i)

theorem inexact_linear (i : C) :
    c.after i - c.sample .First i =
      integrate dt (fun s => c.rate s i) + c.updateDrift dt i := by
  simp only [integrate, updateDrift, writes, updateError, advance]
  ring

theorem drift_zero (step : c.Follows dt) (i : C) : c.updateDrift dt i = 0 := by
  have h := c.inexact_linear dt i
  rw [c.linear dt step i, eq_comm] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem inexact_mass [Fintype C] :
    (∑ i, c.after i) - (∑ i, c.sample .First i) =
      integrate dt (fun s => ∑ i, c.rate s i) + ∑ i, c.updateDrift dt i := by
  rw [← sum_sub_distrib]
  simp only [inexact_linear c dt, sum_add_distrib]
  rw [integrate_sum dt c.rate]

end Step

variable {A : Type} [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m)
  (sides : A → Side × Side) (k : ℝ) (q : C → ℝ) (u : Stage → A → C → ℝ)

def rateError (s : Stage) (i : C) : ℝ :=
  c.rate s i - w.sourced sides k (u s) (c.sample s) q i

def wallMass (s : Stage) : ℝ :=
  m.linkSum (w.scalarLinks sides) k (c.sample s) Link.mass

/-- The three signed wall rates use the same stage samples as the step.
Even a carrier with residual divergence conserves transported mass. -/
theorem rate_decomposition (s : Stage) :
    (∑ i, c.rate s i) = wallMass c w sides k s + (∑ i, q i) +
      ∑ i, rateError c w sides k q u s i := by
  simp only [wallMass, rateError, sum_sub_distrib, Walls.sourced_mass]
  ring

def transportError (volume : ℝ) : ℝ :=
  volume * (integrate dt (fun s => ∑ i, rateError c w sides k q u s i) +
    ∑ i, c.updateDrift dt i)

theorem mass_decomposition (volume : ℝ) :
    volume * (∑ i, c.after i) - volume * (∑ i, c.sample .First i) -
      volume * integrate dt (wallMass c w sides k) - dt * volume * (∑ i, q i) =
      transportError c dt w sides k q u volume := by
  rw [← mul_sub, c.inexact_mass dt]
  simp only [rate_decomposition c w sides k q u, transportError, integrate]
  ring

theorem transport_error_zero (volume : ℝ) (step : c.Follows dt)
    (rate : ∀ s, c.rate s = w.sourced sides k (u s) (c.sample s) q) :
    transportError c dt w sides k q u volume = 0 := by
  simp [transportError, Step.drift_zero c dt step, rateError, rate, integrate]

/-- info: 'Navier.RK3Capture.Step.inexact_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.inexact_mass

/-- info: 'Navier.RK3Capture.mass_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mass_decomposition

/-- info: 'Navier.RK3Capture.transport_error_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transport_error_zero

end
end Navier.RK3Capture
