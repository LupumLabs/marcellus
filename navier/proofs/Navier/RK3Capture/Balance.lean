import Navier.RK3Capture.Quadrature
import Navier.StaggeredCapture.Driving

/-! Space and time together, per unit cell volume. Velocities at the three
sampling times must be closed and solenoidal. The pressure solve and the
floating-point evaluation of a step are not modeled. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3 Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

/-- Moving a stage pressure correction into the rate. The gradient in
the effective rate is scaled by that stage's span before projection. -/
theorem project_stage (s : Stage) (base current dt rate gradient : ℝ) :
    let share : ℝ := match s with
      | .First => 1
      | .Second => 1/4
      | .Third => 2/3
    advance s base current dt rate - share * dt * gradient =
      advance s base current dt (rate - gradient) := by
  cases s <;> simp only [advance] <;> ring

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m) (dt : ℝ)

def energy (x : C → ℝ) : ℝ := ∑ i, x i ^ 2 / 2

section Scalar

variable (sides : A → Side × Side) (k : ℝ) (u : Stage → A → C → ℝ) (c : Step C)

/-- Mass is linear, so it has no temporal defect. -/
theorem scalar_inflow (step : c.Follows dt)
    (rate : ∀ s, c.rate s = w.scalarRate sides k (u s) (c.sample s)) :
    (∑ i, c.after i) - (∑ i, c.sample .First i) =
      integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.mass) := by
  rw [c.mass dt step]
  simp only [rate, Walls.scalar_mass]

theorem scalar_ledger (step : c.Follows dt) (sol : ∀ s, m.Solenoidal (u s))
    (rate : ∀ s, c.rate s = w.scalarRate sides k (u s) (c.sample s)) :
    energy c.after - energy (c.sample .First) =
      integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.power) -
      integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.loss) +
      c.residual dt := by
  have identify (s : Stage) :
      (∑ i, c.sample s i * c.rate s i) =
        m.linkSum (w.scalarLinks sides) k (c.sample s) Link.power -
          m.linkSum (w.scalarLinks sides) k (c.sample s) Link.loss := by
    rw [rate]
    exact w.scalar_balance sides k (u s) (sol s) (c.sample s)
  unfold energy
  rw [c.balance dt step]
  simp only [identify, integrate]
  ring

theorem scalar_loss_nonneg (time : 0 ≤ dt) (hk : 0 ≤ k) :
    0 ≤ integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.loss) :=
  integrate_nonneg time _ fun _ => m.dissipation_nonneg _ _ _ hk

end Scalar

/-- Stage velocities indexed by component, as in the padded face blocks. -/
def velocity (v : A → Step C) (s : Stage) (a : A) := (v a).sample s

section Kinetic

variable [DecidableEq A] (ends : Ends A) (nu : ℝ) (v : A → Step C)

theorem energy_ledger (p : Stage → C → ℝ) (f : Stage → A → C → ℝ)
    (step : ∀ a, (v a).Follows dt) (closed : ∀ s, w.Closed (velocity v s))
    (sol : ∀ s, m.Solenoidal (velocity v s))
    (rate : ∀ s a, (v a).rate s = w.momentum ends nu (velocity v s) (p s) (f s) a) :
    (∑ a, energy (v a).after) - (∑ a, energy (velocity v .First a)) =
      integrate dt (fun s => w.wallPower ends nu (velocity v s)) -
      integrate dt (fun s => w.dissipation ends nu (velocity v s)) +
      integrate dt (fun s => work (velocity v s) (f s)) +
      ∑ a, (v a).residual dt := by
  let power := fun s a => ∑ i, (v a).sample s i * (v a).rate s i
  have identify (s : Stage) : (∑ a, power s a) =
      w.wallPower ends nu (velocity v s) - w.dissipation ends nu (velocity v s) +
        work (velocity v s) (f s) := by
    simp only [power, rate]
    exact w.energy_balance ends nu (velocity v s) (closed s) (sol s) (p s) (f s)
  unfold energy velocity
  rw [← sum_sub_distrib]
  simp only [fun a => Step.balance (v a) dt (step a), sum_add_distrib]
  rw [integrate_sum dt power]
  simp only [identify]
  rw [integrate_split]
  rfl

theorem loss_nonneg (time : 0 ≤ dt) (h : 0 ≤ nu) :
    0 ≤ integrate dt (fun s => w.dissipation ends nu (velocity v s)) :=
  integrate_nonneg time _ fun _ => w.dissipation_nonneg ends nu _ h

end Kinetic
end
/-- info: 'Navier.RK3Capture.ledger_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ledger_rule

/-- info: 'Navier.RK3Capture.scalar_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_row

/-- info: 'Navier.RK3Capture.Step.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.quadratic

/-- info: 'Navier.RK3Capture.defect_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms defect_fourth

/-- info: 'Navier.RK3Capture.project_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms project_stage

/-- info: 'Navier.RK3Capture.scalar_inflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_inflow

/-- info: 'Navier.RK3Capture.scalar_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_ledger

/-- info: 'Navier.RK3Capture.scalar_loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scalar_loss_nonneg

/-- info: 'Navier.RK3Capture.energy_ledger' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms energy_ledger

/-- info: 'Navier.RK3Capture.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loss_nonneg

end Navier.RK3Capture
