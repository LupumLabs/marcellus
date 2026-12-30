import Navier.RK3Capture.Balance
import Navier.StaggeredCapture.Source

/-! Volume source accounting in the simultaneous RK3 step. `q` is sampled
once per cell and held fixed over all three stages. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3 Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m)
  (dt : ℝ) (sides : A → Side × Side) (k : ℝ) (q : C → ℝ) (c : Step C)

/-- A fixed rate enters the ledger once. No mesh or timestep factor
is rounded in this identity. -/
theorem integrate_fixed (x : Stage → ℝ) (r : ℝ) :
    integrate dt (fun s => x s + r) = integrate dt x + dt * r := by
  unfold integrate
  ring

theorem Step.moment (step : c.Follows dt) (z : C → ℝ) :
    pairing z c.after - pairing z (c.sample .First) =
      integrate dt (fun s => pairing z (c.rate s)) := by
  simp only [pairing, ← sum_sub_distrib, ← mul_sub, c.linear dt step]
  rw [← integrate_sum dt (fun s i => z i * c.rate s i)]
  refine sum_congr rfl fun i _ => ?_
  unfold integrate
  ring

section Scalar
variable (u : Stage → A → C → ℝ)

/-- The two additions on the right correspond to `inflow` and `source`
of the scalar ledger. No divergence constraint is needed. -/
theorem source_mass (volume : ℝ) (step : c.Follows dt)
    (rate : ∀ s, c.rate s = w.sourced sides k (u s) (c.sample s) q) :
    volume * (∑ i, c.after i) - volume * (∑ i, c.sample .First i) =
      volume * integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.mass) +
        dt * volume * ∑ i, q i := by
  rw [← mul_sub, c.mass dt step]
  simp only [rate, Walls.sourced_mass]
  rw [integrate_fixed]
  ring

/-- Scalar power samples the source against the evolving cell values.
Unlike its mass contribution this term need not be constant. -/
theorem source_energy (step : c.Follows dt)
    (rate : ∀ s, c.rate s = w.sourced sides k (u s) (c.sample s) q) :
    energy c.after - energy (c.sample .First) =
      integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.power) +
      integrate dt (fun s => pairing (c.sample s) q) -
      integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.loss) -
      integrate dt (fun s => (∑ i, c.sample s i * c.sample s i * m.divergence (u s) i) / 2) +
      c.residual dt := by
  have power (s : Stage) :
      (∑ i, c.sample s i * c.rate s i) =
        m.linkSum (w.scalarLinks sides) k (c.sample s) Link.power + pairing (c.sample s) q -
        m.linkSum (w.scalarLinks sides) k (c.sample s) Link.loss -
        (∑ i, c.sample s i * c.sample s i * m.divergence (u s) i) / 2 := by
    rw [rate]
    exact w.sourced_defect sides k (u s) (c.sample s) q
  unfold energy
  rw [c.balance dt step]
  simp only [power, integrate]
  ring

theorem source_dissipation (time : 0 ≤ dt) (hk : 0 ≤ k) (step : c.Follows dt)
    (sol : ∀ s, m.Solenoidal (u s))
    (rate : ∀ s, c.rate s = w.sourced sides k (u s) (c.sample s) q) :
    energy c.after - energy (c.sample .First) - c.residual dt ≤
      integrate dt (fun s => m.linkSum (w.scalarLinks sides) k (c.sample s) Link.power) +
        integrate dt (fun s => pairing (c.sample s) q) := by
  have div : ∀ s i, m.divergence (u s) i = 0 := sol
  rw [source_energy w dt sides k q c u step rate, add_sub_cancel_right]
  simp only [div, mul_zero, sum_const_zero, zero_div]
  have zero : integrate dt (fun _ => 0) = 0 := by simp [integrate]
  rw [zero, sub_zero]
  exact sub_le_self _ (scalar_loss_nonneg w dt sides k c time hk)

end Scalar

/-- An arbitrary compatible buoyancy exchanges kinetic energy with
a linear scalar moment. After that cancellation the only temporal
defect is kinetic. The source changes the moment by `dt ⟨z,q⟩`. -/
theorem source_coupled [DecidableEq A] (ends : Ends A) (nu : ℝ) (v : A → Step C)
    (p : Stage → C → ℝ) (z : C → ℝ) (b : A → ℝ) (slope : w.Slope z b)
    (other : Stage → A → C → ℝ)
    (scalar : c.Follows dt) (motion : ∀ a, (v a).Follows dt)
    (closed : ∀ s, w.Closed (velocity v s)) (sol : ∀ s, m.Solenoidal (velocity v s))
    (transport : ∀ s, c.rate s = w.sourced sides k (velocity v s) (c.sample s) q)
    (momentum : ∀ s a, (v a).rate s = w.momentum ends nu (velocity v s) (p s)
      (fun a i => m.buoyancy b (c.sample s) (fun _ => 0) a i + other s a i) a) :
    ((∑ a, energy (v a).after) - pairing z c.after) -
      ((∑ a, energy (velocity v .First a)) - pairing z (c.sample .First)) =
      integrate dt (fun s => w.wallPower ends nu (velocity v s) -
        w.dissipation ends nu (velocity v s) + work (velocity v s) (other s) -
        pairing z (m.diffusion (w.scalarLinks sides) k (c.sample s))) -
        dt * pairing z q + ∑ a, (v a).residual dt := by
  let force := fun s a i => m.buoyancy b (c.sample s) (fun _ => 0) a i + other s a i
  have power (s : Stage) :
      w.wallPower ends nu (velocity v s) - w.dissipation ends nu (velocity v s) +
        work (velocity v s) (force s) - pairing z (c.rate s) =
      w.wallPower ends nu (velocity v s) - w.dissipation ends nu (velocity v s) +
        work (velocity v s) (other s) -
        pairing z (m.diffusion (w.scalarLinks sides) k (c.sample s)) - pairing z q := by
    rw [transport, ← w.energy_balance ends nu _ (closed s) (sol s) (p s) (force s)]
    exact w.sourced_exchange sides k _ _ q ends nu (closed s) (sol s) (p s) z b slope (other s)
  let powerRate := fun s => w.wallPower ends nu (velocity v s) -
    w.dissipation ends nu (velocity v s) + work (velocity v s) (force s) - pairing z (c.rate s)
  have split :
      ((∑ a, energy (v a).after) - pairing z c.after) -
        ((∑ a, energy (velocity v .First a)) - pairing z (c.sample .First)) =
        integrate dt powerRate + ∑ a, (v a).residual dt := by
    rw [sub_sub_sub_comm, energy_ledger w dt ends nu v p force motion closed sol momentum,
      c.moment dt scalar z]
    unfold powerRate integrate
    ring
  rw [split]
  simp only [powerRate, power, integrate]
  ring

/-- info: 'Navier.RK3Capture.source_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_mass

/-- info: 'Navier.RK3Capture.source_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_energy

/-- info: 'Navier.RK3Capture.source_dissipation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_dissipation

/-- info: 'Navier.RK3Capture.source_coupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_coupled

end
end Navier.RK3Capture
