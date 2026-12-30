import Navier.RK3Capture.Residual

/-! Kinetic balance for the stage values actually sampled, including
errors in the stage updates, rates and divergence constraint. -/

namespace Navier.RK3Capture

open Finset NavierRK3Capture rk3 Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

variable {A C : Type}

namespace Step

variable (v : Step C) (dt : ℝ)

/-- Perturbation to the intermediate sample relative to taking all
preceding updates exactly at the recorded rates. -/
def sampleDrift (i : C) : Stage → ℝ
  | .First => 0
  | .Second => v.updateError dt i .First
  | .Third => v.updateError dt i .First / 4 + v.updateError dt i .Second

/-- The final perturbation changes the kinetic energy. Earlier
perturbations also change the velocity used to charge work. -/
def quadraticDrift (i : C) : ℝ :=
  (v.after i - v.updateDrift dt i / 2) * v.updateDrift dt i -
    integrate dt (fun s => v.sampleDrift dt i s * v.rate s i)

theorem inexact_quadratic (i : C) :
    v.after i ^ 2 / 2 - v.sample .First i ^ 2 / 2 =
      integrate dt (fun s => v.sample s i * v.rate s i) +
        defect dt (v.rate .First i) (v.rate .Second i) (v.rate .Third i) +
        v.quadraticDrift dt i := by
  simp only [quadraticDrift, sampleDrift, updateDrift, writes, updateError, advance, integrate, defect]
  ring

theorem quadraticDrift_zero (step : v.Follows dt) (i : C) : v.quadraticDrift dt i = 0 := by
  have h := v.inexact_quadratic dt i
  rw [v.quadratic dt step i, eq_comm] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem inexact_balance [Fintype C] :
    energy v.after - energy (v.sample .First) =
      integrate dt (fun s => pairing (v.sample s) (v.rate s)) +
        v.residual dt + ∑ i, v.quadraticDrift dt i := by
  rw [energy, energy, ← sum_sub_distrib]
  simp only [inexact_quadratic v dt, sum_add_distrib, residual, pairing]
  rw [integrate_sum dt (fun s i => v.sample s i * v.rate s i)]

end Step

namespace Kinetic

variable [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m)

def advectionLoss (u : A → C → ℝ) (a : A) : ℝ :=
  (∑ i, u a i * u a i * ((m.divergence u (m.prev a i) + m.divergence u i) / 2)) / 2

/-- Projection and central advection couple to the same cell divergence.
The advection contribution is signed. -/
def divergenceWork (u : A → C → ℝ) (p : C → ℝ) : ℝ :=
  pairing p (m.divergence u) - ∑ a, advectionLoss (m := m) u a

theorem divergence_zero (u : A → C → ℝ) (p : C → ℝ) (sol : m.Solenoidal u) :
    divergenceWork (m := m) u p = 0 := by
  unfold Mesh.Solenoidal at sol
  simp [divergenceWork, pairing, advectionLoss, sol]

theorem inviscid (u : A → C → ℝ) (p : C → ℝ) (closed : w.Closed u) :
    (∑ a, pairing (u a) (w.moving a (fun i =>
      m.transport (m.prev a) u (u a) i - m.gradient p a i))) =
        divergenceWork (m := m) u p := by
  have charge (a : A) :
      pairing (u a) (m.transport (m.prev a) u (u a)) = -advectionLoss (m := m) u a := by
    have both := m.skew_defect (m.prev a) (m.commute a) u (u a) (u a)
    unfold advectionLoss
    linarith only [both]
  have split (x y z : C → ℝ) :
      pairing x (fun i => y i - z i) = pairing x y - pairing x z := by
    simp only [pairing, mul_sub, sum_sub_distrib]
  simp only [Walls.moving_work w u closed, split, sum_sub_distrib, charge, sum_neg_distrib,
    m.gradient_adjoint, divergenceWork]
  ring

variable [DecidableEq A] (ends : Ends A) (nu : ℝ)

theorem power (u : A → C → ℝ) (p : C → ℝ) (f : A → C → ℝ) (closed : w.Closed u) :
    work u (w.momentum ends nu u p f) =
      w.wallPower ends nu u - w.dissipation ends nu u + work u f +
        divergenceWork (m := m) u p := by
  have linear (x y z : C → ℝ) :
      pairing x (fun i => y i + z i) = pairing x y + pairing x z := by
    simp only [pairing, mul_add, sum_add_distrib]
  rw [← w.viscous_work ends nu u closed, ← inviscid w u p closed]
  unfold work Walls.momentum
  simp only [linear, sum_add_distrib, Walls.moving_work w u closed]
  ring

variable (v : A → Step C) (p : Stage → C → ℝ) (f : Stage → A → C → ℝ)

/-- Compare the effective rate, including pressure, with the exact
stencil evaluated at the same stage samples. -/
def rateGap (s : Stage) (a : A) (i : C) : ℝ :=
  (v a).rate s i - w.momentum ends nu (velocity v s) (p s) (f s) a i

def driftPower (s : Stage) : ℝ :=
  divergenceWork (m := m) (velocity v s) (p s) +
    work (velocity v s) (rateGap w ends nu v p f s)

theorem stage (s : Stage) (closed : w.Closed (velocity v s)) :
    (∑ a, pairing (velocity v s a) ((v a).rate s)) =
      w.wallPower ends nu (velocity v s) - w.dissipation ends nu (velocity v s) +
        work (velocity v s) (f s) + driftPower w ends nu v p f s := by
  have split : work (velocity v s) (rateGap w ends nu v p f s) =
      (∑ a, pairing (velocity v s a) ((v a).rate s)) -
        work (velocity v s) (w.momentum ends nu (velocity v s) (p s) (f s)) := by
    simp only [rateGap, work, pairing, mul_sub, sum_sub_distrib]
  rw [driftPower, split, power w ends nu _ _ _ closed]
  ring

variable (dt volume : ℝ)

def defectEnergy : ℝ := volume * ∑ a, (v a).residual dt

def perturbation : ℝ :=
  volume * ((∑ a, ∑ i, (v a).quadraticDrift dt i) +
    integrate dt (driftPower w ends nu v p f))

/-- Exact balance at recorded samples. No assumption that the pressure
solve leaves exactly zero divergence. -/
theorem balance (closed : ∀ s, w.Closed (velocity v s)) :
    volume * (∑ a, energy (v a).after) - volume * (∑ a, energy (velocity v .First a)) +
      volume * integrate dt (fun s => w.dissipation ends nu (velocity v s)) -
      volume * integrate dt (fun s => work (velocity v s) (f s)) -
      volume * integrate dt (fun s => w.wallPower ends nu (velocity v s)) =
        defectEnergy v dt volume + perturbation w ends nu v p f dt volume := by
  rw [← mul_sub, ← sum_sub_distrib]
  have charge (a : A) := (v a).inexact_balance dt
  simp only [velocity, charge, sum_add_distrib]
  rw [integrate_sum dt (fun s a => pairing ((v a).sample s) ((v a).rate s))]
  have eq (s : Stage) := stage w ends nu v p f s (closed s)
  unfold velocity at eq ⊢
  simp only [eq, defectEnergy, perturbation, integrate]
  ring

theorem perturbation_zero (step : ∀ a, (v a).Follows dt)
    (sol : ∀ s, m.Solenoidal (velocity v s))
    (rate : ∀ s a, (v a).rate s = w.momentum ends nu (velocity v s) (p s) (f s) a) :
    perturbation w ends nu v p f dt volume = 0 := by
  have exactUpdate (a : A) := (v a).quadraticDrift_zero dt (step a)
  have div (s : Stage) := divergence_zero (velocity v s) (p s) (sol s)
  simp [perturbation, exactUpdate, driftPower, div, rateGap, rate, work, pairing, integrate]

end Kinetic

/-- info: 'Navier.RK3Capture.Step.inexact_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.inexact_quadratic

/-- info: 'Navier.RK3Capture.Step.quadraticDrift_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.quadraticDrift_zero

/-- info: 'Navier.RK3Capture.Step.inexact_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.inexact_balance

/-- info: 'Navier.RK3Capture.Kinetic.inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.inviscid

/-- info: 'Navier.RK3Capture.Kinetic.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.power

/-- info: 'Navier.RK3Capture.Kinetic.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.balance

/-- info: 'Navier.RK3Capture.Kinetic.perturbation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Kinetic.perturbation_zero

end
end Navier.RK3Capture
