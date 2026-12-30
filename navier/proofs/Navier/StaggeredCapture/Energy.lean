import Navier.StaggeredCapture.Diffusion

/-! Work of the staggered momentum equation with moving and free-slip walls. -/

namespace Navier.StaggeredCapture

open Finset

set_option autoImplicit false
noncomputable section

inductive Boundary (A : Type)
  | freeSlip
  | noSlip (velocity : A → ℝ)

variable {A C : Type}

/-- Only tangential components use this ghost. -/
def Boundary.tangent (a : A) : Boundary A → Side
  | .freeSlip => .insulated
  | .noSlip v => .held (v a)

abbrev Ends (A : Type) := A → Boundary A × Boundary A

def work [Fintype A] [Fintype C] (u f : A → C → ℝ) : ℝ :=
  ∑ a, pairing (u a) (f a)

namespace Walls

variable [DecidableEq A] {m : Mesh A C} (w : Walls m) (ends : Ends A)

/-- A component normal to a wall meets the fixed face at full spacing.
On its pinned row it owns no tangential ghost links, even at corners. -/
def velocityLinks (a b : A) (i : C) : Link :=
  if a = b ∨ w.cut a i then .pair
  else if w.cut b i then .walls ((ends b).1.tangent a) ((ends b).2.tangent a)
  else .pair

/-- Reinstating the pinned row as zero-valued pairs contributes neither
fictitious lid work nor a spurious dissipation at corners. -/
theorem pinned_tangent (u : A → C → ℝ) (closed : w.Closed u)
    (a b : A) (hab : a ≠ b) (i : C) (fixed : w.cut a i) (nu : ℝ) :
    let e := w.velocityLinks ends a b i
    let x := u a (m.prev b i)
    e.power nu (m.g b) x (u a i) = 0 ∧ e.loss nu (m.g b) x (u a i) = 0 := by
  have neighbor := (w.transverse b a hab.symm i).trans fixed
  simp [velocityLinks, fixed, Link.power, Link.loss, closed a i fixed, closed a _ neighbor]

variable [Fintype A] [Fintype C] (nu : ℝ) (u : A → C → ℝ)

def wallPower : ℝ :=
  ∑ a, m.linkSum (w.velocityLinks ends a) nu (u a) Link.power

def dissipation : ℝ :=
  ∑ a, m.linkSum (w.velocityLinks ends a) nu (u a) Link.loss

def viscosity (a : A) : C → ℝ :=
  w.moving a (m.diffusion (w.velocityLinks ends a) nu (u a))

theorem dissipation_nonneg (h : 0 ≤ nu) : 0 ≤ w.dissipation ends nu u :=
  sum_nonneg fun _ _ => m.dissipation_nonneg _ _ _ h

/-- `add_viscosity` paired with velocity gives exactly the difference of
the two terms of `energy_rates_in`, summed over the grid. -/
theorem viscous_work (closed : w.Closed u) :
    work u (w.viscosity ends nu u) = w.wallPower ends nu u - w.dissipation ends nu u := by
  simp only [work, viscosity, moving_work w u closed, Mesh.diffusion_work,
    sum_sub_distrib, wallPower, dissipation]

def momentum (p : C → ℝ) (f : A → C → ℝ) (a : A) (i : C) : ℝ :=
  w.moving a (fun j => m.transport (m.prev a) u (u a) j - m.gradient p a j) i +
    w.viscosity ends nu u a i + w.moving a (f a) i

theorem energy_balance (closed : w.Closed u) (sol : m.Solenoidal u)
    (p : C → ℝ) (f : A → C → ℝ) :
    work u (w.momentum ends nu u p f) =
      w.wallPower ends nu u - w.dissipation ends nu u + work u f := by
  have linear (x y z : C → ℝ) :
      pairing x (fun i => y i + z i) = pairing x y + pairing x z := by
    simp only [pairing, mul_add, sum_add_distrib]
  rw [← viscous_work w ends nu u closed]
  unfold work momentum
  simp only [linear, moving_work w u closed, sum_add_distrib, m.inviscid_energy u sol, zero_add]

theorem energy_dissipates (closed : w.Closed u) (sol : m.Solenoidal u)
    (h : 0 ≤ nu) (p : C → ℝ) (f : A → C → ℝ) :
    work u (w.momentum ends nu u p f) ≤ w.wallPower ends nu u + work u f := by
  rw [energy_balance w ends nu u closed sol]
  exact add_le_add_left (sub_le_self _ (w.dissipation_nonneg ends nu u h)) _

end Walls
end
/-- info: 'Navier.StaggeredCapture.at_wall_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms at_wall_spec

/-- info: 'Navier.StaggeredCapture.Side.ghost_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Side.ghost_spec

/-- info: 'Navier.StaggeredCapture.Link.diffusion_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Link.diffusion_spec

/-- info: 'Navier.StaggeredCapture.Walls.scalar_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.scalar_mass

/-- info: 'Navier.StaggeredCapture.Walls.scalar_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.scalar_balance

/-- info: 'Navier.StaggeredCapture.Walls.energy_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.energy_balance

/-- info: 'Navier.StaggeredCapture.Walls.energy_dissipates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.energy_dissipates

/-- info: 'Navier.StaggeredCapture.Walls.scalar_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.scalar_defect

/-- info: 'Navier.StaggeredCapture.Walls.pinned_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.pinned_tangent

/-- info: 'Navier.StaggeredCapture.Walls.scalar_dissipates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.scalar_dissipates

/-- info: 'Navier.StaggeredCapture.Walls.viscous_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.viscous_work

end Navier.StaggeredCapture
