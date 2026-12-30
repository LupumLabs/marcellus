import Navier.StaggeredCapture.Advection
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi

/-! Zero normal velocity closes both ends of a walled axis. A moving
tangential wall changes the ghost, but cannot transport momentum across it. -/

namespace Navier.StaggeredCapture

open Finset

set_option autoImplicit false
noncomputable section

variable {A C : Type}

/-- At a seam, the lower face in storage and the upper ghost both stand at
zero. A tangential shift stays on the same side of the seam. -/
structure Walls (m : Mesh A C) where
  cut : A → C → Bool
  transverse : ∀ a b, a ≠ b → ∀ i, cut b (m.prev a i) = cut b i

section Cartesian

variable [DecidableEq A] (n : A → ℕ) [∀ a, NeZero (n a)] (g : A → ℝ)

abbrev Cell := ∀ a, Fin (n a)

def cartesian : Mesh A (Cell n) where
  next a := Equiv.addRight (Pi.single a 1)
  commute a b i := by
    change i + Pi.single b 1 + -Pi.single a 1 = i + -Pi.single a 1 + Pi.single b 1
    rw [add_right_comm]
  g := g

def box (walled : A → Bool) : Walls (cartesian n g) where
  cut b i := walled b && decide (i b = 0)
  transverse a b hab i := by
    have coord : (cartesian n g).prev a i b = i b := by
      change i b + -(Pi.single a (1 : Fin (n a)) : Cell n) b = i b
      simp [hab.symm]
    rw [coord]

end Cartesian

namespace Walls

variable {m : Mesh A C} (w : Walls m)

def Closed (u : A → C → ℝ) : Prop := ∀ a i, w.cut a i → u a i = 0

def moving (a : A) (x : C → ℝ) (i : C) : ℝ :=
  if w.cut a i then 0 else x i

theorem moving_work [Fintype C] (u : A → C → ℝ) (h : w.Closed u) (a : A) (x : C → ℝ) :
    pairing (u a) (w.moving a x) = pairing (u a) x := by
  apply sum_congr rfl
  intro i _
  unfold moving
  split
  · rename_i cut
    simp [h a i cut]
  · rfl

theorem scalar_seam (u : A → C → ℝ) (h : w.Closed u)
    (b : A) (i : C) (cut : w.cut b i) (down up : ℝ) :
    flux (m.g b) (u b i) (u b i) down up = 0 := by
  simp [flux, h b i cut]

theorem tangential_seam (u : A → C → ℝ) (h : w.Closed u)
    (a b : A) (hab : a ≠ b) (i : C) (cut : w.cut b i) (down up : ℝ) :
    flux (m.g b) (u b (m.prev a i)) (u b i) down up = 0 := by
  have paired := (w.transverse a b hab i).trans cut
  simp [flux, h b i cut, h b _ paired]

variable [Fintype A] [Fintype C]

/-- The lower and upper wall faces omitted in the momentum rows do not alter
skew-adjointness on fields with homogeneous normal data. -/
theorem skew_on_moving (u x y : A → C → ℝ) (sol : m.Solenoidal u)
    (hx : w.Closed x) (hy : w.Closed y) (a : A) :
    pairing (x a) (w.moving a (m.transport (m.prev a) u (y a))) =
      -pairing (y a) (w.moving a (m.transport (m.prev a) u (x a))) := by
  rw [moving_work w x hx, moving_work w y hy]
  exact m.skew _ (m.commute a) u sol _ _

theorem inviscid_energy (u : A → C → ℝ) (sol : m.Solenoidal u)
    (h : w.Closed u) (p : C → ℝ) :
    ∑ a, pairing (u a) (w.moving a (fun i =>
      m.transport (m.prev a) u (u a) i - m.gradient p a i)) = 0 := by
  simp only [moving_work w u h]
  exact m.inviscid_energy u sol p

end Walls
end
/-- info: 'Navier.StaggeredCapture.Mesh.transport_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.transport_row

/-- info: 'Navier.StaggeredCapture.Mesh.gradient_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.gradient_adjoint

/-- info: 'Navier.StaggeredCapture.Mesh.skew_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.skew_defect

/-- info: 'Navier.StaggeredCapture.Walls.skew_on_moving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.skew_on_moving

/-- info: 'Navier.StaggeredCapture.Walls.inviscid_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.inviscid_energy

/-- info: 'Navier.StaggeredCapture.difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_spec

/-- info: 'Navier.StaggeredCapture.Mesh.scalar_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Mesh.scalar_mass

/-- info: 'Navier.StaggeredCapture.Walls.scalar_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.scalar_seam

/-- info: 'Navier.StaggeredCapture.Walls.tangential_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Walls.tangential_seam

/-- info: 'Navier.StaggeredCapture.box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms box

end Navier.StaggeredCapture
