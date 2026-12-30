import Navier.StaggeredCapture.MomentumDirection

/-! A slab-independent momentum estimate on the physical moving faces. -/

namespace Navier.StaggeredCapture

open Aeneas Aeneas.Std Result WP NavierStaggeredCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset
open Navier.ExactSumCapture (realValue)
open Navier.SourceProofs.Word (exponent)

namespace BinaryMomentum.Grid

variable {A C : Type} [Fintype A] [DecidableEq A] {m : Mesh A C} {g : A → U64}
  (p : Grid m g) (w : Walls m) (u : A → C → U64) (nu : U64) (push : A → C → U64)

/-- Outside the row's axis range the selector is never read. -/
def select (a : A) (j : ℕ) := if h : j < Fintype.card A then p.order ⟨j, h⟩ else a

def lane (a : A) (i : C) : Lane :=
  ⟨push a i, u a i, nu, fun j => p.direction w u a (p.select a j) i⟩

omit [DecidableEq A] in
theorem sum_axes (a : A) (f : A → ℝ) :
    (∑ j ∈ range (Fintype.card A), f (p.select a j)) = ∑ b, f b := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv p.order
  intro j
  simp only [select, dif_pos j.isLt]

theorem lane_target (closed : w.Closed (values u)) (a : A) (i : C) (moving : ¬w.cut a i) :
    (p.lane w u nu push a i).target (Fintype.card A) =
      w.momentum p.walls.ends (realValue nu) (values u) (fun _ => 0) (values push) a i := by
  have adv := p.sum_axes a fun b =>
    ((p.direction w u a b i).advect (u a i)).increment.target
  have diff := p.sum_axes a fun b =>
    (((p.direction w u a b i).diffuse nu).increment (.input (u a i))).target
  simp only [Lane.target, Lane.advect, Lane.diffuse, lane, adv, diff]
  simp only [p.transport w u _ _ i closed, p.diffusion w u, Walls.momentum, Walls.viscosity,
    Walls.moving, if_neg moving, Mesh.gradient, difference, sub_self, mul_zero, sub_zero,
    Mesh.transport, Mesh.diffusion, values]
  ring

def cost (a : A) (i : C) : ℝ :=
  if w.cut a i then 0 else ((p.lane w u nu push a i).result (Fintype.card A)).radius

/-- Slab placement can vary by pass. Each moving face must have
one complete sweep followed by one diffusion update. The rate at a
fixed face is discarded by the velocity closure. -/
def Applied (output : A → C → U64) : Prop :=
  ∀ a i, ¬w.cut a i → (p.lane w u nu push a i).Applied (Fintype.card A) (output a i)

namespace Applied

variable {p w u nu push} {output : A → C → U64} (h : p.Applied w u nu push output)
include h

theorem same {other : A → C → U64} (also : p.Applied w u nu push other)
    (a : A) (i : C) (moving : ¬w.cut a i) : output a i = other a i :=
  (h a i moving).same (also a i moving)

theorem finite_iff :
    (∀ a i, ¬w.cut a i → exponent (output a i) < 2047) ↔
      ∀ a i, ¬w.cut a i → (p.lane w u nu push a i).Safe (Fintype.card A) :=
  ⟨fun ok a i moving => (h a i moving).finite_iff.mp (ok a i moving),
    fun safe a i moving => (h a i moving).finite_iff.mpr (safe a i moving)⟩

variable (closed : w.Closed (values u))
  (finite : ∀ a i, ¬w.cut a i → exponent (output a i) < 2047)
include closed finite

theorem error (a : A) (i : C) :
    |w.moving a (values output a) i -
      w.momentum p.walls.ends (realValue nu) (values u) (fun _ => 0) (values push) a i| ≤
      p.cost w u nu push a i := by
  by_cases cut : w.cut a i
  · simp [cost, Walls.momentum, Walls.viscosity, Walls.moving, cut]
  · rw [← p.lane_target w u nu push closed a i cut, cost, if_neg cut, Walls.moving, if_neg cut]
    exact (h a i cut).error (finite a i cut)

/-- Signed work against any closed test velocity is stable under
the captured row rounding. The input field itself is one choice. -/
theorem work_error [Fintype C] (test : A → C → ℝ) (pinned : w.Closed test) :
    |work test (values output) -
      work test (w.momentum p.walls.ends (realValue nu) (values u) (fun _ => 0) (values push))| ≤
      ∑ a, ∑ i, |test a i| * p.cost w u nu push a i := by
  rw [work, work, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  rw [← w.moving_work _ pinned a (values output a), pairing, pairing, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.error closed finite a i) (abs_nonneg _)

end Applied
end BinaryMomentum.Grid

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.lane_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.lane_target

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.Applied.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.Applied.same

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.Applied.finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.Applied.finite_iff

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.Applied.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.Applied.error

/-- info: 'Navier.StaggeredCapture.BinaryMomentum.Grid.Applied.work_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryMomentum.Grid.Applied.work_error

end
end Navier.StaggeredCapture
