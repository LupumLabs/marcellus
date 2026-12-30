import Navier.RK3Capture.MomentumPower
import Navier.RK3Capture.ProjectionCases

/-! Derive schedule-independent rates in stage order from the two captured passes. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic Binary64

variable {A C : Type} [Fintype A] [DecidableEq A] {m : Mesh A C} {w : Walls m}
  {x y : Projection A C} {ends : Ends A} {nu dt : Sample} {f : Stage → A → C → ℝ}
  {k : x.Momentum w ends nu f} {l : y.Momentum w ends nu f}

namespace Binary64.Projection.Momentum

/-- The axis order is physical input to the rounded fold. A change
in slab or worker assignment need not change this order. Agreement
on the push is bitwise since real equality forgets signed zeros. -/
structure SameData (k : x.Momentum w ends nu f) (l : y.Momentum w ends nu f) : Prop where
  base : ∀ a i, ¬w.cut a i → (x.field a).sample .First i = (y.field a).sample .First i
  push : ∀ s a i, ¬w.cut a i → k.push s a i = l.push s a i
  potential : x.potential = y.potential
  inverse : x.inverse = y.inverse
  walls : k.grid.walls = l.grid.walls
  order : k.grid.order = l.grid.order

namespace SameData

variable (same : k.SameData l)
include same

theorem rates (s : Stage) (samples : ∀ a, (x.field a).sample s = (y.field a).sample s)
    (a : A) (i : C) (moving : ¬w.cut a i) :
    (x.field a).rate s i = (y.field a).rate s i := by
  have sample : x.faces s = y.faces s := funext samples
  have lane : k.grid.lane w (x.faces s) nu.bits (k.push s) a i =
      l.grid.lane w (y.faces s) nu.bits (l.push s) a i := by
    simp only [BinaryMomentum.Grid.lane, BinaryMomentum.Grid.direction,
      BinaryMomentum.Grid.select, sample, same.walls, same.order, same.push s a i moving,
      factors, same.inverse]
  apply (k.rows s a i moving).same
  rw [lane]
  exact l.rows s a i moving

theorem inputs (left : x.Run w dt) (right : y.Run w dt) : x.SameInputs y w := by
  have samples := (left.agree_by_stage right same.base same.rates same.potential same.inverse).1
  exact ⟨same.base, fun s => same.rates s (samples s), same.potential, same.inverse⟩

end SameData
end Binary64.Projection.Momentum

namespace EnergyWord

variable [Fintype C] {volume : Sample} {t u : Reduction nu volume} {r q : EnergyWord}
  (h : Projected x w ends dt f t r)
include h

/-- The momentum rate arrays may start out unrelated. At positive
viscosity the separate Wide work reductions must still agree. -/
theorem Projected.momentum_agree (other : Projected y w ends dt f u q)
    (same : k.SameData l) (rates : nu.value ≠ 0 → t.rates = u.rates) :
    r.before.bits = q.before.bits ∧ r.after.bits = q.after.bits ∧
    r.driven.bits = q.driven.bits ∧ r.dissipated.bits = q.dissipated.bits ∧
    r.wall.bits = q.wall.bits ∧
    ∃ word, ∀ a b, Ledger.read r.terms a = ok word ∧ Ledger.read q.terms b = ok word :=
  h.agree other (same.inputs h.run other.run) rates

end EnergyWord

/-- info: 'Navier.RK3Capture.Binary64.Projection.Momentum.SameData.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Momentum.SameData.inputs

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_agree

end
end Navier.RK3Capture
