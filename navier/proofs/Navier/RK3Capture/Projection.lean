import Navier.RK3Capture.UpdateDrift
import Navier.RK3Capture.GroupSamples
import Navier.StaggeredCapture.BinaryGradient

/-! Compose captured binary64 row calls across the three velocity projections. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted

namespace Binary64

/-- The potential is the unscaled output of each elliptic solve.
The rate is the value fed to RK3 before the pressure correction. -/
structure Projection (A C : Type) where
  field : A → Field C
  inverse : A → Sample
  predicted : Stage → A → C → U64
  potential : Stage → C → U64

namespace Projection

variable {A C : Type} {m : Mesh A C} (x : Projection A C) (w : Walls m) (dt : Sample)

/-- On each moving face the result of the stage loop is the input
to the pressure loop. Only assembled velocities are pinned. The
worker's raw scratch and rate on a wall face need not be finite. -/
structure Run : Prop where
  spacing : ∀ a, (x.inverse a).value = m.g a
  initial : ∀ a i, w.cut a i → (x.field a).sample .First i = 0#u64
  reset : ∀ s a i, w.cut a i → (x.field a).next s i = 0#u64
  update : ∀ s a i, ¬w.cut a i →
    Updated s dt.bits ((x.field a).sample .First i) ((x.field a).sample s i)
      ((x.field a).rate s i) (x.predicted s a i)
  subtract : ∀ s a i, ¬w.cut a i →
    BinaryGradient.Applied (x.inverse a).bits (x.potential s (m.prev a i))
      (x.potential s i) (x.predicted s a i) ((x.field a).next s i)

def Finite := ∀ a i, exponent ((x.field a).after i) < 2047

variable {x w dt} (h : x.Run w dt)
include h

theorem Run.pinned (s : Stage) (a : A) (i : C) (cut : w.cut a i) :
    (x.field a).sample s i = 0#u64 := by
  cases s
  · exact h.initial a i cut
  · exact h.reset .First a i cut
  · exact h.reset .Second a i cut

/-- The assembled velocities agree across row and worker assignments.
There is no comparison of the discarded normal rates or predictions. -/
theorem Run.agree_by_stage {y : Projection A C} (k : y.Run w dt)
    (base : ∀ a i, ¬w.cut a i → (x.field a).sample .First i = (y.field a).sample .First i)
    (rates : ∀ s, (∀ a, (x.field a).sample s = (y.field a).sample s) →
      ∀ a i, ¬w.cut a i → (x.field a).rate s i = (y.field a).rate s i)
    (potential : x.potential = y.potential) (inverse : x.inverse = y.inverse) :
    (∀ s a, (x.field a).sample s = (y.field a).sample s) ∧
      ∀ a, (x.field a).after = (y.field a).after := by
  have first (a : A) : (x.field a).sample .First = (y.field a).sample .First := by
    funext i
    by_cases cut : w.cut a i
    · rw [h.initial a i cut, k.initial a i cut]
    · exact base a i cut
  have next (s : Stage) (equal : ∀ a, (x.field a).sample s = (y.field a).sample s) (a : A) :
      (x.field a).next s = (y.field a).next s := by
    funext i
    by_cases cut : w.cut a i
    · rw [h.reset s a i cut, k.reset s a i cut]
    have predicted : x.predicted s a i = y.predicted s a i := by
      apply (h.update s a i cut).same
      rw [first, equal, rates s equal a i cut]
      exact k.update _ _ _ cut
    apply (h.subtract s a i cut).same
    rw [predicted, potential, inverse]
    exact k.subtract _ _ _ cut
  have second (a : A) : (x.field a).sample .Second = (y.field a).sample .Second :=
    next .First first a
  have third (a : A) : (x.field a).sample .Third = (y.field a).sample .Third :=
    next .Second second a
  refine ⟨?_, fun a => next .Third third a⟩
  intro s
  cases s
  · exact first
  · exact second
  · exact third

theorem Run.agree {y : Projection A C} (k : y.Run w dt)
    (base : ∀ a i, ¬w.cut a i → (x.field a).sample .First i = (y.field a).sample .First i)
    (rates : ∀ s a i, ¬w.cut a i → (x.field a).rate s i = (y.field a).rate s i)
    (potential : x.potential = y.potential) (inverse : x.inverse = y.inverse) :
    (∀ s a, (x.field a).sample s = (y.field a).sample s) ∧
      ∀ a, (x.field a).after = (y.field a).after :=
  h.agree_by_stage k base (fun s _ => rates s) potential inverse

variable (last : x.Finite)
include last

theorem Run.finite_next (s : Stage) (a : A) (i : C) :
    exponent ((x.field a).next s i) < 2047 := by
  by_cases cut : w.cut a i
  · rw [h.reset s a i cut]
    decide
  have previous (j : Stage) (later : j ≠ .First)
      (finite : exponent ((x.field a).next j i) < 2047) :
      exponent ((x.field a).sample j i) < 2047 := by
    have u := ((h.subtract j a i cut).inputs finite).1
    exact ((h.update j a i cut).inputs u).2.2.2.resolve_left later
  have three := previous .Third (by intro eq; cases eq) (last a i)
  cases s
  · exact previous .Second (by intro eq; cases eq) three
  · exact three
  · exact last a i

theorem Run.finite_prediction (s : Stage) (a : A) (i : C) (moving : ¬w.cut a i) :
    exponent (x.predicted s a i) < 2047 :=
  ((h.subtract s a i moving).inputs (h.finite_next last s a i)).1

theorem Run.finite_sample (s : Stage) (a : A) (i : C) :
    exponent ((x.field a).sample s i) < 2047 := by
  by_cases cut : w.cut a i
  · rw [h.pinned s a i cut]
    decide
  obtain ⟨base, _, _, used⟩ := (h.update s a i cut).inputs (h.finite_prediction last s a i cut)
  exact used.elim (by rintro rfl; exact base) id

theorem Run.finite_rate (s : Stage) (a : A) (i : C) (moving : ¬w.cut a i) :
    exponent ((x.field a).rate s i) < 2047 :=
  ((h.update s a i moving).inputs (h.finite_prediction last s a i moving)).2.2.1

end Projection
end Binary64

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.agree

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.finite_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.finite_next

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.finite_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.finite_sample

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.finite_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.finite_rate

end
end Navier.RK3Capture
