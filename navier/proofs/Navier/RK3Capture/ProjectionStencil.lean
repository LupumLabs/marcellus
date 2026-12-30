import Navier.RK3Capture.ProjectionWork
import Navier.StaggeredCapture.SharedGradient

/-! The observed stencil residual and the divergence of the corrected velocity. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted BinaryDivergence
open Navier.ExactRoundCapture (addCost)

namespace Binary64.Projection

variable {A C : Type} {m : Mesh A C} (x : Projection A C) (w : Walls m)

def factors (a : A) := (x.inverse a).bits

/-- Closure takes place before building the right hand side. -/
def prediction (s : Stage) (a : A) (i : C) :=
  if w.cut a i then 0#u64 else x.predicted s a i

def corrected (s : Stage) (a : A) := (x.field a).next s

variable [Fintype A]

def projected (s : Stage) :=
  m.divergence (fun a i => realValue (x.corrected s a i))

/-- Two uses of the same pressure. The solver consumes `rhs`. Applying
the correction to a zero velocity and differentiating measures its
effect with the same orientation as the solver's stencil test. -/
structure Stencil (s : Stage) where
  rhs : Evaluation m x.factors (x.prediction w s)
  negative : A → C → U64
  reset : ∀ a i, w.cut a i → negative a i = 0#u64
  subtract : ∀ a i, ¬w.cut a i →
    BinaryGradient.Applied (x.inverse a).bits (x.potential s (m.prev a i))
      (x.potential s i) 0#u64 (negative a i)
  probe : Evaluation m x.factors negative
  axes : rhs.order = probe.order

namespace Stencil

variable {x w} {s : Stage} (t : x.Stencil w s)

def Finite := t.rhs.Finite ∧ t.probe.Finite

def faceCost (a : A) (i : C) :=
  if w.cut a i then 0
  else addCost (realValue (x.predicted s a i)) (realValue (t.negative a i))

/-- The measured residual against the supplied right hand side.
Both terms are decoded before addition. -/
def residual (i : C) := t.rhs.value i + t.probe.value i

def cost (i : C) :=
  m.divergenceCost t.faceCost i + (t.rhs.cost i + t.probe.cost i)

variable {dt : Sample} (run : x.Run w dt) (last : x.Finite) (finite : t.Finite)
include run last finite

theorem face_error (a : A) (i : C) :
    |realValue (x.corrected s a i) -
      (realValue (x.prediction w s a i) + realValue (t.negative a i))| ≤ t.faceCost a i := by
  rw [corrected, prediction, faceCost]
  by_cases cut : w.cut a i
  · have zero : realValue 0#u64 = 0 := by
      rw [ExactRoundCapture.value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
      simp [ExactRoundCapture.signedBy]
    rw [run.reset _ _ _ cut, t.reset _ _ cut, if_pos cut, if_pos cut, zero,
      add_zero, sub_zero, abs_zero]
  rw [if_neg cut, if_neg cut]
  exact (run.subtract s a i cut).shared (t.subtract a i cut) (run.finite_next last s a i)
    (finite.2.face a i)

/-- No bound on the quality of the solve is assumed. Two divergence rows
and the last velocity subtraction suffice, even at a periodic seam. -/
theorem error (i : C) :
    |x.projected (m := m) s i - t.residual i| ≤ t.cost i := by
  have write := m.divergence_add _ _ _ _ (t.face_error run last finite) i
  rw [projected, residual, cost]
  apply (abs_sub_le _ _ _).trans
  apply add_le_add write
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  exact add_le_add (by rw [abs_sub_comm]; exact t.rhs.error finite.1 i)
    (by rw [abs_sub_comm]; exact t.probe.error finite.2 i)

theorem observed (after : Evaluation m x.factors (x.corrected s)) (ok : after.Finite) (i : C) :
    |after.value i - t.residual i| ≤ after.cost i + t.cost i :=
  (abs_sub_le _ _ _).trans (add_le_add (after.error ok i) (t.error run last finite i))

end Stencil

end Binary64.Projection

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.face_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.face_error

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.error

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.observed

end
end Navier.RK3Capture
