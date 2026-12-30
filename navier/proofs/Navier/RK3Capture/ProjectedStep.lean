import Navier.RK3Capture.ProjectionInputs

/-! The unscaled pressure correction becomes part of the effective stage rate. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted

namespace Binary64.Projection

variable {A C : Type} {m : Mesh A C} (x : Projection A C) (w : Walls m) (dt : Sample)

/-- The exact stage span turns the measured potential into an
effective pressure. No such division is evaluated in binary64. -/
def pressure (s : Stage) (i : C) : ℝ :=
  realValue (x.potential s i) / (share s * dt.value)

def step (a : A) : Step C where
  sample := (x.field a).step.sample
  after := (x.field a).step.after
  rate s := w.moving a fun i =>
    (x.field a).step.rate s i - m.gradient (x.pressure dt s) a i

def charge (a : A) (s : Stage) (i : C) :=
  if w.cut a i then 0
  else (x.field a).charge dt.bits s i +
    BinaryGradient.charge (x.inverse a).bits (x.potential s (m.prev a i))
      (x.potential s i) (x.predicted s a i)

private theorem positive_zero : realValue 0#u64 = 0 := by
  rw [ExactRoundCapture.value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
  simp [ExactRoundCapture.signedBy]

theorem error_eq (a : A) (s : Stage) (i : C) :
    (x.step w dt a).updateError dt.value i s =
      realValue ((x.field a).next s i) - advance s (realValue ((x.field a).sample .First i))
        (realValue ((x.field a).sample s i)) dt.value ((x.step w dt a).rate s i) := by
  cases s <;> rfl

variable {x w dt} (h : x.Run w dt)
include h

theorem Run.closed (s : Stage) : w.Closed (velocity (x.step w dt) s) := by
  intro a i cut
  change realValue ((x.field a).sample s i) = 0
  rw [h.pinned _ _ _ cut, positive_zero]

theorem Run.closed_after : w.Closed (fun a => (x.step w dt a).after) := by
  intro a i cut
  change realValue ((x.field a).next .Third i) = 0
  rw [h.reset _ _ _ cut, positive_zero]

private theorem fixed (a : A) (s : Stage) (i : C) (cut : w.cut a i) :
    (x.step w dt a).updateError dt.value i s = 0 := by
  rw [error_eq, h.reset _ _ _ cut, h.pinned .First _ _ cut, h.pinned _ _ _ cut,
    positive_zero]
  have rate : (x.step w dt a).rate s i = 0 := if_pos cut
  rw [rate]
  cases s <;> simp [advance]

variable (time : 0 < dt.value)
include time

theorem Run.correction (s : Stage) (a : A) (i : C) :
    difference (x.inverse a).value (realValue (x.potential s (m.prev a i)))
      (realValue (x.potential s i)) =
      share s * dt.value * m.gradient (x.pressure dt s) a i := by
  rw [h.spacing, Mesh.gradient, difference, difference, pressure, pressure, ← sub_div,
    mul_left_comm (share s * dt.value) (m.g a),
    mul_div_cancel₀ _ (mul_pos (share_pos s) time).ne']

theorem Run.effective (s : Stage) (a : A) (i : C) (moving : ¬w.cut a i) :
    let b := realValue ((x.field a).sample .First i)
    let u := realValue ((x.field a).sample s i)
    let r := realValue ((x.field a).rate s i)
    advance s b u dt.value ((x.step w dt a).rate s i) =
      advance s b u dt.value r -
        difference (x.inverse a).value (realValue (x.potential s (m.prev a i)))
          (realValue (x.potential s i)) := by
  dsimp only
  rw [h.correction time]
  have rate : (x.step w dt a).rate s i =
      realValue ((x.field a).rate s i) - m.gradient (x.pressure dt s) a i := if_neg moving
  rw [rate]
  symm
  cases s <;> exact project_stage _ _ _ _ _ _

/-- One allowance for the captured advance and one for the measured
projection. An imperfect solve is allowed at each stage. -/
theorem Run.bounded (last : x.Finite) (a : A) :
    (x.step w dt a).Bounded dt.value (x.charge w dt a) := by
  intro s i
  by_cases cut : w.cut a i
  · rw [fixed h a s i cut, abs_zero, charge, if_pos cut]
  rw [error_eq, h.effective time s a i cut, charge, if_neg cut, add_comm]
  have grad := (h.subtract s a i cut).error (h.finite_next last s a i)
  have update := (h.update s a i cut).error (h.finite_prediction last s a i cut)
  apply (abs_sub_le _ _ _).trans
  apply add_le_add grad
  unfold Sample.value
  rw [sub_sub_sub_cancel_right]
  exact update

end Binary64.Projection

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.closed

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.correction

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.bounded

end
end Navier.RK3Capture
