import Navier.RK3Capture.ScalarGrid
import Navier.RK3Capture.UpdateDrift

/-! Link the captured transport and update rows at every stage, independent of slab ownership. -/

namespace Navier.RK3Capture.Transport

open Aeneas Aeneas.Std NavierRK3Capture rk3 Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open BinaryMomentum (values)
open Weighted Finset

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] {m : Mesh A C} {w : Walls m} {k : Sample}
  (p : Transport w k) (dt : Sample) (u : Stage → A → C → U64) (x : Binary64.Field C)

structure Run : Prop where
  closed : ∀ s, w.Closed (values (u s))
  rows : ∀ s, p.Applied (u s) (x.sample s) (x.rate s)
  writes : x.Scalar dt.bits

def charge (s : Stage) (i : C) := (p.result (u s) (x.sample s) i).radius

namespace Run

variable {p dt u x} (run : p.Run dt u x)
include run

/-- With the same scalar input and carrier words, each stage's
captured calls determine the next stage, including signed zeros. -/
theorem agree {y : Binary64.Field C} (other : p.Run dt u y)
    (start : x.sample .First = y.sample .First) : x = y := by
  have rates (s : Stage) (same : x.sample s = y.sample s) : x.rate s = y.rate s := by
    have xs := run.rows s
    rw [same] at xs
    exact xs.same (other.rows s)
  have next (s : Stage) (same : x.sample s = y.sample s) : x.next s = y.next s := by
    funext i
    apply (run.writes s i).same
    rw [start, same, rates s same]
    exact other.writes _ _
  have second : x.sample .Second = y.sample .Second := next .First start
  have third : x.sample .Third = y.sample .Third := next .Second second
  apply run.writes.agree other.writes start
  funext s
  apply rates
  cases s <;> assumption

variable (last : ∀ i, exponent (x.after i) < 2047)
include last

theorem safe (s : Stage) (i : C) : (p.result (u s) (x.sample s) i).safe :=
  ((run.rows s).finite_iff i).mp (run.writes.operands last s i).2

theorem rate (s : Stage) (i : C) :
    |rateError x.step w p.sides k.value p.heating (values ∘ u) s i| ≤ p.charge u x s i :=
  (run.rows s).error i (run.closed s) (run.writes.operands last s i).2

variable [Fintype C]

theorem mass (s : Stage) :
    |∑ i, rateError x.step w p.sides k.value p.heating (values ∘ u) s i| ≤
      ∑ i, p.charge u x s i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => run.rate last s i)

theorem power (s : Stage) :
    |pairing (x.step.sample s) (rateError x.step w p.sides k.value p.heating (values ∘ u) s)| ≤
      ∑ i, |x.step.sample s i| * p.charge u x s i := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (run.rate last s i) (abs_nonneg _)

end Run

/-- info: 'Navier.RK3Capture.Transport.Run.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.agree

/-- info: 'Navier.RK3Capture.Transport.Run.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.safe

/-- info: 'Navier.RK3Capture.Transport.Run.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.mass

/-- info: 'Navier.RK3Capture.Transport.Run.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.power

end
end Navier.RK3Capture.Transport
