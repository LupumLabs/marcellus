import Navier.RK3Capture.ProjectionStencil

/-! Centering the rounded right hand side and comparing with the observed Poisson residual. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted BinaryDivergence Finset
open Navier.ExactRoundCapture (Op addCost)

namespace Binary64.Projection.Stencil

variable {A C : Type} [Fintype A] {m : Mesh A C} {w : Walls m} {x : Projection A C}
  {s : Stage} {dt : Sample} (t : x.Stencil w s) (level : Sample)

/-- The two binary64 operations in the Poisson residual check.
The subtracted level can be an estimate of the mean. -/
def centered (i : C) := Op.sub.word (t.rhs.word i) level.bits

def report (i : C) := Op.add.word (t.probe.word i) (t.centered level i)

def rounding (i : C) :=
  addCost (t.probe.value i) (realValue (t.centered level i)) +
    addCost (t.rhs.value i) (-level.value)

theorem finite_of_report (live : ∀ i, exponent (t.report level i) < 2047) : t.Finite :=
  ⟨fun i => (Op.operands (Op.operands (live i)).2).1, fun i => (Op.operands (live i)).1⟩

theorem report_error (i : C) (live : exponent (t.report level i) < 2047) :
    |realValue (t.report level i) + level.value - t.residual i| ≤ t.rounding level i := by
  rw [show ∀ a b c : ℝ, a + b - c = a - (c - b) by intros; ring,
    residual, add_comm (t.rhs.value i), add_sub_assoc, rounding]
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (Op.add_error live)
  rw [Evaluation.value, add_sub_add_left_eq_sub]
  exact BinaryGradient.sub_error (Op.operands live).2

def allowance (i : C) := t.cost i + t.rounding level i

variable (run : x.Run w dt) (last : x.Finite)
include run last

theorem comparison (live : ∀ j, exponent (t.report level j) < 2047) (i : C) :
    |x.projected (m := m) s i - (realValue (t.report level i) + level.value)| ≤
      t.allowance level i := by
  apply (abs_sub_le _ _ _).trans
  apply add_le_add (t.error run last (t.finite_of_report level live) i)
  rw [abs_sub_comm]
  exact t.report_error level i (live i)

theorem diagnostic {p : U64} (peak : Maximum (t.report level) p)
    (finite : exponent p < 2047) (i : C) :
    |x.projected (m := m) s i - level.value| ≤ realValue p + t.allowance level i := by
  have bound := t.comparison level run last (peak.finite.mp finite) i
  rw [← sub_sub, sub_right_comm] at bound
  have le := abs_sub_le (x.projected (m := m) s i - level.value) (realValue (t.report level i)) 0
  rw [sub_zero, sub_zero] at le
  exact le.trans ((add_le_add bound (peak.upper finite i)).trans_eq (add_comm _ _))

end Binary64.Projection.Stencil

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.finite_of_report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.finite_of_report

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.report_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.report_error

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.comparison

/-- info: 'Navier.RK3Capture.Binary64.Projection.Stencil.diagnostic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Stencil.diagnostic

end
end Navier.RK3Capture
