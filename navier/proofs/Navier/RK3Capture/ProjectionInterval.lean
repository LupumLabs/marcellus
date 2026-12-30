import Navier.RK3Capture.ProjectionWork
import Navier.RK3Capture.QuadraticCharges

/-! An asymmetric interval for kinetic drift at positive cell volume. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted Kinetic

namespace Binary64.Projection

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  (x : Projection A C) (w : Walls m) (dt volume : Sample)

/-- Lower and upper allowances differ by half the squared bound on
each face's final drift, integrated over the volume. -/
def lowerCost :=
  volume.value * ∑ a, ∑ i, ((x.step w dt a).workCost dt.value (x.charge w dt a) i +
    Step.squareCost (x.charge w dt a) i)

def upperCost :=
  volume.value * ∑ a, ∑ i, (x.step w dt a).workCost dt.value (x.charge w dt a) i

theorem ordered (vol : 0 ≤ volume.value) :
    x.upperCost w dt volume ≤ x.lowerCost w dt volume := by
  apply mul_le_mul_of_nonneg_left _ vol
  exact sum_le_sum fun a _ => sum_le_sum fun i _ =>
    le_add_of_nonneg_right (by unfold Step.squareCost; positivity)

variable {x w dt volume} (run : x.Run w dt) (time : 0 < dt.value)
  (last : x.Finite) (vol : 0 ≤ volume.value)

include run time last vol in
theorem Run.interval :
    let drift := volume.value * ∑ a, ∑ i, (x.step w dt a).quadraticDrift dt.value i
    (-x.lowerCost w dt volume) ≤ drift ∧ drift ≤ x.upperCost w dt volume := by
  have each (a : A) (i : C) := (run.bounded time last a).interval i
  dsimp only
  constructor
  · rw [lowerCost, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ vol
    simp only [← sum_neg_distrib]
    exact sum_le_sum fun a _ => sum_le_sum fun i _ => (each a i).1
  · apply mul_le_mul_of_nonneg_left _ vol
    exact sum_le_sum fun a _ => sum_le_sum fun i _ => (each a i).2

variable [DecidableEq A] (x w dt volume) (ends : Ends A) (nu : Sample)
  (f : Stage → A → C → ℝ)

/-- Signed center of the energy residual for a supplied divergence.
This leaves the discrepancy of the nonpressure rates explicit. -/
def center (d : Stage → C → ℝ) :=
  defectEnergy (x.step w dt) dt.value volume.value +
    volume.value * x.spatial w dt ends nu.value f d

def balanceValue :=
  defectEnergy (x.step w dt) dt.value volume.value +
    perturbation w ends nu.value (x.step w dt) (x.pressure dt) f dt.value volume.value

theorem state_error (positive : 0 < dt.value) :
    x.balanceValue w dt volume ends nu f -
      x.center w dt volume ends nu f (x.divergence w dt) =
        volume.value * ∑ a, ∑ i, (x.step w dt a).quadraticDrift dt.value i := by
  rw [balanceValue, center, perturbation, x.integrated_power w dt ends nu.value f positive]
  ring

variable {x w dt volume ends nu f}

include run time last vol

/-- An interval for any measured value with a symmetric measurement
allowance. This applies before and after the residual conversion. -/
theorem Run.enclose {value allowance : ℝ}
    (measured : |value - x.balanceValue w dt volume ends nu f| ≤ allowance) :
    let center := x.center w dt volume ends nu f (x.divergence w dt)
    center - (allowance + x.lowerCost w dt volume) ≤ value ∧
      value ≤ center + (allowance + x.upperCost w dt volume) := by
  obtain ⟨lo, hi⟩ := run.interval time last vol
  rw [← x.state_error w dt volume ends nu f time] at lo hi
  obtain ⟨left, right⟩ := abs_le.mp measured
  dsimp only
  constructor <;> linarith only [lo, hi, left, right]

end Binary64.Projection

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.interval

/-- info: 'Navier.RK3Capture.Binary64.Projection.state_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.state_error

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.enclose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.enclose

end
end Navier.RK3Capture
