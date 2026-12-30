import Navier.RK3Capture.QuadraticCharges
import Navier.RK3Capture.DivergencePairing

/-! Half the scalar squared, with signed divergence readings at the transport samples. -/

namespace Navier.RK3Capture.ScalarEnergy

open Finset NavierRK3Capture rk3 Navier.StaggeredCapture

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} (w : Walls m)
  (sides : A → Side × Side) (k : ℝ) (q : C → ℝ) (c : Step C)
  (u : Stage → A → C → ℝ) (dt : ℝ)

abbrev Readings (m : Mesh A C) (u : Stage → A → C → ℝ) :=
  ∀ s, DivergenceEstimate (m.divergence (u s))

def supply (s : Stage) :=
  m.linkSum (w.scalarLinks sides) k (c.sample s) Link.power + pairing (c.sample s) q

def loss (s : Stage) :=
  m.linkSum (w.scalarLinks sides) k (c.sample s) Link.loss

def square (s : Stage) (i : C) := c.sample s i * c.sample s i

def gap (s : Stage) := pairing (c.sample s) (rateError c w sides k q u s)

/-- The velocity in the conservative scalar flux need not be solenoidal. -/
theorem power (s : Stage) :
    pairing (c.sample s) (c.rate s) =
      supply w sides k q c s - loss w sides k c s -
        pairing (square c s) (m.divergence (u s)) / 2 + gap w sides k q c u s := by
  have split : gap w sides k q c u s = pairing (c.sample s) (c.rate s) -
      pairing (c.sample s) (w.sourced sides k (u s) (c.sample s) q) := by
    simp only [gap, pairing, rateError, mul_sub, sum_sub_distrib]
  rw [split, w.sourced_defect]
  unfold supply loss square pairing
  ring

variable (e : Readings m u)

/-- The unknown constant in a divergence reading cancels against
the centered square. Keep the measured part with its sign. -/
def observed (s : Stage) := (e s).value (square c s) / 2

def uncertainty (s : Stage) := (e s).cost (square c s) / 2

def discrepancy (s : Stage) :=
  gap w sides k q c u s - (pairing (square c s) (m.divergence (u s)) / 2 - observed c u e s)

theorem error (s : Stage) :
    |discrepancy w sides k q c u e s| ≤ |gap w sides k q c u s| + uncertainty c u e s := by
  apply (abs_sub _ _).trans
  apply add_le_add le_rfl
  rw [observed, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    ((e s).bound (square c s) (Kinetic.total_zero (m := m) (u s))) (by norm_num)

/-- Predicted diffusive loss per cell volume. The RK3 time defect
is signed and uses the rates actually presented to the state writes. -/
def center :=
  integrate dt (fun s => supply w sides k q c s - observed c u e s) + c.residual dt -
    (energy c.after - energy (c.sample .First))

theorem decomposition :
    integrate dt (loss w sides k c) - center w sides k q c u dt e =
      integrate dt (discrepancy w sides k q c u e) + ∑ i, c.quadraticDrift dt i := by
  rw [center, c.inexact_balance dt]
  simp only [power w sides k q c u, discrepancy, integrate]
  ring

/-- info: 'Navier.RK3Capture.ScalarEnergy.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms power

/-- info: 'Navier.RK3Capture.ScalarEnergy.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms error

/-- info: 'Navier.RK3Capture.ScalarEnergy.decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decomposition

end
end Navier.RK3Capture.ScalarEnergy
