import Navier.RK3Capture.ScalarPower
import Navier.RK3Capture.ScalarRates
import Navier.RK3Capture.RateReduction

/-! An asymmetric interval for the integrated scalar loss from the captured binary64 rows. -/

namespace Navier.RK3Capture.Transport

open Aeneas Aeneas.Std NavierRK3Capture rk3 Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open BinaryMomentum (values)
open Weighted Finset ScalarEnergy

set_option autoImplicit false
noncomputable section

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C} {w : Walls m} {k : Sample}
  (p : Transport w k) (dt v : Sample) (u : Stage → A → C → U64) (x : Binary64.Field C)
  (e : Readings m (values ∘ u))

def dissipation :=
  v.value * integrate dt.value (loss w p.sides k.value x.step)

def predicted :=
  v.value * center w p.sides k.value p.heating x.step (values ∘ u) dt.value e

def powerCost :=
  integrate |dt.value| fun s =>
    (∑ i, |x.step.sample s i| * p.charge u x s i) + uncertainty x.step (values ∘ u) e s

def lowerCost :=
  v.value * (p.powerCost dt u x e + ∑ i, (x.step.workCost dt.value (x.charge dt.bits) i +
    Step.squareCost (x.charge dt.bits) i))

def upperCost :=
  v.value * (p.powerCost dt u x e + ∑ i, x.step.workCost dt.value (x.charge dt.bits) i)

theorem ordered (vol : 0 ≤ v.value) :
    p.upperCost dt v u x e ≤ p.lowerCost dt v u x e := by
  apply mul_le_mul_of_nonneg_left _ vol
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    le_add_of_nonneg_right (by unfold Step.squareCost; positivity))

namespace Run

variable {p dt v u x} (run : p.Run dt u x) (last : ∀ i, exponent (x.after i) < 2047)
include run last

theorem integrated :
    |integrate dt.value (discrepancy w p.sides k.value p.heating x.step (values ∘ u) e)| ≤
      p.powerCost dt u x e := by
  apply EnergyWord.Reduction.weighted_bound
  intro s
  exact (ScalarEnergy.error _ _ _ _ _ _ _ s).trans (add_le_add (run.power last s) le_rfl)

/-- Only the lower endpoint pays for the square of the write error.
A nonnegative timestep and diffusivity also give the physical floor. -/
theorem interval (time : 0 ≤ dt.value) (diffusivity : 0 ≤ k.value) (vol : 0 ≤ v.value) :
    max 0 (p.predicted dt v u x e - p.lowerCost dt v u x e) ≤ p.dissipation dt v x ∧
      p.dissipation dt v x ≤ p.predicted dt v u x e + p.upperCost dt v u x e := by
  have each (i : C) := (run.writes.bounded last).interval i
  obtain ⟨lo, hi⟩ := abs_le.mp (run.integrated e last)
  have eq := decomposition w p.sides k.value p.heating x.step (values ∘ u) dt.value e
  rw [dissipation, predicted, lowerCost, upperCost, max_le_iff]
  refine ⟨⟨mul_nonneg vol (scalar_loss_nonneg w dt.value p.sides k.value x.step time diffusivity),
    ?_⟩, ?_⟩
  · rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ vol
    rw [sub_le_comm, ← neg_sub, eq, neg_add]
    apply add_le_add (neg_le.mp lo)
    rw [← sum_neg_distrib]
    exact sum_le_sum fun i _ => neg_le.mp (each i).1
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ vol
    rw [add_comm, ← sub_le_iff_le_add, eq]
    exact add_le_add hi (sum_le_sum fun i _ => (each i).2)

end Run

/-- info: 'Navier.RK3Capture.Transport.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ordered

/-- info: 'Navier.RK3Capture.Transport.Run.integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.integrated

/-- info: 'Navier.RK3Capture.Transport.Run.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.interval

end
end Navier.RK3Capture.Transport
