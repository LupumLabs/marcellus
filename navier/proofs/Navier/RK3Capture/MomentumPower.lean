import Navier.StaggeredCapture.MomentumGrid
import Navier.RK3Capture.PeakEnergy

/-! From the recorded push and the two rate passes to kinetic work at all three stages. -/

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

variable {A C : Type} [Fintype A] [DecidableEq A] {m : Mesh A C}
  (x : Projection A C) (w : Walls m) (ends : Ends A) (nu : Sample)
  (f : Stage → A → C → ℝ)

/-- On every moving face the input to the convection loop is
precisely the rounded push used to account for driven work.
Raw rate words on fixed normals do not enter this contract. -/
structure Momentum where
  grid : BinaryMomentum.Grid m x.factors
  boundaries : grid.walls.ends = ends
  push : Stage → A → C → U64
  applied : ∀ s a i, ¬w.cut a i → realValue (push s a i) = f s a i
  rows : ∀ s, grid.Applied w (x.faces s) nu.bits (push s) (fun a => (x.field a).rate s)

namespace Momentum

variable {x w ends nu f} (k : x.Momentum w ends nu f) {dt : Sample}

def charge (s : Stage) := k.grid.cost w (x.faces s) nu.bits (k.push s)

/-- Closure and finite rates are consequences of the projection
trace and final velocities. No per-instruction premise is needed. -/
theorem safe (run : x.Run w dt) (last : x.Finite) (s : Stage) (a : A) (i : C)
    (moving : ¬w.cut a i) :
    (k.grid.lane w (x.faces s) nu.bits (k.push s) a i).Safe (Fintype.card A) :=
  ((k.rows s).finite_iff.mp (run.finite_rate last s)) a i moving

theorem force (s : Stage) :
    w.momentum k.grid.walls.ends nu.value (velocity (x.step w dt) s) (fun _ => 0)
        (BinaryMomentum.values (k.push s)) =
      w.momentum ends nu.value (velocity (x.step w dt) s) (fun _ => 0) (f s) := by
  rw [k.boundaries]
  funext a i
  by_cases cut : w.cut a i
  · simp [Walls.momentum, Walls.moving, cut]
  · simp only [Walls.momentum, Walls.moving, if_neg cut, BinaryMomentum.values,
      k.applied s a i cut]

theorem rate (run : x.Run w dt) (last : x.Finite) (s : Stage) (a : A) (i : C) :
    |x.rateError w dt ends nu.value f s a i| ≤ k.charge s a i := by
  rw [rateError, ← k.force s]
  exact (k.rows s).error (run.closed s) (run.finite_rate last s) a i

variable [Fintype C]

def stageCost (s : Stage) :=
  ∑ a, ∑ i, |realValue ((x.field a).sample s i)| * k.charge s a i

theorem power (run : x.Run w dt) (last : x.Finite) (s : Stage) :
    |x.rateWork w dt ends nu.value f s| ≤ k.stageCost s := by
  rw [rateWork, work, stageCost]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  rw [pairing]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (k.rate run last s a i) (abs_nonneg _)

def cost (dt volume : Sample) := volume.value * integrate dt.value k.stageCost

theorem integrated (run : x.Run w dt) (last : x.Finite) (time : 0 < dt.value)
    {volume : Sample} (vol : 0 ≤ volume.value) :
    |volume.value * integrate dt.value (x.rateWork w dt ends nu.value f)| ≤
      k.cost dt volume := by
  have bound := EnergyWord.Reduction.weighted_bound dt.value _ _ (k.power run last)
  rw [abs_of_pos time] at bound
  rw [abs_mul, abs_of_nonneg vol]
  exact mul_le_mul_of_nonneg_left bound vol

end Momentum
end Binary64.Projection

/-- info: 'Navier.RK3Capture.Binary64.Projection.Momentum.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Momentum.safe

/-- info: 'Navier.RK3Capture.Binary64.Projection.Momentum.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Momentum.rate

/-- info: 'Navier.RK3Capture.Binary64.Projection.Momentum.power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Momentum.power

/-- info: 'Navier.RK3Capture.Binary64.Projection.Momentum.integrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Momentum.integrated

end
end Navier.RK3Capture
