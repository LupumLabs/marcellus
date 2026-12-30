import Navier.RK3Capture.ProjectedStep
import Navier.RK3Capture.DivergencePower

/-! Signed work of the three measured potentials, without a solenoidal hypothesis. -/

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
  (x : Projection A C) (w : Walls m) (dt : Sample)

/-- The divergence of the assembled stage samples in real arithmetic. -/
def divergence (s : Stage) := m.divergence (velocity (x.step w dt) s)

/-- The coefficient on each cell divergence, in potential units. -/
def coefficient (s : Stage) (i : C) :=
  realValue (x.potential s i) -
    share s * dt.value * cellEnergy (velocity (x.step w dt) s) m i

omit [Fintype A] [Fintype C] in
/-- Each moving velocity increment is the integral of raw rates
minus the three unscaled corrections, within the write allowances. -/
theorem Run.linear {x : Projection A C} {w : Walls m} {dt : Sample}
    (h : x.Run w dt) (time : 0 < dt.value) (last : x.Finite)
    (a : A) (i : C) (moving : ¬w.cut a i) :
    |realValue ((x.field a).after i) - realValue ((x.field a).sample .First i) -
      (integrate dt.value (fun s => realValue ((x.field a).rate s i)) -
        writes (fun s => difference (x.inverse a).value
          (realValue (x.potential s (m.prev a i))) (realValue (x.potential s i))))| ≤
      Step.driftCost (x.charge w dt a) i := by
  have rate (s : Stage) : (x.step w dt a).rate s i =
      realValue ((x.field a).rate s i) - m.gradient (x.pressure dt s) a i := if_neg moving
  have effect : integrate dt.value (fun s => (x.step w dt a).rate s i) =
      integrate dt.value (fun s => realValue ((x.field a).rate s i)) -
        writes (fun s => difference (x.inverse a).value
          (realValue (x.potential s (m.prev a i))) (realValue (x.potential s i))) := by
    simp only [rate, h.correction time, integrate, writes, share]
    ring
  change |(x.step w dt a).after i - (x.step w dt a).sample .First i - _| ≤ _
  rw [← effect, Step.inexact_linear, add_sub_cancel_left]
  exact (h.bounded time last a).drift i

def divergenceTerm (d : Stage → C → ℝ) :=
  writes fun s => pairing (x.coefficient w dt s) (d s)

theorem gauge_invariant (offset : Stage → ℝ) :
    (writes fun s => pairing (fun i => x.coefficient w dt s i + offset s)
      (x.divergence w dt s)) = x.divergenceTerm w dt (x.divergence w dt) := by
  simp only [divergenceTerm, divergence, gauge]

theorem zero_divergence (sol : ∀ s, m.Solenoidal (velocity (x.step w dt) s)) :
    x.divergenceTerm w dt (x.divergence w dt) = 0 := by
  unfold Mesh.Solenoidal at sol
  simp [divergenceTerm, writes, divergence, pairing, sol]

omit [Fintype C] in
private theorem charge_cell (time : 0 < dt.value) (s : Stage) (i : C) :
    x.coefficient w dt s i = share s * dt.value *
      (x.pressure dt s i - cellEnergy (velocity (x.step w dt) s) m i) := by
  rw [coefficient, pressure, mul_sub, mul_div_cancel₀ _ (mul_pos (share_pos s) time).ne']

theorem divergence_term (time : 0 < dt.value) :
    integrate dt.value (fun s =>
      divergenceWork (m := m) (velocity (x.step w dt) s) (x.pressure dt s)) =
        x.divergenceTerm w dt (x.divergence w dt) := by
  have term (s : Stage) :
      pairing (x.coefficient w dt s) (x.divergence w dt s) =
        share s * dt.value *
          divergenceWork (m := m) (velocity (x.step w dt) s) (x.pressure dt s) := by
    rw [divergence_pairing, pairing, pairing, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [charge_cell x w dt time, mul_assoc]
    rfl
  simp only [divergenceTerm, writes, term, share, integrate]
  ring

variable [DecidableEq A] (ends : Ends A) (nu : ℝ) (f : Stage → A → C → ℝ)

/-- Discrepancy of the pre-projection rate, covering forcing,
advection and viscosity at the recorded stage samples. -/
def rateError (s : Stage) (a : A) (i : C) :=
  w.moving a ((x.field a).step.rate s) i -
    w.momentum ends nu (velocity (x.step w dt) s) (fun _ => 0) (f s) a i

def rateWork (s : Stage) :=
  work (velocity (x.step w dt) s) (x.rateError w dt ends nu f s)

omit [Fintype C] in
theorem rate_gap (s : Stage) :
    rateGap w ends nu (x.step w dt) (x.pressure dt) f s = x.rateError w dt ends nu f s := by
  funext a i
  rw [rateGap, rateError, Walls.momentum, Walls.momentum]
  change w.moving a (fun j => (x.field a).step.rate s j - m.gradient (x.pressure dt s) a j) i -
    _ = _
  by_cases cut : w.cut a i <;>
    simp only [Walls.moving, cut, Bool.false_eq_true, ↓reduceIte, Mesh.gradient, difference,
      sub_self, mul_zero]
  ring

/-- Both terms use the sampled velocity before the corresponding
stage. The potential comes from the solve after that stage's update. -/
def spatial (d : Stage → C → ℝ) :=
  x.divergenceTerm w dt d + integrate dt.value (x.rateWork w dt ends nu f)

theorem integrated_power (time : 0 < dt.value) :
    integrate dt.value (driftPower w ends nu (x.step w dt) (x.pressure dt) f) =
      x.spatial w dt ends nu f (x.divergence w dt) := by
  rw [spatial, ← divergence_term x w dt time]
  simp only [driftPower, rate_gap, rateWork, integrate]
  ring

end Binary64.Projection

/-- info: 'Navier.RK3Capture.Binary64.Projection.Run.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Run.linear

/-- info: 'Navier.RK3Capture.Binary64.Projection.gauge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.gauge_invariant

/-- info: 'Navier.RK3Capture.Binary64.Projection.divergence_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.divergence_term

/-- info: 'Navier.RK3Capture.Binary64.Projection.rate_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.rate_gap

/-- info: 'Navier.RK3Capture.Binary64.Projection.integrated_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.integrated_power

end
end Navier.RK3Capture
