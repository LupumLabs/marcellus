import Navier.RK3Capture.ProjectionInterval
import Navier.RK3Capture.CertifiedEnergy

/-! EnergyLedger residual from finite rows, measured potentials and stage reductions. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic Binary64 Viscous

namespace EnergyWord

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] {m : Mesh A C}
  (x : Projection A C) (w : Walls m) (ends : Ends A) (dt : Sample)
  {nu volume : Sample} (f : Stage → A → C → ℝ) (t : Reduction nu volume) (r : EnergyWord)

/-- Inputs from the stage calls and the ledger. Closure and finite
velocity words follow from these observations. -/
structure Projected : Prop where
  time : 0 < dt.value
  vol : 0 ≤ volume.value
  run : x.Run w dt
  recorded : Recorded (x.step w dt) f dt volume t.rates r
  traversal : nu.value ≠ 0 → Isolated w ∧
    ∀ s, (visits (t.layers s)).Perm (movingFaces w ends (velocity (x.step w dt) s))

def projectionCost :=
  diagnosticBound (x.step w dt) f dt t

variable {x w ends dt f t r} (h : Projected x w ends dt f t r)
include h

theorem Projected.final : x.Finite :=
  Measured.finite (u := fun a => (x.field a).after) h.recorded.after

theorem Projected.observed : t.Observed w ends (x.step w dt) :=
  ⟨h.run.closed, h.traversal⟩

theorem Projected.measurement :
    let center := x.center w dt volume ends nu f (x.divergence w dt)
    let cost := projectionCost x w dt f t
    center - (cost + x.lowerCost w dt volume) ≤ r.remainder ∧
      r.remainder ≤ center + (cost + x.upperCost w dt volume) :=
  h.run.enclose h.time h.final h.vol (ends := ends) (nu := nu) (f := f)
    (EnergyWord.measurement (x.pressure dt) h.recorded h.observed)

/-- The reported residual includes one further rounding, at the
exact signed sum of the five measured entries. -/
theorem Projected.interval {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    let center := x.center w dt volume ends nu f (x.divergence w dt)
    let cost := errorBound r.remainder + projectionCost x w dt f t
    center - (cost + x.lowerCost w dt volume) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume) :=
  h.run.enclose h.time h.final h.vol (ends := ends) (nu := nu) (f := f)
    (measured_error (x.pressure dt) h.recorded h.observed actual finite)

theorem Projected.error {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    |realValue word - x.center w dt volume ends nu f (x.divergence w dt)| ≤
      errorBound r.remainder + projectionCost x w dt f t + x.lowerCost w dt volume := by
  obtain ⟨lo, hi⟩ := h.interval actual finite
  have order := x.ordered w dt volume h.vol
  rw [abs_le]
  constructor <;> linarith only [lo, hi, order]

/-- Strict separation at both overflow midpoints suffices. No
observation of the residual or its scratch buffer is required. -/
theorem Projected.finite
    (room : let center := x.center w dt volume ends nu f (x.divergence w dt)
            let cost := projectionCost x w dt f t
            (-ExactRoundCapture.overflow) < center - (cost + x.lowerCost w dt volume) ∧
              center + (cost + x.upperCost w dt volume) < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧ (∀ scratch, Ledger.read r.terms scratch = ok word) ∧
      |realValue word - x.center w dt volume ends nu f (x.divergence w dt)| ≤
        errorBound r.remainder + projectionCost x w dt f t + x.lowerCost w dt volume := by
  obtain ⟨word, read⟩ := r.residual
  obtain ⟨lo, hi⟩ := h.measurement
  have finite := read.correct.finite.mpr
    (abs_lt.mpr ⟨room.1.trans_le lo, hi.trans_lt room.2⟩)
  exact ⟨word, finite, read.runs, h.error (read.runs default) finite⟩

end EnergyWord

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.final

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.measurement

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.interval

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.error

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.finite

end
end Navier.RK3Capture
