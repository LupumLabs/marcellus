import Navier.RK3Capture.SampledEnergy

/-! Explicit dependence of the projected energy bound on three measured maxima. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset Weighted Kinetic Binary64 DivergenceEstimate

variable {A C : Type} [Fintype A] [Fintype C] {m : Mesh A C}
  {x : Projection A C} {w : Walls m} {dt : Sample} {a b : Sample}

namespace Binary64.Projection

/-- Coefficient of the measured peak at this stage. Constant
potentials in excess of the kinetic contribution give zero. -/
def sensitivity (x : Projection A C) (w : Walls m) (dt : Sample) (s : Stage) :=
  ∑ i, |centered (x.coefficient w dt s) i|

namespace Readings

variable {r : x.Readings w} (p : r.Peaks a b)

def Peaks.height : Stage → ℝ
  | .First => p.initial.value
  | .Second => p.first.value
  | .Third => p.second.value

def rowCost (r : x.Readings w) (a b : Sample) : Stage → C → ℝ
  | .First => r.initial.cost
  | .Second => r.first.allowance a
  | .Third => r.second.allowance b

def Peaks.charge (dt : Sample) :=
  writes fun s => x.sensitivity w dt s * p.height s +
    ∑ i, |centered (x.coefficient w dt s) i| * r.rowCost a b s i

theorem Peaks.split (run : x.Run w dt) (last : x.Finite) :
    sampleCost (r.peaks run last p) = p.charge dt := by
  have radius (s : Stage) (i : C) :
      (r.peaks run last p s).radius i = p.height s + r.rowCost a b s i := by
    cases s <;> rfl
  rw [sampleCost, Peaks.charge]
  congr 1
  funext s
  simp only [DivergenceEstimate.cost, radius, mul_add, sum_add_distrib, ← sum_mul, sensitivity]

theorem Peaks.bound (run : x.Run w dt) (last : x.Finite) :
    |x.divergenceTerm w dt (x.divergence w dt)| ≤ p.charge dt := by
  have h := sample_error (r.peaks run last p)
  rwa [peaks_work, sub_zero, p.split run last] at h

end Readings

variable [DecidableEq A]

def rateCenter (x : Projection A C) (w : Walls m) (dt volume : Sample)
    (ends : Ends A) (nu : Sample) (f : Stage → A → C → ℝ) :=
  defectEnergy (x.step w dt) dt.value volume.value +
    volume.value * integrate dt.value (x.rateWork w dt ends nu.value f)

theorem peak_center {r : x.Readings w} (p : r.Peaks a b) (run : x.Run w dt)
    (last : x.Finite) (volume : Sample) (ends : Ends A) (nu : Sample)
    (f : Stage → A → C → ℝ) :
    observedCenter volume ends nu f (r.peaks run last p) =
      x.rateCenter w dt volume ends nu f := by
  rw [observedCenter, peaks_work, zero_add, rateCenter]

end Binary64.Projection

namespace EnergyWord

open Projection

variable [DecidableEq A] {ends : Ends A} {nu volume : Sample} {f : Stage → A → C → ℝ}
  {t : Reduction nu volume} {r : EnergyWord} (h : Projected x w ends dt f t r)
  {obs : x.Readings w} (p : obs.Peaks a b)

include h

/-- Three scalar maxima suffice in place of the signed readings.
Only the last conversion depends on the exact ledger remainder. -/
theorem Projected.peak_interval {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    let center := x.rateCenter w dt volume ends nu f
    let cost := errorBound r.remainder + projectionCost x w dt f t
    let rows := volume.value * p.charge dt
    center - (cost + x.lowerCost w dt volume + rows) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume + rows) := by
  simpa only [peak_center, observedCost, p.split h.run h.final] using
    h.sampled_interval (obs.peaks h.run h.final p) actual finite

theorem Projected.peak_finite
    (room : let center := x.rateCenter w dt volume ends nu f
            let cost := projectionCost x w dt f t
            let rows := volume.value * p.charge dt
            (-ExactRoundCapture.overflow) < center - (cost + x.lowerCost w dt volume + rows) ∧
              center + (cost + x.upperCost w dt volume + rows) < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧ (∀ scratch, Ledger.read r.terms scratch = ok word) ∧
      let center := x.rateCenter w dt volume ends nu f
      let cost := errorBound r.remainder + projectionCost x w dt f t
      let rows := volume.value * p.charge dt
      center - (cost + x.lowerCost w dt volume + rows) ≤ realValue word ∧
        realValue word ≤ center + (cost + x.upperCost w dt volume + rows) := by
  have bound := h.sampled_finite (obs.peaks h.run h.final p)
  simp only [peak_center, observedCost, p.split h.run h.final] at bound
  exact bound room

end EnergyWord

/-- info: 'Navier.RK3Capture.Binary64.Projection.Readings.Peaks.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Readings.Peaks.split

/-- info: 'Navier.RK3Capture.Binary64.Projection.Readings.Peaks.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Readings.Peaks.bound

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.peak_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.peak_interval

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.peak_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.peak_finite

end
end Navier.RK3Capture
