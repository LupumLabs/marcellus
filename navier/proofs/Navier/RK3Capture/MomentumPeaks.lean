import Navier.RK3Capture.MomentumEnergy

/-! EnergyLedger error about the time defect using measured maxima and rounded rate passes. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic Binary64 Binary64.Projection

namespace EnergyWord

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] {m : Mesh A C}
  {x : Projection A C} {w : Walls m} {ends : Ends A} {nu dt volume : Sample}
  {f : Stage → A → C → ℝ} (k : x.Momentum w ends nu f)
  {t : Reduction nu volume} {r : EnergyWord} (h : Projected x w ends dt f t r)
  {obs : x.Readings w} {a b : Sample} (p : obs.Peaks a b)

include h

/-- With just the peak readings, the time defect is the entire
center. The two groups of row errors have different RK3 weights. -/
theorem Projected.momentum_peak {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    let center := defectEnergy (x.step w dt) dt.value volume.value
    let cost := errorBound r.remainder + projectionCost x w dt f t
    let spatial := volume.value * p.charge dt + k.cost dt volume
    center - (cost + x.lowerCost w dt volume + spatial) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume + spatial) := by
  simpa only [momentumCenter, peaks_work, mul_zero, add_zero, observedCost, p.split h.run h.final]
    using h.momentum_interval k (obs.peaks h.run h.final p) actual finite

theorem Projected.momentum_peak_finite
    (room : let center := defectEnergy (x.step w dt) dt.value volume.value
            let cost := projectionCost x w dt f t
            let spatial := volume.value * p.charge dt + k.cost dt volume
            (-ExactRoundCapture.overflow) < center - (cost + x.lowerCost w dt volume + spatial) ∧
              center + (cost + x.upperCost w dt volume + spatial) < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧ (∀ scratch, Ledger.read r.terms scratch = ok word) ∧
      let center := defectEnergy (x.step w dt) dt.value volume.value
      let cost := errorBound r.remainder + projectionCost x w dt f t
      let spatial := volume.value * p.charge dt + k.cost dt volume
      center - (cost + x.lowerCost w dt volume + spatial) ≤ realValue word ∧
        realValue word ≤ center + (cost + x.upperCost w dt volume + spatial) := by
  have bound := h.momentum_finite k (obs.peaks h.run h.final p)
  simp only [momentumCenter, peaks_work, mul_zero, add_zero, observedCost, p.split h.run h.final]
    at bound
  exact bound room

theorem Projected.momentum_peak_error {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    |realValue word - defectEnergy (x.step w dt) dt.value volume.value| ≤
      errorBound r.remainder + projectionCost x w dt f t + x.lowerCost w dt volume +
        (volume.value * p.charge dt + k.cost dt volume) := by
  obtain ⟨lo, hi⟩ := h.momentum_peak k p actual finite
  have order := x.ordered w dt volume h.vol
  rw [abs_le]
  constructor <;> linarith only [lo, hi, order]

/-- The bypass eliminates both viscous reduction fields, while
the actual rate calls must still have produced finite words. -/
theorem Projected.momentum_peak_inviscid (zero : nu.value = 0)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    let v := x.step w dt
    let cost := errorBound r.remainder + (kineticBounds v volume + errorBound (pushWork v f dt volume))
    let spatial := volume.value * p.charge dt + k.cost dt volume
    r.dissipated.bits = 0#u64 ∧ r.wall.bits = 0#u64 ∧
      |realValue word - defectEnergy v dt.value volume.value| ≤
        cost + x.lowerCost w dt volume + spatial := by
  have bound := h.momentum_inviscid k (obs.peaks h.run h.final p) zero actual finite
  simp only [momentumCenter, peaks_work, mul_zero, add_zero, observedCost, p.split h.run h.final]
    at bound
  obtain ⟨loss, wall, lo, hi⟩ := bound
  have order := x.ordered w dt volume h.vol
  refine ⟨loss, wall, ?_⟩
  rw [abs_le]
  constructor <;> linarith only [lo, hi, order]

end EnergyWord

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_peak

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_peak_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_peak_finite

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_peak_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_peak_error

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_peak_inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_peak_inviscid

end
end Navier.RK3Capture
