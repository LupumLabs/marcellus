import Navier.RK3Capture.MomentumPower

/-! The signed energy interval after bounding the entire rate discrepancy. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic Binary64

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] {m : Mesh A C}
  {x : Projection A C} {w : Walls m} {ends : Ends A} {nu dt volume : Sample}
  {f : Stage → A → C → ℝ} (k : x.Momentum w ends nu f) (e : x.Samples w dt)

namespace Binary64.Projection

/-- The only signed spatial contribution left is the work
estimated from measured divergence. -/
def momentumCenter (volume : Sample) (e : x.Samples w dt) :=
  defectEnergy (x.step w dt) dt.value volume.value + volume.value * sampleWork e

theorem Momentum.center_error (run : x.Run w dt) (last : x.Finite)
    (time : 0 < dt.value) (vol : 0 ≤ volume.value) :
    |observedCenter volume ends nu f e - momentumCenter volume e| ≤ k.cost dt volume := by
  rw [observedCenter, momentumCenter, add_sub_add_left_eq_sub, ← mul_sub,
    add_sub_cancel_left]
  exact k.integrated run last time vol

end Binary64.Projection

namespace EnergyWord

open Projection

variable {t : Reduction nu volume} {r : EnergyWord} (h : Projected x w ends dt f t r)

include h

theorem Projected.momentum_measurement :
    let center := momentumCenter volume e
    let cost := projectionCost x w dt f t
    let spatial := observedCost volume e + k.cost dt volume
    center - (cost + x.lowerCost w dt volume + spatial) ≤ r.remainder ∧
      r.remainder ≤ center + (cost + x.upperCost w dt volume + spatial) := by
  simpa only [add_assoc] using change_center
    (k.center_error e h.run h.final h.time h.vol) (h.sampled_measurement e)

theorem Projected.momentum_interval {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    let center := momentumCenter volume e
    let cost := errorBound r.remainder + projectionCost x w dt f t
    let spatial := observedCost volume e + k.cost dt volume
    center - (cost + x.lowerCost w dt volume + spatial) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume + spatial) := by
  simpa only [add_assoc] using change_center
    (k.center_error e h.run h.final h.time h.vol) (h.sampled_interval e actual finite)

/-- The premise requires no knowledge of the residual word. It
already includes the rate error and both directional row costs. -/
theorem Projected.momentum_finite
    (room : let center := momentumCenter volume e
            let cost := projectionCost x w dt f t
            let spatial := observedCost volume e + k.cost dt volume
            (-ExactRoundCapture.overflow) < center - (cost + x.lowerCost w dt volume + spatial) ∧
              center + (cost + x.upperCost w dt volume + spatial) < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧ (∀ scratch, Ledger.read r.terms scratch = ok word) ∧
      let center := momentumCenter volume e
      let cost := errorBound r.remainder + projectionCost x w dt f t
      let spatial := observedCost volume e + k.cost dt volume
      center - (cost + x.lowerCost w dt volume + spatial) ≤ realValue word ∧
        realValue word ≤ center + (cost + x.upperCost w dt volume + spatial) := by
  obtain ⟨word, finite, read, _⟩ := h.sampled_finite e
    (center_room (k.center_error e h.run h.final h.time h.vol) (by simpa only [add_assoc] using room))
  exact ⟨word, finite, read, h.momentum_interval k e (read default) finite⟩

theorem Projected.momentum_inviscid (zero : nu.value = 0)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    let center := momentumCenter volume e
    let v := x.step w dt
    let cost := errorBound r.remainder + (kineticBounds v volume + errorBound (pushWork v f dt volume))
    let spatial := observedCost volume e + k.cost dt volume
    r.dissipated.bits = 0#u64 ∧ r.wall.bits = 0#u64 ∧
      center - (cost + x.lowerCost w dt volume + spatial) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume + spatial) := by
  obtain ⟨loss, wall, bounds⟩ := h.sampled_inviscid e zero actual finite
  refine ⟨loss, wall, ?_⟩
  simpa only [add_assoc] using change_center (k.center_error e h.run h.final h.time h.vol) bounds

end EnergyWord

/-- info: 'Navier.RK3Capture.Binary64.Projection.Momentum.center_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.Momentum.center_error

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_measurement

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_interval

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_finite

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.momentum_inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.momentum_inviscid

end
end Navier.RK3Capture
