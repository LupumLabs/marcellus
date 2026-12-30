import Navier.RK3Capture.DivergencePairing
import Navier.RK3Capture.ProjectionCases

/-! Substitute measured divergence in the projected EnergyLedger interval. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted Kinetic Binary64

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A]
  {m : Mesh A C} {x : Projection A C} {w : Walls m}
  {dt : Sample} (volume : Sample) (ends : Ends A) (nu : Sample)
  (f : Stage → A → C → ℝ) (e : x.Samples w dt)

namespace Binary64.Projection

/-- The divergence term now uses only readings. The nonpressure
rate discrepancy is still evaluated against the exact stencil. -/
def observedCenter :=
  defectEnergy (x.step w dt) dt.value volume.value +
    volume.value * (sampleWork e + integrate dt.value (x.rateWork w dt ends nu.value f))

def observedCost := volume.value * sampleCost e

theorem center_error (vol : 0 ≤ volume.value) :
    |x.center w dt volume ends nu f (x.divergence w dt) - observedCenter volume ends nu f e| ≤
      observedCost volume e := by
  rw [center, spatial, observedCenter, observedCost, add_sub_add_left_eq_sub, ← mul_sub,
    add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg vol]
  exact mul_le_mul_of_nonneg_left (sample_error e) vol

end Binary64.Projection

namespace EnergyWord

open Projection

/-- Preserve the distinct endpoints, including any one-sided
quadratic charges, when changing the signed center. -/
theorem change_center {c d a b v p : ℝ}
    (gap : |c - d| ≤ p) (bounds : c - a ≤ v ∧ v ≤ c + b) :
    d - (a + p) ≤ v ∧ v ≤ d + (b + p) := by
  obtain ⟨neg, pos⟩ := abs_le.mp gap
  constructor <;> linarith only [neg, pos, bounds.1, bounds.2]

theorem center_room {c d a b p top : ℝ} (gap : |c - d| ≤ p)
    (room : -top < d - (a + p) ∧ d + (b + p) < top) :
    -top < c - a ∧ c + b < top := by
  obtain ⟨neg, pos⟩ := abs_le.mp gap
  constructor <;> linarith only [neg, pos, room.1, room.2]

variable {volume ends nu f} {t : Reduction nu volume} {r : EnergyWord}
  (h : Projected x w ends dt f t r)

include h

theorem Projected.sampled_measurement :
    let center := observedCenter volume ends nu f e
    let cost := projectionCost x w dt f t
    let rows := observedCost volume e
    center - (cost + x.lowerCost w dt volume + rows) ≤ r.remainder ∧
      r.remainder ≤ center + (cost + x.upperCost w dt volume + rows) :=
  change_center (center_error volume ends nu f e h.vol) h.measurement

theorem Projected.sampled_interval {word : U64} {scratch : Storage}
    (actual : Ledger.read r.terms scratch = ok word) (finite : exponent word < 2047) :
    let center := observedCenter volume ends nu f e
    let cost := errorBound r.remainder + projectionCost x w dt f t
    let rows := observedCost volume e
    center - (cost + x.lowerCost w dt volume + rows) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume + rows) :=
  change_center (center_error volume ends nu f e h.vol) (h.interval actual finite)

/-- A sufficient test using only the interval before conversion.
The returned interval also charges the final conversion. -/
theorem Projected.sampled_finite
    (room : let center := observedCenter volume ends nu f e
            let cost := projectionCost x w dt f t
            let rows := observedCost volume e
            (-ExactRoundCapture.overflow) < center - (cost + x.lowerCost w dt volume + rows) ∧
              center + (cost + x.upperCost w dt volume + rows) < ExactRoundCapture.overflow) :
    ∃ word : U64, exponent word < 2047 ∧ (∀ scratch, Ledger.read r.terms scratch = ok word) ∧
      let center := observedCenter volume ends nu f e
      let cost := errorBound r.remainder + projectionCost x w dt f t
      let rows := observedCost volume e
      center - (cost + x.lowerCost w dt volume + rows) ≤ realValue word ∧
        realValue word ≤ center + (cost + x.upperCost w dt volume + rows) := by
  obtain ⟨word, finite, read, _⟩ := h.finite
    (center_room (center_error volume ends nu f e h.vol) room)
  exact ⟨word, finite, read, h.sampled_interval e (read default) finite⟩

theorem Projected.sampled_inviscid (zero : nu.value = 0)
    {word : U64} {scratch : Storage} (actual : Ledger.read r.terms scratch = ok word)
    (finite : exponent word < 2047) :
    let center := observedCenter volume ends nu f e
    let v := x.step w dt
    let cost := errorBound r.remainder + (kineticBounds v volume + errorBound (pushWork v f dt volume))
    let rows := observedCost volume e
    r.dissipated.bits = 0#u64 ∧ r.wall.bits = 0#u64 ∧
      center - (cost + x.lowerCost w dt volume + rows) ≤ realValue word ∧
      realValue word ≤ center + (cost + x.upperCost w dt volume + rows) := by
  obtain ⟨loss, wall, bounds⟩ := h.inviscid zero actual finite
  exact ⟨loss, wall, change_center (center_error volume ends nu f e h.vol) bounds⟩

end EnergyWord

/-- info: 'Navier.RK3Capture.Binary64.Projection.center_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Binary64.Projection.center_error

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.sampled_measurement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.sampled_measurement

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.sampled_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.sampled_interval

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.sampled_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.sampled_finite

/-- info: 'Navier.RK3Capture.EnergyWord.Projected.sampled_inviscid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EnergyWord.Projected.sampled_inviscid

end
end Navier.RK3Capture
