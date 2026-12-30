import Navier.RK3Capture.RateRows

/-! Physical factors in energy_rates_in, including full and half links. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted (Sample one one_finite one_value half half_finite half_value)
open Navier.WideCapture.Row (Form)

namespace Viscous

namespace Estimate

/-- Multiplication by a binary64 sample first calls `Wide::from`. -/
def Scale (s : Sample) (x z : Estimate) : Prop :=
  ∃ y, Load s y ∧ x.Mul y z

theorem Scale.close {s : Sample} {x z : Estimate} (h : Scale s x z)
    {a : ℝ} (hx : x.Close a) : z.Close (a * s.value) := by
  obtain ⟨_, load, mul⟩ := h
  exact mul.close hx load.close

theorem Scale.nonneg {s : Sample} {x z : Estimate} (h : Scale s x z)
    (hx : 0 ≤ x.out.value) (hs : 0 ≤ s.value) : 0 ≤ z.out.value := by
  obtain ⟨_, load, mul⟩ := h
  exact mul.run.nonneg hx (load.run.exact.symm ▸ hs)

end Estimate

/-- The shared rate is `(g * g) * nu` in that order. The layout has
already validated the inverse spacing. -/
def Rate (nu g : Sample) (out : Estimate) : Prop :=
  0 < g.value ∧ ∃ x square, Estimate.Load g x ∧ x.Scale g square ∧ square.Scale nu out

theorem Rate.close {nu g : Sample} {out : Estimate} (h : Rate nu g out) :
    out.Close (nu.value * g.value^2) := by
  obtain ⟨_, _, _, load, square, scale⟩ := h
  rw [sq, mul_comm]
  exact scale.close (square.close load.close)

theorem Rate.nonneg {nu g : Sample} {out : Estimate} (h : Rate nu g out)
    (viscosity : 0 ≤ nu.value) : 0 ≤ out.out.value := by
  obtain ⟨pos, _, _, load, square, scale⟩ := h
  exact scale.nonneg (square.nonneg (load.run.exact.symm ▸ pos.le) pos.le) viscosity

/-- Wall speed enters the signed work. Half volume applies to a
tangential square only. -/
inductive Factor (rate : Estimate) : Kind Sample → Form → Estimate → Prop
  | interior : Factor rate .interior .squares rate
  | normal {out : Estimate} (scale : rate.Scale ⟨one, one_finite⟩ out) :
      Factor rate .normal .squares out
  | tangent (speed : Option Sample) {out : Estimate} (scale : rate.Scale ⟨half, half_finite⟩ out) :
      Factor rate (.tangent speed) .squares out
  | push (w : Sample) (moving : w.value ≠ 0) {out : Estimate} (scale : rate.Scale w out) :
      Factor rate (.tangent (some w)) .rise out

theorem Factor.close {r out : Estimate} {k : Kind Sample} {form : Form}
    (h : Factor r k form out) {a : ℝ} (hr : r.Close a) :
    out.Close (a * k.values.weight form) := by
  cases h with
  | interior => simpa [Kind.values, Kind.weight] using hr
  | normal scale =>
    simpa only [Sample.value, one_value, Kind.values, Kind.weight] using scale.close hr
  | tangent _ scale =>
    simpa only [Sample.value, half_value, Kind.values, Kind.weight] using scale.close hr
  | push _ _ scale => exact scale.close hr

theorem Factor.nonneg {r out : Estimate} {k : Kind Sample}
    (h : Factor r k .squares out) (hr : 0 ≤ r.out.value) : 0 ≤ out.out.value := by
  cases h with
  | interior => exact hr
  | normal scale => exact scale.nonneg hr (by norm_num [Sample.value, one_value])
  | tangent _ scale => exact scale.nonneg hr (by norm_num [Sample.value, half_value])

namespace Segment

/-- One term added to the row before the volume factor. -/
def Weighted (nu : Sample) (form : Form) (s : Segment) (out : Estimate) : Prop :=
  ∃ rate factor sum, Rate nu s.inverse rate ∧ Factor rate s.kind form factor ∧
    Read form s sum ∧ factor.Mul sum out

variable {nu : Sample} {form : Form} {s : Segment} {out : Estimate}

theorem Weighted.close (h : Weighted nu form s out) :
    out.Close (amount nu.value form s) := by
  obtain ⟨_, _, _, rate, factor, sum, mul⟩ := h
  rw [amount_eq]
  exact mul.close (factor.close rate.close) sum.close

theorem Weighted.nonneg (h : Weighted nu .squares s out)
    (viscosity : 0 ≤ nu.value) : 0 ≤ out.out.value := by
  obtain ⟨_, _, _, rate, factor, sum, mul⟩ := h
  exact mul.run.nonneg (factor.nonneg (rate.nonneg viscosity)) sum.nonneg

end Segment
end Viscous

/-- info: 'Navier.RK3Capture.Viscous.Segment.Weighted.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Segment.Weighted.close

/-- info: 'Navier.RK3Capture.Viscous.Segment.Weighted.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Segment.Weighted.nonneg

end
end Navier.RK3Capture
