import Navier.Tunnel.FirstEvent.Integrated
import Mathlib.Tactic.Ring

/-! Projection of an affine error tube onto the actual first finish plane. -/

namespace Navier.Tunnel.FirstEvent.SignedFinish

noncomputable def center (c : Integrated.Certificate) (slope : ℝ) : ℝ :=
  c.start .y + slope * (c.finish - c.start .x)

noncomputable def radius (c : Integrated.Certificate) (slope : ℝ) : ℝ :=
  c.radius .y + |slope| * c.radius .x

variable {c : Integrated.Certificate} {slope t : ℝ} {q : Point}

/-- Imposing the axial finish equation cancels the nominal time term exactly. -/
theorem error_at_plane (velocity : c.velocity .y = slope * c.velocity .x)
    (plane : q .x = c.finish) :
    q .y - center c slope =
      (q .y - c.nominal t .y) - slope * (q .x - c.nominal t .x) := by
  unfold center Integrated.Certificate.nominal
  rw [velocity, plane]
  ring

theorem bound_at_plane (velocity : c.velocity .y = slope * c.velocity .x)
    (plane : q .x = c.finish) (tube : c.InTube t q) :
    |q .y - center c slope| ≤ radius c slope := by
  rw [error_at_plane (t := t) velocity plane, sub_eq_add_neg]
  calc
    _ ≤ |q .y - c.nominal t .y| + |-(slope * (q .x - c.nominal t .x))| := abs_add_le ..
    _ ≤ radius c slope := by
      rw [radius, abs_neg, abs_mul]
      exact add_le_add (tube .y) (mul_le_mul_of_nonneg_left (tube .x) (abs_nonneg _))

/-- A hit includes either gate edge. A miss needs strict separation from the gate. -/
def Certifies (c : Integrated.Certificate) (slope : ℝ) : FinishClass → Prop
  | .gateHit => c.gateLower ≤ center c slope - radius c slope ∧
      center c slope + radius c slope ≤ c.gateUpper
  | .gateMiss => c.gateLower ≤ c.gateUpper ∧
      (center c slope + radius c slope < c.gateLower ∨
        c.gateUpper < center c slope - radius c slope)

theorem classify {cls : FinishClass} (gate : Certifies c slope cls)
    (bound : |q .y - center c slope| ≤ radius c slope) :
    c.toCourse.HasClass (q .y) cls := by
  have ⟨lo, hi⟩ := abs_le.mp bound
  have lower : center c slope - radius c slope ≤ q .y := by linarith only [lo]
  have upper : q .y ≤ center c slope + radius c slope := by linarith only [hi]
  cases cls with
  | gateHit => exact ⟨gate.1.trans lower, upper.trans gate.2⟩
  | gateMiss =>
    intro hit
    rcases gate.2 with below | above
    · exact (upper.trans_lt below).not_ge hit.1
    · exact (above.trans_le lower).not_ge hit.2

/-- The existing first-event conclusion with the additional finish-plane enclosure. -/
structure FirstFinish (g : Geometry) (c : Integrated.Certificate) (p : Path)
    (slope : ℝ) (cls : FinishClass) (τ : ℝ) : Prop
    extends Integrated.FirstFinish g c p cls τ where
  projected_error : |p.position τ .y - center c slope| ≤ radius c slope

/-- A certified first contact carries the chronology when the gate is changed.
The supplied tube may tighten the original radii at that contact. -/
theorem reclassify {g : Geometry} {p : Path} {checked cls : FinishClass}
    {τ lower upper : ℝ} {radii : Point}
    (first : Integrated.FirstFinish g c p checked τ)
    (velocity : c.velocity .y = slope * c.velocity .x)
    (tube : ({ c with radius := radii } : Integrated.Certificate).InTube τ (p.position τ))
    (gate : Certifies { c with radius := radii, gateLower := lower, gateUpper := upper } slope cls) :
    FirstFinish g { c with radius := radii, gateLower := lower, gateUpper := upper } p slope cls τ := by
  let target : Integrated.Certificate := { c with radius := radii, gateLower := lower, gateUpper := upper }
  have projected : |p.position τ .y - center target slope| ≤ radius target slope :=
    bound_at_plane (c := target) velocity first.at_finish.on_plane tube
  exact ⟨⟨first.time_bounds, first.time_available,
    ⟨first.at_finish.interior, first.at_finish.on_plane, first.at_finish.by_horizon⟩,
    first.incoming_before, first.fluid_prefix, Integrated.Certificate.terminal_bounds
      (c := target) first.time_bounds tube, classify gate projected⟩, projected⟩

end Navier.Tunnel.FirstEvent.SignedFinish
