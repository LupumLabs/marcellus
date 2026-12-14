import Navier.Analysis.ShearColumnAccount
import Navier.HomPolyCapture.Meaning.StrictRatio

/-!
# Four strict comparisons for the two-harmonic time grid

The captured checker proves the comparisons. A second, kernel-checked
interval evaluation proves each bound for the same peak and strip.
-/

namespace Navier.HomPolyCapture.Meaning.ShearGalerkin

open Navier.Shear.Nonlinear Navier.Shear.Nonlinear.Column.Galerkin Band Band.TwoRoll Replay Set
open scoped InnerProductSpace

set_option autoImplicit false
noncomputable section

def ll : StrictRatio := ⟨166681050867313, 10^14, 167, 100⟩
def hl : StrictRatio := ⟨163595492215849, 10^14, 167, 100⟩
def lh : StrictRatio := ⟨166913262258821, 10^14, 167, 100⟩
def hh : StrictRatio := ⟨162450782662985, 10^14, 167, 100⟩

private theorem fits : ll.Fits ∧ hl.Fits ∧ lh.Fits ∧ hh.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : ll.Accepted ∧ hl.Accepted ∧ lh.Accepted ∧ hh.Accepted := by
  rw [ll.accepted_iff fits.1, hl.accepted_iff fits.2.1, lh.accepted_iff fits.2.2.1,
    hh.accepted_iff fits.2.2.2]
  decide

variable {T a b : ℝ}

/-- Independent interval witnesses below the four exported Rust thresholds. -/
theorem enclosures (peak : LinearPeak T) :
    Enclosed T 1.65 (-0.68) ((ll.num:ℝ)/ll.den) ∧
    Enclosed T 1.95 (-0.68) ((hl.num:ℝ)/hl.den) ∧
    Enclosed T 1.65 (-0.38) ((lh.num:ℝ)/lh.den) ∧
    Enclosed T 1.95 (-0.38) ((hh.num:ℝ)/hh.den) := by
  obtain ⟨l,r,s,t⟩ := corners peak
  exact ⟨l.mono (by norm_num [ll]), r.mono (by norm_num [hl]),
    s.mono (by norm_num [lh]), t.mono (by norm_num [hh])⟩

private theorem relax {m : StrictRatio} (fit : m.Fits) (ok : m.Accepted)
    (units : m.units = 167) (scale : m.scale = 100)
    (grid : Enclosed T a b ((m.num:ℝ)/m.den)) : Enclosed T a b 1.67 := by
  have h := m.bound fit ok (by omega) rfl
  rw [units, scale] at h
  norm_num at h
  exact grid.mono (by linarith only [h])

theorem box (peak : LinearPeak T)
    (ha : a ∈ Icc (1.65:ℝ) 1.95) (hb : b ∈ Icc (-0.68:ℝ) (-0.38))
    {u : ℝ → strip.Field} {d : ℝ}
    (flow : Projected (velocity a b) T u (path T false) (path T true) d) :
    ⟪strip.detector,u T⟫_ℝ / 2 ≤ 1.67 + 0.192 * (a^2 + b^2 + ‖u 0‖^2 / 2 + d) := by
  obtain ⟨l,r,s,t⟩ := enclosures peak
  exact rectangle (relax fits.1 accepted.1 rfl rfl l)
    (relax fits.2.1 accepted.2.1 rfl rfl r)
    (relax fits.2.2.1 accepted.2.2.1 rfl rfl s)
    (relax fits.2.2.2 accepted.2.2.2 rfl rfl t) ha hb flow

end
end Navier.HomPolyCapture.Meaning.ShearGalerkin

/-- info: 'Navier.HomPolyCapture.Meaning.ShearGalerkin.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearGalerkin.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearGalerkin.box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearGalerkin.box
