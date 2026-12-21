import Navier.Analysis.ShearColumnModulusLine
import Navier.HomPolyCapture.Meaning.StrictRatio

/-!
# Strict margins for the detector cover

The Rust replay recomputes both operands. Only the final comparisons
are captured. The continuum obligation below includes every box.
-/

namespace Navier.HomPolyCapture.Meaning.ShearModulus

open Navier.Shear.Nonlinear Column.Galerkin.Band.TwoRoll Phased

set_option autoImplicit false

def pilot : StrictRatio := ⟨164256950115415, 10^14, 165, 100⟩
def global : StrictRatio := ⟨162997014469849, 10^14, 163, 100⟩

private theorem fits : pilot.Fits ∧ global.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : pilot.Accepted ∧ global.Accepted := by
  rw [pilot.accepted_iff fits.1, global.accepted_iff fits.2]
  decide

theorem line {T : ℝ} (cover : Covered T ((global.num:ℝ)/global.den)) :
    Covered T 1.63 := by
  have h := global.bound fits.2 accepted.2 (by decide) rfl
  change (global.num:ℝ) / global.den < (163:ℕ) / ((100:ℕ):ℝ) at h
  intro a b c small
  obtain ⟨W,det,price⟩ := cover a b c small
  refine ⟨W,det,price.trans (h.le.trans ?_)⟩
  norm_num

end Navier.HomPolyCapture.Meaning.ShearModulus

/-- info: 'Navier.HomPolyCapture.Meaning.ShearModulus.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearModulus.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearModulus.line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearModulus.line
