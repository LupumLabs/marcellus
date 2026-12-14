import Navier.Analysis.ShearColumnSupport
import Navier.HomPolyCapture.Meaning.StrictRatio

/-! # Transverse cutoffs for the affine column test at mean energy four -/

namespace Navier.HomPolyCapture.Meaning.ShearColumn

open Navier.Shear.Nonlinear Column

set_option autoImplicit false

/-- Squared decay against the available passive allowance at each endpoint. -/
def small : StrictRatio := ⟨52293663821005^2, 10^28, 274797158400, 10^12⟩
def large : StrictRatio := ⟨52293663821005^2, 10^28, 273530880, 10^9⟩

private theorem fits : small.Fits ∧ large.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : small.Accepted ∧ large.Accepted := by
  rw [small.accepted_iff fits.1, large.accepted_iff fits.2]
  decide

theorem margins : Margins := by
  constructor
  · convert small.bound fits.1 accepted.1 (by decide) rfl using 1 <;> norm_num [small]
  · convert large.bound fits.2 accepted.2 (by decide) rfl using 1 <;> norm_num [large]

/-- The core test still quantifies over the actual transverse launches.
No finite set of sampled profiles establishes that hypothesis. -/
theorem mixture {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {s : Finset ι} {w : ι → ℝ} (peak : LinearPeak T)
    (C : ι → Response H) (u : ι → H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (C i).energy (u i) ≤ 4)
    (bounds : ∀ i ∈ s, (C i).Bounds T)
    (core : ∀ i ∈ s, 0.330 < (C i).roll → (C i).spend < 24.355 →
      (C i).Reduced 1.68 0.192) :
    ∑ i ∈ s, w i * (C i).amplitude (u i) ≤ 2.448 := by
  have line (i) (hi : i ∈ s) := (core_iff peak margins (bounds i hi)).mpr (core i hi)
  exact (mixture_le C u (by norm_num) hw mass budget line).trans (by norm_num)

end Navier.HomPolyCapture.Meaning.ShearColumn

/-- info: 'Navier.HomPolyCapture.Meaning.ShearColumn.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearColumn.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearColumn.mixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearColumn.mixture
