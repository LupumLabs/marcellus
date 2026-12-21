import Navier.Analysis.ShearColumnLaunchTail
import Navier.HomPolyCapture.Meaning.ShearColumn

/-!
# A signed tail allowance of five thousandths

The finite checks set tolerances. Each competitive column must still
supply a full evolution comparison and a verified resolved price.
-/

namespace Navier.HomPolyCapture.Meaning.ShearLaunchTail

open Navier.Shear.Nonlinear Column LaunchTail

set_option autoImplicit false

def work : StrictRatio := ⟨57395*768+2000000, 1000*768*625, 96, 1000⟩
def gradient : StrictRatio := ⟨43817^2, 10^12, 4*96*5, 10^6⟩

private theorem fits : work.Fits ∧ gradient.Fits := by
  unfold StrictRatio.Fits
  repeat' first | rfl | constructor

theorem accepted : work.Accepted ∧ gradient.Accepted := by
  rw [work.accepted_iff fits.1, gradient.accepted_iff fits.2]
  decide

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem benchmark {full core : Response H} {q h : V} {K B : ℝ}
    (e : Comparison full core q h K B) (velocity : K ≤ 1/625)
    (stress : 0 ≤ B ∧ B ≤ 57.395) (grad : ‖q‖ ≤ 0.043817)
    (base : price core ≤ 1.675) : full.Supports 1.68 0.192 := by
  have cost : (57.395 + 2/0.768 : ℝ)*(1/625) < 0.096 := by
    convert work.bound fits.1 accepted.1 (by decide) rfl using 1 <;> norm_num [work]
  have small : (0.043817:ℝ)^2 < 4*(0.192-0.096)*0.005 := by
    convert gradient.bound fits.2 accepted.2 (by decide) rfl using 1 <;> norm_num [gradient]
  apply supports e stress.1 (γ := 0.096) (slack := 0.005) _ (by norm_num) grad
    (by linarith only [base]) small.le
  linarith only [mul_le_mul_of_nonneg_left velocity
    (show 0 ≤ B+2/0.768 by linarith only [stress.1]),stress.2,cost]

theorem mixture {ι : Type*} {s : Finset ι} {w : ι → ℝ} {T : ℝ}
    (peak : LinearPeak T) (C : ι → Response H) (u : ι → H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (budget : ∑ i ∈ s, w i * (C i).energy (u i) ≤ 4)
    (bounds : ∀ i ∈ s, (C i).Bounds T)
    (test : ∀ i ∈ s, 0.330 < (C i).roll → (C i).spend < 24.355 →
      ∃ (core : Response H) (q h : V) (K B : ℝ), Nonempty (Comparison (C i) core q h K B) ∧
        K ≤ 1/625 ∧ (0 ≤ B ∧ B ≤ 57.395) ∧ ‖q‖ ≤ 0.043817 ∧ price core ≤ 1.675) :
    ∑ i ∈ s, w i * (C i).amplitude (u i) ≤ 2.448 := by
  apply ShearColumn.mixture peak C u hw mass budget bounds
  intro i hi roll spend
  obtain ⟨_,_,_,_,_,⟨e⟩,path,stress,grad,base⟩ := test i hi roll spend
  exact ((C i).supports_iff (by norm_num)).mp (benchmark e path stress grad base)

end Navier.HomPolyCapture.Meaning.ShearLaunchTail

/-- info: 'Navier.HomPolyCapture.Meaning.ShearLaunchTail.accepted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearLaunchTail.accepted

/-- info: 'Navier.HomPolyCapture.Meaning.ShearLaunchTail.benchmark' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearLaunchTail.benchmark

/-- info: 'Navier.HomPolyCapture.Meaning.ShearLaunchTail.mixture' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.ShearLaunchTail.mixture
