import Navier.Analysis.HallThreshold
import Navier.HomPolyCapture.Meaning.HallRadius

/-!
# A physical radius decision from finite Hall certificates

One set of 222 indices supplies the ordinary interpolant and the lower
test. All 300 pairs of captured comparisons use the lower endpoint rate.
No new comparisons are needed as the budget increases.
-/

namespace Navier.HomPolyCapture.Meaning.Hall

open Navier.Analysis.Hall Finset Necessity Radius

set_option autoImplicit false

theorem certified_interval {S : Finset ℕ} {a : ℕ → ℝ} (p : ℕ → Mode)
    (sub : S ⊆ Icc 1 300) (size : S.card = 222)
    (lower : Threshold.Obstruction S 6480000)
    (zero : ∑ k ∈ range 223, a k = 0)
    (ok : ∀ i ∈ Icc 1 300, (p i).Accepted)
    (bounds : ∀ i ∈ Icc 1 300,
      let A := (ordinary S (fun j => sample j ^ 2)).eval (sample i ^ 2)
      let B := (gainSeries 222 a).eval (sample i ^ 2)
      (p i).Encloses 720000 (sample i) (51 / 100 * A + 49 / 100 * B)
        (5013 / 5000 * A) (1999 / 2000 * A))
    {K : ℝ} (factor : K ∈ Set.Icc (2 : ℝ) 18) :
    Threshold.Exact (K * 600 ^ 2) 442 := by
  have upper := certified442 p (fun _ hi => sample_pos hi) (sample_inj sub) size zero ok bounds
  exact Threshold.exact_radius sub size lower (by norm_num) upper
    ⟨by linarith only [factor.1], by linarith only [factor.2]⟩

end Navier.HomPolyCapture.Meaning.Hall

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.certified_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.certified_interval
