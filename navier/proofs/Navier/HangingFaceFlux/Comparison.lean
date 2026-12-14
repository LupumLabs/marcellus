import Navier.HangingFaceFlux.Analytic

namespace Navier.HangingFaceFlux

noncomputable section

/-- Independent absolute bounds for the supplied square means relative to a reference. -/
structure MeanErrors (supplied reference radius : FiveMeans ℝ) : Prop where
  coarse : |supplied.coarse - reference.coarse| ≤ radius.coarse
  lower : |supplied.lower - reference.lower| ≤ radius.lower
  upper : |supplied.upper - reference.upper| ≤ radius.upper
  nextLower : |supplied.nextLower - reference.nextLower| ≤ radius.nextLower
  nextUpper : |supplied.nextUpper - reference.nextUpper| ≤ radius.nextUpper

private def weightedSum (w a : FiveMeans ℝ) : ℝ :=
  w.coarse * a.coarse + w.lower * a.lower + w.upper * a.upper +
    w.nextLower * a.nextLower + w.nextUpper * a.nextUpper

private def absoluteWeights (w : FiveMeans ℝ) : FiveMeans ℝ :=
  ⟨|w.coarse|, |w.lower|, |w.upper|, |w.nextLower|, |w.nextUpper|⟩

private theorem abs_add_five (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith only [abs_add_le (a+b+c+d) e, abs_add_le (a+b+c) d, abs_add_le (a+b) c,
    abs_add_le a b]

private theorem weightedSum_error (w : FiveMeans ℝ) {supplied reference radius : FiveMeans ℝ}
    (bounds : MeanErrors supplied reference radius) :
    |weightedSum w supplied - weightedSum w reference| ≤ weightedSum (absoluteWeights w) radius := by
  let a := w.coarse * (supplied.coarse - reference.coarse)
  let b := w.lower * (supplied.lower - reference.lower)
  let c := w.upper * (supplied.upper - reference.upper)
  let d := w.nextLower * (supplied.nextLower - reference.nextLower)
  let e := w.nextUpper * (supplied.nextUpper - reference.nextUpper)
  have difference : weightedSum w supplied - weightedSum w reference = a + b + c + d + e := by
    dsimp [weightedSum, a, b, c, d, e]
    ring
  have ha : |a| ≤ |w.coarse| * radius.coarse := by
    simpa [a, abs_mul] using mul_le_mul_of_nonneg_left bounds.coarse (abs_nonneg w.coarse)
  have hb : |b| ≤ |w.lower| * radius.lower := by
    simpa [b, abs_mul] using mul_le_mul_of_nonneg_left bounds.lower (abs_nonneg w.lower)
  have hc : |c| ≤ |w.upper| * radius.upper := by
    simpa [c, abs_mul] using mul_le_mul_of_nonneg_left bounds.upper (abs_nonneg w.upper)
  have hd : |d| ≤ |w.nextLower| * radius.nextLower := by
    simpa [d, abs_mul] using mul_le_mul_of_nonneg_left bounds.nextLower (abs_nonneg w.nextLower)
  have he : |e| ≤ |w.nextUpper| * radius.nextUpper := by
    simpa [e, abs_mul] using mul_le_mul_of_nonneg_left bounds.nextUpper (abs_nonneg w.nextUpper)
  rw [difference]
  refine (abs_add_five a b c d e).trans ?_
  dsimp [weightedSum, absoluteWeights]
  linarith only [ha, hb, hc, hd, he]

def lowerErrorWeight (radius : FiveMeans ℝ) : ℝ :=
  4*radius.coarse + 3*radius.lower + 5*radius.upper + 5*radius.nextLower + 3*radius.nextUpper

def upperErrorWeight (radius : FiveMeans ℝ) : ℝ :=
  4*radius.coarse + 5*radius.lower + 3*radius.upper + 3*radius.nextLower + 5*radius.nextUpper

theorem lowerNumerator_error {supplied reference radius : FiveMeans ℝ}
    (bounds : MeanErrors supplied reference radius) :
    |lowerNumerator supplied - lowerNumerator reference| ≤ lowerErrorWeight radius := by
  simpa [weightedSum, absoluteWeights, lowerNumerator, lowerErrorWeight, sub_eq_add_neg] using
    weightedSum_error ⟨4, 3, -5, -5, 3⟩ bounds

theorem upperNumerator_error {supplied reference radius : FiveMeans ℝ}
    (bounds : MeanErrors supplied reference radius) :
    |upperNumerator supplied - upperNumerator reference| ≤ upperErrorWeight radius := by
  simpa [weightedSum, absoluteWeights, upperNumerator, upperErrorWeight, sub_eq_add_neg] using
    weightedSum_error ⟨4, -5, 3, 3, -5⟩ bounds

private theorem scaled_comparison {scale x y target meanError faceError : ℝ}
    (hscale : 0 ≤ scale) (hmean : |x-y| ≤ meanError) (hface : |scale*y-target| ≤ faceError) :
    |scale*x-target| ≤ scale*meanError + faceError := by
  have split : scale*x-target = scale*(x-y) + (scale*y-target) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hscale]
  exact add_le_add (mul_le_mul_of_nonneg_left hmean hscale) hface

/-- Attach independently established pressure and face remainders in the lower face's
physical units. The reference may be a Taylor polynomial when those bounds are available. -/
theorem lower_readout_comparison (p : Pressure) (hp : p.degreeLETwo) {h κ target faceError : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) {supplied radius : FiveMeans ℝ}
    (hmean : MeanErrors supplied (trueSquareMeans p h) radius)
    (hface : |p.faceMean κ (-h) 0 - target| ≤ faceError) :
    |κ/(8*h) * lowerNumerator supplied - target| ≤ κ/(8*h) * lowerErrorWeight radius + faceError := by
  apply scaled_comparison (positive_readout_scale hh hκ).le (lowerNumerator_error hmean)
  rwa [lower_readout_eq_faceMean p hp hh κ]

/-- The upper-output form of the same conditional comparison. -/
theorem upper_readout_comparison (p : Pressure) (hp : p.degreeLETwo) {h κ target faceError : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) {supplied radius : FiveMeans ℝ}
    (hmean : MeanErrors supplied (trueSquareMeans p h) radius)
    (hface : |p.faceMean κ 0 h - target| ≤ faceError) :
    |κ/(8*h) * upperNumerator supplied - target| ≤ κ/(8*h) * upperErrorWeight radius + faceError := by
  apply scaled_comparison (positive_readout_scale hh hκ).le (upperNumerator_error hmean)
  rwa [upper_readout_eq_faceMean p hp hh κ]

/-- Add the pressure Taylor remainder on the rectangle to each supplied mean radius. -/
def taylorMeanRadii (data : FiveMeans ℝ) (h K : ℝ) : FiveMeans ℝ :=
  let extra := 5 * Real.sqrt 5 * K * h ^ 3 / 6
  ⟨data.coarse + extra, data.lower + extra, data.upper + extra,
    data.nextLower + extra, data.nextUpper + extra⟩

/-- The explicit comparison radius, given the pressure and face Taylor remainder evidence. -/
theorem lower_taylor_comparison (p : Pressure) (hp : p.degreeLETwo) {h κ K target : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) {supplied data : FiveMeans ℝ}
    (hmean : MeanErrors supplied (trueSquareMeans p h) (taylorMeanRadii data h K))
    (hface : |p.faceMean κ (-h) 0 - target| ≤ κ * K * h ^ 2 / 6) :
    |κ / (8*h) * lowerNumerator supplied - target| ≤
      κ / (8*h) * lowerErrorWeight data + (25 * Real.sqrt 5 + 2) * κ * K * h ^ 2 / 12 := by
  have error := lower_readout_comparison p hp hh hκ hmean hface
  refine error.trans_eq ?_
  unfold lowerErrorWeight taylorMeanRadii
  field_simp [ne_of_gt hh]
  ring

theorem upper_taylor_comparison (p : Pressure) (hp : p.degreeLETwo) {h κ K target : ℝ}
    (hh : 0 < h) (hκ : 0 < κ) {supplied data : FiveMeans ℝ}
    (hmean : MeanErrors supplied (trueSquareMeans p h) (taylorMeanRadii data h K))
    (hface : |p.faceMean κ 0 h - target| ≤ κ * K * h ^ 2 / 6) :
    |κ / (8*h) * upperNumerator supplied - target| ≤
      κ / (8*h) * upperErrorWeight data + (25 * Real.sqrt 5 + 2) * κ * K * h ^ 2 / 12 := by
  have error := upper_readout_comparison p hp hh hκ hmean hface
  refine error.trans_eq ?_
  unfold upperErrorWeight taylorMeanRadii
  field_simp [ne_of_gt hh]
  ring

/-- Enlarge a readout interval by a comparison radius before deciding the target sign. -/
theorem comparison_interval {lower upper readout target radius : ℝ}
    (hLower : lower ≤ readout) (hUpper : readout ≤ upper)
    (comparison : |readout-target| ≤ radius) :
    lower-radius ≤ target ∧ target ≤ upper+radius := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp comparison
  constructor <;> linarith

end

end Navier.HangingFaceFlux
