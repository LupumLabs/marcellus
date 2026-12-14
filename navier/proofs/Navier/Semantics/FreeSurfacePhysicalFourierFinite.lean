import Navier.Semantics.FreeSurfacePhysicalFourierSynthesis

/-! Literal agreement with the accepted finite physical band, and L2 completion of its heads. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourier

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeStateSpace
open FreeSurfaceGlobalStateSpace
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem toL2_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Horizontal → E} (hf : Continuous f) (hg : Continuous g) (equal : f = g) :
    toL2 f hf = toL2 g hg := by subst g; rfl

theorem toL2_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Horizontal → E) (hf : ∀ i, Continuous (f i)) :
    toL2 (∑ i ∈ s, f i)
      (by
        convert! continuous_finsetSum s (fun i _ => hf i) using 1
        ext z
        simp only [Finset.sum_apply]) =
      ∑ i ∈ s, toL2 (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s absent ih =>
    simp only [Finset.sum_insert absent]
    exact (toL2_add (f i) (∑ j ∈ s, f j) (hf i) _).trans
      (congrArg (fun z => toL2 (f i) (hf i) + z) ih)

def finiteHeight (p : Point) (s : Finset Index) (x : State p) : Horizontal → ℝ :=
  bandHeight (finiteBand s) (fun i => physicalHeight p (frequency i.1) (x i.1))

def finiteGradient (p : Point) (s : Finset Index) (x : State p) : Horizontal → SlopeVector :=
  fun z => WithLp.toLp 2 ![
    bandSlope (finiteBand s) (fun i => physicalHeight p (frequency i.1) (x i.1)) ![1, 0] z,
    bandSlope (finiteBand s) (fun i => physicalHeight p (frequency i.1) (x i.1)) ![0, 1] z]

theorem finiteHeight_eq_sum (p : Point) (s : Finset Index) (x : State p) :
    finiteHeight p s x = ∑ i ∈ s, height i.1 (physicalHeight p (frequency i) (x i)) := by
  funext z
  simpa only [finiteHeight, bandHeight, finiteBand, frequency_wavevector, Finset.sum_apply] using
    Finset.sum_coe_sort s (fun i => height i.1 (physicalHeight p (frequency i) (x i)) z)

theorem finiteGradient_eq_sum (p : Point) (s : Finset Index) (x : State p) :
    finiteGradient p s x = ∑ i ∈ s, gradient i.1 (physicalHeight p (frequency i) (x i)) := by
  funext z
  apply PiLp.ext
  intro j
  fin_cases j
  · simpa [finiteGradient, gradient, bandSlope, finiteBand,
      WithLp.ofLp_sum, Finset.sum_apply, frequency_wavevector] using
      Finset.sum_coe_sort s (fun i =>
        FreeSurfaceHorizontalRealization.slope i.1 (physicalHeight p (frequency i) (x i)) ![1, 0] z)
  · simpa [finiteGradient, gradient, bandSlope, finiteBand,
      WithLp.ofLp_sum, Finset.sum_apply, frequency_wavevector] using
      Finset.sum_coe_sort s (fun i =>
        FreeSurfaceHorizontalRealization.slope i.1 (physicalHeight p (frequency i) (x i)) ![0, 1] z)

theorem finiteHeight_continuous (p : Point) (s : Finset Index) (x : State p) :
    Continuous (finiteHeight p s x) := bandHeight_continuous _ _

theorem finiteGradient_continuous (p : Point) (s : Finset Index) (x : State p) :
    Continuous (finiteGradient p s x) := by
  rw [finiteGradient_eq_sum]
  convert! continuous_finsetSum s
    (fun i _ => gradient_continuous i.1 (physicalHeight p (frequency i) (x i))) using 1
  ext z
  simp only [Finset.sum_apply]

theorem heightCoefficients_truncate (p : Point) (s : Finset Index) (x : State p) :
    heightCoefficients p (truncate s x) = truncate s (heightCoefficients p x) := by
  apply lp.ext
  funext i
  rw [heightCoefficients_apply, truncate_apply, truncate_apply]
  by_cases inside : i ∈ s <;> simp [inside, heightCoefficients_apply]

theorem slopeCoefficients_truncate (p : Point) (s : Finset Index) (x : State p) :
    slopeCoefficients p (truncate s x) = truncate s (slopeCoefficients p x) := by
  apply lp.ext
  funext i
  rw [slopeCoefficients_apply, truncate_apply, truncate_apply]
  by_cases inside : i ∈ s <;> simp [inside, slopeCoefficients_apply]

theorem heightL2_truncate_sum (p : Point) (s : Finset Index) (x : State p) :
    heightL2 p (truncate s x) =
      ∑ i ∈ s, heightMode i (physicalHeight p (frequency i) (x i)) := by
  change heightSynthesis (heightCoefficients p (truncate s x)) = _
  rw [heightCoefficients_truncate]
  simp only [truncate, map_sum, heightSynthesis_single, heightCoefficients_apply]

theorem slopeL2_truncate_sum (p : Point) (s : Finset Index) (x : State p) :
    slopeL2 p (truncate s x) =
      ∑ i ∈ s, gradientL2 i (physicalHeight p (frequency i) (x i)) := by
  change slopeSynthesis (slopeCoefficients p (truncate s x)) = _
  rw [slopeCoefficients_truncate]
  simp only [truncate, map_sum, slopeSynthesis_single, slopeCoefficients_apply, slopeMode_scaled]

theorem heightL2_finite (p : Point) (s : Finset Index) (x : State p) :
    heightL2 p (truncate s x) = toL2 (finiteHeight p s x) (finiteHeight_continuous p s x) := by
  rw [heightL2_truncate_sum]
  exact (toL2_finsetSum s _ (fun i => height_continuous i.1
    (physicalHeight p (frequency i) (x i)))).symm.trans
      (toL2_congr _ _ (finiteHeight_eq_sum p s x).symm)

theorem slopeL2_finite (p : Point) (s : Finset Index) (x : State p) :
    slopeL2 p (truncate s x) = toL2 (finiteGradient p s x) (finiteGradient_continuous p s x) := by
  rw [slopeL2_truncate_sum]
  exact (toL2_finsetSum s _ (fun i => gradient_continuous i.1
    (physicalHeight p (frequency i) (x i)))).symm.trans
      (toL2_congr _ _ (finiteGradient_eq_sum p s x).symm)

theorem height_head_converges (p : Point) (x : State p) :
    Tendsto (fun s => toL2 (finiteHeight p s x) (finiteHeight_continuous p s x)) atTop
      (𝓝 (heightL2 p x)) := by
  have h := heightL2_hasSum p x
  change Tendsto (fun s : Finset Index =>
    ∑ i ∈ s, heightMode i (physicalHeight p (frequency i) (x i))) atTop (𝓝 (heightL2 p x)) at h
  exact h.congr' (Eventually.of_forall (fun s =>
    (heightL2_truncate_sum p s x).symm.trans (heightL2_finite p s x)))

theorem slope_head_converges (p : Point) (x : State p) :
    Tendsto (fun s => toL2 (finiteGradient p s x) (finiteGradient_continuous p s x)) atTop
      (𝓝 (slopeL2 p x)) := by
  have h := slopeL2_hasSum p x
  change Tendsto (fun s : Finset Index =>
    ∑ i ∈ s, gradientL2 i (physicalHeight p (frequency i) (x i))) atTop (𝓝 (slopeL2 p x)) at h
  exact h.congr' (Eventually.of_forall (fun s =>
    (slopeL2_truncate_sum p s x).symm.trans (slopeL2_finite p s x)))

end
end Navier.Semantics.FreeSurfacePhysicalFourier
