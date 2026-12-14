import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Quadrature
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceSamples
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeWords

/-! Native input spectra and exact accumulation before report rounding. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Projection
open GraphFlux (IntegerSpectrum Radical)
open GraphKinetic (oppositeMean constantMean WeightedPair)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev DepthPower (c : Trajectory) := Fin (c.depthDegree + 1)

/-- The factors used by all rows at one time. For the flat lid the same
constant-one depth factor is used at every depth power. -/
structure SampleFactors (c : Trajectory) where
  depth : DepthPower c → IntegerSpectrum
  load : Fin 3 → Fin 3 → Fin 2 → IntegerSpectrum

abbrev TestProfile (c : Trajectory) :=
  BasisIndex → Fin 3 → Fin 3 → Fin 2 → DepthPower c → ℚ

structure NativeSamples (c : Trajectory) where
  profile : TestProfile c
  graph : Node c → SampleFactors c
  lid : Fin 2 → SampleFactors c

def SampleFactors.row (c : Trajectory) (factors : SampleFactors c) (profile : TestProfile c)
    (k : BasisIndex) : Radical :=
  ∑ a, ∑ m, ∑ ph, ∑ d,
    algebraMap ℚ Radical (profile k m a ph d) * oppositeMean (factors.depth d) (factors.load m a ph)

structure SampleFactors.Matches {c : Trajectory} (factors : SampleFactors c)
    (θ : ℚ) (moving : Bool) : Prop where
  depth : ∀ d : DepthPower c, (factors.depth d).Matches (sampleDepth c θ moving d.val)
  load : ∀ m a ph, (factors.load m a ph).Matches (sampleLoad c θ moving m a ph)

structure NativeSamples.Matches {c : Trajectory} (native : NativeSamples c) : Prop where
  profile : ∀ k, c.active k → ∀ m a ph (d : DepthPower c),
    native.profile k m a ph d = sampleCoefficient c k m a ph d.val
  graph : ∀ i, (native.graph i).Matches (node c i) true
  lid : ∀ j : Fin 2, (native.lid j).Matches (j.val : ℚ) false

/-- The native sparse traversal matches the full sample by checking the
Cartesian profile and the two Fourier input factors in each product. -/
theorem SampleFactors.row_eq {c : Trajectory} (factors : SampleFactors c)
    (profile : TestProfile c) (k : BasisIndex) (θ : ℚ) (moving : Bool)
    (matched : factors.Matches θ moving)
    (coefficients : ∀ m a ph (d : DepthPower c),
      profile k m a ph d = sampleCoefficient c k m a ph d.val) :
    factors.row c profile k = constantMean (sampleSpectrum c θ moving k) := by
  simp only [SampleFactors.row, sampleSpectrum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun d _ => ?_
  simpa only [WeightedPair.accumulate, WeightedPair.spectrum, mul_assoc] using
    WeightedPair.accumulate_eq
      ⟨profile k m a ph d, factors.depth d, factors.load m a ph⟩
      ⟨sampleCoefficient c k m a ph d.val, sampleDepth c θ moving d.val, sampleLoad c θ moving m a ph⟩
      ⟨coefficients m a ph d, matched.depth d, matched.load m a ph⟩

def NativeSamples.graphMoments {c : Trajectory} (native : NativeSamples c) : MomentBank :=
  fun k j => if c.active k ∧ j.val ≤ c.temporalDegree then
    ∑ i, algebraMap ℚ Radical (c.duration * (node c i) ^ j.val * barycentricWeight c i) *
      (native.graph i).row c native.profile k else 0

def lidStartWeight (duration : ℚ) (j : ℕ) : ℚ :=
  duration / ((j + 1) * (j + 2) : ℕ)

def lidEndWeight (duration : ℚ) (j : ℕ) : ℚ := duration / (j + 2 : ℕ)

def NativeSamples.lidMoments {c : Trajectory} (native : NativeSamples c) : MomentBank :=
  fun k j => if c.active k ∧ j.val ≤ c.temporalDegree then
    algebraMap ℚ Radical (lidStartWeight c.duration j.val) * (native.lid 0).row c native.profile k +
    algebraMap ℚ Radical (lidEndWeight c.duration j.val) * (native.lid 1).row c native.profile k
  else 0

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
