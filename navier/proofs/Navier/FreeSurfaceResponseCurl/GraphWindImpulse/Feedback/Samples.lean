import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Moments
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.ProjectionNative
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeSamples
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeMoments

/-! The native sparse signed-wave contraction, followed by the exact temporal
quadrature and lid subtraction, gives the weak impulse in each active row. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Polynomial
open Projection (BasisIndex)
open GraphFlux (ExactSpectrum Radical)
open GraphFlux.ExactSpectrum (band rational realRadical)
open GraphKinetic (WeightedPair constantMean)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def Path.sampleDepth (path : Path) (θ : ℚ) (d : ℕ) : ExactSpectrum :=
  atTime θ path.depthTime ^ d

def Path.sampleLoad (path : Path) (θ : ℚ) (m a : Fin 3) (ph : Fin 2) : ExactSpectrum :=
  (atTime θ (areaTime path.slopeSquareTime) * atTime θ (loadTime path.trajectory a)) * samplePhase m ph

theorem Path.sampleDepth_chart (path : Path) (θ : ℚ) (d : ℕ) :
    path.sampleDepth θ d =
      (1 + rational path.trajectory.parametersQ.depth⁻¹ * atTime θ path.heightTime) ^ d := by
  simp only [Path.sampleDepth, Path.depthTime, map_add, map_one, map_mul,
    show ∀ f, atTime θ (C f) = f from fun _ => eval_C]

theorem Path.sampleLoad_affine (path : Path) (θ : ℚ) (m a : Fin 3) (ph : Fin 2) :
    path.sampleLoad θ m a ph =
      (GraphMechanical.areaSpectrum ((atTime θ (path.slopeTime 0)) ^ 2 + (atTime θ (path.slopeTime 1)) ^ 2) *
        band (fun n h => (1 - θ) * Trajectory.cartesianPhase (path.trajectory.startLoad n) a h +
          θ * Trajectory.cartesianPhase (path.trajectory.endLoad n) a h)) * samplePhase m ph := by
  simp only [Path.sampleLoad, loadTime_at, areaTime, Path.slopeSquareTime, map_add, map_sub, map_one,
    map_mul, map_pow, GraphMechanical.areaSpectrum, show ∀ f, atTime θ (C f) = f from fun _ => eval_C]

def Path.sampleSpectrum (path : Path) (θ : ℚ) (k : BasisIndex) : ExactSpectrum :=
  ∑ a : Fin 3, ∑ m : Fin 3, ∑ ph : Fin 2, ∑ d : DepthPower path.trajectory,
    rational (sampleCoefficient path.trajectory k m a ph d.val) *
      (path.sampleDepth θ d.val * path.sampleLoad θ m a ph)

theorem Path.sample_sum_eq (path : Path) (θ : ℚ) {k : BasisIndex} (active : path.trajectory.active k) :
    path.sampleSpectrum θ k = atTime θ (path.graphLoadTime k) := by
  have basis (a : Fin 3) : atTime θ (path.basisGraphTime k a) =
      (basisDepth path.trajectory k a).eval (atTime θ path.depthTime) := by
    rw [Path.basisGraphTime, Polynomial.hom_eval₂]
    have constants : (atTime θ).comp C = RingHom.id ExactSpectrum := RingHom.ext fun _ => Polynomial.eval_C
    rw [constants]
    rfl
  simp only [Path.sampleSpectrum, Path.sampleDepth, Path.sampleLoad, Path.graphLoadTime,
    map_sum, map_mul, basis, eval_basisDepth path.trajectory active, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun d _ => ?_
  ring

def Path.exactImpulse (path : Path) (k : BasisIndex) : Radical :=
  if path.trajectory.active k then
    (∑ i : Node path, algebraMap ℚ Radical (path.trajectory.duration * path.weight i) *
      constantMean (path.sampleSpectrum (path.node i) k)) -
        algebraMap ℚ Radical path.trajectory.duration *
          constantMean (GraphWindImpulse.sampleSpectrum path.trajectory (1 / 2) false k)
  else 0

theorem Path.exactImpulse_denotes (path : Path) (k : BasisIndex) (active : path.trajectory.active k) :
    realRadical (path.exactImpulse k) = path.sourceImpulse k := by
  have lid := basisMean_node path.trajectory false active (1 / 2 : ℚ)
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at lid
  rw [Path.exactImpulse, if_pos active, Path.sourceImpulse, path.graphMoment_quadrature active,
    lidMoment_midpoint, lid]
  simp only [map_sub, map_sum, map_mul, AlgHom.commutes, Path.sample_sum_eq path _ active, Rat.cast_mul]
  rfl

theorem Path.stored_impulse (c : Trajectory) (k : BasisIndex) :
    (Path.stored c).sourceImpulse k = GraphWindImpulse.sourceImpulse c k := by
  have density (θ : ℝ) : (Path.stored c).graphDensity k θ = basisDensity c true k θ := by
    funext x
    simp only [Path.graphDensity, Path.stored_graph, basisDensity, surfaceArea, surfaceDepth, if_true,
      GraphMechanical.SurfaceModel.area]
    rfl
  simp only [Path.sourceImpulse, GraphWindImpulse.sourceImpulse, Path.graphMoment, Path.graphMean,
    GraphWindImpulse.graphMoment, moment, basisMean, Fin.val_zero, pow_zero, one_mul, density]
  rfl

/-- Only the input profile and the two families of Fourier operands are
checked. The projected covector is the result of their signed contractions. -/
structure GraphFactorsMatch (path : Path) (factors : SampleFactors path.trajectory) (θ : ℚ) : Prop where
  depth : ∀ d : DepthPower path.trajectory, (factors.depth d).Matches (path.sampleDepth θ d.val)
  load : ∀ m a ph, (factors.load m a ph).Matches (path.sampleLoad θ m a ph)

structure NativeSamples (path : Path) where
  profile : TestProfile path.trajectory
  graph : Node path → SampleFactors path.trajectory
  lid : SampleFactors path.trajectory

structure NativeSamples.Matches {path : Path} (native : NativeSamples path) : Prop where
  profile : ∀ k, path.trajectory.active k → ∀ m a ph (d : DepthPower path.trajectory),
    native.profile k m a ph d = sampleCoefficient path.trajectory k m a ph d.val
  graph : ∀ i, GraphFactorsMatch path (native.graph i) (path.node i)
  lid : native.lid.Matches (1 / 2) false

private theorem graphRow_eq {path : Path} (factors : SampleFactors path.trajectory)
    (profile : TestProfile path.trajectory) (k : BasisIndex) (θ : ℚ)
    (checked : GraphFactorsMatch path factors θ)
    (coefficients : ∀ m a ph (d : DepthPower path.trajectory),
      profile k m a ph d = sampleCoefficient path.trajectory k m a ph d.val) :
    factors.row path.trajectory profile k = constantMean (path.sampleSpectrum θ k) := by
  simp only [SampleFactors.row, Path.sampleSpectrum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun ph _ => Finset.sum_congr rfl fun d _ => ?_
  simpa only [WeightedPair.accumulate, WeightedPair.spectrum, mul_assoc] using
    WeightedPair.accumulate_eq
      ⟨profile k m a ph d, factors.depth d, factors.load m a ph⟩
      ⟨sampleCoefficient path.trajectory k m a ph d.val, path.sampleDepth θ d.val, path.sampleLoad θ m a ph⟩
      ⟨coefficients m a ph d, checked.depth d, checked.load m a ph⟩

def NativeSamples.impulse {path : Path} (native : NativeSamples path) (k : BasisIndex) : Radical :=
  if path.trajectory.active k then
    (∑ i : Node path, algebraMap ℚ Radical (path.trajectory.duration * path.weight i) *
      (native.graph i).row path.trajectory native.profile k) -
        algebraMap ℚ Radical path.trajectory.duration * native.lid.row path.trajectory native.profile k
  else 0

theorem NativeSamples.impulse_eq_exact {path : Path} (native : NativeSamples path)
    (checked : native.Matches) (k : BasisIndex) : native.impulse k = path.exactImpulse k := by
  by_cases active : path.trajectory.active k
  · rw [NativeSamples.impulse, Path.exactImpulse, if_pos active, if_pos active,
      native.lid.row_eq native.profile k (1 / 2) false checked.lid (checked.profile k active)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [graphRow_eq _ _ _ _ (checked.graph i) (checked.profile k active)]
  · simp [NativeSamples.impulse, Path.exactImpulse, active]

theorem NativeSamples.impulse_denotes {path : Path} (native : NativeSamples path)
    (checked : native.Matches) (k : BasisIndex) (active : path.trajectory.active k) :
    realRadical (native.impulse k) = path.sourceImpulse k := by
  rw [native.impulse_eq_exact checked, path.exactImpulse_denotes k active]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
