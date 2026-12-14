import Navier.FreeSurfaceResponseCurl.WetChartHandoff.WaveSupport
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.StoredCell

/-! The executed moment descriptor and an alias-free phase grid enclose
the signed work from one stored B4 candidate. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Aeneas.Std (U32)
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open NonlinearWetStage ReciprocalGraph
open GraphFlux (Spectrum ExactSpectrum)
open GraphFlux.ExactSpectrum (lift value)
open GraphKinetic (DepthSpectrum kineticEnergy kineticDensity)
open ProjectedKineticPower (velocitySpectrum velocitySpectrum_match storedVelocity storedVelocity_decode)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem timePolynomial_eq_of_support {degrees : Finset ℕ} (p : Parameters) (poly : DepthSpectrum)
    (covers : poly.support ⊆ degrees) (x : Horizontal) :
    timePolynomial poly.support (phaseCoefficient p poly x) =
      timePolynomial degrees (phaseCoefficient p poly x) := by
  funext t
  apply Finset.sum_subset covers
  intro k _ absent
  simp [phaseCoefficient, Polynomial.notMem_support_iff.mp absent]

structure MomentInputs (degrees : Finset ℕ) where
  index : ℕ → U32
  result : ℕ → U32 × U32
  exactIndex : ∀ k ∈ degrees, (index k).val = k
  called : ∀ k ∈ degrees, NavierWetChartSource.radau_excess (index k) = .ok (some (result k))

def integralBounds (degrees : Finset ℕ) (coeff : ℕ → Bounds) : Bounds :=
  Bounds.sum degrees (fun k => Bounds.scale (integralMoment k : ℝ) (coeff k))

private theorem integralBounds_contains (degrees : Finset ℕ) (coeff : ℕ → Bounds) (a : ℕ → ℝ)
    (contained : ∀ k ∈ degrees, (coeff k).Contains (a k)) :
    (integralBounds degrees coeff).Contains (∫ t in (0 : ℝ)..1, timePolynomial degrees a t) := by
  rw [timePolynomial_integral]
  apply Bounds.sum_contains
  intro k hk
  simpa [integralMoment] using Bounds.scale_contains (contained k hk) (integralMoment k : ℝ)

def gridBounds {nx ny : ℕ} (sample : Fin nx × Fin ny → Bounds) : Bounds :=
  Bounds.scale (((nx : ℝ) * ny)⁻¹) (Bounds.sum Finset.univ sample)

private theorem phase_at_grid (p : Parameters) {nx ny : ℕ} (j : Fin nx × Fin ny) (a : ExactSpectrum) :
    Spectrum.physical p (lift a) (p.fundamental⁻¹ • phaseNode j) =
      Spectrum.denote (lift a) (phaseNode j) := by
  simp [Spectrum.physical, smul_smul, p.fundamental_pos.ne']

variable {n : ℕ} {ι : Type} [Fintype ι] (c : FrozenCell n ι)
  (b : c.Branch) {ball : c.Ball b} (candidate : c.StoredCandidate b ball)

def sweepProfiles : WetVolume.VelocityProfiles :=
  velocitySpectrum c.basis (storedVelocity (candidate.words 1))

def sweepPolynomial : DepthSpectrum :=
  affineWorkPolynomial c.receipt.parametersQ.depth c.chart (endpointChart c (candidate.words 1))
    (kineticPolynomial c.receipt.parametersQ (sweepProfiles c b candidate))

def storedAffineTrace (t : ℝ) (x : Horizontal) : ℝ :=
  let words := candidate.words 1
  affineTrace c.receipt.parameters (c.velocity words.decode.fst)
    c.rows.frozenGraph (endpointGraph c words) t x

theorem sweepPolynomial_trace (matched : c.Matches) (x : Horizontal) :
    (fun t => storedAffineTrace c b candidate t x) =
      timePolynomial (sweepPolynomial c b candidate).support
        (phaseCoefficient c.receipt.parameters (sweepPolynomial c b candidate) x) := by
  apply affineWorkPolynomial_trace c.receipt.parametersQ
  · simpa only [sweepProfiles, FrozenCell.velocity, GraphWindImpulse.Trajectory.parameters, storedVelocity_decode] using
      velocitySpectrum_match c.receipt.parameters c.basis (storedVelocity (candidate.words 1))
  · exact FrozenCell.chart_matches matched
  · exact endpointChart_value c matched (candidate.words 1)

theorem stored_trace_integral (x : Horizontal) :
    (∫ t in (0 : ℝ)..1, storedAffineTrace c b candidate t x) =
      ∫ z in c.rows.frozenGraph x..endpointGraph c (candidate.words 1) x,
        kineticDensity c.receipt.parameters.physical.1.density (c.velocity (candidate.words 1).decode.fst) z x :=
  affine_trace_pointwise _ _ _ _ x

/-- Operand contact for the outward native sample arithmetic. The finite
sum can consume dense, zero-padded temporal coefficient words. Each
horizontal average is exact for the indicated support, irrespective of the
location or sign of any swept strip. -/
theorem native_sweep_bounds (matched : c.Matches) (d : ℕ) (dAdmitted : d ≤ 5)
    (degree : ∀ i, (sweepProfiles c b candidate i).natDegree ≤ d)
    (source : MomentInputs (Finset.range (2 * d + 1))) {nx ny : ℕ} (px : 0 < nx) (py : 0 < ny)
    (velocityWidth graphWidth : Fin 2 → ℕ)
    (vel : ∀ axis i k, WaveBound ((sweepProfiles c b candidate i).coeff k) axis (velocityWidth axis))
    (old : ∀ axis, WaveBound c.graph axis (graphWidth axis))
    (new : ∀ axis, WaveBound (storedHeightSpectrum c.rows.band (candidate.words 1)) axis (graphWidth axis))
    (gridX : 2 * velocityWidth 0 + (2 * d + 1) * graphWidth 0 < nx)
    (gridY : 2 * velocityWidth 1 + (2 * d + 1) * graphWidth 1 < ny)
    (samples : Fin nx × Fin ny → ℕ → Bounds)
    (enclosed : ∀ j k, k ∈ Finset.range (2 * d + 1) → (samples j k).Contains (phaseCoefficient c.receipt.parameters
      (sweepPolynomial c b candidate) (c.receipt.parameters.fundamental⁻¹ • phaseNode j) k)) :
    let words := candidate.words 1
    let u := c.velocity words.decode.fst
    let swept := kineticEnergy c.receipt.parameters u (endpointGraph c words) -
      kineticEnergy c.receipt.parameters u c.rows.frozenGraph
    let excess := normalizedMean c.receipt.parameters (fun x =>
      radau (fun t => storedAffineTrace c b candidate t x) -
        (∫ t in (0 : ℝ)..1, storedAffineTrace c b candidate t x))
    (gridBounds (fun j => integralBounds (Finset.range (2 * d + 1)) (samples j))).Contains swept ∧
      (gridBounds (fun j => excessBounds (Finset.range (2 * d + 1)) source.result (samples j))).Contains excess := by
  dsimp only
  let p := c.receipt.parameters
  let T := sweepPolynomial c b candidate
  let field := fun moment => Spectrum.physical p (lift (momentSpectrum moment T))
  let degrees := Finset.range (2 * d + 1)
  have covers : T.support ⊆ degrees := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp _ hk).trans
      (affineWorkPolynomial_degree c.receipt.parametersQ (sweepProfiles c b candidate) _ _ degree)))
  have admitted : ∀ k ∈ degrees, k ≤ 10 := by
    intro k hk
    have before := Finset.mem_range.mp hk
    omega
  have width (m : ℕ → ℚ) (axis : Fin 2) :
      WaveBound (momentSpectrum m T) axis (2 * velocityWidth axis + (2 * d + 1) * graphWidth axis) :=
    affineMoment_waveBound c.receipt.parametersQ (sweepProfiles c b candidate) c.chart
      (endpointChart c (candidate.words 1)) m d axis _ _ (vel axis) degree
      (WaveBound.chart _ (old axis)) (WaveBound.chart _ (new axis))
  have resolved (m : ℕ → ℚ) :
      ∀ k ∈ (lift (momentSpectrum m T)).support, k ≠ 0 → ¬(nx : ℤ) ∣ k 0 ∨ ¬(ny : ℤ) ∣ k 1 :=
    affineMoment_resolved (width m 0) (width m 1) gridX gridY
  have within (x : Horizontal) :
      timePolynomial degrees (phaseCoefficient p T x) = (fun t => storedAffineTrace c b candidate t x) := by
    rw [← timePolynomial_eq_of_support p T covers, ← sweepPolynomial_trace c b candidate matched]
  have integral (x : Horizontal) : field integralMoment x =
      ∫ t in (0 : ℝ)..1, storedAffineTrace c b candidate t x := by
    change (value (p.fundamental • x) (momentSpectrum integralMoment T)).re = _
    rw [integralMoment_column, ← sweepPolynomial_trace c b candidate matched]
  have excess (x : Horizontal) : field correctionMoment x =
      radau (fun t => storedAffineTrace c b candidate t x) -
        (∫ t in (0 : ℝ)..1, storedAffineTrace c b candidate t x) := by
    change (value (p.fundamental • x) (momentSpectrum correctionMoment T)).re = _
    rw [correctionMoment_column, ← sweepPolynomial_trace c b candidate matched]
  have sweepMean : normalizedMean p (field integralMoment) =
      kineticEnergy p (c.velocity (candidate.words 1).decode.fst) (endpointGraph c (candidate.words 1)) -
      kineticEnergy p (c.velocity (candidate.words 1).decode.fst) c.rows.frozenGraph := by
    have finish : Continuous (endpointGraph c (candidate.words 1)) :=
      (frozenGeometry_smooth _ _ _ _).continuous
    rw [kineticChange_eq_strip p c.frozen_smooth.continuous finish (c.velocity_smooth _)]
    simp only [funext integral, stored_trace_integral, signedStrip, p]
  constructor
  · rw [← sweepMean]
    apply phaseMean_bounds p px py _ (resolved integralMoment)
    intro j
    let x := p.fundamental⁻¹ • phaseNode j
    rw [← phase_at_grid p j]
    change (integralBounds degrees (samples j)).Contains (field integralMoment x)
    rw [integral x, ← within x]
    exact integralBounds_contains degrees (samples j) (phaseCoefficient p T x) (enclosed j)
  · rw [← funext excess]
    apply phaseMean_bounds p px py _ (resolved correctionMoment)
    intro j
    let x := p.fundamental⁻¹ • phaseNode j
    rw [← phase_at_grid p j]
    change (excessBounds degrees source.result (samples j)).Contains (field correctionMoment x)
    rw [excess x, ← within x]
    exact excessBounds_contains degrees (phaseCoefficient p T x) (samples j) source.index source.result
      source.exactIndex admitted source.called (enclosed j)

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
