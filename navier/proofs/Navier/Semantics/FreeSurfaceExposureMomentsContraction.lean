import Navier.Semantics.FreeSurfaceExposureMomentsProducer

/-! On a centred rectangle the two second moments `E[r s]`,
`E[s²]` (and `E[r²]`) are sums over pairs of basis elements `(mode, phase)` of a mask-free spatial
pair table (window factors times centre values at the sum and difference wavevectors) times a
mask-free time pair table (`B̄`, exact power integrals); the two means are sums over basis
elements of a spatial mean table times a time mean table. The mask selects the index sets only.
These are the sums the integer kernel must enclose. -/

namespace Navier.Semantics.FreeSurfaceExposureMoments

open Set FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open Navier.FreeSurfaceResponse

set_option autoImplicit false

noncomputable section

/-! ### Basis expansions -/

/-- Unit phase vector. -/
def unit (p : Fin 2) : PhaseVector := WithLp.toLp 2 fun q => if q = p then 1 else 0

theorem slope_expand (k : Wavevector) (a : PhaseVector) (d x : Horizontal) :
    slope k a d x = ∑ p, a p * slope k (unit p) d x := by
  simp [FreeSurfaceHorizontalRealization.slope, unit, Fin.sum_univ_two]
  ring

theorem pairMoment_expand (c w : Horizontal) (k l : Wavevector) (a b : PhaseVector)
    (d : Horizontal) :
    pairMoment c w k l a b d = ∑ p, ∑ q, a p * b q * pairMoment c w k l (unit p) (unit q) d := by
  simp [pairMoment, diffPair, sumPair, rotate, wave, Fin.sum_univ_two, unit]
  ring

/-! ### Shutter linearity -/

namespace Shutter

variable {ι : Type*} [Fintype ι] (S : Shutter ι)

theorem mean_const_mul (a : ℝ) (f : ι → ℝ → ℝ) :
    S.mean (fun c θ => a * f c θ) = a * S.mean f := by
  simp only [mean, intervalIntegral.integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem mean_finsetSum {T : Type*} (s : Finset T) (f : T → ι → ℝ → ℝ)
    (hf : ∀ t ∈ s, ∀ c, Continuous (f t c)) :
    S.mean (fun c θ => ∑ t ∈ s, f t c θ) = ∑ t ∈ s, S.mean (f t) := by
  simp only [mean]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [intervalIntegral.integral_finsetSum fun t ht => (hf t ht c).intervalIntegrable _ _,
    Finset.mul_sum]

theorem mean_sum_mul {T : Type*} (s : Finset T) (X : T → ℝ) (g : T → ι → ℝ → ℝ)
    (hg : ∀ t ∈ s, ∀ c, Continuous (g t c)) :
    S.mean (fun c θ => ∑ t ∈ s, X t * g t c θ) = ∑ t ∈ s, X t * S.mean (g t) := by
  rw [S.mean_finsetSum s (fun t c θ => X t * g t c θ)
    fun t ht c => continuous_const.mul (hg t ht c)]
  exact Finset.sum_congr rfl fun t _ => S.mean_const_mul (X t) (g t)

end Shutter

/-! ### Tables -/

/-- Mask-free spatial pair table. -/
def spaceTable (c w d : Horizontal) (i : Fin 3) (p : Fin 2) (j : Fin 3) (q : Fin 2) : ℝ :=
  pairMoment c w (κ i) (κ j) (unit p) (unit q) d

/-- Mask-free spatial mean table. -/
def spaceMean (c w d : Horizontal) (i : Fin 3) (p : Fin 2) : ℝ :=
  windowFactor (κ i) w * slope (κ i) (unit p) d c

namespace Acquisition

variable {ι : Type*} [Fintype ι] (A : Acquisition ι)

/-- Mask-free time pair table `B̄`; closed form `Shutter.mean_quadratic_mul`. -/
def timeTable (i : Fin 3) (p : Fin 2) (j : Fin 3) (q : Fin 2) : ℝ :=
  A.shutter.mean fun c θ => quadratic (A.stage c i p) θ * quadratic (A.stage c j q) θ

/-- Mask-free time mean table; closed form `Shutter.mean_quadratic`. -/
def timeMean (i : Fin 3) (p : Fin 2) : ℝ :=
  A.shutter.mean fun c θ => quadratic (A.stage c i p) θ

theorem phases_amplitude (c : ι) (θ : ℝ) (i : Fin 3) (p : Fin 2) :
    CatalogueObservation.phases (A.amplitude c θ) i p = quadratic (A.stage c i p) θ := rfl

/-- Pair contraction under the shutter. -/
theorem pair_contraction (cc ww : Horizontal) (P Q : Finset (Fin 3)) :
    A.shutter.mean (fun c θ => ∑ i ∈ P, ∑ j ∈ Q, pairMoment cc ww (κ i) (κ j)
        (CatalogueObservation.phases (A.amplitude c θ) i)
        (CatalogueObservation.phases (A.amplitude c θ) j) A.direction) =
      ∑ i ∈ P, ∑ j ∈ Q, ∑ p, ∑ q, spaceTable cc ww A.direction i p j q * A.timeTable i p j q := by
  have cq (i : Fin 3) (p : Fin 2) (c : ι) : Continuous fun θ => quadratic (A.stage c i p) θ :=
    quadratic_continuous _
  have e : ∀ c θ, (∑ i ∈ P, ∑ j ∈ Q, pairMoment cc ww (κ i) (κ j)
      (CatalogueObservation.phases (A.amplitude c θ) i)
      (CatalogueObservation.phases (A.amplitude c θ) j) A.direction) =
      ∑ i ∈ P, ∑ j ∈ Q, ∑ p, ∑ q, spaceTable cc ww A.direction i p j q *
        (quadratic (A.stage c i p) θ * quadratic (A.stage c j q) θ) := fun c θ => by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pairMoment_expand]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [spaceTable, phases_amplitude]
    ring
  simp only [e]
  rw [A.shutter.mean_finsetSum P _ fun i _ c => by fun_prop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.shutter.mean_finsetSum Q _ fun j _ c => by fun_prop]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [A.shutter.mean_finsetSum Finset.univ _ fun p _ c => by fun_prop]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [A.shutter.mean_sum_mul Finset.univ (fun q => spaceTable cc ww A.direction i p j q)
    (fun q c θ => quadratic (A.stage c i p) θ * quadratic (A.stage c j q) θ)
    fun q _ c => (cq i p c).mul (cq j q c)]
  rfl

/-- (b) with time: on a centred rectangle, `E[r s]` is the masked contraction of the spatial
and time tables. -/
theorem cross_contraction {cc ww : Horizontal} {hw : ∀ i, 0 < ww i}
    (hR : A.rectangle = centred cc ww hw) :
    A.cross = A.k0 ^ 2 * ∑ i ∈ retained A.mask, ∑ j ∈ dropped A.mask, ∑ p, ∑ q,
      spaceTable cc ww A.direction i p j q * A.timeTable i p j q := by
  unfold Acquisition.cross exposureMean
  rw [hR]
  have step : ∀ c θ, (centred cc ww hw).mean
      (fun x => A.retainedOf A.amplitude c θ x * A.omittedOf A.amplitude c θ x) =
      A.k0 ^ 2 * ∑ i ∈ retained A.mask, ∑ j ∈ dropped A.mask, pairMoment cc ww (κ i) (κ j)
        (CatalogueObservation.phases (A.amplitude c θ) i)
        (CatalogueObservation.phases (A.amplitude c θ) j) A.direction := fun c θ =>
    (raw_moments cc ww hw A.k0 A.mask (A.amplitude c θ) A.direction).2.2.1
  simp only [step]
  rw [A.shutter.mean_const_mul, pair_contraction]

/-- `E[s^2]`: the same tables, omitted against omitted. -/
theorem square_contraction {cc ww : Horizontal} {hw : ∀ i, 0 < ww i}
    (hR : A.rectangle = centred cc ww hw) :
    A.squareS = A.k0 ^ 2 * ∑ i ∈ dropped A.mask, ∑ j ∈ dropped A.mask, ∑ p, ∑ q,
      spaceTable cc ww A.direction i p j q * A.timeTable i p j q := by
  unfold Acquisition.squareS exposureMean
  rw [hR]
  have step : ∀ c θ, (centred cc ww hw).mean (fun x => A.omittedOf A.amplitude c θ x ^ 2) =
      A.k0 ^ 2 * ∑ i ∈ dropped A.mask, ∑ j ∈ dropped A.mask, pairMoment cc ww (κ i) (κ j)
        (CatalogueObservation.phases (A.amplitude c θ) i)
        (CatalogueObservation.phases (A.amplitude c θ) j) A.direction := fun c θ =>
    (raw_moments cc ww hw A.k0 A.mask (A.amplitude c θ) A.direction).2.2.2
  simp only [step]
  rw [A.shutter.mean_const_mul, pair_contraction]

/-- Mean contraction under the shutter. -/
theorem mean_contraction (cc ww : Horizontal) (P : Finset (Fin 3)) :
    A.shutter.mean (fun c θ => ∑ i ∈ P, windowFactor (κ i) ww *
        slope (κ i) (CatalogueObservation.phases (A.amplitude c θ) i) A.direction cc) =
      ∑ i ∈ P, ∑ p, spaceMean cc ww A.direction i p * A.timeMean i p := by
  have e : ∀ c θ, (∑ i ∈ P, windowFactor (κ i) ww *
      slope (κ i) (CatalogueObservation.phases (A.amplitude c θ) i) A.direction cc) =
      ∑ i ∈ P, ∑ p, spaceMean cc ww A.direction i p * quadratic (A.stage c i p) θ := fun c θ => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slope_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [spaceMean, phases_amplitude]
    ring
  simp only [e]
  rw [A.shutter.mean_finsetSum P _ fun i _ c => by fun_prop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.shutter.mean_sum_mul Finset.univ (fun p => spaceMean cc ww A.direction i p)
    (fun p c θ => quadratic (A.stage c i p) θ) fun p _ c => quadratic_continuous _]
  rfl

/-- `E r` and `E s`: the spatial mean table against the time mean table. -/
theorem means_contraction {cc ww : Horizontal} {hw : ∀ i, 0 < ww i}
    (hR : A.rectangle = centred cc ww hw) :
    A.meanR = A.k0 * ∑ i ∈ retained A.mask, ∑ p, spaceMean cc ww A.direction i p * A.timeMean i p ∧
      A.meanS = A.k0 * ∑ i ∈ dropped A.mask, ∑ p, spaceMean cc ww A.direction i p * A.timeMean i p := by
  unfold Acquisition.meanR Acquisition.meanS exposureMean
  rw [hR]
  have r : ∀ c θ, (centred cc ww hw).mean (A.retainedOf A.amplitude c θ) =
      A.k0 * ∑ i ∈ retained A.mask, windowFactor (κ i) ww *
        slope (κ i) (CatalogueObservation.phases (A.amplitude c θ) i) A.direction cc := fun c θ =>
    (raw_moments cc ww hw A.k0 A.mask (A.amplitude c θ) A.direction).1
  have s : ∀ c θ, (centred cc ww hw).mean (A.omittedOf A.amplitude c θ) =
      A.k0 * ∑ i ∈ dropped A.mask, windowFactor (κ i) ww *
        slope (κ i) (CatalogueObservation.phases (A.amplitude c θ) i) A.direction cc := fun c θ =>
    (raw_moments cc ww hw A.k0 A.mask (A.amplitude c θ) A.direction).2.1
  simp only [r, s]
  rw [A.shutter.mean_const_mul, A.shutter.mean_const_mul, mean_contraction, mean_contraction]
  exact ⟨rfl, rfl⟩

/-- `E[r^2]`: retained against retained, for `v_hi`. -/
theorem retainedSquare_contraction {cc ww : Horizontal} {hw : ∀ i, 0 < ww i}
    (hR : A.rectangle = centred cc ww hw) :
    exposureMean A.rectangle A.shutter (fun c θ x => A.retainedOf A.amplitude c θ x ^ 2) =
      A.k0 ^ 2 * ∑ i ∈ retained A.mask, ∑ j ∈ retained A.mask, ∑ p, ∑ q,
        spaceTable cc ww A.direction i p j q * A.timeTable i p j q := by
  unfold exposureMean
  rw [hR]
  have step : ∀ c θ, (centred cc ww hw).mean (fun x => A.retainedOf A.amplitude c θ x ^ 2) =
      A.k0 ^ 2 * ∑ i ∈ retained A.mask, ∑ j ∈ retained A.mask, pairMoment cc ww (κ i) (κ j)
        (CatalogueObservation.phases (A.amplitude c θ) i)
        (CatalogueObservation.phases (A.amplitude c θ) j) A.direction := fun c θ =>
    retained_square cc ww hw A.k0 A.mask (A.amplitude c θ) A.direction
  simp only [step]
  rw [A.shutter.mean_const_mul, pair_contraction]

end Acquisition

end
end Navier.Semantics.FreeSurfaceExposureMoments

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.slope_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.slope_expand

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.pairMoment_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.pairMoment_expand

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_const_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_finsetSum

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_sum_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Shutter.mean_sum_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.phases_amplitude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.phases_amplitude

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.pair_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.pair_contraction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.cross_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.cross_contraction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.square_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.square_contraction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.mean_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.mean_contraction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.means_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.means_contraction

/-- info: 'Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.retainedSquare_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureMoments.Acquisition.retainedSquare_contraction
