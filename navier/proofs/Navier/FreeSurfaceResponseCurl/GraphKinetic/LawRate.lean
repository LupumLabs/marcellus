import Navier.FreeSurfaceResponseCurl.GraphKinetic.Geometry

/-! The Reynolds derivative of kinetic energy in the actual graph column. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceHorizontalRealization Transport
open scoped BigOperators ContDiff Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def kineticEnergy (p : Parameters) (v : SlabVelocity) (eta : Horizontal → ℝ) : ℝ :=
  columnMean p eta (kineticDensity p.physical.1.density v)

def movingBoundaryPower (p : Parameters) (v : SlabVelocity) (eta e : Horizontal → ℝ) : ℝ :=
  normalizedMean p (fun x => kineticDensity p.physical.1.density v (eta x) x * e x)

def kineticRate (p : Parameters) (v vdot : SlabVelocity) (eta e : Horizontal → ℝ) : ℝ :=
  columnMean p eta (kineticPowerDensity p.physical.1.density v vdot) + movingBoundaryPower p v eta e

private def timePartial {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : ℝ × A → ℝ) (q : ℝ × A) : ℝ :=
  fderiv ℝ f q (1, 0)

private theorem timePartial_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ × A → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (timePartial f) :=
  ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

private theorem timePartial_hasDerivAt {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ × A → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (a : A) :
    HasDerivAt (fun s => f (s, a)) (timePartial f (t, a)) t :=
  (((hf.differentiable (by simp)) (t, a)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a)))

/-- Reynolds differentiation with the bed fixed and the Eulerian fields
extended in Cartesian coordinates across the upper surface. -/
theorem kineticEnergy_hasDerivAt (p : Parameters) (v : ℝ → SlabVelocity)
    (eta : ℝ → Horizontal → ℝ) (t₀ : ℝ) (vdot : SlabVelocity) (e : Horizontal → ℝ)
    (smoothV : ∀ i, ContDiff ℝ ∞ (fun q : ℝ × SlabPoint => packed (fun z x => v q.1 z x i) q.2))
    (smoothEta : ContDiff ℝ ∞ (Function.uncurry eta))
    (rateV : ∀ z x i, HasDerivAt (fun t => v t z x i) (vdot z x i) t₀)
    (rateEta : ∀ x, HasDerivAt (fun t => eta t x) (e x) t₀) :
    HasDerivAt (fun t => kineticEnergy p (v t) (eta t)) (kineticRate p (v t₀) vdot (eta t₀) e) t₀ := by
  let ρ := p.physical.1.density
  let k (t : ℝ) := kineticDensity ρ (v t)
  let packedK (q : ℝ × SlabPoint) := packed (k q.1) q.2
  have smoothK : ContDiff ℝ ∞ packedK :=
    contDiff_const.mul (ContDiff.sum fun i _ => (smoothV i).pow 2)
  let dk (t z : ℝ) (x : Horizontal) := timePartial packedK (t, position z x)
  let de (t : ℝ) (x : Horizontal) := timePartial eta.uncurry (t, x)
  have kRate (t z : ℝ) (x : Horizontal) : HasDerivAt (fun s => k s z x) (dk t z x) t := by
    simpa only [dk, packedK, packed_position] using timePartial_hasDerivAt smoothK t (position z x)
  have rateContact (z : ℝ) (x : Horizontal) : dk t₀ z x = kineticPowerDensity ρ (v t₀) vdot z x := by
    have piece (i : Fin 3) : HasDerivAt (fun t => (v t z x i) ^ 2) (2 * (v t₀ z x i * vdot z x i)) t₀ := by
      have h := (rateV z x i).fun_pow 2
      simpa [mul_assoc] using h
    have d := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => piece i)).const_mul (ρ / 2)
    have eq := (kRate t₀ z x).unique d
    rw [eq, ← Finset.mul_sum, kineticPowerDensity]
    ring
  have etaContact (x : Horizontal) : de t₀ x = e x :=
    (timePartial_hasDerivAt smoothEta t₀ x).unique (rateEta x)
  let column (t : ℝ) := columnIntegral p (eta t) (k t)
  let dcolumn (t : ℝ) (x : Horizontal) := columnIntegral p (eta t) (dk t) x + k t (eta t x) x * de t x
  have kContinuous : Continuous (Function.uncurry (fun q : ℝ × Horizontal => fun z => k q.1 z q.2)) := by
    change Continuous (fun q : (ℝ × Horizontal) × ℝ => k q.1.1 q.2 q.1.2)
    simpa only [Function.comp_def, packedK, packed_position] using
      smoothK.continuous.comp (by unfold position; fun_prop :
        Continuous (fun q : (ℝ × Horizontal) × ℝ => (q.1.1, position q.2 q.1.2)))
  have dkContinuous : Continuous (Function.uncurry (fun q : ℝ × Horizontal => fun z => dk q.1 z q.2)) :=
    (timePartial_continuous smoothK).comp (by unfold position; fun_prop :
      Continuous (fun q : (ℝ × Horizontal) × ℝ => (q.1.1, position q.2 q.1.2)))
  have columnContinuous : Continuous (Function.uncurry column) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous kContinuous smoothEta.continuous
  have dcolumnContinuous : Continuous (Function.uncurry dcolumn) := by
    apply Continuous.add (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      dkContinuous smoothEta.continuous)
    apply Continuous.mul _ (timePartial_continuous smoothEta)
    have chart : Continuous (fun q : ℝ × Horizontal => (q, eta.uncurry q)) := by fun_prop
    exact kContinuous.comp chart
  have columnRate (t : ℝ) (x : Horizontal) : HasDerivAt (fun s => column s x) (dcolumn t x) t := by
    have chart : Continuous (fun q : ℝ × ℝ => ((q.1, x), q.2)) := by fun_prop
    exact movingInterval_hasDerivAt (f := fun s z => k s z x) (ft := fun s z => dk s z x)
      (kContinuous.comp chart) (dkContinuous.comp chart) (fun s z => kRate s z x)
      (smoothEta.continuous.comp (by fun_prop : Continuous (fun s : ℝ => (s, x))))
      (timePartial_hasDerivAt smoothEta t x)
  have result := normalizedMean_hasDerivAt p t₀ columnContinuous dcolumnContinuous columnRate
  change HasDerivAt (fun t => kineticEnergy p (v t) (eta t)) _ t₀ at result
  refine result.congr_deriv ?_
  have value (x : Horizontal) : dcolumn t₀ x = columnIntegral p (eta t₀) (kineticPowerDensity ρ (v t₀) vdot) x +
      k t₀ (eta t₀ x) x * e x := by
    simp only [dcolumn, columnIntegral, rateContact, etaContact]
  rw [show dcolumn t₀ = _ from funext value]
  have heightContinuous : Continuous (eta t₀) := smoothEta.continuous.comp
    (by fun_prop : Continuous (fun x : Horizontal => (t₀, x)))
  have rateContinuous : Continuous e := by
    rw [← funext etaContact]
    exact (timePartial_continuous smoothEta).comp
      (by fun_prop : Continuous (fun x : Horizontal => (t₀, x)))
  have powerContinuous : Continuous (packed (kineticPowerDensity ρ (v t₀) vdot)) := by
    have same : dk t₀ = kineticPowerDensity ρ (v t₀) vdot := funext fun z => funext (rateContact z)
    rw [← same]
    change Continuous (fun q : SlabPoint => timePartial packedK (t₀, q))
    exact (timePartial_continuous smoothK).comp (continuous_const.prodMk continuous_id)
  have kSnap : Continuous (packed (k t₀)) :=
    smoothK.continuous.comp (continuous_const.prodMk continuous_id)
  exact normalizedMean_add p (columnIntegral_continuous p heightContinuous powerContinuous)
    ((value_continuous kSnap heightContinuous).mul rateContinuous)

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
