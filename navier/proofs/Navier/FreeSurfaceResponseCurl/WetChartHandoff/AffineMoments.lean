import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Column
import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Temporal

/-! Substituting the affine chart in the complete kinetic polynomial gives
an exact time polynomial at every horizontal position. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Polynomial
open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ResidualPolynomial (RationalParameters)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (rational value)
open GraphKinetic
open Transport (SlabVelocity)
open WetVolume (VelocityProfiles VelocityMatch)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def affineChart (r₀ r₁ : ExactSpectrum) : DepthSpectrum :=
  C r₀ + C (r₁ - r₀) * X

def affineWorkPolynomial (H : ℚ) (r₀ r₁ : ExactSpectrum) (density : DepthSpectrum) : DepthSpectrum :=
  C (rational H * (r₁ - r₀)) * density.comp (affineChart r₀ r₁)

def affineTrace (p : Parameters) (u : SlabVelocity) (old next : Horizontal → ℝ)
    (t : ℝ) (x : Horizontal) : ℝ :=
  let δ := next x - old x
  δ * kineticDensity p.physical.1.density u (δ * t + old x) x

/-- Every term in the affine sweep uses the endpoint fields on the same
Cartesian coordinates. The depth factor occurs once, in the top rate. -/
theorem affineWorkPolynomial_value (p : RationalParameters) (profiles : VelocityProfiles)
    (u : SlabVelocity) (matchV : VelocityMatch p.parameters profiles u)
    {r₀ r₁ : ExactSpectrum} {old next : Horizontal → ℝ}
    (start : ∀ x, value (p.parameters.fundamental • x) r₀ = (depthCoordinate p.parameters (old x) : ℂ))
    (finish : ∀ x, value (p.parameters.fundamental • x) r₁ = (depthCoordinate p.parameters (next x) : ℂ))
    (t : ℝ) (x : Horizontal) :
    (affineWorkPolynomial p.depth r₀ r₁ (kineticPolynomial p profiles)).eval₂
        (value (p.parameters.fundamental • x)) (t : ℂ) = (affineTrace p.parameters u old next t x : ℂ) := by
  let δ := next x - old x
  let z := δ * t + old x
  have depth : (p.depth : ℝ) = p.parameters.physical.1.depth := rfl
  have shift : depthCoordinate p.parameters (next x) - depthCoordinate p.parameters (old x) =
      δ / (p.depth : ℝ) := by
    simp only [depthCoordinate, ← depth, δ, ← sub_div]
    congr 1
    ring
  have rate : (p.depth : ℝ) * (δ / (p.depth : ℝ)) = δ := by
    rw [depth]
    field_simp [p.parameters.physical.2.depth.ne']
  have chart : depthCoordinate p.parameters (old x) + (δ / (p.depth : ℝ)) * t =
      depthCoordinate p.parameters z := by
    simp only [depthCoordinate, ← depth, z]
    ring
  unfold affineWorkPolynomial affineChart
  simp only [eval₂_mul, eval₂_C, eval₂_comp, eval₂_add, eval₂_sub, eval₂_X, map_mul, map_sub, start x, finish x,
    GraphFlux.ExactSpectrum.value_rational, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, shift, rate, chart]
  rw [show eval₂ (value (p.parameters.fundamental • x)) (depthCoordinate p.parameters z : ℂ)
      (kineticPolynomial p profiles) = depthValue p.parameters z x (kineticPolynomial p profiles) from rfl,
    kineticPolynomial_value p profiles u matchV]
  exact (Complex.ofReal_mul _ _).symm

/-- Substituting an affine chart preserves the maximal depth degree.
The degree bound applies to the full polynomial, so there is no omitted
temporal coefficient at the executed cutoff. -/
theorem affineWorkPolynomial_degree (p : RationalParameters) (profiles : VelocityProfiles)
    (r₀ r₁ : ExactSpectrum) {d : ℕ} (profileDegree : ∀ i, (profiles i).natDegree ≤ d) :
    (affineWorkPolynomial p.depth r₀ r₁ (kineticPolynomial p profiles)).natDegree ≤ 2 * d := by
  have chartDegree : (affineChart r₀ r₁).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  have kineticDegree : (kineticPolynomial p profiles).natDegree ≤ 2 * d := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_pow_le_of_le 2 (profileDegree i)
  unfold affineWorkPolynomial
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_comp_le.trans (by
      simpa only [mul_one] using Nat.mul_le_mul kineticDegree chartDegree))

def phaseCoefficient (p : Parameters) (poly : DepthSpectrum) (x : Horizontal) (k : ℕ) : ℝ :=
  (value (p.fundamental • x) (poly.coeff k)).re

theorem temporalExpansion (p : Parameters) (poly : DepthSpectrum) (x : Horizontal) (t : ℝ) :
    (poly.eval₂ (value (p.fundamental • x)) (t : ℂ)).re =
      timePolynomial poly.support (phaseCoefficient p poly x) t := by
  change Complex.reAddGroupHom (poly.eval₂ (value (p.fundamental • x)) (t : ℂ)) = _
  rw [eval₂_eq_sum]
  simp only [Polynomial.sum, map_sum, timePolynomial, phaseCoefficient, Complex.coe_reAddGroupHom,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def momentSpectrum (moment : ℕ → ℚ) (poly : DepthSpectrum) : ExactSpectrum :=
  ∑ k ∈ poly.support, poly.coeff k * rational (moment k)

theorem momentSpectrum_value (p : Parameters) (moment : ℕ → ℚ) (poly : DepthSpectrum) (x : Horizontal) :
    (value (p.fundamental • x) (momentSpectrum moment poly)).re =
      ∑ k ∈ poly.support, phaseCoefficient p poly x k * (moment k : ℝ) := by
  change Complex.reAddGroupHom (value (p.fundamental • x) (momentSpectrum moment poly)) = _
  simp only [momentSpectrum, map_sum, map_mul, Complex.coe_reAddGroupHom,
    GraphFlux.ExactSpectrum.value_rational, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, phaseCoefficient]

def integralMoment (k : ℕ) : ℚ := 1 / (k + 1)
def correctionMoment (k : ℕ) : ℚ := (3 / 4) * (1 / 3) ^ k + 1 / 4 - integralMoment k

theorem correctionMoment_cast (k : ℕ) :
    (correctionMoment k : ℝ) = NavierWetChartSource.excessMoment k := by
  simp [correctionMoment, integralMoment, NavierWetChartSource.excessMoment]

theorem affineWorkPolynomial_trace (p : RationalParameters) (profiles : VelocityProfiles)
    (u : SlabVelocity) (matchV : VelocityMatch p.parameters profiles u)
    {r₀ r₁ : ExactSpectrum} {old next : Horizontal → ℝ}
    (start : ∀ x, value (p.parameters.fundamental • x) r₀ = (depthCoordinate p.parameters (old x) : ℂ))
    (finish : ∀ x, value (p.parameters.fundamental • x) r₁ = (depthCoordinate p.parameters (next x) : ℂ))
    (x : Horizontal) :
    let poly := affineWorkPolynomial p.depth r₀ r₁ (kineticPolynomial p profiles)
    (fun t => affineTrace p.parameters u old next t x) = timePolynomial poly.support (phaseCoefficient p.parameters poly x) := by
  dsimp only
  funext t
  rw [← temporalExpansion, affineWorkPolynomial_value p profiles u matchV start finish, Complex.ofReal_re]

theorem integralMoment_column (p : Parameters) (poly : DepthSpectrum) (x : Horizontal) :
    (value (p.fundamental • x) (momentSpectrum integralMoment poly)).re =
      ∫ t in (0 : ℝ)..1, timePolynomial poly.support (phaseCoefficient p poly x) t := by
  rw [momentSpectrum_value, timePolynomial_integral]
  simp [integralMoment]

theorem correctionMoment_column (p : Parameters) (poly : DepthSpectrum) (x : Horizontal) :
    let f := timePolynomial poly.support (phaseCoefficient p poly x)
    (value (p.fundamental • x) (momentSpectrum correctionMoment poly)).re =
      radau f - (∫ t in (0 : ℝ)..1, f t) := by
  dsimp only
  rw [momentSpectrum_value, radau_timePolynomial_excess]
  simp only [correctionMoment_cast]

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
