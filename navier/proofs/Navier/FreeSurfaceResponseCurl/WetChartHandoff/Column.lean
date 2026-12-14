import Navier.FreeSurfaceResponseCurl.WetChartHandoff.SignedSweep
import Navier.FreeSurfaceResponseCurl.WetVolume.Moments

/-! The oriented strip at fixed Cartesian velocity. The exact wet-mass
difference and the depth coefficient divided difference measure one change. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open ResidualPolynomial (RationalParameters)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (rational value realRadical)
open GraphKinetic
open Transport (SlabVelocity SlabScalar packed SmoothVelocity)
open WetVolume (VelocityProfiles VelocityMatch massPair)
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def signedStrip (p : Parameters) (old next : Horizontal → ℝ) (f : SlabScalar) : ℝ :=
  normalizedMean p (fun x => ∫ z in old x..next x, f z x)

theorem columnChange_eq_strip (p : Parameters) {old next : Horizontal → ℝ} {f : SlabScalar}
    (old_cont : Continuous old) (next_cont : Continuous next) (cont : Continuous (packed f)) :
    columnMean p next f - columnMean p old f = signedStrip p old next f := by
  rw [columnMean, columnMean, ← normalizedMean_sub p
    (columnIntegral_continuous p next_cont cont) (columnIntegral_continuous p old_cont cont)]
  unfold signedStrip
  congr 1
  funext x
  exact intervalIntegral.integral_interval_sub_left
    ((depth_continuous cont x).intervalIntegrable _ _)
    ((depth_continuous cont x).intervalIntegrable _ _)

theorem kineticChange_eq_strip (p : Parameters) {old next : Horizontal → ℝ} {u : SlabVelocity}
    (old_cont : Continuous old) (next_cont : Continuous next) (smooth : SmoothVelocity u) :
    kineticEnergy p u next - kineticEnergy p u old =
      signedStrip p old next (kineticDensity p.physical.1.density u) :=
  columnChange_eq_strip p old_cont next_cont (kineticDensity_smooth smooth _).continuous

theorem kineticEnergy_eq_mass (p : Parameters) (u : SlabVelocity) (top : Horizontal → ℝ) :
    kineticEnergy p u top = massPair p top u u / 2 := by
  have pair (z : ℝ) (x : Horizontal) : kineticDensity p.physical.1.density u z x =
      (1 / 2 : ℝ) * (p.physical.1.density * ∑ i, u z x i * u z x i) := by
    simp only [kineticDensity, pow_two]
    ring
  unfold kineticEnergy massPair columnMean columnIntegral
  simp_rw [pair]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [normalizedMean_const_mul]
  ring

/-- Exact depth-integrated geometry at a fixed velocity. The signed
difference can be evaluated after separate primitives or as one strip. -/
def stripSpectrum (H : ℚ) (r₀ r₁ : ExactSpectrum) (a : DepthSpectrum) : ExactSpectrum :=
  columnSpectrum H r₁ a - columnSpectrum H r₀ a

theorem stripSpectrum_eq_dividedDifference (H : ℚ) (r₀ r₁ : ExactSpectrum) (a : DepthSpectrum) :
    stripSpectrum H r₀ r₁ a = (r₁ - r₀) * ∑ n ∈ a.support,
      rational (H / (n + 1 : ℚ)) * a.coeff n *
        ∑ j ∈ Finset.range (n + 1), r₁ ^ j * r₀ ^ (n - j) := by
  unfold stripSpectrum columnSpectrum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have factor := geom_sum₂_mul r₁ r₀ (n + 1)
  simp only [Nat.add_sub_cancel] at factor
  rw [show (r₁ - r₀) * (rational (H / (n + 1 : ℚ)) * a.coeff n *
      (∑ j ∈ Finset.range (n + 1), r₁ ^ j * r₀ ^ (n - j))) =
        (rational (H / (n + 1 : ℚ)) * a.coeff n) *
          ((∑ j ∈ Finset.range (n + 1), r₁ ^ j * r₀ ^ (n - j)) * (r₁ - r₀)) by ring, factor]
  ring

theorem stripSpectrum_mean (p : Parameters) (H : ℚ) (depth : (H : ℝ) = p.physical.1.depth)
    (a : DepthSpectrum) {r₀ r₁ : ExactSpectrum} (old next : Horizontal → ℝ)
    (start : ∀ x, value (p.fundamental • x) r₀ = (depthCoordinate p (old x) : ℂ))
    (finish : ∀ x, value (p.fundamental • x) r₁ = (depthCoordinate p (next x) : ℂ)) :
    realRadical (constantCoefficient (stripSpectrum H r₀ r₁ a)) =
      signedStrip p old next (fun z x => (depthValue p z x a).re) := by
  apply constantCoefficient_mean
  intro x
  simp only [stripSpectrum, map_sub, Complex.sub_re, columnSpectrum_value p H depth a r₁ _ x (finish x),
    columnSpectrum_value p H depth a r₀ _ x (start x)]
  have cont : Continuous (fun z => (depthValue p z x a).re) := by
    change Continuous (fun z => (a.eval₂ (value (p.fundamental • x)) (depthCoordinate p z : ℂ)).re)
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, depthCoordinate]
    exact Complex.continuous_re.comp (by fun_prop)
  exact intervalIntegral.integral_interval_sub_left
    (cont.intervalIntegrable _ _) (cont.intervalIntegrable _ _)

def kineticPolynomial (p : RationalParameters) (u : VelocityProfiles) : DepthSpectrum :=
  Polynomial.C (rational (p.density / 2)) * ∑ i, u i ^ 2

theorem kineticPolynomial_value (p : RationalParameters) (u : VelocityProfiles)
    (v : SlabVelocity) (matchV : VelocityMatch p.parameters u v) (z : ℝ) (x : Horizontal) :
    depthValue p.parameters z x (kineticPolynomial p u) =
      (kineticDensity p.parameters.physical.1.density v z x : ℂ) := by
  change depthValue p.parameters z x (kineticPolynomial p u) =
    (( (p.density : ℝ) / 2 * ∑ i, v z x i ^ 2 : ℝ) : ℂ)
  have constant : depthValue p.parameters z x (Polynomial.C (rational (p.density / 2))) =
      (((p.density / 2 : ℚ) : ℝ) : ℂ) := by simp [depthValue]
  simp only [kineticPolynomial, map_mul, map_sum, map_pow, constant, matchV z x,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Rat.cast_div,
    Rat.cast_ofNat]

theorem kineticStrip_mean (p : RationalParameters) (profiles : VelocityProfiles)
    (v : SlabVelocity) (matchV : VelocityMatch p.parameters profiles v) (smooth : SmoothVelocity v)
    {r₀ r₁ : ExactSpectrum} {old next : Horizontal → ℝ}
    (start_cont : Continuous old) (finish_cont : Continuous next)
    (start : ∀ x, value (p.parameters.fundamental • x) r₀ = (depthCoordinate p.parameters (old x) : ℂ))
    (finish : ∀ x, value (p.parameters.fundamental • x) r₁ = (depthCoordinate p.parameters (next x) : ℂ)) :
    realRadical (constantCoefficient (stripSpectrum p.depth r₀ r₁ (kineticPolynomial p profiles))) =
      kineticEnergy p.parameters v next - kineticEnergy p.parameters v old := by
  rw [stripSpectrum_mean p.parameters p.depth rfl _ old next start finish,
    kineticChange_eq_strip p.parameters start_cont finish_cont smooth]
  simp only [kineticPolynomial_value p profiles v matchV, Complex.ofReal_re]

/-- Each horizontal point satisfies the exact affine work identity in
physical metres. The depth Jacobian is already included in the top motion. -/
theorem affine_trace_pointwise (p : Parameters) (v : SlabVelocity)
    (old next : Horizontal → ℝ) (x : Horizontal) :
    (∫ t in (0 : ℝ)..1,
      (next x - old x) * kineticDensity p.physical.1.density v
        ((next x - old x) * t + old x) x) =
    ∫ z in old x..next x, kineticDensity p.physical.1.density v z x :=
  affine_trace_exact (fun z => kineticDensity p.physical.1.density v z x) (old x) (next x)

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
