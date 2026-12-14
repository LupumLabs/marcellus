import Navier.FreeSurfaceResponseCurl.GraphFlux.SpectrumGraph

/-! The three exact spectral powers and their meanings on the physical patch. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse
open Navier.Semantics.FreeSurfaceHorizontalRealization

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace ExactSpectrum

theorem physical_eq (p : Parameters) {a : ExactSpectrum} {f : Horizontal → ℝ}
    (pointwise : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) :
    Spectrum.physical p (lift a) = f := by
  funext x
  exact congrArg Complex.re (pointwise x)

theorem hermitian_of_physical_value (p : Parameters) {a : ExactSpectrum} {f : Horizontal → ℝ}
    (pointwise : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) :
    Spectrum.Hermitian (lift a) := by
  apply Spectrum.Hermitian.of_real (f := fun x => f (p.fundamental⁻¹ • x))
  intro x
  simpa only [value, RingHom.comp_apply, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne',
    one_smul] using pointwise (p.fundamental⁻¹ • x)

theorem power_eq_physical (p : Parameters) (a : ExactSpectrum)
    (real : Spectrum.Hermitian (lift a)) :
    realRadical (power a) = normalizedMean p (fun x => Spectrum.physical p (lift a) x ^ 2) := by
  rw [power_cast, Spectrum.normalizedMean_square p real]

end ExactSpectrum

/-- Exact mean-square accumulators, before any directed dyadic conversion. -/
structure MeanSquares where
  fullMinusFlat : Radical
  outsideCatalogue : Radical
  fullMinusFlatAndFirstVariation : Radical

namespace Operands

open ExactSpectrum

def meanSquares (o : Operands) : MeanSquares where
  fullMinusFlat := power (o.full - o.flat)
  outsideCatalogue := power (Spectrum.omitted o.full)
  fullMinusFlatAndFirstVariation := power (o.full - (o.flat + o.variation))

def retainedField (o : Operands) (p : Parameters) : Horizontal → ℝ :=
  Spectrum.physical p (Spectrum.retained (lift o.full))

theorem meanSquares_eq (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental) :
    let f := graphFlux (o.velocity p) (o.graph p)
    let f₀ := graphFlux (o.velocity p) 0
    let q := firstVariation (o.velocity p) (o.graph p)
    realRadical o.meanSquares.fullMinusFlat =
      normalizedMean p (fun x => (f x - f₀ x) ^ 2) ∧
    realRadical o.meanSquares.outsideCatalogue =
      normalizedMean p (fun x => (f x - o.retainedField p x) ^ 2) ∧
    realRadical o.meanSquares.fullMinusFlatAndFirstVariation =
      normalizedMean p (fun x => (f x - (f₀ x + q x)) ^ 2) := by
  dsimp only
  have f := o.value_full p hh hk
  have f₀ := o.value_flat p hh hk
  have q := o.value_variation p hh hk
  have h₁ (x : Horizontal) :
      value (p.fundamental • x) (o.full - o.flat) =
        ((graphFlux (o.velocity p) (o.graph p) x - graphFlux (o.velocity p) 0 x : ℝ) : ℂ) := by
    rw [map_sub, f, f₀, Complex.ofReal_sub]
  have h₃ (x : Horizontal) :
      value (p.fundamental • x) (o.full - (o.flat + o.variation)) =
        ((graphFlux (o.velocity p) (o.graph p) x -
          (graphFlux (o.velocity p) 0 x + firstVariation (o.velocity p) (o.graph p) x) : ℝ) : ℂ) := by
    rw [map_sub, map_add, f, f₀, q, Complex.ofReal_sub, Complex.ofReal_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [meanSquares, power_eq_physical p _ (hermitian_of_physical_value p h₁), physical_eq p h₁]
  · rw [meanSquares, power_cast, lift_omitted,
      ← Spectrum.normalizedMean_square p (hermitian_of_physical_value p f).omitted]
    simp only [Spectrum.physical_omitted, physical_eq p f, retainedField]
  · rw [meanSquares, power_eq_physical p _ (hermitian_of_physical_value p h₃), physical_eq p h₃]

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
