import Navier.FreeSurfaceResponseCurl.GraphFlux.Source
import Navier.FreeSurfaceResponseCurl.GraphFlux.Geometry

/-! Zero-frequency conservation in the signed source spectra. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters capturedRows)
open FreeSurfaceHorizontalRealization Transport.Source ExactSpectrum
open scoped ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem ExactSpectrum.zeroCoefficient_of_zeroMean (p : Parameters) {a : ExactSpectrum}
    {f : Horizontal → ℝ} (real : ∀ x, value (p.fundamental • x) a = (f x : ℂ))
    (zero : normalizedMean p f = 0) : a 0 = 0 := by
  have hReal := hermitian_of_physical_value p real
  have hCoeff : (lift a 0).re = 0 := by
    rw [← Spectrum.normalizedMean_physical p, physical_eq p real, zero]
  apply complexRadical_injective
  calc
    complexRadical (a 0) = lift a 0 := (lift_coeff a 0).symm
    _ = ((lift a 0).re : ℂ) := hReal.zero_mode_real.symm
    _ = complexRadical 0 := by rw [hCoeff, Complex.ofReal_zero, map_zero]

theorem Operands.constant_modes_zero (o : Operands) (p : Parameters)
    (hh : (o.depth : ℝ) = p.physical.1.depth) (hk : (o.fundamental : ℝ) = p.fundamental)
    (bed : ∀ m ph, (Projection.realProfiles o.poloidal m ph).eval 0 = 0) :
    o.full 0 = 0 ∧ o.flat 0 = 0 ∧ o.variation 0 = 0 := by
  have smooth : ContDiff ℝ ∞ (o.graph p) := physicalHeight_smooth p _
  have periodic (x : Horizontal) (j : Fin 2) :
      o.graph p (x + p.period • Pi.single j 1) = o.graph p x :=
    Transport.physicalHeight_periodic p _ x j
  exact ⟨zeroCoefficient_of_zeroMean p (o.value_full p hh hk)
      (graphFlux_mean_zero p _ _ _ smooth periodic bed),
    zeroCoefficient_of_zeroMean p (o.value_flat p hh hk)
      (graphFlux_mean_zero p _ _ 0 contDiff_const (fun _ _ => rfl) bed),
    zeroCoefficient_of_zeroMean p (o.value_variation p hh hk)
      (firstVariation_mean_zero p _ _ _ smooth periodic)⟩

/-- The zero mode belongs to the outside-catalogue spectrum and vanishes for
the committed response by impermeability and periodic conservation. -/
theorem successful_source_constant_modes_zero {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) :
    let o := sourceOperands receipt
    o.full 0 = 0 ∧ o.flat 0 = 0 ∧ o.variation 0 = 0 := by
  dsimp only
  apply Operands.constant_modes_zero _ (originalParameters receipt admitted)
    (sourceOperands_depth receipt admitted) (sourceOperands_fundamental receipt admitted)
  have profile : Projection.realProfiles (sourceOperands receipt).poloidal =
      rowPolynomials .poloidal (capturedRows receipt) 1 := by
    simpa only [sourceOperands, operandsFromState, sourceOperands_profile endpoint] using
      Projection.sourceProfile_real endpoint .poloidal
  rw [profile]
  exact fun m ph => poloidal_row_bed (capturedRows receipt m ph) 1

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
