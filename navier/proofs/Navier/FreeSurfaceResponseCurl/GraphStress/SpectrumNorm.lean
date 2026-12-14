import Navier.FreeSurfaceResponseCurl.GraphStress.Spectrum
import Navier.FreeSurfaceResponseCurl.Stretching.Triad

/-! Scalar and Cartesian-vector Parseval identities for the stress spectra on
the normalized horizontal patch. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.FreeSurfaceResponse
open Navier.Semantics.FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum Radical)
open GraphFlux.ExactSpectrum (value power realRadical lift)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem continuous_of_values (p : Parameters) {a : ExactSpectrum} {f : Horizontal → ℝ}
    (equal : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) : Continuous f := by
  rw [← GraphFlux.ExactSpectrum.physical_eq p equal]
  exact (GraphFlux.Spectrum.denote_continuous (lift a)).comp (by fun_prop)

theorem continuous_vector_of_values (p : Parameters) {a : Fin 3 → ExactSpectrum} {f : Horizontal → Vector}
    (equal : ∀ x i, value (p.fundamental • x) (a i) = (f x i : ℂ)) : Continuous f :=
  continuous_pi fun i => continuous_of_values p (fun x => equal x i)

theorem scalar_meanSquare_of_values (p : Parameters) {a : ExactSpectrum} {f : Horizontal → ℝ}
    (equal : ∀ x, value (p.fundamental • x) a = (f x : ℂ)) :
    realRadical (power a) = normalizedMean p (fun x => f x ^ 2) := by
  rw [GraphFlux.ExactSpectrum.power_eq_physical p a (GraphFlux.ExactSpectrum.hermitian_of_physical_value p equal),
    GraphFlux.ExactSpectrum.physical_eq p equal]

/-- All three component powers are summed before a square root is taken. -/
def vectorPower (a : Fin 3 → ExactSpectrum) : Radical := ∑ i, power (a i)

theorem vector_meanSquare_of_values (p : Parameters) {a : Fin 3 → ExactSpectrum}
    {f : Horizontal → Vector}
    (equal : ∀ x i, value (p.fundamental • x) (a i) = (f x i : ℂ)) :
    realRadical (vectorPower a) = normalizedMean p (fun x => ∑ i, f x i ^ 2) := by
  rw [vectorPower, map_sum, Stretching.normalizedMean_sum]
  · exact Finset.sum_congr rfl fun i _ => scalar_meanSquare_of_values p (fun x => equal x i)
  · intro i
    exact (continuous_of_values p (fun x => equal x i)).pow 2

namespace Operands

theorem value_normalFlat (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.spectra.normalFlat = ((o.physicalFields x).normalFlat : ℂ) :=
  congrArg StressFields.normalFlat (o.value_spectra x)

theorem value_normalFull (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.spectra.normalFull = ((o.physicalFields x).normalFull : ℂ) :=
  congrArg StressFields.normalFull (o.value_spectra x)

theorem value_normalDifference (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.spectra.normalDifference = ((o.physicalFields x).normalDifference : ℂ) :=
  congrArg StressFields.normalDifference (o.value_spectra x)

theorem value_tangentFlat (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.spectra.tangentFlat i) = ((o.physicalFields x).tangentFlat i : ℂ) :=
  congrArg (fun f => f.tangentFlat i) (o.value_spectra x)

theorem value_tangentFull (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.spectra.tangentFull i) = ((o.physicalFields x).tangentFull i : ℂ) :=
  congrArg (fun f => f.tangentFull i) (o.value_spectra x)

theorem value_tangentDifference (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.spectra.tangentDifference i) = ((o.physicalFields x).tangentDifference i : ℂ) :=
  congrArg (fun f => f.tangentDifference i) (o.value_spectra x)

theorem value_normalViscous (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.spectra.normalViscous = ((o.physicalFields x).normalViscous : ℂ) :=
  congrArg StressFields.normalViscous (o.value_spectra x)

theorem value_curvatureNumerator (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.spectra.curvature = ((o.physicalFields x).curvature : ℂ) :=
  congrArg StressFields.curvature (o.value_spectra x)

theorem value_normalApplied (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.spectra.normalApplied = ((o.physicalFields x).normalApplied : ℂ) :=
  congrArg StressFields.normalApplied (o.value_spectra x)

theorem value_tangentViscous (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.spectra.tangentViscous i) = ((o.physicalFields x).tangentViscous i : ℂ) :=
  congrArg (fun f => f.tangentViscous i) (o.value_spectra x)

theorem value_tangentApplied (o : Operands) (x : Horizontal) (i : Fin 3) :
    value (o.p.fundamental • x) (o.spectra.tangentApplied i) = ((o.physicalFields x).tangentApplied i : ℂ) :=
  congrArg (fun f => f.tangentApplied i) (o.value_spectra x)

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphStress
