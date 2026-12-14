import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumFields
import Navier.FreeSurfaceResponseCurl.GraphKinetic.Law

/-! The real zero frequencies denote signed physical quantities. Each of the
five column integrands and each of the surface terms has its own convolution. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open Navier.FreeSurfaceResponse Navier.Semantics
open FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (band value realRadical)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Operands

def physicalLedger (o : Operands) : Ledger ℝ where
  energy := kineticEnergy o.p o.velocity o.graph
  rate := kineticRate o.p o.velocity o.velocityRate o.graph o.graphRate
  dissipation := dissipation o.p o.velocity o.graph
  pressureWork := pressureWork o.p o.velocity o.pressure o.graph
  viscousWork := viscousWork o.p o.velocity o.graph
  linearBulk := linearBulk o.p o.velocity o.velocityRate o.pressure o.graph
  advection := advectiveBulk o.p o.velocity o.graph
  slip := surfaceSlip o.p o.velocity o.graph o.graphRate

theorem depthValue_energyPolynomial (o : Operands) (z : ℝ) (x : Horizontal) :
    depthValue o.p z x o.energyPolynomial = (kineticDensity o.p.physical.1.density o.velocity z x : ℂ) := by
  simp only [energyPolynomial, kineticDensity, map_mul, map_sum, map_pow, depthValue_C,
    depthValue_velocity, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
    Rat.cast_div, Rat.cast_ofNat]
  rfl

theorem depthValue_powerPolynomial (o : Operands) (z : ℝ) (x : Horizontal) :
    depthValue o.p z x o.powerPolynomial =
      (kineticPowerDensity o.p.physical.1.density o.velocity o.velocityRate z x : ℂ) := by
  simp only [powerPolynomial, kineticPowerDensity, map_mul, map_sum, depthValue_C, depthValue_velocity,
    depthValue_rate, Complex.ofReal_mul, Complex.ofReal_sum]
  rfl

theorem depthValue_dissipationPolynomial (o : Operands) (z : ℝ) (x : Horizontal) :
    depthValue o.p z x o.dissipationPolynomial = (dissipationDensity o.p o.velocity z x : ℂ) := by
  simp only [dissipationPolynomial, dissipationDensity, map_mul, map_sum, map_pow, map_add,
    depthValue_C, depthValue_gradient, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_add, Rat.cast_div, Rat.cast_ofNat]
  rfl

theorem depthValue_linearBulkPolynomial (o : Operands) (z : ℝ) (x : Horizontal) :
    depthValue o.p z x o.linearBulkPolynomial =
      (linearBulkDensity o.p o.velocity o.velocityRate o.pressure z x : ℂ) := by
  unfold linearBulkPolynomial linearBulkDensity
  rw [map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, o.depthValue_velocity, Complex.ofReal_mul]
  congr 1
  rw [(depthValue o.p z x).map_sub, (depthValue o.p z x).map_add]
  simp only [map_mul, depthValue_C, depthValue_rate, depthValue_pressureGradient,
    depthValue_laplacian, laplacian, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub]
  rfl

theorem depthValue_advectionPolynomial (o : Operands) (z : ℝ) (x : Horizontal) :
    depthValue o.p z x o.advectionPolynomial = (advectiveBulkDensity o.p o.velocity z x : ℂ) := by
  simp only [advectionPolynomial, advectiveBulkDensity, map_sum, map_mul, depthValue_C,
    depthValue_velocity, depthValue_gradient, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

theorem value_topEnergy (o : Operands) (x : Horizontal) :
    value (o.p.fundamental • x) o.topEnergy =
      (kineticDensity o.p.physical.1.density o.velocity (o.graph x) x : ℂ) :=
  (value_eval o.p (o.graph x) x _ _ (o.value_chart x)).trans (o.depthValue_energyPolynomial (o.graph x) x)

theorem mean_topFluxEnergy (o : Operands) :
    realRadical (constantCoefficient (o.topEnergy * o.stress.volume.full)) =
      normalizedMean o.p (fun x => kineticDensity o.p.physical.1.density o.velocity (o.graph x) x *
        GraphFlux.graphFlux o.velocity o.graph x) := by
  apply constantCoefficient_mean
  intro x
  simp only [map_mul, o.value_topEnergy, o.value_full, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem mean_add (a b : ExactSpectrum) :
    realRadical (constantCoefficient (a + b)) =
      realRadical (constantCoefficient a) + realRadical (constantCoefficient b) := by
  change realRadical (constantCoefficient a + constantCoefficient b) = _
  exact map_add realRadical _ _

theorem spectra_mean (o : Operands) :
    o.spectra.map (fun a => realRadical (constantCoefficient a)) = o.physicalLedger := by
  apply Ledger.ext
  · exact o.integrate_mean _ _ o.depthValue_energyPolynomial
  · change realRadical (constantCoefficient (o.integrate o.powerPolynomial + o.topEnergy * band o.heightRate)) =
      kineticRate o.p o.velocity o.velocityRate o.graph o.graphRate
    rw [mean_add, o.integrate_mean _ _ o.depthValue_powerPolynomial]
    unfold kineticRate movingBoundaryPower columnMean
    congr 1
    apply constantCoefficient_mean
    intro x
    simp only [map_mul, o.value_topEnergy, o.value_graphRate, ← Complex.ofReal_mul, Complex.ofReal_re]
  · exact o.integrate_mean _ _ o.depthValue_dissipationPolynomial
  · exact constantCoefficient_mean _ _ _ (fun x => congrArg Complex.re (o.value_pressureWork x))
  · exact constantCoefficient_mean _ _ _ (fun x => congrArg Complex.re (o.value_viscousWork x))
  · exact o.integrate_mean _ _ o.depthValue_linearBulkPolynomial
  · exact o.integrate_mean _ _ o.depthValue_advectionPolynomial
  · change realRadical (constantCoefficient (o.topEnergy * (band o.heightRate - o.stress.volume.full))) =
      surfaceSlip o.p o.velocity o.graph o.graphRate
    unfold surfaceSlip
    apply constantCoefficient_mean
    intro x
    simp only [map_mul, map_sub, o.value_topEnergy, o.value_graphRate,
      o.value_full, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]

end Operands

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
