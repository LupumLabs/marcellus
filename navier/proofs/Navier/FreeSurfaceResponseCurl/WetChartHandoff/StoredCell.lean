import Navier.FreeSurfaceResponseCurl.WetChartHandoff.Column
import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Grounded

/-! The affine sweep and the B5 join use the actual later B4 stage words.
All admitted elevations enter the chart, with the ambient Cartesian velocity
unchanged when the chart changes. -/

namespace Navier.FreeSurfaceResponseCurl.WetChartHandoff

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Navier.FreeSurfaceResponse.ResidualWords (rationalWord rationalWord_cast)
open GraphFlux (ExactSpectrum)
open GraphFlux.ExactSpectrum (value realRadical)
open GraphKinetic (constantCoefficient kineticEnergy)
open ReciprocalGraph WetVolume NonlinearWetStage
open ProjectedKineticPower (velocitySpectrum velocitySpectrum_match storedVelocity storedVelocity_decode)
open scoped ContDiff BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

variable {ν ι : Type} [Fintype ι]

/-- The full height band is synthesized directly from the original words. -/
def storedHeightSpectrum (band : Band ι) (words : StateWords ν (PhaseIndex ι)) : ExactSpectrum :=
  ∑ m, GraphFlux.ExactSpectrum.pair (band.frequency m).wavevector
    (fun ph => rationalWord (words.height (m, ph)).val)

theorem storedHeightSpectrum_value [Fintype ν] (p : Parameters) (band : Band ι)
    (words : StateWords ν (PhaseIndex ι)) (x : Horizontal) :
    value (p.fundamental • x) (storedHeightSpectrum band words) =
      (frozenGeometry p band false words.decode.snd x : ℂ) := by
  simp only [storedHeightSpectrum, map_sum, GraphFlux.ExactSpectrum.value_pair, frozenGeometry,
    Bool.false_eq_true, ↓reduceIte, surface, bandHeight, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro m _
  congr 2
  apply PiLp.ext
  intro ph
  exact rationalWord_cast (words.height (m, ph)).val

variable {n : ℕ} (c : FrozenCell n ι)

abbrev CellWords := StateWords (Fin n) (PhaseIndex ι)

def endpointGraph (words : CellWords (ι := ι) (n := n)) : Horizontal → ℝ :=
  frozenGeometry c.rows.parameters c.rows.band false words.decode.snd

def endpointChart (words : CellWords (ι := ι) (n := n)) : ExactSpectrum :=
  WetVolume.chart c.receipt.parametersQ.depth (storedHeightSpectrum c.rows.band words)

theorem endpointChart_value (matched : c.Matches) (words : CellWords (ι := ι) (n := n)) (x : Horizontal) :
    value (c.receipt.parameters.fundamental • x) (endpointChart c words) =
      (depthCoordinate c.receipt.parameters (endpointGraph c words x) : ℂ) := by
  apply chart_value c.receipt.parameters _ rfl _ _ _ x
  intro y
  simpa only [endpointGraph, matched.parameters] using
    storedHeightSpectrum_value c.receipt.parameters c.rows.band words y

variable (b : c.Branch) {ball : c.Ball b}
  (candidate : c.StoredCandidate b ball)

/-- The later nonlinear candidate's stiffly accurate last stage is the one
carried to the following audit. The same words build the full chart and
supply its unchanged Cartesian endpoint field. -/
theorem stored_endpoint_sweep (matched : c.Matches) :
    let words := candidate.words 1
    let u := c.velocity words.decode.fst
    let a := kineticPolynomial c.receipt.parametersQ (velocitySpectrum c.basis (storedVelocity words))
    realRadical (constantCoefficient (stripSpectrum c.receipt.parametersQ.depth
      c.chart (endpointChart c words) a)) =
      kineticEnergy c.receipt.parameters u (endpointGraph c words) -
        kineticEnergy c.receipt.parameters u c.rows.frozenGraph := by
  dsimp only
  apply kineticStrip_mean c.receipt.parametersQ
  · simpa only [FrozenCell.velocity, GraphWindImpulse.Trajectory.parameters, storedVelocity_decode] using
      velocitySpectrum_match c.receipt.parameters c.basis (storedVelocity (candidate.words 1))
  · exact c.velocity_smooth _
  · exact c.frozen_smooth.continuous
  · exact (frozenGeometry_smooth _ _ _ _).continuous
  · exact FrozenCell.chart_matches matched
  · exact endpointChart_value c matched (candidate.words 1)

end
end Navier.FreeSurfaceResponseCurl.WetChartHandoff
