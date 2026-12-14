import Navier.FreeSurfaceResponseCurl.Source.JetArithmetic
import Navier.FreeSurfaceResponseCurl.Source.PolynomialArithmetic

/-! The emitted four-jet evaluator computes the original receipt polynomials
and their required normalized-depth derivatives. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponse (wordValue)
open Navier.FreeSurfaceResponseVerticalEnstrophy.Source (TimeMeaning)
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open free_surface.response.words (RowWords)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

theorem phase_jets_successful (row : RowWords) (time : CellLocalTime)
    (weights : CellInterpolation) (depth : VorticityDepth) (chart : kernel.Depth)
    (timeMeaning : TimeMeaning time row.temporal.stages weights)
    (depthValue : (chart.mantissa.val : ℝ) = wordValue depth.bits.val * (2 : ℝ) ^ chart.fraction.val)
    (output : kernel.Jets) (actual : kernel.phase_jets row weights chart = ok (.Ok output)) :
    ∀ jet, jetValue output jet (fieldExponent weights chart) =
      jet.value row (wordValue time.bits.val) (wordValue depth.bits.val) := by
  refine JetArithmetic.phase_jets_from_polynomials row weights chart
    (wordValue time.bits.val) (wordValue depth.bits.val) depthValue ?_ output actual
  intro transverse places orderBound called power
  cases transverse
  · exact phase_polynomial_successful row weights false time orderBound timeMeaning places called power
  · exact phase_polynomial_successful row weights true time orderBound timeMeaning places called power

end
end Navier.FreeSurfaceResponseCurl.Source
