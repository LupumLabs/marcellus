import Navier.FreeSurfaceResponseCurl.Semantics
import Navier.FreeSurfaceResponseVerticalEnstrophy.Captured
import Navier.FreeSurfaceResponse.CatalogueObservation.TimeWord

/-! The velocity polynomials at the receipt's original admitted time and order. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl

open Navier.FreeSurfaceResponse Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters Rows amplitude capturedRows
  originalParameters slopeProfile sectorBasis)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeTraction
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def rowPolynomial (sector : Sector) (row : RowWords) (theta : ℝ) : Polynomial ℝ :=
  spatial sector (fun i => amplitude row sector i theta)

def rowPolynomials (sector : Sector) (rows : Rows) (theta : ℝ) : DepthPolynomials :=
  fun mode phase => rowPolynomial sector (rows mode phase) theta

/-- The poloidal and transverse shapes enter the existing velocity readout at
their respective derivatives. Both use the same original time polynomial. -/
theorem rowPolynomials_slopes (rows : Rows) (theta : ℝ) :
    evaluateDepth (differentiateDepth (rowPolynomials .poloidal rows theta)) =
      slopeProfile .poloidal rows theta ∧
    evaluateDepth (rowPolynomials .transverse rows theta) = slopeProfile .transverse rows theta := by
  constructor <;> funext mode r <;> apply PiLp.ext <;> intro phase <;>
    simp [evaluateDepth, differentiateDepth, rowPolynomials, rowPolynomial, spatial, shape,
      slopeProfile, sectorBasis, ClampedPolynomial.profile, Polynomial.eval_finsetSum]

inductive DepthJet where
  | poloidalValue
  | poloidalCurvature
  | transverseValue
  | transverseGradient

def DepthJet.sector : DepthJet → Sector
  | .poloidalValue | .poloidalCurvature => .poloidal
  | .transverseValue | .transverseGradient => .transverse

def DepthJet.differentiate (jet : DepthJet) (p : Polynomial ℝ) : Polynomial ℝ :=
  match jet with
  | .poloidalValue | .transverseValue => p
  | .poloidalCurvature => p.derivative.derivative
  | .transverseGradient => p.derivative

def DepthJet.value (jet : DepthJet) (row : RowWords) (theta r : ℝ) : ℝ :=
  (jet.differentiate (rowPolynomial jet.sector row theta)).eval r

theorem DepthJet.value_eq (jet : DepthJet) (row : RowWords) (theta r : ℝ) :
    jet.value row theta r = ∑ i : Fin 8, amplitude row jet.sector i theta *
      (jet.differentiate (shape jet.sector i)).eval r := by
  cases jet <;>
    simp [DepthJet.value, DepthJet.sector, DepthJet.differentiate, rowPolynomial, spatial,
      Polynomial.eval_finsetSum]

/-- The basis and cell-local interpolation of the original six receipt rows. -/
def receiptVelocity (receipt : Receipt) (admitted : AdmittedParameters receipt) (time : U64) :=
  let rows := capturedRows receipt
  let theta := wordValue time.val
  physicalVelocity (originalParameters receipt admitted)
    (rowPolynomials .poloidal rows theta) (rowPolynomials .transverse rows theta)

def receiptCoefficient (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (time depth : U64) (mode axis : Fin 3) : PhaseVector :=
  let rows := capturedRows receipt
  let theta := wordValue time.val
  depthCoefficient (originalParameters receipt admitted) (rowPolynomials .poloidal rows theta)
    (rowPolynomials .transverse rows theta) (wordValue depth.val) mode axis

theorem receipt_curl_eq (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (time depth : U64) (turns : FreeSurfaceHorizontalRealization.Horizontal) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    cartesianCurl (receiptVelocity receipt admitted time)
      (p.physical.1.depth * wordValue depth.val - p.physical.1.depth)
      (p.period • turns) axis = turnHeight (fun mode => receiptCoefficient receipt admitted time depth mode axis) turns :=
  cartesianCurl_turn_eq _ _ _ _ _ _

theorem receipt_verticalCurl_eq (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (time : U64) (z : ℝ) (x : FreeSurfaceHorizontalRealization.Horizontal) :
    let p := originalParameters receipt admitted
    let rows := capturedRows receipt
    let theta := wordValue time.val
    cartesianCurl (receiptVelocity receipt admitted time) z x 2 =
      Navier.FreeSurfaceResponseVerticalEnstrophy.verticalCurl p
        (slopeProfile .poloidal rows theta) (slopeProfile .transverse rows theta) (depthCoordinate p z) x := by
  intro p rows theta
  obtain ⟨poloidal, transverse⟩ := rowPolynomials_slopes rows theta
  unfold receiptVelocity
  change cartesianCurl (physicalVelocity p (rowPolynomials .poloidal rows theta)
    (rowPolynomials .transverse rows theta)) z x 2 = _
  rw [verticalCurl_eq, poloidal, transverse]

end
end Navier.FreeSurfaceResponseCurl
