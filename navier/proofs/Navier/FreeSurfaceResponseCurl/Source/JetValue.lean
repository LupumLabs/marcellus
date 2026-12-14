import Navier.FreeSurfaceResponseCurl.Source.Denotation

/-! The four signed local depth jets over the common temporal and spatial chart. -/

open Aeneas Aeneas.Std NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.Source

open Navier.FreeSurfaceResponseResidualSource.SignedArithmetic (denote)
open Navier.Semantics FreeSurfaceCellCertificate
open free_surface.response.vorticity

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev CellInterpolation := free_surface.response.vertical_enstrophy.kernel.CellInterpolation

def fieldExponent (time : CellInterpolation) (depth : kernel.Depth) : ℤ :=
  let weights : free_surface.response.vertical_enstrophy.kernel.TimeWeights := time
  (-1074 : ℤ) - weights.fractional_bits.val - 9 * (depth.fraction.val : ℤ)

def jetInteger (jets : kernel.Jets) : DepthJet → ℤ
  | .poloidalValue => denote jets.w
  | .poloidalCurvature => denote jets.w_rr
  | .transverseValue => denote jets.b
  | .transverseGradient => denote jets.b_r

def jetValue (jets : kernel.Jets) (jet : DepthJet) (exponent : ℤ) : ℝ :=
  (jetInteger jets jet : ℝ) * (2 : ℝ) ^ exponent / 2520

def jetVector (jets : Fin 2 → kernel.Jets) (jet : DepthJet) (exponent : ℤ) : PhaseVector :=
  WithLp.toLp 2 (fun phase => jetValue (jets phase) jet exponent)

end
end Navier.FreeSurfaceResponseCurl.Source
