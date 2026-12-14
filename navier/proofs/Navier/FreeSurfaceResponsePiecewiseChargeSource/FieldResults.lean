import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations

/-! Concrete successful reconstruction results. Both local arithmetic
interfaces are discharged by their actual emitted-operation proofs.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldResults

open WordMeaning ReconstructionInterface
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true

theorem temporal_successful (ctx : Context) (words : Array U64 3#usize)
    (fractional : U32) (hF : fractional.val ≤ 256) (output : TimeValues) (next : Context)
    (actual : polynomial.temporal ctx words fractional = ok (.Ok output,next)) :
    ∀ t, timeRational output t = shapeDenominator fractional *
      scalarPowers (fun node => OriginalWords.wordRational (entry words node)) t :=
  FieldReconstruction.temporal_successful ArithmeticFacts.verified
    ReconstructionOperations.verified ctx words fractional hF output next actual

theorem field_successful (ctx : Context) (output : Raw)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256) (next : Context)
    (actual : polynomial.field ctx packet dual selected fractional = ok (.Ok output,next)) (t : Fin 3) :
    tensorPolynomial output t = Polynomial.C (shapeDenominator fractional) *
      fieldPolynomial (OriginalWords.cellData packet dual) ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction t ⟨selected.element.val,he⟩ :=
  FieldReconstruction.field_successful ArithmeticFacts.verified ReconstructionOperations.verified
    ctx output packet dual selected hm hp he fractional hF next actual t

end Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldResults
