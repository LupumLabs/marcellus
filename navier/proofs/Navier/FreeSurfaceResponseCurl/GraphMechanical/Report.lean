import Navier.FreeSurfaceResponseCurl.GraphMechanical.NativeWords
import Navier.FreeSurfaceResponseCurl.GraphMechanical.ReportCenters
import Navier.FreeSurfaceResponseCurl.GraphMechanical.Source

/-! Signed Q96 enclosures for all thirteen mechanical quantities in the
report, using the committed receipt and the checked integer operands. -/

open Aeneas Aeneas.Std

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Receipt)
open NavierFreeSurfaceResponseDetailSource.free_surface.response (Prepared)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters)
open GraphKinetic (ColumnSizes SignedWords)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def NativePairs.words (pairs : NativePairs) (o : Operands)
    (errors : NativeErrorSpectra) : Ledger SignedWords :=
  nativeWords o errors pairs.means

/-- Native input checks compare the signed Fourier limbs and weights. The
center values, rational shifts and directed words are then computed. -/
theorem source_report_q96_encloses (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (sizes : ColumnSizes) (native : NativePairs) (errors : NativeErrorSpectra)
    (covered : sizes.Covers (sourceOperands receipt admitted))
    (checked : native.Matches (referencePairs (sourceOperands receipt admitted) sizes))
    (errorsChecked : errors.Matches (sourceOperands receipt admitted)) :
    let o := sourceOperands receipt admitted
    Ledger.Rel SignedWords.Encloses (native.words o errors) (physicalLedger .exact o) := by
  let o := sourceOperands receipt admitted
  change Ledger.Rel SignedWords.Encloses (nativeWords o errors native.means) (physicalLedger .exact o)
  rw [nativeMeans_eq o sizes native covered checked]
  exact nativeWords_encloses o errors errorsChecked

theorem successful_commit_q96_enclosures (prepared : Prepared)
    (below : prepared.state.steps.val < U64.max) (admitted : AdmittedParameters prepared.receipt)
    (sizes : ColumnSizes) (native : NativePairs) (errors : NativeErrorSpectra)
    (covered : sizes.Covers (sourceOperands prepared.receipt admitted))
    (checked : native.Matches (referencePairs (sourceOperands prepared.receipt admitted) sizes))
    (errorsChecked : errors.Matches (sourceOperands prepared.receipt admitted)) :
    let o := sourceOperands prepared.receipt admitted
    let committed := Navier.FreeSurfaceResponseDetailSource.Commit.committed prepared below
    Prepared.commit prepared = Result.ok (prepared.receipt, committed) ∧
      o.stress.volume = GraphFlux.operandsFromState prepared.receipt
        (Continuation.wordState committed.state.values) ∧
      Ledger.Rel SignedWords.Encloses (native.words o errors) (physicalLedger .exact o) := by
  obtain ⟨call, state⟩ := GraphKinetic.sourceOperands_of_commit prepared below admitted
  exact ⟨call, state, source_report_q96_encloses _ _ sizes native errors covered checked errorsChecked⟩

/-- The total-rate interval contains the terminal-side derivative of the
physical energy along the original trajectory in seconds. -/
theorem source_report_total_rate_endLeft (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val)
    (sizes : ColumnSizes) (native : NativePairs) (errors : NativeErrorSpectra)
    (covered : sizes.Covers (sourceOperands receipt admitted))
    (checked : native.Matches (referencePairs (sourceOperands receipt admitted) sizes))
    (errorsChecked : errors.Matches (sourceOperands receipt admitted)) :
    let o := sourceOperands receipt admitted
    let dt := wordValue receipt.duration.bits.val
    ∃ rate : ℝ, HasDerivWithinAt (storedEnergy .exact receipt admitted) rate (Set.Icc 0 dt) dt ∧
      (native.words o errors).totalRate.Encloses rate := by
  let o := sourceOperands receipt admitted
  exact ⟨(physicalLedger .exact o).totalRate, source_energy_endLeft .exact receipt admitted durationPositive,
    (source_report_q96_encloses _ _ sizes native errors covered checked errorsChecked).totalRate⟩

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
