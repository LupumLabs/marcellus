import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer

/-! Public actual-return and conditional physical-history boundary. Native
capture/publication custody is separate. Finite weak-solution regularity and
the initial physical discrepancy are explicit; no desired charge, flux or
outward inequality is supplied by the caller. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer

open Set MeasureTheory
open Navier.FreeSurfaceResponsePiecewiseChargeSource
open Navier.FreeSurface.PiecewiseCharge
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem original_words_successful (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : kernel.mixed.ExactMixedCellCharge) (actual : kernel.mixed.evaluate_cell packet dual=ok (.Ok output)) :
    Interface.ChargesMeaning packet dual output :=
  (ChargeNormalization.evaluate_cell_successful packet dual output actual).2

theorem original_cell_valid (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (output : kernel.mixed.ExactMixedCellCharge) (actual : kernel.mixed.evaluate_cell packet dual=ok (.Ok output)) :
    (OriginalWords.cellData packet dual).Valid :=
  (ChargeNormalization.evaluate_cell_successful packet dual output actual).1

theorem radius_successful (prior : radius.DimensionalRadius) (duration : U64) (charge : kernel.mixed.ExactMixedCellCharge)
    (candidates : RadiusCalls.Candidates) (output : radius.RadiusAssessment)
    (actual : radius.kernel.mixed.evaluate_radius prior duration charge candidates=ok (.Ok output)) :
    RadiusMeaning.SuccessfulRadius prior duration charge candidates output :=
  RadiusMeaning.evaluate_radius_successful prior duration charge candidates output actual

variable {N : ℕ}

theorem finite_physical_history (words : HistoryWords.Sequence N) (accepted : HistoryConsumer.Accepted words)
    (u : (m : Fin 3) → ℝ → W (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (solution : ∀ n,n<N → History.SolutionOn words.data accepted.data_valid words.initial u U n)
    (initialBound : Real.sqrt (∑ m,‖U m (words.initial : ℝ)-
        History.snapshot words.data accepted.data_valid m words.source‖^2/2)≤accepted.radiusAt 0) :
    ∀ n,n<N → ∀ t : ℝ,t∈Icc (History.semanticStart words.data words.initial n : ℝ)
      (History.semanticStart words.data words.initial (n+1)) →
      History.errorRoot words.data accepted.data_valid words.initial U n t≤
        RadiusMeaning.radiusReal (accepted.prior ⟨N,by omega⟩).words :=
  HistoryConsumer.finite_physical_history words accepted u U solution initialBound

theorem semantic_horizon (words : HistoryWords.Sequence N) (accepted : HistoryConsumer.Accepted words)
    (u : (m : Fin 3) → ℝ → W (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (solution : ∀ n,n<N → History.SolutionOn words.data accepted.data_valid words.initial u U n)
    (initialBound : Real.sqrt (∑ m,‖U m (words.initial : ℝ)-
        History.snapshot words.data accepted.data_valid m words.source‖^2/2)≤accepted.radiusAt 0)
    (t : ℝ) (time : t∈Icc (words.initial : ℝ) (words.semanticTime N : ℝ)) :
    ∃ n,n<N ∧ t∈Icc (words.semanticTime n : ℝ) (words.semanticTime (n+1) : ℝ) ∧
      History.errorRoot words.data accepted.data_valid words.initial U n t≤
        RadiusMeaning.radiusReal (accepted.prior ⟨N,by omega⟩).words :=
  HistoryConsumer.semantic_horizon words accepted u U solution initialBound t time

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.original_words_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.original_words_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.original_cell_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.original_cell_valid

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.radius_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.radius_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.finite_physical_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.finite_physical_history

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.semantic_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Producer.semantic_horizon
