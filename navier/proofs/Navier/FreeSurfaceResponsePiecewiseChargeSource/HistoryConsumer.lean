import Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords
import Navier.FreeSurfaceResponsePiecewiseChargeSource.RadiusMeaning
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Evaluation

/-! Finite physical history from actual cell and radius successes. The only
analytic hypotheses are the weak solution and its continuous representative
on the accepted intervals, and its initial discrepancy from the source frame.
The call record supplies exact word custody, rather than outward inequalities
or desired charge identities. Native history ownership is a separate layer. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer

open Set MeasureTheory
open Navier.FreeSurface.PiecewiseCharge
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable {N : ℕ}

/-- A finite record of actual pure calls and exact returned-next/prior word
custody. No arithmetic comparison or physical charge meaning is assumed. -/
structure Accepted (words : HistoryWords.Sequence N) where
  charge : Fin N → ExactCellCharge
  prior : Fin (N+1) → radius.DimensionalRadius
  candidates : Fin N → radius.RadiusCandidates
  assessment : Fin N → radius.RadiusAssessment
  cell_actual : ∀ n,kernel.evaluate_cell (words.packet n) (words.dual n)=ok (.Ok (charge n))
  radius_actual : ∀ n,radius.kernel.evaluate_radius
    (prior ⟨n.val,by omega⟩) (words.packet n).duration (charge n) (candidates n)=ok (.Ok (assessment n))
  next_words : ∀ n,(assessment n).radius.words=(prior ⟨n.val+1,by omega⟩).words

variable {words : HistoryWords.Sequence N}

theorem Accepted.cell_valid (accepted : Accepted words) (n : Fin N) :
    (OriginalWords.cellData (words.packet n) (words.dual n)).Valid :=
  Evaluation.original_cell_valid _ _ _ (accepted.cell_actual n)

theorem Accepted.charge_meaning (accepted : Accepted words) (n : Fin N) :
    OriginalWords.ChargesMeaning (words.packet n) (words.dual n) (accepted.charge n) :=
  Evaluation.original_words_successful _ _ _ (accepted.cell_actual n)

/-- Positivity of all real cells follows from their actual admission. The
positive dummy duration discharges validity beyond the finite horizon. -/
theorem Accepted.data_valid (accepted : Accepted words) : words.data.Valid :=
  HistoryWords.valid_of_cells words accepted.cell_valid

/-- Extend only the finite radius sequence as a constant after the horizon;
no radius call outside the accepted prefix is required. -/
def Accepted.radiusAt (accepted : Accepted words) (n : ℕ) : ℝ :=
  if before : n≤N then RadiusMeaning.radiusReal (accepted.prior ⟨n,by omega⟩).words
  else RadiusMeaning.radiusReal (accepted.prior ⟨N,by omega⟩).words

theorem Accepted.radius_at (accepted : Accepted words) (n : ℕ) (before : n≤N) :
    accepted.radiusAt n=RadiusMeaning.radiusReal (accepted.prior ⟨n,by omega⟩).words := by
  simp only [Accepted.radiusAt,dif_pos before]

theorem Accepted.radius_nonnegative (accepted : Accepted words) (n : ℕ) :
    0≤accepted.radiusAt n := by
  unfold Accepted.radiusAt
  split <;> exact RadiusMeaning.radius_real_nonnegative _

/-- The actual checker validates each prior and returned word. Custody then
transfers that canonical representation to every member of the finite chain. -/
theorem Accepted.canonical (accepted : Accepted words) (n : Fin (N+1)) :
    RadiusCalls.Canonical (accepted.prior n).words := by
  by_cases before : n.val<N
  · have contact := RadiusMeaning.evaluate_radius_successful _ _ _ _ _
      (accepted.radius_actual ⟨n.val,before⟩)
    exact contact.prior_canonical
  · have endpoint : n.val=N := by omega
    have contact := RadiusMeaning.evaluate_radius_successful _ _ _ _ _
      (accepted.radius_actual words.last)
    have returned := contact.returned_canonical
    rw [accepted.next_words words.last] at returned
    have last : (⟨words.last.val+1,by omega⟩ : Fin (N+1))=n := by
      apply Fin.ext
      have positive := words.nonempty
      dsimp only [HistoryWords.Sequence.last]
      omega
    rw [last] at returned
    exact returned

/-- Both square-root comparisons are obtained from successful emitted calls.
The exact original charge and duration replace their actual rational quotients. -/
theorem Accepted.outward (accepted : Accepted words) (n : ℕ) (before : n<N) :
    EnergyHistory.radiusStep (accepted.radiusAt n) ((words.data.cell n).I : ℝ)
      ((words.data.cell n).K : ℝ) (words.data.duration n : ℝ)≤accepted.radiusAt (n+1) := by
  let index : Fin N := ⟨n,before⟩
  have contact := RadiusMeaning.evaluate_radius_successful _ _ _ _ _ (accepted.radius_actual index)
  have meaning := accepted.charge_meaning index
  have recurrence := contact.recurrence
  rw [accepted.next_words index,meaning.2.2.2.1,meaning.2.2.2.2.1] at recurrence
  rw [accepted.radius_at n before.le,accepted.radius_at (n+1) (by omega)]
  rw [HistoryWords.cell_before words index,HistoryWords.duration_before words n before]
  exact recurrence

/-- The final finite consumer uses actual successful returns at its public
boundary. Weak-solution, regularity and initial-discrepancy premises are the
physical hypotheses of History.SolutionOn, only for n<N. -/
theorem finite_physical_history (words : HistoryWords.Sequence N) (accepted : Accepted words)
    (u : (m : Fin 3) → ℝ → W (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (solution : ∀ n,n<N → History.SolutionOn words.data accepted.data_valid words.initial u U n)
    (initialBound : Real.sqrt (∑ m,‖U m (words.initial : ℝ)-
        History.snapshot words.data accepted.data_valid m words.source‖^2/2)≤accepted.radiusAt 0) :
    ∀ n,n<N → ∀ t : ℝ,t∈Icc (History.semanticStart words.data words.initial n : ℝ)
      (History.semanticStart words.data words.initial (n+1)) →
      History.errorRoot words.data accepted.data_valid words.initial U n t≤
        RadiusMeaning.radiusReal (accepted.prior ⟨N,by omega⟩).words := by
  have physical := History.finite_physical_history words.data accepted.data_valid words.initial N
    (HistoryWords.predecessor_join words) u U solution words.source (HistoryWords.source_join words)
    accepted.radiusAt initialBound accepted.outward
  simpa only [accepted.radius_at N le_rfl] using physical

/-- The accepted semantic intervals cover the entire original-duration
horizon, including endpoints, with no post-horizon solution premise. -/
theorem semantic_horizon (words : HistoryWords.Sequence N) (accepted : Accepted words)
    (u : (m : Fin 3) → ℝ → W (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point words.data accepted.data_valid) (ModalCandidate.frequency m))
    (solution : ∀ n,n<N → History.SolutionOn words.data accepted.data_valid words.initial u U n)
    (initialBound : Real.sqrt (∑ m,‖U m (words.initial : ℝ)-
        History.snapshot words.data accepted.data_valid m words.source‖^2/2)≤accepted.radiusAt 0)
    (t : ℝ) (time : t∈Icc (words.initial : ℝ) (words.semanticTime N : ℝ)) :
    ∃ n,n<N ∧ t∈Icc (words.semanticTime n : ℝ) (words.semanticTime (n+1) : ℝ) ∧
      History.errorRoot words.data accepted.data_valid words.initial U n t≤
        RadiusMeaning.radiusReal (accepted.prior ⟨N,by omega⟩).words := by
  rw [← HistoryWords.semantic_start_original words N le_rfl] at time
  obtain ⟨n,before,inside⟩ := History.semantic_cell_cover words.data accepted.data_valid words.initial N
    words.nonempty t time
  refine ⟨n,before,?_,finite_physical_history words accepted u U solution initialBound n before t inside⟩
  simpa only [HistoryWords.semantic_start_original words n before.le,
    HistoryWords.semantic_start_original words (n+1) (by omega)] using inside

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.data_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.data_valid

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.charge_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.charge_meaning

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.canonical

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.Accepted.outward

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.finite_physical_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.finite_physical_history

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.semantic_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryConsumer.semantic_horizon
