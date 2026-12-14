import Navier.FreeSurfaceResponsePiecewiseChargeSource.HistoryWords
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.RadiusMeaning
import Navier.FreeSurface.PiecewiseMixedCharge.History

/-! Mixed finite physical history from actual cell/radius returns and exact
returned-next word custody. Original history denotation, state padding and
semantic durations are reused unchanged. Loads may jump at accepted joins.
Native ownership, cancellation and atomic publication are separate layers. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer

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

variable {N : ℕ}

/-- Only actual successful mixed calls and word custody are stored. No
desired charge identity, interface certificate or outward inequality is input. -/
structure Accepted (words : HistoryWords.Sequence N) where
  charge : Fin N → kernel.mixed.ExactMixedCellCharge
  prior : Fin (N+1) → radius.DimensionalRadius
  candidates : Fin N → RadiusCalls.Candidates
  assessment : Fin N → radius.RadiusAssessment
  cell_actual : ∀ n,kernel.mixed.evaluate_cell (words.packet n) (words.dual n)=ok (.Ok (charge n))
  radius_actual : ∀ n,radius.kernel.mixed.evaluate_radius
    (prior ⟨n.val,by omega⟩) (words.packet n).duration (charge n) (candidates n)=ok (.Ok (assessment n))
  next_words : ∀ n,(assessment n).radius.words=(prior ⟨n.val+1,by omega⟩).words

variable {words : HistoryWords.Sequence N}

theorem Accepted.cell_valid (accepted : Accepted words) (n : Fin N) :
    (Interface.cellData (words.packet n) (words.dual n)).Valid :=
  (Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_successful
    _ _ _ (accepted.cell_actual n)).1

theorem Accepted.charge_meaning (accepted : Accepted words) (n : Fin N) :
    Interface.ChargesMeaning (words.packet n) (words.dual n) (accepted.charge n) :=
  (Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ChargeNormalization.evaluate_cell_successful
    _ _ _ (accepted.cell_actual n)).2

/-- Actual cell admission gives positive parameters and original durations.
The unchanged positive-duration padding requires no later runtime call. -/
theorem Accepted.data_valid (accepted : Accepted words) : words.data.Valid :=
  HistoryWords.valid_of_cells words accepted.cell_valid

/-- Radius is extended constantly only to satisfy the analytic sequence type.
No post-horizon radius call or physical-solution premise is introduced. -/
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

/-- The actual checker supplies the outward comparison; actual cell meaning
substitutes I_mix and J. D is the stored original duration, never clock drift. -/
theorem Accepted.outward (accepted : Accepted words) (n : ℕ) (before : n<N) :
    EnergyHistory.radiusStep (accepted.radiusAt n)
      (Navier.FreeSurface.PiecewiseMixedCharge.cellIMix (words.data.cell n) : ℝ)
      (Navier.FreeSurface.PiecewiseMixedCharge.cellJ (words.data.cell n) : ℝ)
      (words.data.duration n : ℝ)≤accepted.radiusAt (n+1) := by
  let index : Fin N := ⟨n,before⟩
  have contact := RadiusMeaning.evaluate_radius_successful _ _ _ _ _ (accepted.radius_actual index)
  have meaning := accepted.charge_meaning index
  have recurrence := contact.recurrence
  rw [accepted.next_words index,meaning.2.2.2.1,meaning.2.2.2.2.1] at recurrence
  rw [accepted.radius_at n before.le,accepted.radius_at (n+1) (by omega)]
  rw [HistoryWords.cell_before words index,HistoryWords.duration_before words n before]
  exact recurrence

/-- Physical hypotheses are only the weak solution/regularity on n<N and the
initial source discrepancy. No charge or outward comparison is supplied. -/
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
  have physical := Navier.FreeSurface.PiecewiseMixedCharge.History.finite_physical_history
    words.data accepted.data_valid words.initial N (HistoryWords.predecessor_join words)
    u U solution words.source (HistoryWords.source_join words) accepted.radiusAt
    initialBound accepted.outward
  simpa only [accepted.radius_at N le_rfl] using physical

/-- Exact cumulative original durations cover the finite horizon. The old
state padding creates no future packet, load-continuity or PDE hypothesis. -/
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
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.cell_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.cell_valid

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.charge_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.charge_meaning

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.data_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.data_valid

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.canonical

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.Accepted.outward

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.finite_physical_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.finite_physical_history

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.semantic_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.HistoryConsumer.semantic_horizon
