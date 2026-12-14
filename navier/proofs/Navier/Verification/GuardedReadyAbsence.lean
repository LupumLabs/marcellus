import Navier.Verification.GuardedContinuationInvariant
import Navier.Arithmetic.PolygonMeaning

/-! Ready's actual construction, incoming radius and paid original entries. -/

namespace Navier.Verification.GuardedReadyAbsence

open Aeneas Aeneas.Std Result WP NavierEpisodeProducerSource
open hybrid.reference_episode hybrid.reference_episode.guarded
open reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs
open Navier.Verification.GuardedContinuationInvariant
open Navier.Verification.OwnedManifest
open scoped NNReal

set_option autoImplicit false
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def analysisRing (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) : Navier.Endpoint.Ring :=
  PolygonMeaning.inputRing ready.saved.execution.model ready.saved.execution.model_valid

noncomputable def sourceState (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    Navier.Endpoint.State (analysisRing staged manifest prepared ready) :=
  PolygonMeaning.storedState (analysisRing staged manifest prepared ready) ready.saved.execution.model.source

noncomputable def preparedDuration (prepared : PreparedGuardedDelay) : ℝ :=
  (Word.magnitude prepared.interval.duration : ℝ) / 2 ^ 1074

def analysisInput (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) : PolygonInput :=
  PolygonConstructionAdmission.originalInput ready.saved.execution.model ready.saved.slabs staged.radius

/-- Success supplies the construction and capacity facts; they are not caller premises. -/
theorem ready_constructed (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready)) :
    PolygonConstructionAdmission.Admitted (analysisInput staged manifest prepared ready) ∧
      PolygonConstruction.Constructed (analysisInput staged manifest prepared ready)
        ready.saved.execution.bound := by
  have called := ready.saved.execution.polygon_call
  rw [OwnedPolygonBridge.polygon_agrees] at called
  have checked := PolygonConstruction.public_polygon_spec ready.saved.execution.model ready.saved.slabs
    staged.radius ready.saved.polygon ready.saved.execution.model_valid coherent
  simp only [Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView] at called
  simp only [called, spec_ok, PolygonConstruction.EvaluationOutcome] at checked
  exact ⟨checked.1, checked.2.2⟩

/-- The retained source identifies the incoming radius, including nonzero uncertainty. -/
theorem ready_inherited_source_radius (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) :
    staged.radius = staged.source.radius ∧ ready.saved.execution.bound.inherited = staged.source.radius := by
  have owned : ready.owned.inherited = staged.source.radius := by
    have same := ready.custody.source.symm.trans ready.source_retained
    exact congrArg (fun snapshot : EpisodeSnapshot => snapshot.radius) same
  have original := saved_analysis_inherited staged manifest ready.owned ready.saved
  exact ⟨original.symm.trans owned, ready.saved.execution.correspondence.inherited.symm.trans owned⟩

/-- Cell admission comes from a paid successful call at this original occurrence. -/
theorem ready_original_cell (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (entry : Nat) (inside : entry < manifest.count.val) :
    (boundaryAt manifest entry).cell.val < ready.saved.execution.model.source.val.length := by
  obtain ⟨index, before, after, original, called, positive, debit⟩ :=
    ready.covered entry (Nat.zero_le _) inside
  rw [OwnedPolygonBridge.check_agrees] at called
  have checked := OwnedPolygon.check_returned ready.saved.execution.bound ready.owned
    ready.saved.execution.bound_admitted ready.saved.execution.correspondence
    (boundaryAt manifest entry).cell (boundaryAt manifest entry).threshold before after (.Ok none) called
  have nonempty : before.remaining ≠ 0#usize := by scalar_tac
  simp only [OwnedPolygon.CheckOutcome, if_neg nonempty] at checked
  have admitted := (PolygonCellGuard.decision_success_meaning ready.saved.execution.bound
    (boundaryAt manifest entry).cell (boundaryAt manifest entry).threshold none checked.2).1
  simpa only [ready.saved.execution.bound_source] using admitted

private theorem bound_elapsed_slot (bound : PolygonBound) (admitted : PolygonCellGuard.Admitted bound) :
    ∃ elapsed, NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed bound = ok elapsed ∧
      elapsed = PolygonConstruction.slot bound.cuts (bound.slabs.val.length - 1) := by
  obtain ⟨last, subtracted, value⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len bound.slabs) (y := 1#usize) (by have lower := admitted.nonempty; scalar_tac))
  have last_value : last.val = bound.slabs.val.length - 1 := by scalar_tac
  obtain ⟨elapsed, read, same⟩ := spec_imp_exists
    (Array.index_usize_spec bound.cuts last (by have small := admitted.slabs; scalar_tac))
  refine ⟨elapsed, ?_, ?_⟩
  · simp only [NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed,
      subtracted, read, bind_tc_ok]
  · have active : last.val < bound.cuts.val.length := by have small := admitted.slabs; scalar_tac
    simp only [PolygonConstruction.slot, ← last_value, List.getElem?_eq_getElem active, Option.getD_some, same]

private theorem zero_elapsed : denote reference.history.ElapsedTime.ZERO = 0 := by
  unfold reference.history.ElapsedTime.ZERO reference.Register.ZERO denote
  exact Navier.SourceProofs.Tolerance.value_repeat_zero (N := 34#usize) 34 (le_refl _)

/-- The exact final cut is the prepared duration, not a rounded sum of slab times. -/
theorem ready_exact_duration_numerator (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready))
    (duration : Duration.Valid staged.prepared.assessment.duration) :
    PolygonConstruction.timePrefix (analysisInput staged manifest prepared ready) ready.saved.slabs.val.length =
      Word.magnitude prepared.interval.duration := by
  obtain ⟨shape, history, frames, same, chain, stored, counted⟩ :=
    ready_constructed staged manifest prepared ready coherent
  obtain ⟨elapsed, called, slot⟩ := bound_elapsed_slot ready.saved.execution.bound
    ready.saved.execution.bound_admitted
  have retained : elapsed = ready.saved.execution.elapsed := by
    have actual := ready.saved.execution.elapsed_called
    have bridge : NavierEpisodeProducerSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed
        ready.saved.execution.bound =
      NavierArithmeticSource.reference.transport.periodic.audit.polygon.PolygonBound.elapsed
        ready.saved.execution.bound := by
      run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
        Lean.Meta.withTransparency .all do
          goal.applyRfl
          pure []
    rw [bridge] at actual
    simpa only [Result.ok.injEq] using called.symm.trans actual
  rw [retained, same] at slot
  have nonempty : 1 ≤ ready.saved.slabs.val.length := shape.nonempty
  have cut := stored.cuts (ready.saved.slabs.val.length - 1) (by
    change ready.saved.slabs.val.length - 1 < ready.saved.slabs.val.length
    omega)
  have count : ready.saved.slabs.val.length - 1 + 1 = ready.saved.slabs.val.length := by omega
  rw [count] at cut
  have elapsed := HistoryDelay.elapsed_after_delay_spec reference.history.ElapsedTime.ZERO
    staged.prepared.assessment.duration duration
  have actual := ready.saved.execution.history
  have bridge : NavierEpisodeProducerSource.reference.history.delay.ElapsedTime.after_delay
      reference.history.ElapsedTime.ZERO staged.prepared.assessment.duration =
    NavierArithmeticSource.reference.history.delay.ElapsedTime.after_delay
      reference.history.ElapsedTime.ZERO staged.prepared.assessment.duration := by
    run_tac Lean.Elab.Tactic.liftMetaTactic fun goal => do
      Lean.Meta.withTransparency .all do
        goal.applyRfl
        pure []
  simp only [Navier.SourceProofs.Arithmetic.GuardedInterval.stagedView] at actual
  rw [bridge] at actual
  simp only [actual, spec_ok] at elapsed
  rw [zero_elapsed, Nat.zero_add] at elapsed
  have final : denote ready.saved.execution.elapsed =
      PolygonConstruction.timePrefix (analysisInput staged manifest prepared ready) ready.saved.slabs.val.length :=
    (congrArg denote slot).trans cut
  rw [← final, ready.saved.execution.elapsed_equal, elapsed.1, ready.custody.duration]

private theorem cellUpper_nodes (input : PolygonInput) (ring : Navier.Endpoint.Ring)
    (shape : PolygonConstructionAdmission.Admitted input) (length : input.source.val.length = ring.cells)
    (bound : PolygonBound) (constructed : PolygonConstruction.Constructed input bound)
    (index : Nat) (inside : index < input.slabs.val.length) (cell : Fin ring.cells) (raw : Std.Usize)
    (same_cell : raw.val = cell.val) :
    PolygonCellGuard.cellUpper bound raw index =
      max (PolygonMeaning.node input ring index cell) (PolygonMeaning.node input ring (index + 1) cell) +
        AffineGuard.radiusValue (PolygonConstruction.slot bound.radii index) := by
  have first_inside : cell.val < (PolygonConstruction.firstAt input index).val.length := by
    rw [PolygonMeaning.node_shape input shape index (by omega), length]
    exact cell.isLt
  have last_inside : cell.val < (PolygonConstructionAdmission.slabAt input index).endpoint.val.length := by
    rw [(shape.shape index (Nat.zero_le _) inside).1, length]
    exact cell.isLt
  rw [PolygonMeaning.node_succ, PolygonMeaning.storedState_cellAt _ _ cell last_inside]
  change PolygonCellGuard.cellUpper bound raw index =
    max (PolygonMeaning.storedState ring (PolygonConstruction.firstAt input index) cell)
      (PolygonCellGuard.wordValue (PolygonCellGuard.cellAt
        (PolygonConstructionAdmission.slabAt input index).endpoint cell.val).bits) +
      AffineGuard.radiusValue (PolygonConstruction.slot bound.radii index)
  rw [PolygonMeaning.storedState_cellAt _ _ cell first_inside]
  obtain ⟨history, frames, same_bound, chain, stored, counted⟩ := constructed
  rw [same_bound]
  simp only [PolygonCellGuard.cellUpper, PolygonCellGuard.suffixUpper,
    PolygonCellGuard.predecessorAt, PolygonCellGuard.Upper, same_cell,
    PolygonConstruction.boundOf, PolygonConstruction.firstAt,
    PolygonCellGuard.slabAt, PolygonConstructionAdmission.slabAt,
    PolygonCellGuard.radiusAt, PolygonConstruction.slot, show (0#usize).val = 0 by rfl]
  split_ifs <;> rfl

/-- Each original occurrence keeps its own threshold and incoming family radius. -/
def DeclaredBelow (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared) : Prop :=
  ∀ entry, entry < manifest.count.val →
    ∃ cell : Fin (analysisRing staged manifest prepared ready).cells,
      cell.val = (boundaryAt manifest entry).cell.val ∧
      ∀ initial : Navier.Endpoint.State (analysisRing staged manifest prepared ready),
        Navier.Endpoint.distance (sourceState staged manifest prepared ready) initial ≤
          (PolygonMeaning.amountRadius staged.source.radius : ℝ) →
        ∀ time ∈ Set.Icc 0 (preparedDuration prepared),
          (analysisRing staged manifest prepared ready).endpoint time initial cell <
            PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits

/-- Actual Ready receipts justify separation at every interior time and both cuts. -/
theorem ready_declared_manifest_below (staged : StagedEpisodeDelay) (manifest : Manifest)
    (prepared : PreparedGuardedDelay) (ready : ReadyEvidence staged manifest prepared)
    (coherent : PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready))
    (duration : Duration.Valid staged.prepared.assessment.duration) :
    DeclaredBelow staged manifest prepared ready := by
  obtain ⟨shape, constructed⟩ := ready_constructed staged manifest prepared ready coherent
  let model := ready.saved.execution.model
  let valid := ready.saved.execution.model_valid
  let ring := PolygonMeaning.inputRing model valid
  let input := analysisInput staged manifest prepared ready
  let chain := PolygonMeaning.decodedChain model valid ready.saved.slabs staged.radius
    shape coherent ready.saved.slabs.val.length (le_refl _)
  have elapsed : (chain.elapsed : ℝ) = preparedDuration prepared := by
    rw [PolygonMeaning.decodedChain_elapsed]
    change (PolygonConstruction.timePrefix (analysisInput staged manifest prepared ready)
      ready.saved.slabs.val.length : ℝ) / 2 ^ 1074 =
        (Word.magnitude prepared.interval.duration : ℝ) / 2 ^ 1074
    exact congrArg (fun value : Nat => (value : ℝ) / 2 ^ 1074)
      (ready_exact_duration_numerator staged manifest prepared ready coherent duration)
  have nonempty : 0 < chain.length := by
    rw [PolygonMeaning.decodedChain_length]
    have lower : 1 ≤ ready.saved.slabs.val.length := shape.nonempty
    omega
  intro entry inside
  let cell : Fin model.source.val.length :=
    ⟨(boundaryAt manifest entry).cell.val, ready_original_cell staged manifest prepared ready entry inside⟩
  have guarded : chain.CellGuarded cell (PolygonMeaning.amountRadius staged.radius)
      (PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits) := by
    apply PolygonMeaning.decodedChain_cellGuarded
    intro index active
    have strict := ready_every_original_guard staged manifest prepared ready entry inside index
      (by simpa only [ready.saved.execution.bound_slabs] using active)
    rw [cellUpper_nodes input ring shape rfl ready.saved.execution.bound constructed index active
      cell (boundaryAt manifest entry).cell rfl] at strict
    rw [PolygonMeaning.constructed_radius_value input ready.saved.execution.bound constructed index active] at strict
    exact strict
  refine ⟨cell, rfl, ?_⟩
  intro initial initialBound time within
  have radius := (ready_inherited_source_radius staged manifest prepared ready).1
  have initialBound' : Navier.Endpoint.distance (PolygonMeaning.storedState ring model.source) initial ≤
      (PolygonMeaning.amountRadius staged.radius : ℝ) := by
    rw [radius]
    exact initialBound
  have within' : time ∈ Set.Icc 0 (chain.elapsed : ℝ) := by simpa only [elapsed] using within
  exact chain.cell_below nonempty initial (PolygonMeaning.amountRadius staged.radius) cell
    (PolygonCellGuard.wordValue (boundaryAt manifest entry).threshold.bits) initialBound' guarded time within'

/-- Every finite actual continuation history yields the same conditional interval law. -/
theorem history_ready_declared_manifest_below [NavierSource.PublicTypes] [NavierSource.PublicOperations]
    (owner : EpisodeDelayOwner) (target : F64)
    (limit : reference.transport.periodic.audit.affine.time.endpoint.limit.EndpointLimit)
    (rhs afterRhs : reference.rhs.AuditBudget)
    (endpoint afterEndpoint : reference.transport.periodic.audit.affine.time.endpoint.EndpointBudget)
    (staged : StagedEpisodeDelay)
    (stageBack : Navier.Verification.EpisodeProducer.StageReturned → EpisodeDelayOwner)
    (manifest : Manifest) (request : DelayRequest) (pending : PendingGuardedDelay)
    (prepared : PreparedGuardedDelay) (budget afterBudget : CellGuardBudget)
    (back : GuardedDelayProgress → PendingGuardedDelay) (bounded : manifest.count.val ≤ 64)
    (produced : EpisodeDelayOwner.stage owner target limit rhs endpoint =
      ok (.Ok staged, stageBack, afterRhs, afterEndpoint))
    (history : History staged manifest request pending)
    (actual : PendingGuardedDelay.resume pending budget = ok (.Ready prepared, back, afterBudget)) :
    ∃ ready : ReadyEvidence staged manifest prepared,
      PolygonConstruction.CoherentSlabs (analysisInput staged manifest prepared ready) →
      Duration.Valid staged.prepared.assessment.duration → DeclaredBelow staged manifest prepared ready := by
  obtain ⟨ready⟩ := history_ready_evidence owner target limit rhs afterRhs endpoint afterEndpoint
    staged stageBack manifest request pending prepared budget afterBudget back bounded produced history actual
  exact ⟨ready, ready_declared_manifest_below staged manifest prepared ready⟩

end Navier.Verification.GuardedReadyAbsence

/-- info: 'Navier.Verification.GuardedReadyAbsence.analysisRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.analysisRing
/-- info: 'Navier.Verification.GuardedReadyAbsence.sourceState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.sourceState
/-- info: 'Navier.Verification.GuardedReadyAbsence.preparedDuration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.preparedDuration
/-- info: 'Navier.Verification.GuardedReadyAbsence.analysisInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.analysisInput
/-- info: 'Navier.Verification.GuardedReadyAbsence.ready_constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.ready_constructed
/-- info: 'Navier.Verification.GuardedReadyAbsence.ready_inherited_source_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.ready_inherited_source_radius
/-- info: 'Navier.Verification.GuardedReadyAbsence.ready_original_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.ready_original_cell
/-- info: 'Navier.Verification.GuardedReadyAbsence.ready_exact_duration_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.ready_exact_duration_numerator
/-- info: 'Navier.Verification.GuardedReadyAbsence.DeclaredBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.DeclaredBelow
/-- info: 'Navier.Verification.GuardedReadyAbsence.ready_declared_manifest_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.ready_declared_manifest_below
/-- info: 'Navier.Verification.GuardedReadyAbsence.history_ready_declared_manifest_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Verification.GuardedReadyAbsence.history_ready_declared_manifest_below
