import Navier.FreeSurfaceResponseResidualSource.ChargeLedger
import Navier.FreeSurfaceResponseResidualSource.ScaleObserved

/-! Each observed Scale success appends exactly its source contribution to an
ordered native ledger. Immutable visit snapshots survive workspace reuse.
The owner-history induction must construct these local witnesses internally. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)

namespace Navier.FreeSurfaceResponseResidualSource.ChargeTraversal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger

noncomputable section

private theorem arrayAt_set {T : Type} {N : Usize} (values : Array T N) (updated : Usize)
    (value : T) (index : Fin N.val) :
    ScaleAssembly.arrayAt (values.set updated value) index =
      if updated.val = index.val then value else ScaleAssembly.arrayAt values index := by
  by_cases same : updated.val = index.val
  · rw [if_pos same]
    exact Array.getElem_Nat_set_eq values updated index.val value (by simp) same
  · rw [if_neg same]
    exact Array.getElem_Nat_set_ne values updated index.val value (by simp) same

theorem advanced_sums {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {before after : State}
    (invariant : Active visits entry before) (advanced : ScaleAssembly.Advanced before invariant.cursor after)
    (channel : Fin 3) : value after.workspace channel =
      visits.total channel + channelPrefix entry (before.index.val+1) channel := by
  obtain ⟨scaled, result, _, _, installed, equation, _⟩ := advanced.accumulation
  rw [channelPrefix_next]
  change SignedArithmetic.denote (ScaleAssembly.arrayAt after.workspace.charges ⟨channel.val, channel.isLt⟩) = _
  rw [installed, arrayAt_set]
  by_cases same : before.index.val = channel.val
  · rw [if_pos same, if_pos same]
    have word_same : before.index = channelWord channel := by
      apply UScalar.eq_of_val_eq
      exact same
    have exact_result : SignedArithmetic.denote result = value before.workspace channel + contribution entry channel := by
      simp only [word_same] at equation
      change SignedArithmetic.denote result = value before.workspace channel +
        SignedArithmetic.denote (ScaleAssembly.moment before.workspace (channelWord channel) channel.isLt) *
          (ScaleAssembly.factorValue before.workspace (channelWord channel) : ℤ) at equation
      rw [invariant.snapshot] at equation
      exact equation
    rw [exact_result, invariant.sums]
    omega
  · rw [if_neg same, if_neg same, add_zero]
    exact invariant.sums channel

theorem advanced_frame {before after : State} {valid : ScaleAssembly.CursorValid before}
    (advanced : ScaleAssembly.Advanced before valid after) :
    after.workspace.inputs = before.workspace.inputs ∧
      after.workspace.denominator = before.workspace.denominator ∧
      after.channel = before.channel ∧ after.first = before.first ∧ after.second = before.second := by
  have frame := advanced.frame
  change after = _ at frame
  have channel := congrArg (fun state : State => state.channel) frame
  have first := congrArg (fun state : State => state.first) frame
  have second := congrArg (fun state : State => state.second) frame
  exact ⟨congrArg (fun state => state.workspace.inputs) frame,
    congrArg (fun state => state.workspace.denominator) frame, channel, first, second⟩

theorem advance_channel {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {before after : State}
    (invariant : Active visits entry before) (advanced : ScaleAssembly.Advanced before invariant.cursor after)
    (more : before.index.val < 2) : Active visits entry after := by
  have not_last : before.index.val+1 ≠ 3 := by omega
  have moments := advanced.cursor.moments
  rw [if_neg not_last] at moments
  have frame := advanced.frame
  have workspace := congrArg State.workspace frame
  change after.workspace = {before.workspace with moments := after.workspace.moments, charges := after.workspace.charges} at workspace
  rw [moments] at workspace
  have snapshot : after.workspace = {entry.entry.workspace with charges := after.workspace.charges} := by
    rw [workspace, invariant.snapshot]
  obtain ⟨_, _, channel, first, second⟩ := advanced_frame advanced
  refine ⟨?_, ?_, ?_, channel.trans invariant.channel, first.trans invariant.first,
    second.trans invariant.second, snapshot,
    ChargeNormalization.scale_preserves_exact advanced invariant.moments_exact more,
    advanced.preservesMomentsCanonical invariant.moments_canonical,
    advanced.preservesCanonical invariant.charges_canonical,
    advanced.preservesNonnegative invariant.charges_nonnegative, ?_⟩
  · simpa only [if_neg not_last] using advanced.cursor.stage
  · simpa only [if_neg not_last, invariant.visit] using advanced.cursor.mode_phase
  · have index := advanced.cursor.index
    rw [if_neg not_last] at index
    omega
  · intro channel
    have index := advanced.cursor.index
    rw [if_neg not_last] at index
    rw [index]
    exact advanced_sums invariant advanced channel

structure VisitFinished {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (entry : VisitWitness setup count) (after : State) : Prop where
  accumulator : Accumulator (.snoc visits entry) after.workspace
  index : after.index.val = 0
  visit : after.mode_phase.val = count+1
  stage : after.stage = ScaleAssembly.nextStage (count+1)
  reset : after.workspace.moments = ScaleAssembly.zeroMoments
  seed : ResidualTraversal.MomentSeed after
  canonical_moments : ScaleAssembly.MomentsCanonical after.workspace

theorem finish_visit {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {before after : State}
    (invariant : Active visits entry before) (advanced : ScaleAssembly.Advanced before invariant.cursor after)
    (last : before.index.val = 2) : VisitFinished visits entry after := by
  have final_channel : before.index.val+1 = 3 := by omega
  obtain ⟨inputs, denominator, channel, first, second⟩ := advanced_frame advanced
  obtain ⟨reset, zero⟩ := ChargeNormalization.scale_final_reset advanced last
  refine ⟨⟨inputs.trans invariant.inputs, denominator.trans invariant.denominator,
    advanced.preservesCanonical invariant.charges_canonical,
    advanced.preservesNonnegative invariant.charges_nonnegative, ?_⟩,
    ?_, ?_, ?_, reset, ?_, advanced.preservesMomentsCanonical invariant.moments_canonical⟩
  · intro channel
    have sums := advanced_sums invariant advanced channel
    rw [final_channel, channelPrefix_full] at sums
    exact sums
  · simpa only [if_pos final_channel] using advanced.cursor.index
  · simpa only [if_pos final_channel, invariant.visit] using advanced.cursor.mode_phase
  · simpa only [if_pos final_channel, invariant.visit] using advanced.cursor.stage
  · exact ⟨channel.trans invariant.channel, first.trans invariant.first, second.trans invariant.second, zero⟩

theorem VisitFinished.bound {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {after : State}
    (_ : VisitFinished visits entry after) : count+1 ≤ 6 := by have := entry.bound; omega

theorem VisitFinished.position {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {after : State}
    (finished : VisitFinished visits entry after) : 3*after.mode_phase.val + after.index.val = 3*(count+1) := by
  rw [finished.visit, finished.index, add_zero]

theorem VisitFinished.last_stage {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt}
    {visits : Visits setup 5} {entry : VisitWitness setup 5} {after : State}
    (finished : VisitFinished visits entry after) : after.stage = .Combine ∧
      after.mode_phase.val = 6 ∧ 3*after.mode_phase.val + after.index.val = 18 := by
  refine ⟨?_, finished.visit, ?_⟩
  · simpa only [ScaleAssembly.nextStage, ↓reduceIte] using finished.stage
  · simpa using finished.position

structure Advanced {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (entry : VisitWitness setup count) (before after : State)
    (invariant : Active visits entry before) : Prop where
  source : ScaleAssembly.Advanced before invariant.cursor after
  counter : before.completed_batches.val < 18446744073709551615
  progress : 3*after.mode_phase.val+after.index.val = 3*before.mode_phase.val+before.index.val+1
  next : (before.index.val < 2 ∧ Active visits entry after) ∨
    (before.index.val = 2 ∧ VisitFinished visits entry after)

theorem step_successful (receipt : TraversalContext.Receipt) {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} (before after : State)
    (invariant : Active visits entry before) (called : step receipt before = ok (.Ok (), after)) :
    Advanced visits entry before after invariant := by
  have counter := ScaleObserved.scale_counter receipt before after invariant.stage called
  have source := ScaleAssembly.step_successful receipt before after invariant.cursor invariant.stage counter.1 called
  refine ⟨source, counter.1, source.cursor.progress, ?_⟩
  by_cases more : before.index.val < 2
  · exact Or.inl ⟨more, advance_channel invariant source more⟩
  · have last : before.index.val = 2 := by have := invariant.index; omega
    exact Or.inr ⟨last, finish_visit invariant source last⟩

theorem step_refused (receipt : TraversalContext.Receipt) {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} (before after : State)
    (invariant : Active visits entry before) (refusal : ResidualTerminal)
    (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ (refusal = .ArithmeticInvariant .Scale ∨ refusal = .ArithmeticCapacity .Scale) :=
  ScaleObserved.scale_refused receipt before after invariant.stage refusal called

set_option backward.isDefEq.respectTransparency false in
theorem step_refused_capacity (receipt : TraversalContext.Receipt) {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} (before after : State)
    (invariant : Active visits entry before) (refusal : ResidualTerminal)
    (called : step receipt before = ok (.Err refusal, after)) :
    after = before ∧ refusal = .ArithmeticCapacity .Scale := by
  obtain ⟨mode, mode_call, _⟩ := spec_imp_exists (Usize.div_spec before.mode_phase (y := 2#usize) (by decide))
  obtain ⟨phase, phase_call, _⟩ := spec_imp_exists (Usize.rem_spec before.mode_phase (y := 2#usize) (by decide))
  unfold step at called
  rw [mode_call, bind_tc_ok, phase_call, bind_tc_ok, invariant.stage,
    ScaleAssembly.moment_read before.workspace before.index invariant.index, bind_tc_ok,
    invariant.sign_bits before.index invariant.index] at called
  simp only [Bool.false_eq_true, ↓reduceIte] at called
  obtain ⟨scaled, _, continued⟩ := TraversalContext.bind_success called
  cases scaled with
  | Err capacity =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
    cases continued
    exact ⟨rfl, rfl⟩
  | Ok scaled =>
    simp only [checked, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at continued
    obtain ⟨charge, _, continued⟩ := TraversalContext.bind_success continued
    obtain ⟨sum, _, continued⟩ := TraversalContext.bind_success continued
    cases sum with
    | Err capacity =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at continued
      cases continued
      exact ⟨rfl, rfl⟩
    | Ok sum =>
      simp only [bind_tc_ok] at continued
      obtain ⟨charges, _, continued⟩ := TraversalContext.bind_success continued
      obtain ⟨index, _, continued⟩ := TraversalContext.bind_success continued
      obtain ⟨⟨moments, next_stage, visit, next_index⟩, _, continued⟩ := TraversalContext.bind_success continued
      dsimp! only at continued
      obtain ⟨batches, _, ended⟩ := TraversalContext.bind_success continued
      simp at ended

/-- The three actual channel calls construct one complete visit, including its
reset. Their successful increments give the local batch count directly. -/
theorem visit_successful (receipt : TraversalContext.Receipt) {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (entry : VisitWitness setup count) (first second after : State)
    (accumulator : Accumulator visits entry.entry.workspace)
    (called0 : step receipt entry.entry = ok (.Ok (), first))
    (called1 : step receipt first = ok (.Ok (), second))
    (called2 : step receipt second = ok (.Ok (), after)) :
    VisitFinished visits entry after ∧ after.completed_batches.val = entry.entry.completed_batches.val+3 := by
  have start := Active.start visits entry accumulator
  have index0 : entry.entry.index.val = 0 := by rw [entry.moments.traversal.index]; rfl
  have advanced0 := step_successful receipt entry.entry first start called0
  have active1 := advance_channel start advanced0.source (by rw [index0]; decide)
  have index1 : first.index.val = 1 := by simpa [index0] using advanced0.source.cursor.index
  have advanced1 := step_successful receipt first second active1 called1
  have active2 := advance_channel active1 advanced1.source (by rw [index1]; decide)
  have index2 : second.index.val = 2 := by simpa [index1] using advanced1.source.cursor.index
  have advanced2 := step_successful receipt second after active2 called2
  refine ⟨finish_visit active2 advanced2.source index2, ?_⟩
  have batches0 := advanced0.source.batches
  have batches1 := advanced1.source.batches
  have batches2 := advanced2.source.batches
  omega

def ledgerTotal {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : ℤ := visits.total 0 + visits.total 1 + visits.total 2

structure Complete {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt}
    (visits : Visits setup 6) (after : State) : Prop where
  accumulator : Accumulator visits after.workspace
  stage : after.stage = .Complete
  total : (denote after.workspace.total : ℤ) = ledgerTotal visits
  denominator : ∃ positive, after.workspace.checked_denominator = some positive ∧
    positive = setup.denominator ∧ 0 < denote positive

theorem combine_successful (receipt : TraversalContext.Receipt) {setup : SetupWitness receipt}
    (visits : Visits setup 6) (before after : State) (accumulator : Accumulator visits before.workspace)
    (stage : before.stage = .Combine) (called : step receipt before = ok (.Ok (), after)) :
    CombineAssembly.Advanced before after ∧ Complete visits after := by
  have counter := ScaleObserved.combine_counter receipt before after stage called
  have advanced := CombineAssembly.step_successful receipt before after stage counter.1 called
  have frame := advanced.frame
  change after = _ at frame
  have inputs := congrArg (fun state => state.workspace.inputs) frame
  have denominator := congrArg (fun state => state.workspace.denominator) frame
  have charges := congrArg (fun state => state.workspace.charges) frame
  refine ⟨advanced, accumulator.transport inputs denominator charges, advanced.stage, ?_, ?_⟩
  · have total := advanced.signed_total accumulator.canonical accumulator.nonnegative
    change (denote after.workspace.total : ℤ) = value before.workspace 0 + value before.workspace 1 + value before.workspace 2 at total
    simpa only [accumulator.sums, ledgerTotal] using total
  · obtain ⟨positive, _, installed, original, positive_value⟩ := advanced.denominator
    exact ⟨positive, installed, original.trans accumulator.denominator, positive_value⟩

theorem Complete.eighteen {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt}
    {visits : Visits setup 6} {after : State} (_ : Complete visits after) :
    visits.entries.length = 6 ∧ visits.entries.map Sigma.fst = List.range 6 ∧ 3*visits.entries.length = 18 := by
  exact ⟨visits.entries_length, visits.entries_order, by rw [visits.entries_length]⟩

end
end Navier.FreeSurfaceResponseResidualSource.ChargeTraversal
