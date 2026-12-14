import Navier.FreeSurfaceResponseResidualSource.ChargeWitness

/-! Ordered native contribution ledgers. The indexed snoc history fixes each
snapshot's visit tag and permits at most six visits. Owner history constructs
this local invariant; the ledger is not external certificate authority. -/

open Aeneas Aeneas.Std NavierFreeSurfaceResponseResidualSource
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.ChargeLedger

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness

noncomputable section

inductive Visits {receipt : TraversalContext.Receipt} (setup : SetupWitness receipt) : Nat → Type
  | nil : Visits setup 0
  | snoc {count : Nat} (previous : Visits setup count) (entry : VisitWitness setup count) : Visits setup (count+1)

def Visits.total {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (channel : Fin 3) : ℤ :=
  match visits with
  | .nil => 0
  | .snoc previous entry => previous.total channel + contribution entry channel

def Visits.entries {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : List (Sigma (VisitWitness setup)) :=
  match visits with
  | .nil => []
  | .snoc previous entry => previous.entries ++ [⟨_, entry⟩]

theorem Visits.bound {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : count ≤ 6 := by
  cases visits with
  | nil => decide
  | snoc previous entry => have := entry.bound; omega

theorem Visits.entries_length {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : visits.entries.length = count := by
  induction visits with
  | nil => rfl
  | snoc previous entry induction => simp [entries, induction]

theorem Visits.entries_order {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : visits.entries.map Sigma.fst = List.range count := by
  induction visits with
  | nil => rfl
  | snoc previous entry induction => simp [entries, induction, List.range_succ]

theorem Visits.total_nonnegative {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (channel : Fin 3) : 0 ≤ visits.total channel := by
  induction visits with
  | nil => exact le_rfl
  | snoc previous entry induction => exact add_nonneg induction (contribution_nonnegative entry channel)

theorem Visits.total_entries {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (channel : Fin 3) :
    visits.total channel = (visits.entries.map (fun entry => contribution entry.2 channel)).sum := by
  induction visits with
  | nil => rfl
  | snoc previous entry induction => simp [total, entries, induction]

theorem Visits.addition_bound {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) : 3*count ≤ 18 := by have := visits.bound; omega

def value (workspace : Workspace) (channel : Fin 3) : ℤ :=
  SignedArithmetic.denote (ScaleAssembly.charge workspace (channelWord channel) channel.isLt)

def channelPrefix {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (entry : VisitWitness setup count) (written : Nat) (channel : Fin 3) : ℤ :=
  if channel.val < written then contribution entry channel else 0

theorem channelPrefix_zero {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (entry : VisitWitness setup count) (channel : Fin 3) : channelPrefix entry 0 channel = 0 := by
  simp [channelPrefix]

theorem channelPrefix_full {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (entry : VisitWitness setup count) (channel : Fin 3) : channelPrefix entry 3 channel = contribution entry channel := by
  exact if_pos channel.isLt

theorem channelPrefix_next {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (entry : VisitWitness setup count) (written : Nat) (channel : Fin 3) :
    channelPrefix entry (written+1) channel = channelPrefix entry written channel +
      if written = channel.val then contribution entry channel else 0 := by
  unfold channelPrefix
  split_ifs <;> omega

structure Accumulator {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (workspace : Workspace) : Prop where
  inputs : workspace.inputs = setup.inputs
  denominator : workspace.denominator = setup.denominator
  canonical : ScaleAssembly.ChargesCanonical workspace
  nonnegative : ScaleAssembly.ChargesNonnegative workspace
  sums : ∀ channel : Fin 3, value workspace channel = visits.total channel

theorem zero_charge (workspace : Workspace) (zero : workspace.charges = Initialization.zeroWorkspace.charges)
    (channel : Usize) (bound : channel.val < 3) :
    ScaleAssembly.charge workspace channel bound = arithmetic.Integer.ZERO 160#usize := by
  change ScaleAssembly.arrayAt workspace.charges ⟨channel.val, bound⟩ = _
  rw [zero]
  change (List.replicate (3#usize : Usize).val (arithmetic.Integer.ZERO 160#usize))[channel.val]'_ = _
  exact List.getElem_replicate (by change channel.val < 3; exact bound)

theorem Accumulator.initial {receipt : TraversalContext.Receipt} (setup : SetupWitness receipt) (workspace : Workspace)
    (inputs : workspace.inputs = setup.inputs) (denominator : workspace.denominator = setup.denominator)
    (zero : workspace.charges = Initialization.zeroWorkspace.charges) : Accumulator (Visits.nil (setup := setup)) workspace := by
  refine ⟨inputs, denominator, ?_, ?_, ?_⟩
  · intro channel bound
    rw [zero_charge workspace zero channel bound]
    exact MomentCanonical.zero_canonical 160#usize
  · intro channel bound
    rw [zero_charge workspace zero channel bound, SignedArithmetic.zero_value]
  · intro channel
    rw [value, zero_charge workspace zero (channelWord channel) channel.isLt, SignedArithmetic.zero_value]
    rfl

theorem Accumulator.transport {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {before after : Workspace} (invariant : Accumulator visits before)
    (inputs : after.inputs = before.inputs) (denominator : after.denominator = before.denominator)
    (charges : after.charges = before.charges) : Accumulator visits after := by
  refine ⟨inputs.trans invariant.inputs, denominator.trans invariant.denominator, ?_, ?_, ?_⟩
  · intro channel bound
    change ScaleAssembly.Canonical (ScaleAssembly.arrayAt after.charges ⟨channel.val, bound⟩)
    rw [charges]
    exact invariant.canonical channel bound
  · intro channel bound
    change 0 ≤ SignedArithmetic.denote (ScaleAssembly.arrayAt after.charges ⟨channel.val, bound⟩)
    rw [charges]
    exact invariant.nonnegative channel bound
  · intro channel
    change SignedArithmetic.denote (ScaleAssembly.arrayAt after.charges ⟨channel.val, channel.isLt⟩) = _
    rw [charges]
    exact invariant.sums channel

structure Active {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (entry : VisitWitness setup count) (state : State) : Prop where
  stage : state.stage = .Scale
  visit : state.mode_phase.val = count
  index : state.index.val < 3
  channel : state.channel = 0#usize
  first : state.first = 0#usize
  second : state.second = 0#usize
  snapshot : state.workspace = {entry.entry.workspace with charges := state.workspace.charges}
  moments_exact : ChargeNormalization.MomentsExact state.workspace
  moments_canonical : ScaleAssembly.MomentsCanonical state.workspace
  charges_canonical : ScaleAssembly.ChargesCanonical state.workspace
  charges_nonnegative : ScaleAssembly.ChargesNonnegative state.workspace
  sums : ∀ channel : Fin 3,
    value state.workspace channel = visits.total channel + channelPrefix entry state.index.val channel

theorem Active.cursor {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {state : State}
    (invariant : Active visits entry state) : ScaleAssembly.CursorValid state :=
  ⟨invariant.index, by rw [invariant.visit]; exact entry.bound⟩

theorem Active.start {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    (visits : Visits setup count) (entry : VisitWitness setup count)
    (accumulator : Accumulator visits entry.entry.workspace) : Active visits entry entry.entry := by
  refine ⟨entry.moments.traversal.stage, entry.mode_phase, ?_, entry.moments.traversal.channel,
    entry.moments.traversal.first, entry.moments.traversal.second, rfl,
    entry.exact_moments, entry.moments.canonical, accumulator.canonical, accumulator.nonnegative, ?_⟩
  · rw [entry.moments.traversal.index]
    decide
  · intro channel
    rw [accumulator.sums, entry.moments.traversal.index]
    simp only [show (0#usize : Usize).val = 0 from rfl, channelPrefix_zero, add_zero]

theorem Active.inputs {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {state : State}
    (invariant : Active visits entry state) : state.workspace.inputs = setup.inputs := by
  rw [invariant.snapshot]
  exact entry.inputs

theorem Active.denominator {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {state : State}
    (invariant : Active visits entry state) : state.workspace.denominator = setup.denominator := by
  rw [invariant.snapshot]
  exact entry.denominator

theorem Active.sign_bits {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {state : State}
    (invariant : Active visits entry state) (channel : Usize) (bound : channel.val < 3) :
    (ScaleAssembly.moment state.workspace channel bound).negative = false := by
  rw [invariant.snapshot]
  exact entry.moments.sign_bits channel bound

theorem Active.position_bound {receipt : TraversalContext.Receipt} {setup : SetupWitness receipt} {count : Nat}
    {visits : Visits setup count} {entry : VisitWitness setup count} {state : State}
    (invariant : Active visits entry state) : 3*state.mode_phase.val + state.index.val < 18 := by
  rw [invariant.visit]
  have := invariant.index
  have := entry.bound
  omega

end
end Navier.FreeSurfaceResponseResidualSource.ChargeLedger
