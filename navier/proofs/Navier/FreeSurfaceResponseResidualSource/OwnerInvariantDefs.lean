import Navier.FreeSurfaceResponseResidualSource.ChargeTraversal

/-! Concrete stage data carried by the initialized owner induction. Prefixes
constrain only this visit's writes; old storage remains reusable. Setup and
visit snapshots are constructed during source transitions. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantDefs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger
abbrev Receipt := TraversalContext.Receipt

noncomputable section

structure VisitCore {receipt : Receipt} (setup : SetupWitness receipt) (count : Nat)
    (visits : Visits setup count) (state : State) : Prop where
  bound : count < 6
  visit : state.mode_phase.val = count
  accumulator : Accumulator visits state.workspace

structure Seeded {receipt : Receipt} (setup : SetupWitness receipt) (count : Nat)
    (visits : Visits setup count) (state : State) : Prop where
  core : VisitCore setup count visits state
  seed : ResidualTraversal.MomentSeed state
  canonical : ScaleAssembly.MomentsCanonical state.workspace

structure Reconstruction {receipt : Receipt} (setup : SetupWitness receipt) (count : Nat)
    (visits : Visits setup count) (state : State) : Prop where
  seeded : Seeded setup count visits state
  factors : FactorAssembly.FactorsMeaning setup.inputs
    (ResidualPrefix.catalogueWord ⟨count, seeded.core.bound⟩) state.workspace.factors
  written : ReconstructionPrefix.Prefix receipt setup.inputs ⟨count, seeded.core.bound⟩
    state.workspace state.index.val

structure Based {receipt : Receipt} (setup : SetupWitness receipt) (count : Nat)
    (visits : Visits setup count) (base : Workspace) (state : State) : Prop where
  core : VisitCore setup count visits state
  context : ResidualPrefix.Context receipt setup.inputs ⟨count, core.bound⟩ base
  same : ResidualPrefix.SameData base state.workspace

structure Residual {receipt : Receipt} (setup : SetupWitness receipt) (count : Nat)
    (visits : Visits setup count) (base : Workspace) (kind : Fin 3) (state : State) : Prop where
  based : Based setup count visits base state
  seed : ResidualTraversal.MomentSeed state
  canonical : ScaleAssembly.MomentsCanonical state.workspace
  written : ResidualPrefix.Prefix receipt setup.inputs ⟨count, based.core.bound⟩
    base state.workspace kind state.index.val
  earlier : ∀ other : Fin 3, other.val < kind.val →
    ResidualPrefix.Completed receipt setup.inputs ⟨count, based.core.bound⟩ base state.workspace other

structure Moments {receipt : Receipt} (setup : SetupWitness receipt) (count : Nat)
    (visits : Visits setup count) (base : Workspace) (state : State) : Prop where
  based : Based setup count visits base state
  columns : ∀ kind : Fin 3,
    ResidualPrefix.Completed receipt setup.inputs ⟨count, based.core.bound⟩ base state.workspace kind
  invariant : MomentCanonical.Invariant state

inductive CoreInv (receipt : Receipt) : State → Prop where
  | admission {count : Nat} {state : State} (history : AdmissionPrefix.History receipt count state) : CoreInv receipt state
  | clocks (setup : SetupWitness receipt) {state : State} (stage : state.stage = .Clocks)
      (inside : state.index.val < 2) (visit : state.mode_phase.val = 0)
      (accumulator : Accumulator (Visits.nil (setup := setup)) state.workspace)
      (seed : ResidualTraversal.MomentSeed state) (canonical : ScaleAssembly.MomentsCanonical state.workspace) :
      CoreInv receipt state
  | factors (setup : SetupWitness receipt) {count : Nat} (visits : Visits setup count) {state : State}
      (invariant : Seeded setup count visits state) (stage : state.stage = .ModeFactors)
      (index : state.index.val = 0) (even : count % 2 = 0) : CoreInv receipt state
  | reconstruction (setup : SetupWitness receipt) {count : Nat} (visits : Visits setup count) {state : State}
      (invariant : Reconstruction setup count visits state) (stage : state.stage = .Reconstruction)
      (inside : state.index.val < 60) : CoreInv receipt state
  | residual (setup : SetupWitness receipt) {count : Nat} (visits : Visits setup count)
      (base : Workspace) (kind : Fin 3) {state : State}
      (invariant : Residual setup count visits base kind state) (stage : state.stage = ResidualPrefix.stage kind)
      (inside : state.index.val < ResidualPrefix.count kind) : CoreInv receipt state
  | moments (setup : SetupWitness receipt) {count : Nat} (visits : Visits setup count)
      (base : Workspace) {state : State} (invariant : Moments setup count visits base state) : CoreInv receipt state
  | scale (setup : SetupWitness receipt) {count : Nat} (visits : Visits setup count)
      (entry : VisitWitness setup count) {state : State} (invariant : Active visits entry state) : CoreInv receipt state
  | combine (setup : SetupWitness receipt) (visits : Visits setup 6) {state : State}
      (accumulator : Accumulator visits state.workspace) (stage : state.stage = .Combine) : CoreInv receipt state
  | complete (setup : SetupWitness receipt) (visits : Visits setup 6) {state : State}
      (complete : ChargeTraversal.Complete visits state) : CoreInv receipt state

/-- A terminal latch ends the obligation to maintain live workspace prefixes. -/
def StateInv (receipt : Receipt) (state : State) : Prop := state.terminal = none → CoreInv receipt state

theorem initial (receipt : Receipt) : StateInv receipt (Initialization.initial receipt).state := by
  intro _
  exact CoreInv.admission AdmissionPrefix.History.initial

theorem latch_closed (receipt : Receipt) (state : State) (reason : ResidualTerminal)
    (_ : StateInv receipt state) : StateInv receipt {state with terminal := some reason} := by
  intro impossible
  cases impossible

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantDefs
