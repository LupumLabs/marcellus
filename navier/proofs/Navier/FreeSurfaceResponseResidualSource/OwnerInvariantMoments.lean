import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFrames
import Navier.FreeSurfaceResponseResidualSource.OwnerStepFacts

/-! The last actual moment update constructs the immutable visit witness from
its just-completed workspace. No independent snapshot list seeds the ledger. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantMoments

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness ChargeLedger OwnerInvariantDefs

noncomputable section

theorem successful {receipt : Receipt} (setup : SetupWitness receipt) {count : Nat}
    (visits : Visits setup count) (base : Workspace) (before after : State)
    (invariant : Moments setup count visits base before)
    (called : step receipt before = ok (.Ok (), after)) : CoreInv receipt after := by
  have counted := OwnerStepFacts.moments_counted receipt before after invariant.invariant.traversal.stage called
  have counter := counted.safe
  obtain ⟨advanced, continuing | complete⟩ :=
      MomentCanonical.step_successful receipt before after invariant.invariant counter.1 called
  · have core := (OwnerInvariantFrames.moments advanced).core invariant.based.core
    exact CoreInv.moments setup visits base
      ⟨⟨core, invariant.based.context, OwnerInvariantFrames.moments_sameData advanced base invariant.based.same⟩,
        fun kind => OwnerInvariantFrames.moments_columns advanced kind (invariant.columns kind), continuing⟩
  · have core := (OwnerInvariantFrames.moments advanced).core invariant.based.core
    let entry := VisitWitness.capture setup ⟨count, core.bound⟩ base after invariant.based.context
      (OwnerInvariantFrames.moments_sameData advanced base invariant.based.same) core.accumulator.denominator
      (fun kind => OwnerInvariantFrames.moments_columns advanced kind (invariant.columns kind)) complete core.visit
    exact CoreInv.scale setup visits entry (Active.start visits entry core.accumulator)

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantMoments
