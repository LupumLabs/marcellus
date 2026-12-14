import Navier.FreeSurfaceResponseResidualSource.OwnerInvariantDefs
import Navier.FreeSurfaceResponseResidualSource.CancellationTrace
import Navier.FreeSurfaceResponseResidualSource.Readouts

/-! Exact copying performed by the actual public finish call. Completion and
positive denominator authority will be supplied by initialized owner history. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource

namespace Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFinish

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open free_surface.response.residual ChargeWitness

noncomputable section

structure Contact (self : ResidualAssessment) (charge : SquaredResidualCharge) : Prop where
  unlatched : self.state.terminal = none
  stage : self.state.stage = .Complete
  denominator : self.state.workspace.checked_denominator = some charge.denominator
  receipt : charge.receipt = self.receipt
  components : ∀ channel : Fin 3,
    Readouts.component charge channel =
      (ScaleAssembly.charge self.state.workspace (channelWord channel) channel.isLt).magnitude
  total : charge.total = self.state.workspace.total
  chart : charge.chart = self.state.chart

private theorem unfinished_guard (stage : ResidualStage) (unfinished : stage ≠ .Complete) :
    CancellationTrace.stageActive stage = true := by
  cases stage <;> simp_all [CancellationTrace.stageActive]

set_option backward.isDefEq.respectTransparency false in
theorem successful (self : ResidualAssessment) (charge : SquaredResidualCharge)
    (called : ResidualAssessment.finish self = ok (.Complete charge)) : Contact self charge := by
  unfold ResidualAssessment.finish at called
  cases terminal : self.state.terminal with
  | some reason => simp only [terminal] at called; cases called
  | none =>
    rw [terminal, CancellationTrace.stage_guard, bind_tc_ok] at called
    by_cases finished : self.state.stage = .Complete
    · rw [finished] at called
      simp only [CancellationTrace.stageActive, Bool.false_eq_true, ↓reduceIte] at called
      cases stored : self.state.workspace.checked_denominator with
      | none =>
        simp only [stored, core.option.Option.take] at called
        cases called
      | some denominator =>
        simp only [stored, core.option.Option.take] at called
        dsimp! only at called
        rw [ScaleAssembly.charge_read self.state.workspace 0#usize (by decide), bind_tc_ok,
          RegisterOps.clone_call, bind_tc_ok,
          ScaleAssembly.charge_read self.state.workspace 1#usize (by decide), bind_tc_ok,
          RegisterOps.clone_call, bind_tc_ok,
          ScaleAssembly.charge_read self.state.workspace 2#usize (by decide), bind_tc_ok,
          RegisterOps.clone_call, bind_tc_ok] at called
        cases called
        refine ⟨terminal, finished, stored, rfl, ?_, rfl, rfl⟩
        intro channel
        fin_cases channel <;> rfl
    · rw [unfinished_guard self.state.stage finished] at called
      simp only [↓reduceIte] at called
      cases called

end
end Navier.FreeSurfaceResponseResidualSource.OwnerInvariantFinish
