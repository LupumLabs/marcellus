import Navier.FreeSurfaceGeometrySource.Flow

/-! Forward totality for the extractor's actual bind/Try syntax. These are
logical composition rules: every source operation and continuation must supply
its own typed-return proof. No numerical behavior is modeled or assumed here. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true

namespace Navier.FreeSurfaceGeometrySource.TotalFlow

open free_surface.geometry

theorem bind_total {α β : Type} {operation : Result α} {next : α → Result β}
    (operationTotal : ∃ value, operation = ok value)
    (nextTotal : ∀ value, ∃ returned, next value = ok returned) :
    ∃ returned, (do let value ← operation; next value) = ok returned := by
  obtain ⟨value, operationCall⟩ := operationTotal
  obtain ⟨returned, nextCall⟩ := nextTotal value
  exact ⟨returned, by rw [operationCall, bind_tc_ok, nextCall]⟩

theorem capacity_total {α β : Type}
    {operation : Result (core.result.Result α fixed.Capacity)}
    {next : α → Result (core.result.Result β fixed.Capacity)}
    (operationTotal : ∃ value, operation = ok value)
    (nextTotal : ∀ value, ∃ returned, next value = ok returned) :
    ∃ returned, (do
      let result ← operation
      let cf ← core.result.Result.Insts.CoreOpsTry.branch result
      match cf with
      | core.ops.control_flow.ControlFlow.Continue value => next value
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          β (core.convert.FromSame fixed.Capacity) residual) = ok returned := by
  obtain ⟨result, operationCall⟩ := operationTotal
  cases result with
  | Err failure =>
    refine ⟨.Err failure, ?_⟩
    simp [operationCall, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok value =>
    obtain ⟨returned, nextCall⟩ := nextTotal value
    exact ⟨returned, by simpa only [operationCall, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch] using nextCall⟩

#print axioms bind_total
#print axioms capacity_total

end Navier.FreeSurfaceGeometrySource.TotalFlow
