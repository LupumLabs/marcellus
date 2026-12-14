import Navier.FreeSurfaceGeometrySource.FixedTotal

/-! Actual pure accounting always returns a typed result, including exhausted
credits, counter capacity, and every explicit cancellation observation. The
native observation adapter is outside these theorems. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.MeterTotal

open free_surface.geometry WP

theorem charge_total (before : Meter) : ∃ returned, Meter.charge before = ok returned := by
  by_cases empty : before.remaining = 0#u32
  · simp [Meter.charge, empty]
  · obtain ⟨remaining, remainingCall, _⟩ := spec_imp_exists
      (U32.sub_spec (x := before.remaining) (y := 1#u32) (by scalar_tac))
    cases batchesCall : U32.checked_add before.statistics.batches 1#u32 with
    | none =>
      simp [Meter.charge, empty, batchesCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from]
    | some batches =>
      simp [Meter.charge, empty, batchesCall, remainingCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch]

theorem observed_total (before : Meter) (cancelled : Bool) :
    ∃ returned, Meter.observed before cancelled = ok returned := by
  cases cancelled with
  | true => exact ⟨_, rfl⟩
  | false =>
    obtain ⟨returned, called⟩ := charge_total before
    exact ⟨returned, by simpa only [Meter.observed, Bool.false_eq_true, ↓reduceIte] using called⟩

theorem phase_total (before : Meter) : ∃ returned, Meter.phase before = ok returned := by
  cases phaseCall : U32.checked_add before.statistics.phase_calls 1#u32 <;>
    simp [Meter.phase, phaseCall, fixed.checked, lift,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      GeometryRefusal.Insts.CoreConvertFromCapacity.from]

theorem point_total (before : Meter) : ∃ returned, Meter.point before = ok returned := by
  obtain ⟨pair, charged⟩ := charge_total before
  rcases pair with ⟨result, next⟩
  cases result with
  | Err failure =>
    simp [Meter.point, charged, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok unitValue =>
    cases unitValue
    cases pointCall : U32.checked_add next.statistics.point_bundles 1#u32 <;>
      simp [Meter.point, charged, pointCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from]

theorem node_total (before : Meter) (cancelled : Bool) :
    ∃ returned, Meter.node before cancelled = ok returned := by
  obtain ⟨pair, observed⟩ := observed_total before cancelled
  rcases pair with ⟨result, next⟩
  cases result with
  | Err failure =>
    simp [Meter.node, observed, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok unitValue =>
    cases unitValue
    cases nodeCall : U32.checked_add next.statistics.nodes 1#u32 <;>
      simp [Meter.node, observed, nodeCall, fixed.checked, lift,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        GeometryRefusal.Insts.CoreConvertFromCapacity.from]

#print axioms charge_total
#print axioms observed_total
#print axioms phase_total
#print axioms point_total
#print axioms node_total

end Navier.FreeSurfaceGeometrySource.MeterTotal
