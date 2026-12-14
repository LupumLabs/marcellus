import Navier.FreeSurfaceGeometrySource.BridgeTotal
import Navier.FreeSurfaceGeometrySource.IntervalSimpleTotal
import Navier.FreeSurfaceGeometrySource.Arrays
import Navier.FreeSurfaceGeometrySource.Machine

/-! Typed return of the actual fixed three-mode rate computation. Array
indices and the unguarded i32-to-Q48 multiplication are justified explicitly;
every subsequent arithmetic refusal is transported as a Rust result. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.KernelRateTotal

open free_surface.geometry Arithmetic TotalFlow
open Navier.FreeSurface.PhaseSource (arrayWord)

macro "capacity_leaves" : tactic => `(tactic|
  repeat' first
  | (with_reducible exact ⟨_, rfl⟩)
  | (with_reducible apply bind_total (IntervalTotal.mul_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.add_total _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (IntervalTotal.magnitude_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok, fixed.Enclosure.point])
  | (with_reducible apply bind_total (IntervalTotal.square_total _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok])
  | (with_reducible apply bind_total (FixedTotal.add3_total _ _ _)
     intro result
     cases result <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
       bind_tc_ok]))

theorem mode_total (graph : Graph) (ray : Ray) (mode : Usize) (inside : mode.val < 3) :
    ∃ returned, kernel.mode_rates graph ray mode = ok returned := by
  have waveRead := Arrays.read3 free_surface.response.WAVES mode inside
  have amplitudeRead := Arrays.read3 graph.amplitudes mode inside
  obtain ⟨firstFactor, firstCall, _⟩ := Machine.i32_scaled
    (arrayWord (Arrays.at3 free_surface.response.WAVES ⟨mode.val, inside⟩) 0)
  obtain ⟨secondFactor, secondCall, _⟩ := Machine.i32_scaled
    (arrayWord (Arrays.at3 free_surface.response.WAVES ⟨mode.val, inside⟩) 1)
  simp only [kernel.mode_rates, waveRead, Arrays.read0, Arrays.read1, lift,
    Products.scale_call, firstCall, secondCall, fixed.Enclosure.point,
    amplitudeRead, Arrays.read3_0, Arrays.read3_1, bind_tc_ok]
  capacity_leaves

theorem rates_total (graph : Graph) (ray : Ray) :
    ∃ returned, kernel.rates graph ray = ok returned := by
  simp only [kernel.rates, Arrays.read0, Arrays.read1, bind_tc_ok]
  apply bind_total (mode_total graph ray 0#usize (by decide))
  intro result
  cases result with
  | Err failure =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok first =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply bind_total (mode_total graph ray 1#usize (by decide))
    intro result
    cases result with
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok second =>
      simp only [bind_tc_ok]
      apply bind_total (mode_total graph ray 2#usize (by decide))
      intro result
      cases result with
      | Err failure =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      | Ok third =>
        simp only [bind_tc_ok]
        capacity_leaves

#print axioms mode_total
#print axioms rates_total

end Navier.FreeSurfaceGeometrySource.KernelRateTotal
