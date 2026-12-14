import Navier.FreeSurfaceResponseSurfaceNormalSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.FreeSurfaceResponseDetailBoundSource.Context

/-! Consequences of the actual new context validator needed by the endpoint
reconstruction. The original receipt capture supplies ancestry separately. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Context

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseDetailBoundSource.Context
open ResultFacts
open free_surface.response.surface_normal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

local instance : NeZero (2#usize).val := ⟨by decide⟩

theorem temporal_eq_call (left right : free_surface.response.words.TemporalDescriptor) :
    free_surface.response.words.TemporalDescriptor.Insts.CoreCmpPartialEqTemporalDescriptor.eq left right =
      NavierFreeSurfaceResponseDetailBoundSource.free_surface.response.words.TemporalDescriptor.Insts.CoreCmpPartialEqTemporalDescriptor.eq left right := rfl

structure Meaning (words : SurfaceNormalWords) : Prop where
  order_upper : (entry words.row.order 0).val ≤ 8
  stages : words.row.temporal.stages.val = 1 ∨ words.row.temporal.stages.val = 2

theorem successful (words : SurfaceNormalWords) (actual : kernel.valid_context words = ok true) :
    Meaning words := by
  unfold kernel.valid_context at actual
  obtain ⟨_, actual⟩ := guard_success _ _ actual
  obtain ⟨_, actual⟩ := guard_success _ _ actual
  obtain ⟨_, actual⟩ := require_success _ _ actual
  obtain ⟨wave, waveCall, actual⟩ := bind_success _ _ _ actual
  obtain ⟨_, actual⟩ := accept_success _ _ actual
  obtain ⟨_, actual⟩ := require_success _ _ actual
  obtain ⟨_, actual⟩ := accept_success _ _ actual
  rw [entry_call words.row.order 0#usize (by decide), bind_tc_ok] at actual
  obtain ⟨_, actual⟩ := require_success _ _ actual
  obtain ⟨upper, actual⟩ := require_success _ _ actual
  rw [entry_call words.row.order 1#usize (by decide), bind_tc_ok] at actual
  obtain ⟨_, actual⟩ := require_success _ _ actual
  obtain ⟨_, actual⟩ := require_success _ _ actual
  have orderUpper : (entry words.row.order 0).val ≤ 8 := by
    unfold free_surface.response.MAX_VERTICAL at upper
    have indexEq : (⟨(0#usize).val, by decide⟩ : Fin (2#usize).val) = 0 := by decide
    rw [indexEq] at upper
    scalar_tac
  rw [SharedArithmetic.descriptor_call, Navier.FreeSurfaceResponseSource.Capture.descriptor_call,
    bind_tc_ok] at actual
  obtain ⟨first, firstCall, actual⟩ := bind_success _ _ _ actual
  rw [temporal_eq_call] at firstCall
  cases first with
  | true =>
    have same := temporal_eq_successful _ _ firstCall
    refine ⟨orderUpper, Or.inl ?_⟩
    rw [same]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at actual
    rw [SharedArithmetic.descriptor_call, Navier.FreeSurfaceResponseSource.Capture.descriptor_call,
      bind_tc_ok, temporal_eq_call] at actual
    have same := temporal_eq_successful _ _ actual
    refine ⟨orderUpper, Or.inr ?_⟩
    rw [same]
    rfl

end Navier.FreeSurfaceResponseSurfaceNormalSource.Context
