import Navier.FreeSurface.Observation
import Navier.FreeSurface.Evolution

/-! Exact finite accounting of the emitted observing owner. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationAccumulation

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev Accumulation := free_surface.observation.Accumulation

private theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (obtain ⟨reply, $called, $rest⟩ := bind_success _ _ $actual
     have has_value : ∃ value, reply = core.result.Result.Ok value := by
       cases reply with
       | Ok value => exact ⟨value, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $rest:ident
     obtain ⟨$input, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $rest:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $rest:ident))

def phaseIncrement (r : free_surface.CellReconstruction) (weight : Std.U32) (i : Fin 2) : ℤ :=
  (Word.wordValue (Evolution.phaseWord r.eta_start i) +
    Word.wordValue (Evolution.phaseWord r.eta_end i)) * weight.val

def heightMagnitude (phase : free_surface.Q44Phase) : ℕ :=
  (Word.wordValue (Evolution.phaseWord phase 0)).natAbs +
    (Word.wordValue (Evolution.phaseWord phase 1)).natAbs

structure RecordMeaning (before after : Accumulation) (r : free_surface.CellReconstruction)
    (charge : free_surface.CellCharge) (weight : Std.U32) (first : Bool) : Prop where
  phase0 : Word.signedValue after.phase0 = Word.signedValue before.phase0 + phaseIncrement r weight 0
  phase1 : Word.signedValue after.phase1 = Word.signedValue before.phase1 + phaseIncrement r weight 1
  canonical0 : Word.Canonical after.phase0
  canonical1 : Word.Canonical after.phase1
  forcing : after.forcing_q80.val = before.forcing_q80.val + charge.forcing_squared.val
  residual : after.residual_q80.val = before.residual_q80.val + charge.residual_squared.val
  kinematic : after.kinematic_q64.val = before.kinematic_q64.val + charge.kinematic.val
  jump : after.jump_q64.val = before.jump_q64.val + charge.jump.val
  first_jump : after.first_jump_q64 = if first then charge.jump else before.first_jump_q64
  height_monotone : before.height_q32.val ≤ after.height_q32.val
  height_start : heightMagnitude r.eta_start ≤ after.height_q32.val * 2 ^ 12
  height_end : heightMagnitude r.eta_end ≤ after.height_q32.val * 2 ^ 12

/-- Every successful accounting step has exact signed phase sums and exact
charge sums. Its height bound encloses both source endpoints, with upward rounding. -/
theorem record_success (before after : Accumulation) (r : free_surface.CellReconstruction)
    (charge : free_surface.CellCharge) (weight : Std.U32) (first : Bool)
    (actual : free_surface.observation.Accumulation.record before r charge weight first = ok (.Ok after)) :
    RecordMeaning before after r charge weight first := by
  have s0 : Array.index_usize r.eta_start.words 0#usize = ok (Evolution.phaseWord r.eta_start 0) :=
    Evolution.phaseWord_read r.eta_start 0#usize (by decide)
  have e0 : Array.index_usize r.eta_end.words 0#usize = ok (Evolution.phaseWord r.eta_end 0) :=
    Evolution.phaseWord_read r.eta_end 0#usize (by decide)
  have s1 : Array.index_usize r.eta_start.words 1#usize = ok (Evolution.phaseWord r.eta_start 1) :=
    Evolution.phaseWord_read r.eta_start 1#usize (by decide)
  have e1 : Array.index_usize r.eta_end.words 1#usize = ok (Evolution.phaseWord r.eta_end 1) :=
    Evolution.phaseWord_read r.eta_end 1#usize (by decide)
  simp only [free_surface.observation.Accumulation.record, s0, bind_tc_ok] at actual
  unpack_checked a0 ac0 rest from actual
  simp only [e0, bind_tc_ok] at rest
  unpack_checked b0 bc0 rest from rest
  simp only [s1, bind_tc_ok] at rest
  unpack_checked a1 ac1 rest from rest
  simp only [e1, bind_tc_ok] at rest
  unpack_checked b1 bc1 rest from rest
  have av0 := ObservationArithmetic.add_word_success _ _ _ _ ac0
  have bv0 := ObservationArithmetic.add_word_success _ _ _ _ bc0
  have av1 := ObservationArithmetic.add_word_success _ _ _ _ ac1
  have bv1 := ObservationArithmetic.add_word_success _ _ _ _ bc1
  obtain ⟨ds0, dc0, dv0, _, _⟩ := Word.decode_exact (Evolution.phaseWord r.eta_start 0)
  obtain ⟨ds1, dc1, dv1, _, _⟩ := Word.decode_exact (Evolution.phaseWord r.eta_start 1)
  obtain ⟨de0, ec0, ev0, _, _⟩ := Word.decode_exact (Evolution.phaseWord r.eta_end 0)
  obtain ⟨de1, ec1, ev1, _, _⟩ := Word.decode_exact (Evolution.phaseWord r.eta_end 1)
  simp only [reference.free_surface.decode, dc0, dc1, bind_tc_ok] at rest
  unpack_checked startHeight shc rest from rest
  simp only [ec0, ec1, bind_tc_ok] at rest
  unpack_checked endHeight ehc rest from rest
  have shv := ObservationArithmetic.add_success _ _ _ shc
  have ehv := ObservationArithmetic.add_success _ _ _ ehc
  have sh : heightMagnitude r.eta_start = startHeight.val := by
    unfold heightMagnitude
    rw [← dv0, ← dv1, Word.signedValue_abs, Word.signedValue_abs]
    exact shv.symm
  have eh : heightMagnitude r.eta_end = endHeight.val := by
    unfold heightMagnitude
    rw [← ev0, ← ev1, Word.signedValue_abs, Word.signedValue_abs]
    exact ehv.symm
  let maximum := if startHeight > endHeight then startHeight else endHeight
  have maximumCall : (if startHeight > endHeight then ok startHeight else ok endHeight) = ok maximum := by
    dsimp only [maximum]
    split <;> rfl
  have maximumBounds : startHeight.val ≤ maximum.val ∧ endHeight.val ≤ maximum.val := by
    dsimp only [maximum]
    split <;> scalar_tac
  have shift : (1#u128 <<< 12#i32) = ok 4096#u128 := by rfl
  simp only [maximumCall, shift, bind_tc_ok] at rest
  unpack_checked ceiling ceilingCall rest from rest
  unpack_checked height heightCall rest from rest
  have heightValue := ObservationArithmetic.narrow_success _ _ heightCall
  have enclosed := (ObservationArithmetic.ceil_div_success maximum 4096#u128 ceiling (by decide) ceilingCall).1
  let bound := if height > before.height_q32 then height else before.height_q32
  have boundCall : (if height > before.height_q32 then ok height else ok before.height_q32) = ok bound := by
    dsimp only [bound]
    split <;> rfl
  have bounds : height.val ≤ bound.val ∧ before.height_q32.val ≤ bound.val := by
    dsimp only [bound]
    split <;> scalar_tac
  simp only [boundCall, lift, bind_tc_ok] at rest
  unpack_checked forcing forcingCall rest from rest
  unpack_checked residual residualCall rest from rest
  unpack_checked kinematic kinematicCall rest from rest
  unpack_checked jump jumpCall rest from rest
  have fv := ObservationArithmetic.add_success _ _ _ forcingCall
  have rv := ObservationArithmetic.add_success _ _ _ residualCall
  have kv := ObservationArithmetic.add_success _ _ _ kinematicCall
  have jv := ObservationArithmetic.add_success _ _ _ jumpCall
  rw [ObservationArithmetic.cast64_128] at kv jv
  have hstart : heightMagnitude r.eta_start ≤ bound.val * 2 ^ 12 := by
    rw [sh]
    change maximum.val ≤ ceiling.val * 4096 at enclosed
    nlinarith [maximumBounds.1, bounds.1]
  have hend : heightMagnitude r.eta_end ≤ bound.val * 2 ^ 12 := by
    rw [eh]
    change maximum.val ≤ ceiling.val * 4096 at enclosed
    nlinarith [maximumBounds.2, bounds.1]
  cases first <;> cases rest
  all_goals refine ⟨?_, ?_, bv0.2, bv1.2, fv, rv, kv, jv, rfl, bounds.2, hstart, hend⟩
  all_goals (simp only [phaseIncrement]; linarith [av0.1, bv0.1, av1.1, bv1.1])

end Navier.FreeSurface.ObservationAccumulation
