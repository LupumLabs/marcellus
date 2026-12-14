import Navier.FreeSurface.Observation

/-! Shared meanings of the actual state-radius and first-event selection calls. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceObservationSource

namespace Navier.FreeSurface.ObservationStateRadius

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

abbrev History := free_surface.observation.History

def Selected (history : History) (choice : Option free_surface.observation.InitialBound)
    (initial : Std.U32) (jumps : Std.U128) : Prop :=
  (choice = some (.BeforeFirstEvent initial) ∧ jumps = history.accumulation.jump_q64) ∨
  (choice = some (.AfterFirstEvent initial) ∧
    history.accumulation.first_jump_q64.val ≤ history.accumulation.jump_q64.val ∧
    jumps.val = history.accumulation.jump_q64.val - history.accumulation.first_jump_q64.val)

structure NumericState (history : History) (initial mismatch root : Std.U32)
    (jumps state : Std.U128) : Prop where
  root_bound : initial.val ^ 2 * 2 ^ 17 + history.accumulation.residual_q80.val ≤ root.val ^ 2 * 2 ^ 17
  state_exact : state.val = root.val +
    ObservationArithmetic.ceilQuotient (history.accumulation.kinematic_q64.val + jumps.val) (2 ^ 32) + mismatch.val

theorem selected_initial_success (history : History)
    (choice : Option free_surface.observation.InitialBound) (initial : Std.U32) (jumps : Std.U128)
    (actual : free_surface.observation.History.selected_initial history choice = ok (.Ok (initial, jumps))) :
    Selected history choice initial jumps := by
  cases choice with
  | none => simp only [free_surface.observation.History.selected_initial] at actual; cases actual
  | some bound =>
    cases bound with
    | BeforeFirstEvent radius =>
      simp only [free_surface.observation.History.selected_initial] at actual
      cases actual
      exact Or.inl ⟨rfl, rfl⟩
    | AfterFirstEvent radius =>
      cases difference : Std.U128.checked_sub history.accumulation.jump_q64
          (core.convert.num.FromU128U64.from history.accumulation.first_jump_q64) with
      | none =>
        simp only [free_surface.observation.History.selected_initial, difference, lift, bind_tc_ok] at actual
        cases actual
      | some value =>
        simp only [free_surface.observation.History.selected_initial, difference, lift, bind_tc_ok] at actual
        cases actual
        have bounds := Std.U128.checked_sub_bv_spec history.accumulation.jump_q64
          (core.convert.num.FromU128U64.from history.accumulation.first_jump_q64)
        simp only [difference, ObservationArithmetic.cast64_128] at bounds
        exact Or.inr ⟨rfl, bounds.1, bounds.2.1⟩

theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : call >>= next = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call <;> simp_all [bind_tc_ok, bind_tc_fail, bind_tc_div]

local macro "unpack_checked " input:ident called:ident rest:ident " from " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $rest⟩ := bind_success _ _ saved
     clear saved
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

private theorem q32 : free_surface.observation.Q32 = ok 4294967296#u128 := by
  unfold free_surface.observation.Q32
  rfl
private theorem shift17 : (1#u128 <<< 17#i32) = ok 131072#u128 := rfl
private theorem shift17_value : (131072#u128).val = 2 ^ 17 := rfl
private theorem q32_value : (4294967296#u128).val = 2 ^ 32 := rfl

theorem state_radius_success (history : History) (initial mismatch root : Std.U32)
    (jumps state : Std.U128)
    (actual : free_surface.observation.History.state_radius history initial jumps mismatch root = ok (.Ok state)) :
    NumericState history initial mismatch root jumps state := by
  simp only [free_surface.observation.History.state_radius, lift, bind_tc_ok] at actual
  unpack_checked initialSquare initialSquareCall rest from actual
  simp only [shift17, bind_tc_ok] at rest
  unpack_checked initialScaled initialScaledCall rest from rest
  unpack_checked needed neededCall rest from rest
  unpack_checked rootSquare rootSquareCall rest from rest
  unpack_checked rootScaled rootScaledCall rest from rest
  have isv := ObservationArithmetic.multiply_success _ _ _ initialSquareCall
  have itv := ObservationArithmetic.multiply_success _ _ _ initialScaledCall
  have nv := ObservationArithmetic.add_success _ _ _ neededCall
  have rsv := ObservationArithmetic.multiply_success _ _ _ rootSquareCall
  have rtv := ObservationArithmetic.multiply_success _ _ _ rootScaledCall
  split at rest
  · cases rest
  · have numericRoot : needed.val ≤ rootScaled.val := by scalar_tac
    unpack_checked defectsNumerator defectsNumeratorCall rest from rest
    simp only [q32, bind_tc_ok] at rest
    unpack_checked defects defectsCall rest from rest
    unpack_checked rootDefects rootDefectsCall rest from rest
    have sv := ObservationArithmetic.add_success _ _ _ rest
    have dnv := ObservationArithmetic.add_success _ _ _ defectsNumeratorCall
    have dv := ObservationArithmetic.ceil_div_value _ _ _ (by decide) defectsCall
    have rdv := ObservationArithmetic.add_success _ _ _ rootDefectsCall
    constructor
    · simpa only [nv, itv, isv, rtv, rsv, ObservationArithmetic.cast32_128, shift17_value, pow_two] using numericRoot
    · simpa only [rdv, dv, dnv, ObservationArithmetic.cast32_128, q32_value] using sv

end Navier.FreeSurface.ObservationStateRadius
