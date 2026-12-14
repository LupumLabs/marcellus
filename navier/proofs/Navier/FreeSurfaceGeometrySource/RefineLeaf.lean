import Navier.FreeSurfaceGeometrySource.Push
import Navier.FreeSurfaceGeometrySource.Monotone
import Navier.FreeSurfaceGeometrySource.Outcomes
import Navier.FreeSurfaceGeometrySource.Limits

/-! The actual called post-quality source leaf preserves ordered search and
refuses without manufacturing geometry authority. No source continuation is
replaced by an opaque model. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.RefineLeaf

open free_surface.geometry Arithmetic SearchMeaning State Flow

private theorem stack_length (state : search.Search) : Slice.len (Array.to_slice state.stack) = 25#usize := by
  have value : (Slice.len (Array.to_slice state.stack)).val = 25 := by simp [Array.to_slice]
  scalar_tac

private theorem saved_unchanged {state : search.Search} {established : Bool}
    (recorded : established = true → state.existence = some state.current.interval) :
    (if established then some state.current.interval else state.existence) = state.existence := by
  by_cases bit : established = true
  · simp only [bit, if_true, recorded bit]
  · simp [bit]

theorem push_sound {query : Query} {limits : free_surface.geometry.Limits}
    {state afterSearch : search.Search} {middle : I128} {established : Bool}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (invariant : Invariant query state) (limitsSound : Limits.Sound limits)
    (between : state.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ state.current.interval.upper.val)
    (existence : established = true → Exists query state.current.interval)
    (recorded : established = true → state.existence = some state.current.interval)
    (beforeDepth : state.current.depth < limits.depth)
    (called : (if state.pending >= 25#usize then
        ok (core.result.Result.Err GeometryRefusal.Capacity, state)
      else do
        let depth ← state.current.depth+1#u8
        let stack ← Array.update state.stack state.pending {
          interval := { lower := middle, upper := state.current.interval.upper }
          depth
          existence := established }
        let pending ← state.pending+1#usize
        ok (core.result.Result.Ok none, { state with
          current := { interval := { lower := state.current.interval.lower, upper := middle }, depth, existence := false }
          stack
          pending })) =
      (ok (returned, afterSearch) : Result (core.result.Result (Option Outcome) GeometryRefusal × search.Search))) :
    Outcomes.StepSound query returned afterSearch := by
  by_cases noRoom : state.pending >= 25#usize
  · simp only [if_pos noRoom, Result.ok.injEq, Prod.mk.injEq] at called
    obtain ⟨sameResult, sameState⟩ := called
    cases sameResult
    cases sameState
    exact invariant.certificate
  · rw [if_neg noRoom] at called
    have room : state.pending.val < 25 := by scalar_tac
    obtain ⟨depth, depthCall, tail⟩ := bind_success called
    obtain ⟨stack, stackCall, tail⟩ := bind_success tail
    obtain ⟨pending, pendingCall, tail⟩ := bind_success tail
    simp only [Result.ok.injEq, Prod.mk.injEq] at tail
    obtain ⟨sameResult, sameState⟩ := tail
    cases sameResult
    cases sameState
    have depthData := Limits.depth_successor limitsSound beforeDepth depthCall
    have pendingData := Limits.pending_successor room pendingCall
    have savedSame := saved_unchanged recorded
    have preserved := Push.split invariant between existence room stackCall pendingData.1 depthData.2
      invariant.inspected_bound
    simpa only [Outcomes.StepSound, savedSame] using preserved


theorem refine_sound {query : Query} {limits : free_surface.geometry.Limits}
    {state afterSearch : search.Search} {middle width : I128}
    {point : kernel.Point} {derivative : Interval} {established : Bool}
    {returned : core.result.Result (Option Outcome) GeometryRefusal}
    (invariant : Invariant query state) (limitsSound : Limits.Sound limits)
    (between : state.current.interval.lower.val ≤ middle.val ∧ middle.val ≤ state.current.interval.upper.val)
    (existence : established = true → Exists query state.current.interval)
    (recorded : established = true → state.existence = some state.current.interval)
    (pointInside : Contains point.clearance (Meaning.clearance query.graph query.words (real middle)))
    (derivativeInside : ∀ parameter, In state.current.interval parameter →
      Contains derivative (Meaning.derivative query.graph query.words parameter))
    (called : search.refine query limits { state.current with existence := established }
      (middle, width) point derivative state = ok (returned, afterSearch)) :
    Outcomes.StepSound query returned afterSearch := by
  simp only [search.refine, lift, bind_tc_ok, stack_length] at called
  change (if state.current.depth >= limits.depth then _ else _) = _ at called
  by_cases atDepth : state.current.depth >= limits.depth
  · rw [if_pos atDepth] at called
    obtain ⟨reason, reasonCall, tail⟩ := bind_success called
    simp only [search.unresolved, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at tail
    obtain ⟨sameResult, sameState⟩ := tail
    cases sameResult
    exact Outcomes.unresolved_sound invariant.certificate reason
  · rw [if_neg atDepth] at called
    have beforeDepth : state.current.depth < limits.depth := by scalar_tac
    by_cases atLower : middle = state.current.interval.lower
    · simp only [if_pos atLower, search.unresolved, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at called
      obtain ⟨sameResult, sameState⟩ := called
      cases sameResult
      exact Outcomes.unresolved_sound invariant.certificate .Precision
    · rw [if_neg atLower] at called
      by_cases atUpper : middle = state.current.interval.upper
      · simp only [if_pos atUpper, search.unresolved, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at called
        obtain ⟨sameResult, sameState⟩ := called
        cases sameResult
        exact Outcomes.unresolved_sound invariant.certificate .Precision
      · rw [if_neg atUpper] at called
        by_cases existsBit : established = true
        · rw [if_pos existsBit] at called
          by_cases decreasingBit : derivative.upper < 0#i128
          · rw [if_pos decreasingBit] at called
            have decreasing := Signs.strictly_decreasing derivativeInside (by scalar_tac)
            by_cases positiveBit : point.clearance.lower > 0#i128
            · rw [if_pos positiveBit] at called
              obtain ⟨depth, depthCall, tail⟩ := bind_success called
              simp only [Result.ok.injEq, Prod.mk.injEq] at tail
              obtain ⟨sameResult, sameState⟩ := tail
              cases sameResult
              cases sameState
              have depthData := Limits.depth_successor limitsSound beforeDepth depthCall
              have positiveMiddle := Signs.positive pointInside (by scalar_tac)
              have preserved := Monotone.refine_right invariant between (existence existsBit) decreasing positiveMiddle
                depthData.2 invariant.inspected_bound
              simpa only [Outcomes.StepSound, recorded existsBit] using preserved
            · rw [if_neg positiveBit] at called
              by_cases nonpositiveBit : point.clearance.upper <= 0#i128
              · rw [if_pos nonpositiveBit] at called
                obtain ⟨depth, depthCall, tail⟩ := bind_success called
                simp only [Result.ok.injEq, Prod.mk.injEq] at tail
                obtain ⟨sameResult, sameState⟩ := tail
                cases sameResult
                cases sameState
                have depthData := Limits.depth_successor limitsSound beforeDepth depthCall
                have nonpositiveMiddle := Signs.nonpositive pointInside (by scalar_tac)
                have preserved := Monotone.refine_left invariant between (existence existsBit) decreasing nonpositiveMiddle
                  depthData.2 invariant.inspected_bound
                simpa only [Outcomes.StepSound, recorded existsBit] using preserved
              · rw [if_neg nonpositiveBit] at called
                exact push_sound (established := true) invariant limitsSound between
                  (fun _ => existence existsBit) (fun _ => recorded existsBit) beforeDepth called
          · rw [if_neg decreasingBit] at called
            exact push_sound (established := true) invariant limitsSound between
                  (fun _ => existence existsBit) (fun _ => recorded existsBit) beforeDepth called
        · rw [if_neg existsBit] at called
          exact push_sound (established := false) invariant limitsSound between
            (by simp) (by simp) beforeDepth called


#print axioms push_sound
#print axioms refine_sound

end Navier.FreeSurfaceGeometrySource.RefineLeaf
