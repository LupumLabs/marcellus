import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
import Navier.FreeSurfaceResponseDetailSource.ArrayFacts

/-! Exact signed temporal weights from the actual emitted original-time chart. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Weights

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation
open free_surface.response.residual.arithmetic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input, rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

abbrev Values := Array (Integer 96#usize) 3#usize

def expected (time : kernel.TimeChart) (stages : Usize) : Fin 3 → ℤ :=
  let u : ℤ := natDenote time.denominator
  let t : ℤ := natDenote time.numerator
  fun index => if stages.val = 1 then
    match index.val with | 0 => 2*(u^2-t*u) | 1 => 2*t*u | _ => 0
  else match index.val with
    | 0 => 2*(u^2-4*t*u+3*t^2) | 1 => 9*(t*u-t^2) | _ => 3*t^2-t*u

def Meaning (time : kernel.TimeChart) (stages : Usize) (weights : Values) : Prop :=
  ∀ index : Fin 3, intDenote (entry weights ⟨index.val,index.isLt⟩) = expected time stages index

private theorem entry_three {T : Type} (a b c : T) (index : Fin 3) :
    entry (Array.make 3#usize [a,b,c]) ⟨index.val,index.isLt⟩ =
      match index.val with | 0 => a | 1 => b | _ => c := by
  fin_cases index <;> rfl

theorem admitted_successful (time : kernel.TimeChart) (stages : Usize) (weights : Values)
    (actual : kernel.temporal_weights_admitted time stages = ok (.Ok weights)) : Meaning time stages weights := by
  unfold kernel.temporal_weights_admitted at actual
  extract_checked (multiply 96#usize time.denominator time.denominator) as uu, uuCall at actual
  extract_checked (multiply 96#usize time.numerator time.denominator) as tuNat, tuCall at actual
  extract_checked (multiply 96#usize time.numerator time.numerator) as tt, ttCall at actual
  obtain ⟨u2, u2Call, actual⟩ := bind_success (Integer.signed uu false) _ _ actual
  obtain ⟨tu, tuSignedCall, actual⟩ := bind_success (Integer.signed tuNat false) _ _ actual
  obtain ⟨t2, t2Call, actual⟩ := bind_success (Integer.signed tt false) _ _ actual
  have uuEq := multiply_successful 96#usize _ _ _ uuCall
  have tuEq := multiply_successful 96#usize _ _ _ tuCall
  have ttEq := multiply_successful 96#usize _ _ _ ttCall
  have u2Eq := (signed_successful _ _ _ u2Call).1
  have tuSignedEq := (signed_successful _ _ _ tuSignedCall).1
  have t2Eq := (signed_successful _ _ _ t2Call).1
  simp only [Bool.false_eq_true, ↓reduceIte, uuEq, tuEq, ttEq, Nat.cast_mul] at u2Eq tuSignedEq t2Eq
  by_cases euler : stages = 1#usize
  · rw [if_pos euler] at actual
    extract_checked (Integer.subtract u2 tu) as first, firstCall at actual
    extract_checked (Integer.scale_word first 2#u64) as first2, first2Call at actual
    extract_checked (Integer.scale_word tu 2#u64) as middle2, middle2Call at actual
    cases actual
    have firstEq := signed_subtract_successful _ _ _ firstCall
    have first2Eq := scale_word_successful _ _ _ first2Call
    have middle2Eq := scale_word_successful _ _ _ middle2Call
    intro index
    rw [entry_three]
    fin_cases index <;>
      simp only [
        expected, euler, show (1#usize : Usize).val = 1 from rfl, ↓reduceIte,
        first2Eq, middle2Eq, firstEq, u2Eq, tuSignedEq, zero_value,
        show (2#u64 : U64).val = 2 from rfl, Nat.cast_ofNat]
    all_goals ring
  · rw [if_neg euler] at actual
    extract_checked (Integer.scale_word tu 4#u64) as tu4, tu4Call at actual
    extract_checked (Integer.subtract u2 tu4) as first0, first0Call at actual
    extract_checked (Integer.scale_word t2 3#u64) as tt3, tt3Call at actual
    extract_checked (Integer.add first0 tt3) as first1, first1Call at actual
    extract_checked (Integer.scale_word first1 2#u64) as first, firstCall at actual
    extract_checked (Integer.subtract tu t2) as middle0, middle0Call at actual
    extract_checked (Integer.scale_word middle0 9#u64) as middle, middleCall at actual
    extract_checked (Integer.subtract tt3 tu) as last, lastCall at actual
    cases actual
    have tu4Eq := scale_word_successful _ _ _ tu4Call
    have first0Eq := signed_subtract_successful _ _ _ first0Call
    have tt3Eq := scale_word_successful _ _ _ tt3Call
    have first1Eq := signed_add_successful _ _ _ first1Call
    have firstEq := scale_word_successful _ _ _ firstCall
    have middle0Eq := signed_subtract_successful _ _ _ middle0Call
    have middleEq := scale_word_successful _ _ _ middleCall
    have lastEq := signed_subtract_successful _ _ _ lastCall
    have notEuler : stages.val ≠ 1 := by intro same; apply euler; scalar_tac
    intro index
    rw [entry_three]
    fin_cases index <;>
      simp only [
        expected, if_neg notEuler, firstEq, first1Eq, first0Eq, tu4Eq, tt3Eq,
        middleEq, middle0Eq, lastEq, u2Eq, tuSignedEq, t2Eq,
        show (2#u64 : U64).val = 2 from rfl, show (3#u64 : U64).val = 3 from rfl,
        show (4#u64 : U64).val = 4 from rfl, show (9#u64 : U64).val = 9 from rfl, Nat.cast_ofNat]
    all_goals ring

theorem successful (time : kernel.TimeChart) (stages : Usize) (weights : Values)
    (actual : kernel.temporal_weights time stages = ok (.Ok weights)) :
    (stages.val = 1 ∨ stages.val = 2) ∧ Meaning time stages weights := by
  by_cases euler : stages = 1#usize
  · have value : stages.val = 1 := by scalar_tac
    refine ⟨Or.inl value, admitted_successful time stages weights ?_⟩
    simpa [kernel.temporal_weights, euler] using actual
  · by_cases radau : stages = 2#usize
    · have value : stages.val = 2 := by scalar_tac
      refine ⟨Or.inr value, admitted_successful time stages weights ?_⟩
      simpa [kernel.temporal_weights, euler, radau] using actual
    · simp [kernel.temporal_weights, euler, radau] at actual

end Navier.FreeSurfaceResponseSurfaceObservationSource.Weights
