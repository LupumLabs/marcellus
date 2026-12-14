import Navier.FreeSurfaceResponseSurfaceNormalSource.PhysicalAssembly
import Navier.FreeSurfaceResponseSurfaceNormalSource.ReconstructionCalls
import Navier.FreeSurfaceResponseSurfaceNormalSource.Context
import Navier.FreeSurfaceResponseSurfaceNormalSource.Rate
import Navier.FreeSurfaceResponseSurfaceNormalSource.Prefix
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurfaceResponseSurfaceNormalSource.CapturedWords

/-! Actual successful original-word endpoint reconstruction, including the
bounded eight-shape loop and the row's own physical-time rate numerator. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceNormalSource

namespace Navier.FreeSurfaceResponseSurfaceNormalSource.Reconstruction

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic ResultFacts
open free_surface.response.surface_normal
open free_surface.response.residual.arithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (3#usize).val := ⟨by decide⟩
local instance : NeZero (8#usize).val := ⟨by decide⟩


def slopeTerm (words : SurfaceNormalWords) (i : Fin 8) : ℝ :=
  OriginalWords.slopeWeight i * decoded (OriginalWords.endpointCoefficients words.row (CapturedWords.right words.side)) i
def thirdTerm (words : SurfaceNormalWords) (i : Fin 8) : ℝ :=
  OriginalWords.thirdWeight i * decoded (OriginalWords.endpointCoefficients words.row (CapturedWords.right words.side)) i
def rateTerm (words : SurfaceNormalWords) (i : Fin 8) : ℝ :=
  OriginalWords.slopeWeight i * ExactComponents.rateNumerator words.row .poloidal i (CapturedWords.right words.side)

def body (words : SurfaceNormalWords) (inputs : kernel.Inputs) (normal height : Signed) :
    State → Result (ControlFlow State (core.result.Result kernel.Jets Capacity)) :=
  fun (a,b,c,index) => kernel.reconstruct_terms_loop.body words inputs normal height a b c index

def Transition (words : SurfaceNormalWords) (inputs : kernel.Inputs) (i : Fin 8)
    (a b c : Signed) : State → Prop := fun (a',b',c',next) =>
  next.val = i.val + 1 ∧
  (intDenote a' : ℝ) = (intDenote a : ℝ) + WordMeaning.scale inputs.fractional_bits * slopeTerm words i ∧
  (intDenote b' : ℝ) = (intDenote b : ℝ) + WordMeaning.scale inputs.fractional_bits * thirdTerm words i ∧
  (intDenote c' : ℝ) = (intDenote c : ℝ) + WordMeaning.scale inputs.fractional_bits * rateTerm words i

local macro "extract_flow " first:term " as " value:ident ", " called:ident " at " actual:ident " excluding " forbidden:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
         exact False.elim ($forbidden error ($actual).symm)
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem active_successful (words : SurfaceNormalWords) (inputs : kernel.Inputs)
    (normal height a b c : Signed) (index : Usize)
    (bound : inputs.fractional_bits.val < 256) (inside : index.val < 8)
    (active : index.val < (entry words.row.order 0).val)
    (stages : words.row.temporal.stages.val = 1 ∨ words.row.temporal.stages.val = 2)
    (flow : ControlFlow State (core.result.Result kernel.Jets Capacity))
    (forbidden : ∀ error, flow ≠ .done (.Err error))
    (actual : body words inputs normal height (a,b,c,index) = ok flow) :
    ∃ next, flow = .cont next ∧ Transition words inputs ⟨index.val, inside⟩ a b c next := by
  let i : Fin 8 := ⟨index.val, inside⟩
  have indexEq : address i = index := UScalar.eq_imp _ _ rfl
  have weightsCall := top_call i
  rw [indexEq] at weightsCall
  unfold body kernel.reconstruct_terms_loop.body at actual
  dsimp only at actual
  erw [entry_call words.row.order 0#usize (by decide), bind_tc_ok,
    if_pos (show index < entry words.row.order 0 by scalar_tac), weightsCall, bind_tc_ok] at actual
  simp only [right_call, bind_tc_ok, endpoint_call words.row index inside _ stages] at actual
  extract_flow (free_surface.response.residual.scaled_small
    (entry (OriginalWords.endpointCoefficients words.row (CapturedWords.right words.side)) i) inputs.fractional_bits)
    as small, smallCall at actual excluding forbidden
  extract_flow (Integer.widen 160#usize small) as coefficient, coefficientCall at actual excluding forbidden
  have coefficientValue := widened _ _ bound small coefficient smallCall coefficientCall
  extract_flow (Integer.scale_word coefficient (slopeWord i)) as slopeProduct, slopeProductCall at actual excluding forbidden
  extract_flow (Integer.add a slopeProduct) as slopeNext, slopeNextCall at actual excluding forbidden
  extract_flow (Integer.scale_word coefficient (thirdWord i)) as thirdProduct, thirdProductCall at actual excluding forbidden
  extract_flow (Integer.add b thirdProduct) as thirdNext, thirdNextCall at actual excluding forbidden
  extract_flow (kernel.rate_numerator words.row index (CapturedWords.right words.side) inputs.fractional_bits)
    as rate, rateCall at actual excluding forbidden
  extract_flow (Integer.widen 160#usize rate) as rateWide, rateWideCall at actual excluding forbidden
  extract_flow (Integer.scale_word rateWide (slopeWord i)) as rateProduct, rateProductCall at actual excluding forbidden
  extract_flow (Integer.add c rateProduct) as rateNext, rateNextCall at actual excluding forbidden
  obtain ⟨next, nextCall, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
  rw [nextCall, bind_tc_ok] at actual
  refine ⟨(slopeNext, thirdNext, rateNext, next), (Result.ok.inj actual).symm, ?_⟩
  have slopeProductEq := scale_word_successful _ _ _ slopeProductCall
  have slopeNextEq := signed_add_successful _ _ _ slopeNextCall
  have thirdProductEq := scale_word_successful _ _ _ thirdProductCall
  have thirdNextEq := signed_add_successful _ _ _ thirdNextCall
  have rateValue := Rate.successful words.row index inside (CapturedWords.right words.side)
    inputs.fractional_bits bound rate rateCall
  change (intDenote rate : ℝ) = WordMeaning.scale inputs.fractional_bits *
    ExactComponents.rateNumerator words.row .poloidal i (CapturedWords.right words.side) at rateValue
  have rateWideEq := signed_widen_successful 160#usize _ _ rateWideCall
  have rateProductEq := scale_word_successful _ _ _ rateProductCall
  have rateNextEq := signed_add_successful _ _ _ rateNextCall
  refine ⟨by scalar_tac, ?_, ?_, ?_⟩
  · rw [slopeNextEq, slopeProductEq]
    push_cast
    rw [coefficientValue, slope_word]
    unfold slopeTerm decoded
    ring
  · rw [thirdNextEq, thirdProductEq]
    push_cast
    rw [coefficientValue, third_word]
    unfold thirdTerm decoded
    ring
  · rw [rateNextEq, rateProductEq, rateWideEq]
    push_cast
    rw [rateValue, slope_word]
    unfold rateTerm
    ring

def Invariant (words : SurfaceNormalWords) (inputs : kernel.Inputs) : State → Prop :=
  fun (a,b,c,index) => index.val ≤ (entry words.row.order 0).val ∧
    (intDenote a : ℝ) = WordMeaning.scale inputs.fractional_bits * Prefix.sum (slopeTerm words) index.val ∧
    (intDenote b : ℝ) = WordMeaning.scale inputs.fractional_bits * Prefix.sum (thirdTerm words) index.val ∧
    (intDenote c : ℝ) = WordMeaning.scale inputs.fractional_bits * Prefix.sum (rateTerm words) index.val

private theorem prefix_outputs (words : SurfaceNormalWords) :
    Prefix.sum (slopeTerm words) (entry words.row.order 0).val = OriginalWords.slope words.row (CapturedWords.right words.side) ∧
    Prefix.sum (thirdTerm words) (entry words.row.order 0).val = OriginalWords.third words.row (CapturedWords.right words.side) ∧
    Prefix.sum (rateTerm words) (entry words.row.order 0).val = OriginalWords.rateSlopeNumerator words.row (CapturedWords.right words.side) := by
  simp [Prefix.sum, slopeTerm, thirdTerm, rateTerm, OriginalWords.slope, OriginalWords.third,
    OriginalWords.rateSlopeNumerator, OriginalWords.value, OriginalWords.active, OriginalWords.rateNumerator, mul_ite]

theorem terms_successful (words : SurfaceNormalWords) (inputs : kernel.Inputs) (phase : Fin 2)
    (normal height : Signed) (jets : kernel.Jets)
    (bound : inputs.fractional_bits.val < 256) (context : Context.Meaning words)
    (normalValue : (intDenote normal : ℝ) = WordMeaning.scale inputs.fractional_bits *
      OriginalWords.normal words.row phase (CapturedWords.right words.side))
    (heightValue : (intDenote height : ℝ) = WordMeaning.scale inputs.fractional_bits *
      OriginalWords.height words.row (CapturedWords.right words.side))
    (actual : kernel.reconstruct_terms words inputs normal height = ok (.Ok jets)) :
    PhysicalAssembly.JetsMeaning words inputs phase (CapturedWords.right words.side) jets := by
  unfold kernel.reconstruct_terms kernel.reconstruct_terms_loop at actual
  refine LoopFacts.successful (body := body words inputs normal height)
    (invariant := Invariant words inputs)
    (measure := fun state : State => (entry words.row.order 0).val - state.2.2.2.val)
    (post := fun returned : core.result.Result kernel.Jets Capacity => match returned with
      | .Err _ => True
      | .Ok output => PhysicalAssembly.JetsMeaning words inputs phase (CapturedWords.right words.side) output)
    (preserves := ?_) (finishes := ?_)
    (state := (Integer.ZERO 160#usize, Integer.ZERO 160#usize, Integer.ZERO 160#usize, 0#usize))
    (valid := by simp [Invariant, zero_value, Prefix.zero]) (output := .Ok jets) (actual := actual)
  · rintro ⟨a,b,c,index⟩ ⟨a',b',c',next⟩ ⟨within, aEq, bEq, cEq⟩ called
    by_cases active : index.val < (entry words.row.order 0).val
    · obtain ⟨nextState, same, advance, aUpdate, bUpdate, cUpdate⟩ := active_successful words inputs
        normal height a b c index bound (by have := context.order_upper; omega) active context.stages
        (.cont (a',b',c',next)) (by intro error; simp) called
      cases same
      change next.val = index.val + 1 at advance
      change Invariant words inputs (a',b',c',next) ∧
        (entry words.row.order 0).val - next.val < (entry words.row.order 0).val - index.val
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · rw [aUpdate, aEq, advance, Prefix.step _ _ (by have := context.order_upper; omega)]
        ring
      · rw [bUpdate, bEq, advance, Prefix.step _ _ (by have := context.order_upper; omega)]
        ring
      · rw [cUpdate, cEq, advance, Prefix.step _ _ (by have := context.order_upper; omega)]
        ring
    · unfold body kernel.reconstruct_terms_loop.body at called
      dsimp only at called
      erw [entry_call words.row.order 0#usize (by decide), bind_tc_ok,
        if_neg (show ¬index < entry words.row.order 0 by scalar_tac)] at called
      cases called
  · rintro ⟨a,b,c,index⟩ returned ⟨within, aEq, bEq, cEq⟩ called
    cases returned with
    | Err error => trivial
    | Ok output =>
      by_cases active : index.val < (entry words.row.order 0).val
      · obtain ⟨next, impossible, _⟩ := active_successful words inputs normal height a b c index bound
          (by have := context.order_upper; omega) active context.stages (.done (.Ok output))
          (by intro error; simp) called
        cases impossible
      · have last : index.val = (entry words.row.order 0).val := by omega
        unfold body kernel.reconstruct_terms_loop.body at called
        dsimp only at called
        erw [entry_call words.row.order 0#usize (by decide), bind_tc_ok,
          if_neg (show ¬index < entry words.row.order 0 by scalar_tac)] at called
        cases called
        obtain ⟨slopeEq, thirdEq, rateEq⟩ := prefix_outputs words
        exact ⟨normalValue, heightValue, by simpa only [last, slopeEq] using aEq,
          by simpa only [last, thirdEq] using bEq, by simpa only [last, rateEq] using cEq⟩

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error => simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem successful (words : SurfaceNormalWords) (inputs : kernel.Inputs) (phase : Fin 2)
    (phaseMatch : words.phase.val = phase.val) (admitted : Admission.InputsMeaning words inputs)
    (jets : kernel.Jets) (actual : kernel.reconstruct words inputs = ok (.Ok jets)) :
    PhysicalAssembly.JetsMeaning words inputs phase (CapturedWords.right words.side) jets := by
  have context := Context.successful words admitted.context
  unfold kernel.reconstruct at actual
  rw [selected_normal words phase phaseMatch, bind_tc_ok] at actual
  extract_checked (free_surface.response.residual.scaled_small
    (OriginalWords.endpointNormalWord words.row phase (CapturedWords.right words.side)) inputs.fractional_bits)
    as normalSmall, normalSmallCall at actual
  extract_checked (Integer.widen 160#usize normalSmall) as normal, normalCall at actual
  rw [selected_height words context.stages, bind_tc_ok] at actual
  extract_checked (free_surface.response.residual.scaled_small
    (OriginalWords.endpointHeightWord words.row (CapturedWords.right words.side)) inputs.fractional_bits)
    as heightSmall, heightSmallCall at actual
  extract_checked (Integer.widen 160#usize heightSmall) as height, heightCall at actual
  exact terms_successful words inputs phase normal height jets admitted.bound context
    (widened _ _ admitted.bound normalSmall normal normalSmallCall normalCall)
    (widened _ _ admitted.bound heightSmall height heightSmallCall heightCall) actual

end
end Navier.FreeSurfaceResponseSurfaceNormalSource.Reconstruction
