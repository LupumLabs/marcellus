import Navier.FreeSurfaceResponseDetailBoundSource.ReconstructionTerms
import Navier.FreeSurfaceResponseDetailBoundSource.ShapeJets
import Navier.FreeSurfaceResponseDetailBoundSource.Monomials
import Navier.FreeSurfaceResponseDetailBoundSource.Rate
import Navier.FreeSurfaceResponseDetailBoundSource.LoopFacts

/-! The actual reconstruction accumulates signed products before radii are
formed. This module keeps captured discarded words and all rate masks explicit. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseDetailBoundSource

namespace Navier.FreeSurfaceResponseDetailBoundSource.Reconstruction

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open SharedArithmetic ResultFacts ReconstructionTerms
open free_surface.response.observation_bound
open free_surface.response.residual.arithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (8#usize).val := ⟨by decide⟩
private theorem zeroIndex : (0 : Fin (2#usize).val).val = 0 := by decide
private theorem oneIndex : (1 : Fin (2#usize).val).val = 1 := by decide

abbrev Signed := free_surface.response.residual.arithmetic.Integer 160#usize
abbrev State := Signed × Signed × Signed × Signed × Signed × Usize

def body (words : DetailPressureWords) (inputs : kernel.Inputs)
    (monomials : Array (reference.Register 160#usize) 9#usize) : State →
    Result (ControlFlow State (core.result.Result kernel.Jets Capacity)) :=
  fun (a,b,c,d,e,index) => kernel.reconstruct_monomials_loop.body
    words.transfer.source_surviving words.transfer.target_surviving
    words.transfer.discarded_poloidal words.successor inputs monomials
    words.transfer.previous a b c d e index

def Transition (words : DetailPressureWords) (bits : U32) (Z S : ℝ) (i : Fin 8)
    (a b c d e : Signed) : State → Prop := fun (a',b',c',d',e',next) =>
  next.val = i.val + 1 ∧
  (intDenote a' : ℝ) = (intDenote a : ℝ) + slopeTerm words bits Z S i ∧
  (intDenote b' : ℝ) = (intDenote b : ℝ) + thirdTerm words bits Z S i ∧
  (intDenote c' : ℝ) = (intDenote c : ℝ) + lostRateTerm words bits Z S i ∧
  (intDenote d' : ℝ) = (intDenote d : ℝ) + keptRateTerm words bits Z S i ∧
  (intDenote e' : ℝ) = (intDenote e : ℝ) + newRateTerm words bits Z S i

private theorem add_product {R : Usize} (accumulator left : Signed)
    (right : free_surface.response.residual.arithmetic.Integer R) (product output : Signed)
    (multiplied : Integer.multiply 160#usize left right = ok (.Ok product))
    (added : Integer.add accumulator product = ok (.Ok output)) :
    (intDenote output : ℝ) = (intDenote accumulator : ℝ) +
      (intDenote left : ℝ) * (intDenote right : ℝ) := by
  have productValue := signed_multiply_successful 160#usize left right product multiplied
  have outputValue := signed_add_successful accumulator product output added
  exact_mod_cast outputValue.trans (congrArg (fun value => intDenote accumulator + value) productValue)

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

theorem active_successful (words : DetailPressureWords) (inputs : kernel.Inputs)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (bounded : inputs.fractional_bits.val < 256)
    (monomialsMeaning : ShapeJets.MonomialsMeaning monomials Z S)
    (a b c d e : Signed) (index : Usize) (inside : index.val < 8)
    (flow : ControlFlow State (core.result.Result kernel.Jets Capacity))
    (forbidden : ∀ error, flow ≠ .done (.Err error))
    (actual : body words inputs monomials (a,b,c,d,e,index) = ok flow) :
    ∃ next, flow = .cont next ∧ Transition words inputs.fractional_bits Z S
      ⟨index.val,inside⟩ a b c d e next := by
  have active : index < free_surface.response.MAX_VERTICAL := by
    simp only [free_surface.response.MAX_VERTICAL]; scalar_tac
  unfold body kernel.reconstruct_monomials_loop.body at actual
  dsimp! only at actual
  rw [if_pos active] at actual
  extract_flow (kernel.shape_jets index monomials) as shape, shapeCall at actual excluding forbidden
  have shapes := ShapeJets.shape_jets_successful index monomials Z S shape inside monomialsMeaning shapeCall
  erw [entry_call words.transfer.discarded_poloidal index inside, bind_tc_ok] at actual
  extract_flow (free_surface.response.residual.scaled_small
    (entry words.transfer.discarded_poloidal ⟨index.val,inside⟩) inputs.fractional_bits) as coefficient, coefficientCall at actual excluding forbidden
  have coefficientValue := WordMeaning.small_real_mul _ inputs.fractional_bits bounded coefficient coefficientCall
  erw [entry_call shape 0#usize (by decide), bind_tc_ok] at actual
  extract_flow (Integer.multiply 160#usize (entry shape 0) coefficient) as slopeProduct, slopeProductCall at actual excluding forbidden
  extract_flow (Integer.add a slopeProduct) as slopeNext, slopeAddCall at actual excluding forbidden
  have slopeUpdate := add_product a (entry shape 0) coefficient slopeProduct slopeNext slopeProductCall slopeAddCall
  erw [entry_call shape 1#usize (by decide), bind_tc_ok] at actual
  extract_flow (Integer.multiply 160#usize (entry shape 1) coefficient) as thirdProduct, thirdProductCall at actual excluding forbidden
  extract_flow (Integer.add b thirdProduct) as thirdNext, thirdAddCall at actual excluding forbidden
  have thirdUpdate := add_product b (entry shape 1) coefficient thirdProduct thirdNext thirdProductCall thirdAddCall
  extract_flow (kernel.rate_numerator words.transfer.previous index true inputs.fractional_bits) as oldRate, oldRateCall at actual excluding forbidden
  have oldRateValue := Rate.successful words.transfer.previous index inside true inputs.fractional_bits bounded oldRate oldRateCall
  simp only [entry_call words.transfer.source_surviving 0#usize (by decide),
    entry_call words.transfer.target_surviving 0#usize (by decide),
    entry_call words.successor.order 0#usize (by decide), bind_tc_ok] at actual
  split_ifs at actual
  all_goals
    first
    | (extract_flow (Integer.multiply 160#usize (entry shape 0) oldRate) as oldProduct, oldProductCall at actual excluding forbidden
       first
       | (extract_flow (Integer.add d oldProduct) as retainedNext, retainedCall at actual excluding forbidden
          have retainedUpdate := add_product d (entry shape 0) oldRate oldProduct retainedNext oldProductCall retainedCall)
       | (extract_flow (Integer.add c oldProduct) as discardedNext, discardedCall at actual excluding forbidden
          have discardedUpdate := add_product c (entry shape 0) oldRate oldProduct discardedNext oldProductCall discardedCall))
    | skip
  all_goals
    first
    | (extract_flow (kernel.rate_numerator words.successor index false inputs.fractional_bits) as newRate, newRateCall at actual excluding forbidden
       have newRateValue := Rate.successful words.successor index inside false inputs.fractional_bits bounded newRate newRateCall
       extract_flow (Integer.multiply 160#usize (entry shape 0) newRate) as newProduct, newProductCall at actual excluding forbidden
       extract_flow (Integer.add e newProduct) as successorNext, successorCall at actual excluding forbidden
       have successorUpdate := add_product e (entry shape 0) newRate newProduct successorNext newProductCall successorCall)
    | skip
  all_goals
    obtain ⟨nextIndex,advanced,tail⟩ := bind_success (index + 1#usize) _ _ actual
    have advancing := Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
    simp only [advanced,spec_ok] at advancing
    have nextValue : nextIndex.val = index.val + 1 := by scalar_tac
    simp only [Result.ok.injEq] at tail
    refine ⟨_,tail.symm,?_⟩
    simp_all only [Transition,slopeTerm,thirdTerm,lostRateTerm,keptRateTerm,newRateTerm,
      oldRateTerm,UScalar.lt_equiv,entry,zeroIndex,oneIndex,
      show (0#usize : Usize).val = 0 from rfl]
    simp

def Invariant (words : DetailPressureWords) (bits : U32) (Z S : ℝ) : State → Prop :=
  fun (a,b,c,d,e,index) => index.val ≤ 8 ∧
    (intDenote a : ℝ) = partialSum index.val (slopeTerm words bits Z S) ∧
    (intDenote b : ℝ) = partialSum index.val (thirdTerm words bits Z S) ∧
    (intDenote c : ℝ) = partialSum index.val (lostRateTerm words bits Z S) ∧
    (intDenote d : ℝ) = partialSum index.val (keptRateTerm words bits Z S) ∧
    (intDenote e : ℝ) = partialSum index.val (newRateTerm words bits Z S)

theorem transition_invariant (words : DetailPressureWords) (bits : U32) (Z S : ℝ)
    (a b c d e : Signed) (index : Usize) (inside : index.val < 8) (next : State)
    (previous : Invariant words bits Z S (a,b,c,d,e,index))
    (progress : Transition words bits Z S ⟨index.val,inside⟩ a b c d e next) :
    Invariant words bits Z S next ∧ next.2.2.2.2.2.val > index.val := by
  rcases next with ⟨a',b',c',d',e',next⟩
  rcases previous with ⟨_,aValue,bValue,cValue,dValue,eValue⟩
  rcases progress with ⟨nextValue,aNext,bNext,cNext,dNext,eNext⟩
  dsimp only at nextValue aNext bNext cNext dNext eNext ⊢
  refine ⟨⟨by omega,?_,?_,?_,?_,?_⟩,by omega⟩
  · rw [nextValue,partialSum_next _ ⟨index.val,inside⟩,aNext,aValue]
  · rw [nextValue,partialSum_next _ ⟨index.val,inside⟩,bNext,bValue]
  · rw [nextValue,partialSum_next _ ⟨index.val,inside⟩,cNext,cValue]
  · rw [nextValue,partialSum_next _ ⟨index.val,inside⟩,dNext,dValue]
  · rw [nextValue,partialSum_next _ ⟨index.val,inside⟩,eNext,eValue]

theorem reconstruct_monomials_successful (words : DetailPressureWords) (inputs : kernel.Inputs)
    (monomials : Array (reference.Register 160#usize) 9#usize) (Z S : ℝ)
    (bounded : inputs.fractional_bits.val < 256)
    (monomialsMeaning : ShapeJets.MonomialsMeaning monomials Z S) (output : kernel.Jets)
    (actual : kernel.reconstruct_monomials words inputs monomials = ok (.Ok output)) :
    JetsMeaning words inputs.fractional_bits Z S output := by
  let initial : State := (Integer.ZERO 160#usize,Integer.ZERO 160#usize,Integer.ZERO 160#usize,
    Integer.ZERO 160#usize,Integer.ZERO 160#usize,0#usize)
  have initialMeaning : Invariant words inputs.fractional_bits Z S initial := by
    simp only [Invariant,initial,zero_value,Int.cast_zero,
      show (0#usize : Usize).val = 0 from rfl,partialSum_zero]
    decide
  change loop (body words inputs monomials) initial = ok (.Ok output) at actual
  have returned := LoopFacts.successful (body words inputs monomials)
    (Invariant words inputs.fractional_bits Z S) (fun state => 8 - state.2.2.2.2.2.val)
    (fun returned => ∀ value, returned = .Ok value → JetsMeaning words inputs.fractional_bits Z S value)
    (preserves := ?_) (finishes := ?_) initial initialMeaning (.Ok output) actual
  · exact returned output rfl
  · rintro ⟨a,b,c,d,e,index⟩ next valid called
    have inside : index.val < 8 := by
      by_contra inactive
      have guard : ¬index < free_surface.response.MAX_VERTICAL := by
        simp only [free_surface.response.MAX_VERTICAL]; scalar_tac
      simp! only [body,kernel.reconstruct_monomials_loop.body,if_neg guard] at called
      cases called
    obtain ⟨computed,same,progress⟩ := active_successful words inputs monomials Z S bounded
      monomialsMeaning a b c d e index inside (.cont next) (by intro error impossible; cases impossible) called
    have nextSame : next = computed := ControlFlow.cont.inj same
    subst computed
    have invariantNext := transition_invariant words inputs.fractional_bits Z S a b c d e index inside next valid progress
    refine ⟨invariantNext.1,?_⟩
    dsimp only
    have nextBound := invariantNext.1.1
    have nextLater := invariantNext.2
    omega
  · rintro ⟨a,b,c,d,e,index⟩ returned valid called value same
    subst returned
    by_cases inside : index.val < 8
    · obtain ⟨computed,impossible,_⟩ := active_successful words inputs monomials Z S bounded
        monomialsMeaning a b c d e index inside (.done (.Ok value))
        (by intro error impossible; cases impossible) called
      cases impossible
    · have guard : ¬index < free_surface.response.MAX_VERTICAL := by
        simp only [free_surface.response.MAX_VERTICAL]; scalar_tac
      have last : index.val = 8 := by have := valid.1; omega
      have fields : kernel.Jets.mk a b c d e = value := by
        simpa! only [body,kernel.reconstruct_monomials_loop.body,if_neg guard,
          Result.ok.injEq,ControlFlow.done.injEq,core.result.Result.Ok.injEq] using called
      subst value
      rcases valid with ⟨_,aValue,bValue,cValue,dValue,eValue⟩
      constructor
      · simpa only [last,partialSum_eight] using aValue
      · simpa only [last,partialSum_eight] using bValue
      · simpa only [last,partialSum_eight] using cValue
      · simpa only [last,partialSum_eight] using dValue
      · simpa only [last,partialSum_eight] using eValue

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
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
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $actual:ident))

theorem successful (words : DetailPressureWords) (inputs : kernel.Inputs)
    (bounded : inputs.fractional_bits.val < 256) (output : kernel.Jets)
    (actual : kernel.reconstruct words inputs = ok (.Ok output)) :
    JetsMeaning words inputs.fractional_bits
      (natDenote (entry inputs.values 6) : ℝ) (natDenote (entry inputs.values 7) : ℝ) output := by
  unfold kernel.reconstruct at actual
  extract_checked (kernel.monomials inputs) as monomials,monomialsCall at actual
  have native := Monomials.successful inputs monomials monomialsCall
  have meaning : ShapeJets.MonomialsMeaning monomials
      (natDenote (entry inputs.values 6) : ℝ) (natDenote (entry inputs.values 7) : ℝ) := by
    intro p
    exact_mod_cast native p
  exact reconstruct_monomials_successful words inputs monomials _ _ bounded meaning output actual

end
end Navier.FreeSurfaceResponseDetailBoundSource.Reconstruction
