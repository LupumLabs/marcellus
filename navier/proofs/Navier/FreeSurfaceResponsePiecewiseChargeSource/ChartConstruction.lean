import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartMeaning

/-! The complete successful common-chart return, including original parameter
decoding, actual denominator construction and the terminating loop branch. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction

open WordMeaning ChartCalls ChartMeaning ReconstructionInterface
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem finish_meaning (ctx : Context) (packet : OriginalWords.CellWords)
    (fractional : U32) (bounded : fractional.val ≤ 256)
    (parameters1 : Array (Integer 16#usize) 7#usize) (output : kernel.Chart) (next : Context)
    (calls : ChartBuild.FinishCalls ctx packet fractional parameters1 output next)
    (priorValues : ∀ i : Fin 7, i.val < 6 → (intDenote (entry parameters1 i) : ℚ) =
      (2 : ℚ)^fractional.val*packetParameter packet i) :
    Meaning packet fractional output := by
  have durationMeaning := (ReconstructionOperations.verified.decoded ctx packet.duration fractional bounded
    calls.duration calls.c1 calls.durationCall).2
  have oneMeaning := ArithmeticFacts.verified.natural 160#usize calls.c1 1#u64 calls.one calls.c2 calls.oneCall
  change natDenote calls.one = 1 at oneMeaning
  have pMeaning := ReconstructionOperations.verified.shift calls.c2 calls.one
    (UScalar.cast .Usize fractional) calls.p calls.c3 calls.pCall
  have fractionalCast : (UScalar.cast .Usize fractional).val = fractional.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    scalar_tac
  rw [oneMeaning,fractionalCast,one_mul] at pMeaning
  have initialShapeMeaning := ArithmeticFacts.verified.natural 160#usize calls.c3 590587200#u64
    calls.initialShape calls.c4 calls.initialShapeCall
  have shapeMeaning := ReconstructionOperations.verified.shift calls.c4 calls.initialShape
    polynomial.SHAPE_SHIFT calls.shape calls.c5 calls.shapeCall
  rw [initialShapeMeaning,FieldCalls.shape_shift_value] at shapeMeaning
  have firstCommonMeaning := ArithmeticFacts.verified.mul_nat 160#usize calls.c5 calls.p calls.shape
    calls.firstCommon calls.c6 calls.firstCommonCall
  have commonMeaning := ArithmeticFacts.verified.word_nat calls.c6 calls.firstCommon 2#u64
    calls.common calls.c7 calls.commonCall
  rw [firstCommonMeaning,pMeaning,shapeMeaning] at commonMeaning
  have physicalMeaning := monomial_rational_successful calls.c7 _ fractional _ _ _
    calls.physical calls.c8 calls.physicalCall
  have weightMeaning := monomial_rational_successful calls.c8 _ fractional _ _ _
    calls.weight calls.c9 calls.weightCall
  have energyMeaning := monomial_rational_successful calls.c9 _ fractional _ _ _
    calls.energy calls.c10 calls.energyCall
  rw [Factors.powers_values] at physicalMeaning weightMeaning energyMeaning
  have normMeaning := ChartBuild.norm_denominator_successful calls.c10 calls.norm next calls.normCall
  rw [calls.returned]
  refine ⟨rfl,?_,?_,?_,?_,normMeaning,?_,?_⟩
  · intro i
    change (intDenote (entry (parameters1.set 6#usize calls.duration) i) : ℚ) =
      (2 : ℚ)^fractional.val*packetParameter packet i
    rw [entry_set]
    change (intDenote (if i.val = 6 then calls.duration else entry parameters1 i) : ℚ) =
      (2 : ℚ)^fractional.val*packetParameter packet i
    by_cases last : i.val = 6
    · rw [if_pos last]
      have same : i = 6 := Fin.ext last
      rw [same]
      exact durationMeaning
    · rw [if_neg last]
      exact priorValues i (by have := i.isLt; omega)
  · change (natDenote calls.p : ℚ) = (2 : ℚ)^fractional.val
    exact_mod_cast pMeaning
  · change (natDenote calls.common : ℚ) = shapeDenominator fractional
    rw [commonMeaning]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    unfold shapeDenominator
    rw [pow_succ]
    norm_num
    ring
  · convert physicalMeaning using 1
    rfl
  · convert weightMeaning using 1
    rfl
  · convert energyMeaning using 1
    rfl

private abbrev State := Context × Array (Integer 16#usize) 7#usize × Usize
private abbrev Returned := core.result.Result kernel.Chart Refusal × Context

private theorem continuation_successful (ctx : Context) (packet : OriginalWords.CellWords)
    (fractional : U32) (bounded : fractional.val ≤ 256)
    (parameters1 parameters2 : Array (Integer 16#usize) 7#usize) (index nextIndex : Usize)
    (next : Context)
    (actual : kernel.chart_loop.body packet fractional ctx parameters1 index =
      ok (.cont (next,parameters2,nextIndex))) :
    ∃ inside : index.val < 6, nextIndex.val = index.val+1 ∧
      ∀ i : Fin 7, (intDenote (entry parameters2 i) : ℚ) =
        if i.val = index.val then (2 : ℚ)^fractional.val*packetParameter packet ⟨index.val,by omega⟩
        else (intDenote (entry parameters1 i) : ℚ) := by
  unfold kernel.chart_loop.body at actual
  by_cases inside : index < 6#usize
  · simp only [if_pos inside] at actual
    have within : index.val < 6 := by scalar_tac
    rw [entry_call packet.«parameters» index within,bind_tc_ok] at actual
    obtain ⟨⟨decoded,after⟩,decodedCall,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases decoded with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      rw [update_call parameters1 index (by change index.val < 7; omega) value,bind_tc_ok] at tail
      obtain ⟨advanced,advancedCall,tail⟩ := bind_success _ _ _ tail
      have same := Prod.mk.inj (ControlFlow.cont.inj (Result.ok.inj tail))
      have parametersEqual := (Prod.mk.inj same.2).1.symm
      have indexEqual := (Prod.mk.inj same.2).2.symm
      have addition := UScalar.add_equiv index 1#usize
      rw [advancedCall] at addition
      have advancedMeaning : nextIndex.val = index.val+1 := by rw [indexEqual]; simpa using addition.2.1
      refine ⟨within,advancedMeaning,?_⟩
      intro i
      rw [parametersEqual,entry_set]
      split_ifs with selected
      · have decodedMeaning := (ReconstructionOperations.verified.decoded ctx
          (entry packet.«parameters» ⟨index.val,within⟩) fractional bounded value after decodedCall).2
        simpa only [packetParameter,dif_pos within] using decodedMeaning
      · rfl
  · simp only [if_neg inside] at actual
    obtain ⟨⟨decoded,after⟩,_decodedCall,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases decoded with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok value =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      rw [FieldCalls.index_mut_call parameters1 6#usize (by decide),bind_tc_ok] at tail
      simp only [uncurry_apply_pair] at tail
      obtain ⟨⟨one,afterone⟩,_oneCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases one with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok one =>
        simp only [bind_tc_ok] at tail
        simp only [lift,bind_tc_ok] at tail
        obtain ⟨⟨p,afterp⟩,_pCall,tail⟩ := bind_success _ _ _ tail
        simp only [uncurry_apply_pair] at tail
        cases p with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok p =>
          simp only [bind_tc_ok] at tail
          rw [FieldCalls.shape_odd_call,bind_tc_ok] at tail
          obtain ⟨⟨initialShape,afterinitialShape⟩,_initialShapeCall,tail⟩ := bind_success _ _ _ tail
          simp only [uncurry_apply_pair] at tail
          cases initialShape with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
          | Ok initialShape =>
            simp only [bind_tc_ok] at tail
            obtain ⟨⟨shape,aftershape⟩,_shapeCall,tail⟩ := bind_success _ _ _ tail
            simp only [uncurry_apply_pair] at tail
            cases shape with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
            | Ok shape =>
              simp only [bind_tc_ok] at tail
              obtain ⟨⟨firstCommon,afterfirstCommon⟩,_firstCommonCall,tail⟩ := bind_success _ _ _ tail
              simp only [uncurry_apply_pair] at tail
              cases firstCommon with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
              | Ok firstCommon =>
                simp only [bind_tc_ok] at tail
                obtain ⟨⟨common,aftercommon⟩,_commonCall,tail⟩ := bind_success _ _ _ tail
                simp only [uncurry_apply_pair] at tail
                cases common with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                | Ok common =>
                  simp only [bind_tc_ok] at tail
                  obtain ⟨⟨physical,afterphysical⟩,_physicalCall,tail⟩ := bind_success _ _ _ tail
                  simp only [uncurry_apply_pair] at tail
                  cases physical with
                  | Err error =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                  | Ok physical =>
                    simp only [bind_tc_ok] at tail
                    obtain ⟨⟨weight,afterweight⟩,_weightCall,tail⟩ := bind_success _ _ _ tail
                    simp only [uncurry_apply_pair] at tail
                    cases weight with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                    | Ok weight =>
                      simp only [bind_tc_ok] at tail
                      obtain ⟨⟨energy,afterenergy⟩,_energyCall,tail⟩ := bind_success _ _ _ tail
                      simp only [uncurry_apply_pair] at tail
                      cases energy with
                      | Err error =>
                        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                      | Ok energy =>
                        simp only [bind_tc_ok] at tail
                        obtain ⟨⟨norm,afternorm⟩,_normCall,tail⟩ := bind_success _ _ _ tail
                        simp only [uncurry_apply_pair] at tail
                        cases norm with
                        | Err error =>
                          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                        | Ok norm =>
                          simp only [bind_tc_ok] at tail
                          cases tail

theorem chart_successful (ctx : Context) (packet : OriginalWords.CellWords)
    (fractional : U32) (bounded : fractional.val ≤ 256) (output : kernel.Chart) (next : Context)
    (actual : kernel.chart ctx packet fractional = ok (.Ok output,next)) :
    Meaning packet fractional output := by
  let inv := fun state : State => state.2.2.val ≤ 6 ∧
    ∀ i : Fin 7, i.val < state.2.2.val → (intDenote (entry state.2.1 i) : ℚ) =
      (2 : ℚ)^fractional.val*packetParameter packet i
  let post := fun returned : Returned => ∀ result after,
    returned = (.Ok result,after) → Meaning packet fractional result
  unfold kernel.chart kernel.chart_loop at actual
  have checked : post (.Ok output,next) := LoopFacts.successful
    (fun (context,parameters1,index) => kernel.chart_loop.body packet fractional context parameters1 index)
    inv (fun state => 6-state.2.2.val) post
    (by
      rintro ⟨context,parameters1,index⟩ ⟨after,parameters2,nextIndex⟩ ⟨bound,priorValues⟩ called
      obtain ⟨inside,advanced,updated⟩ := continuation_successful context packet fractional bounded
        parameters1 parameters2 index nextIndex after called
      change index.val ≤ 6 at bound
      change nextIndex.val = index.val+1 at advanced
      change ∀ i : Fin 7, i.val < index.val → (intDenote (entry parameters1 i) : ℚ) =
        (2 : ℚ)^fractional.val*packetParameter packet i at priorValues
      refine ⟨⟨?_,?_⟩,?_⟩
      · change nextIndex.val ≤ 6
        omega
      · intro i before
        change i.val < nextIndex.val at before
        change (intDenote (entry parameters2 i) : ℚ) = _
        rw [updated i]
        split_ifs with same
        · have equal : (⟨index.val,by omega⟩ : Fin 7) = i := Fin.ext same.symm
          rw [equal]
        · exact priorValues i (by omega)
      · change 6-nextIndex.val < 6-index.val
        omega)
    (by
      rintro ⟨context,parameters1,index⟩ returned ⟨bound,priorValues⟩ called result after same
      subst returned
      by_cases inside : index < 6#usize
      · unfold kernel.chart_loop.body at called
        simp only [if_pos inside] at called
        have within : index.val < 6 := by scalar_tac
        rw [entry_call packet.«parameters» index within,bind_tc_ok] at called
        obtain ⟨⟨decoded,afterDecode⟩,_decodedCall,tail⟩ := bind_success _ _ _ called
        simp only [uncurry_apply_pair] at tail
        cases decoded with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
          rw [update_call parameters1 index (by change index.val < 7; omega) value,bind_tc_ok] at tail
          obtain ⟨advanced,_advancedCall,tail⟩ := bind_success _ _ _ tail
          cases tail
      · obtain ⟨calls⟩ := ChartBuild.finish_calls_successful context packet fractional parameters1 index inside result after called
        apply finish_meaning context packet fractional bounded parameters1 result after calls
        intro i before
        change index.val ≤ 6 at bound
        change ∀ i : Fin 7, i.val < index.val → (intDenote (entry parameters1 i) : ℚ) =
          (2 : ℚ)^fractional.val*packetParameter packet i at priorValues
        apply priorValues i
        have finished : 6 ≤ index.val := by scalar_tac
        omega)
    _
    (by
      refine ⟨by change 0 ≤ 6; omega,?_⟩
      intro i impossible
      change i.val < 0 at impossible
      omega)
    (.Ok output,next) actual
  exact checked output next rfl

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartConstruction
