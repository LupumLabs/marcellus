import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Successful original-word guards. These results refer to the actual native
decoder and admission calls; no caller-supplied positivity certificate is used.
-/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission

open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Emit
abbrev positive_word := free_surface.response.piecewise_flow.charge.kernel.positive_word
abbrev admission := free_surface.response.piecewise_flow.charge.kernel.admission
abbrev parameters := free_surface.response.piecewise_flow.charge.kernel.admission_parameters
abbrev parameters_loop := free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop
abbrev parameters_body := free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop.body
end Emit

theorem positive_word_successful (word : U64)
    (actual : Emit.positive_word word = ok (.Ok ())) :
    Navier.SourceProofs.Word.exponent word < 2047 ∧
      0 < OriginalWords.wordRational word := by
  obtain ⟨returned,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.WordAdmission.parts_spec word)
  cases returned with
  | none =>
    have refusal : free_surface.response.piecewise_flow.charge.arithmetic.parts word =
        ok (.Err .Nonfinite) := by
      rw [ReconstructionOperations.parts_call,called,bind_tc_ok]
      rfl
    simp [Emit.positive_word,
      free_surface.response.piecewise_flow.charge.kernel.positive_word,refusal,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | some part =>
    have decoded : Navier.FreeSurfaceResponseResidualSource.WordAdmission.Decoded word part :=
      meaning.2
    have decoded_call : free_surface.response.piecewise_flow.charge.arithmetic.parts word =
        ok (.Ok (part.mantissa,part.exponent,part.negative)) := by
      rw [ReconstructionOperations.parts_call,called,bind_tc_ok]
      rfl
    unfold Emit.positive_word
      free_surface.response.piecewise_flow.charge.kernel.positive_word at actual
    simp only [decoded_call,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,
      uncurry_apply_pair] at actual
    by_cases zero : part.mantissa = 0#u64
    · simp [zero] at actual
    · simp only [if_neg zero] at actual
      cases negative : part.negative with
      | true => simp [negative] at actual
      | false =>
        have positive : 0 < part.mantissa.val := by scalar_tac
        refine ⟨decoded.finite,?_⟩
        change 0 < Navier.FreeSurfaceResponse.ResidualWords.rationalWord word.val
        rw [← decoded.exact]
        unfold Navier.FreeSurfaceResponseResidualSource.WordAdmission.partsValue
        simp only [negative,Bool.false_eq_true,↓reduceIte]
        exact mul_pos (by exact_mod_cast positive) (by positivity)

/-- Extract the actual original-word guard calls and final chart capacities
from the complete admission body, including all clock and packet visits. -/
theorem admission_calls_successful (ctx : Context) (packet : OriginalWords.CellWords)
    (dual : OriginalWords.DualWords) (fractional integer : U32) (next : Context)
    (actual : Emit.admission ctx packet dual = ok (.Ok (fractional,integer),next)) :
    ∃ initialFractional initialInteger : U32,
      free_surface.response.piecewise_flow.charge.kernel.admission_waves packet = ok (.Ok ()) ∧
      free_surface.response.piecewise_flow.charge.kernel.admission_parameters packet 0#u32 0#u32 =
        ok (.Ok (),initialFractional,initialInteger) ∧
      Emit.positive_word packet.duration = ok (.Ok ()) ∧
      fractional.val ≤ 256 ∧ integer.val ≤ 64 := by
  unfold Emit.admission free_surface.response.piecewise_flow.charge.kernel.admission at actual
  obtain ⟨waves,wavesCall,tail⟩ := bind_success _ _ _ actual
  cases waves with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok token =>
    cases token
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨parameters,f0,i0⟩,parametersCall,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases parameters with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok token =>
      cases token
      simp only [bind_tc_ok] at tail
      obtain ⟨duration,durationCall,tail⟩ := bind_success _ _ _ tail
      cases duration with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
      | Ok token =>
        cases token
        simp only [bind_tc_ok] at tail
        obtain ⟨⟨visited,f1,i1⟩,_visitCall,tail⟩ := bind_success _ _ _ tail
        simp only [uncurry_apply_pair] at tail
        cases visited with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
        | Ok token =>
          cases token
          simp only [bind_tc_ok] at tail
          obtain ⟨start,_startCall,tail⟩ := bind_success _ _ _ tail
          cases start with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
          | Ok start =>
            simp only [bind_tc_ok] at tail
            obtain ⟨clock0,_clock0Call,tail⟩ := bind_success _ _ _ tail
            obtain ⟨stage0,_stage0Call,tail⟩ := bind_success _ _ _ tail
            cases stage0 with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
            | Ok stage0 =>
              simp only [bind_tc_ok] at tail
              obtain ⟨clock1,_clock1Call,tail⟩ := bind_success _ _ _ tail
              obtain ⟨stage1,_stage1Call,tail⟩ := bind_success _ _ _ tail
              cases stage1 with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
              | Ok stage1 =>
                simp only [bind_tc_ok] at tail
                obtain ⟨⟨modes,f2,i2⟩,_modesCall,tail⟩ := bind_success _ _ _ tail
                simp only [uncurry_apply_pair] at tail
                cases modes with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
                | Ok token =>
                  cases token
                  simp only [bind_tc_ok] at tail
                  split at tail
                  · cases tail
                  · rename_i fractionalGuard
                    split at tail
                    · cases tail
                    · rename_i integerGuard
                      have same : (f2,i2) = (fractional,integer) :=
                        core.result.Result.Ok.inj (Prod.mk.inj (Result.ok.inj tail)).1
                      rcases Prod.mk.inj same with ⟨rfl,rfl⟩
                      refine ⟨f0,i0,wavesCall,parametersCall,durationCall,?_,?_⟩
                      · unfold free_surface.response.piecewise_flow.charge.CHARGE_INPUT_FRACTIONAL_BITS at fractionalGuard
                        scalar_tac
                      · unfold free_surface.response.piecewise_flow.charge.CHARGE_INPUT_INTEGER_BITS at integerGuard
                        scalar_tac

private abbrev ParameterState := U32 × U32 × Usize
private abbrev ParameterReturn := core.result.Result Unit Refusal × U32 × U32

private def parameterStep (packet : OriginalWords.CellWords) (index : Usize) :
    ControlFlow ParameterState ParameterReturn → Prop
  | .cont (_,_,next) => ∃ inside : index.val < 6,
      next.val = index.val + 1 ∧
      0 < OriginalWords.wordRational (entry packet.«parameters» ⟨index.val,inside⟩)
  | .done (returned,_,_) => returned = .Ok () → 6 ≤ index.val

private theorem parameters_body_successful (packet : OriginalWords.CellWords)
    (fractional integer : U32) (index : Usize)
    (flow : ControlFlow ParameterState ParameterReturn)
    (actual : Emit.parameters_body packet fractional integer index = ok flow) :
    parameterStep packet index flow := by
  unfold Emit.parameters_body
    free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop.body at actual
  by_cases inside : index < 6#usize
  · simp only [if_pos inside] at actual
    have within : index.val < 6 := by scalar_tac
    rw [entry_call packet.«parameters» index within,bind_tc_ok] at actual
    obtain ⟨positive,positiveCall,tail⟩ := bind_success _ _ _ actual
    cases positive with
    | Err error =>
      have same : flow = .done (.Err error,fractional,integer) := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
      simp [same,parameterStep]
    | Ok token =>
      cases token
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      obtain ⟨⟨visited,f1,i1⟩,_visitCall,tail⟩ := bind_success _ _ _ tail
      simp only [uncurry_apply_pair] at tail
      cases visited with
      | Err error =>
        have same : flow = .done (.Err error,f1,i1) := by
          simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
        simp [same,parameterStep]
      | Ok token =>
        cases token
        simp only [bind_tc_ok] at tail
        have advanced := add_one index (by omega : index.val < 8)
        rw [advanced,bind_tc_ok] at tail
        have same : flow = .cont (f1,i1,small (index.val+1) (by omega)) :=
          (Result.ok.inj tail).symm
        rw [same]
        exact ⟨within,rfl,(positive_word_successful _ positiveCall).2⟩
  · have same : flow = .done (.Ok (),fractional,integer) := by
      simpa only [if_neg inside,Result.ok.injEq] using actual.symm
    rw [same]
    intro _
    scalar_tac

/-- The complete six-parameter loop checks every original parameter word. -/
theorem parameters_successful (packet : OriginalWords.CellWords)
    (fractional integer outFractional outInteger : U32)
    (actual : Emit.parameters packet fractional integer = ok (.Ok (),outFractional,outInteger)) :
    ∀ index : Fin 6, 0 < OriginalWords.wordRational (entry packet.«parameters» index) := by
  let inv := fun state : ParameterState => state.2.2.val ≤ 6 ∧
    ∀ index : Fin 6, index.val < state.2.2.val →
      0 < OriginalWords.wordRational (entry packet.«parameters» index)
  let post := fun returned : ParameterReturn => ∀ f i,
    returned = (.Ok (),f,i) →
      ∀ index : Fin 6, 0 < OriginalWords.wordRational (entry packet.«parameters» index)
  unfold Emit.parameters free_surface.response.piecewise_flow.charge.kernel.admission_parameters
    free_surface.response.piecewise_flow.charge.kernel.admission_parameters_loop at actual
  have checked : post (.Ok (),outFractional,outInteger) := LoopFacts.successful
    (fun (f,i,index) => Emit.parameters_body packet f i index)
    inv (fun state => 6-state.2.2.val) post
    (by
      rintro ⟨f,i,index⟩ ⟨f1,i1,next⟩ ⟨bound,priorValues⟩ called
      obtain ⟨within,advanced,positive⟩ :=
        parameters_body_successful packet f i index (.cont (f1,i1,next)) called
      change index.val ≤ 6 at bound
      change next.val = index.val+1 at advanced
      change ∀ query : Fin 6, query.val < index.val →
        0 < OriginalWords.wordRational (entry packet.«parameters» query) at priorValues
      refine ⟨⟨?_,?_⟩,?_⟩
      · change next.val ≤ 6
        omega
      · intro query before
        change query.val < next.val at before
        by_cases earlier : query.val < index.val
        · exact priorValues query earlier
        · have same : (⟨index.val,within⟩ : Fin 6) = query := Fin.ext (by change index.val = query.val; omega)
          rwa [same] at positive
      · change 6-next.val < 6-index.val
        omega)
    (by
      rintro ⟨f,i,index⟩ returned ⟨bound,priorValues⟩ called f1 i1 same
      subst returned
      change index.val ≤ 6 at bound
      change ∀ query : Fin 6, query.val < index.val →
        0 < OriginalWords.wordRational (entry packet.«parameters» query) at priorValues
      have finished := parameters_body_successful packet f i index (.done (.Ok (),f1,i1)) called
      have lower : 6 ≤ index.val := finished rfl
      intro query
      exact priorValues query (by omega))
    (fractional,integer,0#usize)
    (by
      refine ⟨?_,?_⟩
      · change (0#usize).val ≤ 6
        decide
      · intro index before
        change index.val < 0 at before
        omega)
    (.Ok (),outFractional,outInteger) actual
  exact checked outFractional outInteger rfl

theorem admission_successful (ctx : Context) (packet : OriginalWords.CellWords)
    (dual : OriginalWords.DualWords) (fractional integer : U32) (next : Context)
    (actual : Emit.admission ctx packet dual = ok (.Ok (fractional,integer),next)) :
    fractional.val ≤ 256 ∧ integer.val ≤ 64 ∧
      (∀ index : Fin 6, 0 < (OriginalWords.cellData packet dual).parameters index) ∧
      0 < (OriginalWords.cellData packet dual).duration := by
  obtain ⟨f,i,_waves,parameters,duration,fractionalBound,integerBound⟩ :=
    admission_calls_successful ctx packet dual fractional integer next actual
  refine ⟨fractionalBound,integerBound,?_,?_⟩
  · exact parameters_successful packet 0#u32 0#u32 f i parameters
  · exact (positive_word_successful packet.duration duration).2

end Navier.FreeSurfaceResponsePiecewiseChargeSource.Admission
