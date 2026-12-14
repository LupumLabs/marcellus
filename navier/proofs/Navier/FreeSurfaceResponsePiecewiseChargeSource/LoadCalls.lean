import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldResults

/-! Actual original-word load and height calls, with exact integer scaling.
All operations used below are discharged by the emitted arithmetic proofs. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls

open WordMeaning SharedArithmetic ReconstructionInterface FieldCalls
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

private theorem converted_error_impossible {B : Type} (error : Refusal)
    (context : Context) (output : B) (final : Context)
    (actual : (do
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B
        (core.convert.FromSame Refusal) (.Err error)
      ok (refused,context))=ok (.Ok output,final)) : False := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual

syntax "load_context_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| load_context_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_impossible _ _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

def heightWords (packet : OriginalWords.CellWords) (mode : Fin 3) (phase : Fin 2) : Array U64 3#usize :=
  Array.make 3#usize [entry (entry packet.source mode).height phase,
    entry (entry (entry packet.stages ⟨(0#usize).val,by decide⟩) mode).height phase,
    entry (entry (entry packet.stages ⟨(1#usize).val,by decide⟩) mode).height phase]

theorem height_call (ctx : Context) (packet : OriginalWords.CellWords) (mode phase : Usize)
    (hm : mode.val<3) (hp : phase.val<2) (fractional : U32) :
    kernel.height ctx packet mode phase fractional=
      polynomial.temporal ctx (heightWords packet ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) fractional := by
  unfold kernel.height
  simp! only [entry_call packet.source mode hm,bind_tc_ok,
    entry_call (entry packet.source ⟨mode.val,hm⟩).height phase hp,bind_tc_ok,
    entry_call packet.stages 0#usize (by decide),bind_tc_ok,
    entry_call (entry packet.stages ⟨(0#usize).val,by decide⟩) mode hm,
    entry_call (entry (entry packet.stages ⟨(0#usize).val,by decide⟩) ⟨mode.val,hm⟩).height phase hp,bind_tc_ok,
    entry_call packet.stages 1#usize (by decide),bind_tc_ok,
    entry_call (entry packet.stages ⟨(1#usize).val,by decide⟩) mode hm,
    entry_call (entry (entry packet.stages ⟨(1#usize).val,by decide⟩) ⟨mode.val,hm⟩).height phase hp,bind_tc_ok]
  rfl

theorem height_words_entry (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (node : Fin 3) :
    OriginalWords.wordRational (entry (heightWords packet mode phase) node)=
      ((OriginalWords.cellData packet dual).states node).height mode phase := by
  fin_cases node <;> rfl

theorem height_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2) (fractional : U32) (hF : fractional.val≤256)
    (output : TimeValues) (next : Context)
    (actual : kernel.height ctx packet mode phase fractional=ok (.Ok output,next)) :
    ∀ t,timeRational output t=shapeDenominator fractional*
      scalarPowers (fun node => ((OriginalWords.cellData packet dual).states node).height
        ⟨mode.val,hm⟩ ⟨phase.val,hp⟩) t := by
  rw [height_call ctx packet mode phase hm hp fractional] at actual
  intro t
  have contact := FieldResults.temporal_successful ctx _ fractional hF output next actual t
  simpa only [height_words_entry packet dual] using contact

theorem load_scale_successful (ctx : Context) (initial output : TimeValues) (next : Context)
    (actual : kernel.load_scale ctx initial=ok (.Ok output,next)) :
    ∀ t,timeRational output t=timeRational initial t*FieldReconstruction.shapeFactor := by
  have bodySame : kernel.load_scale_loop.body=polynomial.temporal_scale_loop.body := rfl
  have contact : polynomial.temporal_scale ctx initial=ok (.Ok output,next) := by
    simpa only [kernel.load_scale,kernel.load_scale_loop,bodySame,
      polynomial.temporal_scale,polynomial.temporal_scale_loop] using actual
  exact FieldReconstruction.temporal_scale_successful ArithmeticFacts.verified ReconstructionOperations.verified
    ctx initial output next contact

def endpointWord (packet : OriginalWords.CellWords) (side : Fin 2) (mode component : Fin 3) (phase : Fin 2) : U64 :=
  entry (entry (entry (entry packet.endpoint_load side) mode) component) phase

theorem load_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase component : Usize) (hm : mode.val<3) (hp : phase.val<2) (hc : component.val<3)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.load ctx packet mode phase component fractional=ok (.Ok output,next)) :
    ∀ t,timeRational output t=shapeDenominator fractional*
      affinePowers (fun side => (OriginalWords.cellData packet dual).endpointLoad side
        ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩) t := by
  unfold kernel.load at actual
  simp! only [entry_call packet.endpoint_load 0#usize (by decide),bind_tc_ok,
    entry_call (entry packet.endpoint_load ⟨(0#usize).val,by decide⟩) mode hm,
    entry_call (entry (entry packet.endpoint_load ⟨(0#usize).val,by decide⟩) ⟨mode.val,hm⟩) component hc,
    entry_call (entry (entry (entry packet.endpoint_load ⟨(0#usize).val,by decide⟩) ⟨mode.val,hm⟩) ⟨component.val,hc⟩) phase hp] at actual
  load_context_step a afterA decodedA tail at actual
  have zeroUsize : (0#usize).val=0 := by scalar_tac
  have oneUsize : (1#usize).val=1 := by scalar_tac
  have zeroIndex : (⟨(0#usize).val,by decide⟩ : Fin 2)=(0 : Fin 2) := Fin.ext (by scalar_tac)
  have oneIndex : (⟨(1#usize).val,by decide⟩ : Fin 2)=(1 : Fin 2) := Fin.ext (by scalar_tac)
  have aMeaning : rational a=(2 : ℚ)^fractional.val*OriginalWords.wordRational
      (endpointWord packet 0 ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩) := by
    simpa only [rational,endpointWord,zeroIndex] using
      (ReconstructionOperations.verified.decoded ctx _ fractional hF a afterA decodedA).2
  simp! only [entry_call packet.endpoint_load 1#usize (by decide),bind_tc_ok,
    entry_call (entry packet.endpoint_load ⟨(1#usize).val,by decide⟩) mode hm,
    entry_call (entry (entry packet.endpoint_load ⟨(1#usize).val,by decide⟩) ⟨mode.val,hm⟩) component hc,
    entry_call (entry (entry (entry packet.endpoint_load ⟨(1#usize).val,by decide⟩) ⟨mode.val,hm⟩) ⟨component.val,hc⟩) phase hp] at tail
  load_context_step b afterB decodedB tail at tail
  have bMeaning : rational b=(2 : ℚ)^fractional.val*OriginalWords.wordRational
      (endpointWord packet 1 ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩) := by
    simpa only [rational,endpointWord,oneIndex] using
      (ReconstructionOperations.verified.decoded afterA _ fractional hF b afterB decodedB).2
  rw [row_zero_call,bind_tc_ok] at tail
  load_context_step first afterFirst firstCall tail at tail
  have firstMeaning := scale_rational ArithmeticFacts.verified afterB a first 2#u64 afterFirst firstCall
  rw [index_mut_call timeValueZero 0#usize (by decide),bind_tc_ok,uncurry_apply_pair] at tail
  load_context_step difference afterDifference differenceCall tail at tail
  have differenceMeaning := subtract_rational ArithmeticFacts.verified afterFirst b a difference afterDifference differenceCall
  rw [update_call (timeValueZero.set 0#usize first) 1#usize (by decide) difference,bind_tc_ok,
    entry_call ((timeValueZero.set 0#usize first).set 1#usize difference) 1#usize (by decide),bind_tc_ok] at tail
  simp only [entry_set,↓reduceIte] at tail
  load_context_step second afterSecond secondCall tail at tail
  have secondMeaning := scale_rational ArithmeticFacts.verified afterDifference difference second 2#u64 afterSecond secondCall
  rw [update_call ((timeValueZero.set 0#usize first).set 1#usize difference) 1#usize (by decide) second,bind_tc_ok] at tail
  have contact := load_scale_successful afterSecond _ output next tail
  intro t
  rw [contact t]
  have seedMeaning : timeRational (((timeValueZero.set 0#usize first).set 1#usize difference).set 1#usize second) t=
      2*(2 : ℚ)^fractional.val*affinePowers (fun side => (OriginalWords.cellData packet dual).endpointLoad side
        ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩) t := by
    have firstValue : rational first=2*((2 : ℚ)^fractional.val*OriginalWords.wordRational
        (endpointWord packet 0 ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩)) := by
      rw [firstMeaning,aMeaning]
      norm_num
      ring
    have secondValue : rational second=2*((2 : ℚ)^fractional.val*OriginalWords.wordRational
        (endpointWord packet 1 ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩)-
        (2 : ℚ)^fractional.val*OriginalWords.wordRational
        (endpointWord packet 0 ⟨mode.val,hm⟩ ⟨component.val,hc⟩ ⟨phase.val,hp⟩)) := by
      rw [secondMeaning,differenceMeaning,aMeaning,bMeaning]
      norm_num
      ring
    fin_cases t
    · change rational first=_
      rw [firstValue]
      change _=2*(2 : ℚ)^fractional.val*OriginalWords.wordRational _
      simp only [endpointWord]
      ring
    · change rational second=_
      rw [secondValue]
      change _=2*(2 : ℚ)^fractional.val*(OriginalWords.wordRational _-OriginalWords.wordRational _)
      simp only [endpointWord]
      ring
    · have zero := row_zero_meaning ArithmeticFacts.verified (2 : Fin 3)
      simpa [timeRational,timeInteger,entry_set,zeroUsize,oneUsize,affinePowers] using zero
  rw [seedMeaning]
  unfold shapeDenominator FieldReconstruction.shapeFactor
  rw [pow_succ]
  norm_num
  ring

theorem integer_clone_call {N : Usize} (value : Integer N) :
    free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone value=ok value := by
  have same : free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone value=
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone value := rfl
  rw [same]
  exact Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.clone_spec value

private def SurfaceStep (out : Raw) (input : TimeValues) (t : Usize)
    (flow : ControlFlow (Raw × Usize) Raw) : Prop :=
  match flow with
  | .cont (updated,next) => t.val<3 ∧ next.val=t.val+1 ∧
      ∀ q,tensorRational updated q=if q.1.val=t.val ∧ q.2.val=0 then timeRational input q.1 else tensorRational out q
  | .done result => 3≤t.val ∧ result=out

private theorem surface_body (input : TimeValues) (out : Raw) (t : Usize)
    (flow : ControlFlow (Raw × Usize) Raw)
    (actual : kernel.surface_polynomial_loop.body input out t=ok flow) :
    SurfaceStep out input t flow := by
  unfold kernel.surface_polynomial_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active,entry_call input t ht,bind_tc_ok,integer_clone_call,bind_tc_ok,
      entry_call out t ht,bind_tc_ok,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
      update_call (entry out ⟨t.val,ht⟩) 0#usize (by decide) (entry input ⟨t.val,ht⟩),bind_tc_ok,
      add_one t (by omega),bind_tc_ok] at actual
    cases actual
    refine ⟨ht,by simp only [small_val],?_⟩
    intro q
    rw [tensor_set_cell]
    have zeroVal : (0#usize).val=0 := by scalar_tac
    rw [zeroVal]
    by_cases same : q.1.val=t.val ∧ q.2.val=0
    · rw [if_pos same,if_pos same]
      have timeEq : q.1=⟨t.val,ht⟩ := Fin.ext same.1
      rw [timeEq]
      rfl
    · rw [if_neg same,if_neg same]
  · rw [if_neg active] at actual
    cases actual
    exact ⟨by scalar_tac,rfl⟩

theorem surface_coefficients_successful (input : TimeValues) (output : Raw)
    (actual : kernel.surface_polynomial input=ok output) :
    ∀ q,tensorRational output q=if q.2.val=0 then timeRational input q.1 else 0 := by
  unfold kernel.surface_polynomial kernel.surface_polynomial_loop at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  let inv := fun state : Raw × Usize => state.2.val≤3 ∧
    ∀ q,tensorRational state.1 q=if q.1.val<state.2.val ∧ q.2.val=0 then timeRational input q.1 else tensorRational rawZero q
  let post := fun result : Raw => ∀ q,tensorRational result q=if q.2.val=0 then timeRational input q.1 else 0
  exact LoopFacts.successful (fun (out,t) => kernel.surface_polynomial_loop.body input out t)
    inv (fun state => 3-state.2.val) post
    (by
      rintro ⟨array,index⟩ ⟨array1,index1⟩ ⟨within,meaning⟩ called
      obtain ⟨active,advanced,changed⟩ := surface_body input array index (.cont (array1,index1)) called
      refine ⟨⟨by change index1.val≤3; omega,?_⟩,by change 3-index1.val<3-index.val; omega⟩
      intro q
      change tensorRational array1 q=(if q.1.val< index1.val ∧ q.2.val=0 then _ else _)
      rw [changed q]
      by_cases written : q.1.val=index.val ∧ q.2.val=0
      · rw [if_pos written,if_pos (by omega)]
      · rw [if_neg written,meaning q]
        have sameGuard : (q.1.val< index.val ∧ q.2.val=0)↔q.1.val< index1.val ∧ q.2.val=0 := by omega
        by_cases before : q.1.val< index.val ∧ q.2.val=0
        · rw [if_pos before,if_pos (sameGuard.mp before)]
        · rw [if_neg before,if_neg (fun h => before (sameGuard.mpr h))])
    (by
      rintro ⟨array,index⟩ result ⟨within,meaning⟩ called
      obtain ⟨finished,same⟩ := surface_body input array index (.done result) called
      subst result
      intro q
      have previous := meaning q
      change tensorRational array q=(if q.1.val< index.val ∧ q.2.val=0 then _ else _) at previous
      simpa only [show q.1.val< index.val from by have := q.1.isLt; omega,true_and,
        raw_zero_meaning ArithmeticFacts.verified] using previous)
    (rawZero,0#usize)
    ⟨by change 0≤3; omega,by intro q; change _=(if q.1.val<0 ∧ q.2.val=0 then _ else _); simp only [Nat.not_lt_zero,false_and,if_false]⟩
    output actual

theorem row_affine {N : Usize} (value : Row N) (a b : ℚ)
    (meaning : ∀ q,rowRational value q=if q.val=0 then a else if q.val=1 then b else 0) :
    rowPolynomial value=Polynomial.C a+Polynomial.C b*Polynomial.X := by
  ext n
  by_cases inside : n<10
  · rw [row_coefficient value ⟨n,inside⟩,meaning]
    simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
    split_ifs <;> first | omega | ring
  · rw [row_coefficient_outside value n (by omega)]
    simp [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X,
      show n≠0 by omega,show n≠1 by omega]

theorem surface_polynomial_successful (input : TimeValues) (output : Raw)
    (actual : kernel.surface_polynomial input=ok output) (time : Fin 3) :
    tensorPolynomial output time=Polynomial.C (timeRational input time) := by
  have contact := surface_coefficients_successful input output actual
  have affine := row_affine (entry output time) (timeRational input time) 0 (by
    intro q
    have coefficient := contact (time,q)
    change rowRational (entry output time) q=_ at coefficient
    simpa only [ite_self] using coefficient)
  simpa only [tensorPolynomial,map_zero,zero_mul,add_zero] using affine

private def GoodFlow {S B : Type}
    (flow : ControlFlow S (core.result.Result B Refusal × Context)) : Prop :=
  match flow with
  | .cont _ => True
  | .done (.Ok _,_) => True
  | .done (.Err _,_) => False

private theorem refused_flow_false {S B : Type} (error : Refusal) (context : Context)
    (flow : ControlFlow S (core.result.Result B Refusal × Context)) (good : GoodFlow flow)
    (actual : (do
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B
        (core.convert.FromSame Refusal) (.Err error)
      ok (.done (refused,context)))=ok flow) : False := by
  change ok (.done (.Err error,context))=ok flow at actual
  cases actual
  exact good

syntax "load_flow_step " ident ident ident ident " at " ident " using " ident : tactic
macro_rules
  | `(tactic| load_flow_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident using $good:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (refused_flow_false _ _ _ $good $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

private theorem set_twice {T : Type} {N : Usize} (values : Array T N) (index : Usize) (a b : T) :
    (values.set index a).set index b=values.set index b := by
  apply array_ext
  intro q
  simp only [entry_set]
  split_ifs <;> rfl

private theorem time_set_meaning (out : TimeValues) (t : Usize) (ht : t.val<3)
    (value : Integer 16#usize) (target : Fin 3 → ℚ)
    (meaning : rational value=target ⟨t.val,ht⟩) :
    ∀ q,timeRational (out.set t value) q=if q.val=t.val then target q else timeRational out q := by
  intro q
  change rational (entry (out.set t value) q)=_
  rw [entry_set]
  by_cases same : q.val=t.val
  · rw [if_pos same,if_pos same,meaning]
    have eq : q=⟨t.val,ht⟩ := Fin.ext same
    rw [eq]
  · rw [if_neg same,if_neg same]
    rfl

def vectorCoefficient (x y : TimeValues) (nx ny : I64) (phase : Usize) (transverse : Bool)
    (time : Fin 3) : ℚ :=
  if transverse then -(ny.val : ℚ)*timeRational x time+(nx.val : ℚ)*timeRational y time else
    (if phase=0#usize then -1 else 1)*
      ((nx.val : ℚ)*timeRational x time+(ny.val : ℚ)*timeRational y time)

private def VectorStep (x y : TimeValues) (nx ny : I64) (phase : Usize) (transverse : Bool)
    (out : TimeValues) (t : Usize)
    (flow : ControlFlow (Context × Bool × TimeValues × Usize) (core.result.Result TimeValues Refusal × Context)) : Prop :=
  match flow with
  | .cont (_,flag,updated,next) => flag=transverse ∧ t.val<3 ∧ next.val=t.val+1 ∧
      ∀ q,timeRational updated q=if q.val=t.val then vectorCoefficient x y nx ny phase transverse q else timeRational out q
  | .done result => ∀ output,ArrayOutput result output → 3≤t.val ∧ output=out

private theorem vector_body (x y : TimeValues) (nx ny : I64) (phase : Usize) (transverse : Bool)
    (ctx : Context) (out : TimeValues) (t : Usize)
    (flow : ControlFlow (Context × Bool × TimeValues × Usize) (core.result.Result TimeValues Refusal × Context))
    (actual : kernel.vector_load_terms_loop.body x y nx ny phase ctx transverse out t=ok flow) :
    VectorStep x y nx ny phase transverse out t flow := by
  by_cases good : GoodFlow flow
  · unfold kernel.vector_load_terms_loop.body at actual
    by_cases active : t<3#usize
    · have ht : t.val<3 := by scalar_tac
      rw [if_pos active,entry_call x t ht,bind_tc_ok] at actual
      cases transverse with
      | false =>
        rw [if_neg Bool.false_ne_true] at actual
        load_flow_step a afterA firstCall tail at actual using good
        have aMeaning := signed_scale_rational ArithmeticFacts.verified ctx _ a nx afterA firstCall
        rw [entry_call y t ht,bind_tc_ok] at tail
        load_flow_step b afterB secondCall tail at tail using good
        have bMeaning := signed_scale_rational ArithmeticFacts.verified afterA _ b ny afterB secondCall
        load_flow_step sum afterSum sumCall tail at tail using good
        have sumMeaning := add_rational ArithmeticFacts.verified afterB a b sum afterSum sumCall
        rw [index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair] at tail
        by_cases phaseZero : phase=0#usize
        · rw [if_pos phaseZero] at tail
          dsimp! only at tail
          rw [entry_call (out.set t sum) t ht,bind_tc_ok] at tail
          simp only [entry_set,↓reduceIte] at tail
          simp only [bind_assoc_eq] at tail
          obtain ⟨opposite,oppositeCall,tail⟩ := bind_success _ _ _ tail
          have oppositeMeaning : rational opposite= -rational sum := by
            exact_mod_cast negate_successful sum opposite oppositeCall
          rw [update_call (out.set t sum) t ht opposite,bind_tc_ok,set_twice,
            add_one t (by omega),bind_tc_ok] at tail
          cases tail
          refine ⟨rfl,ht,by simp only [small_val],?_⟩
          apply time_set_meaning out t ht opposite _
          rw [oppositeMeaning,sumMeaning,aMeaning,bMeaning]
          simp only [vectorCoefficient,Bool.false_eq_true,if_false,if_pos phaseZero]
          dsimp only [rational,timeRational,timeInteger]
          ring
        · rw [if_neg phaseZero,bind_tc_ok] at tail
          dsimp! only at tail
          rw [add_one t (by omega),bind_tc_ok] at tail
          cases tail
          refine ⟨rfl,ht,by simp only [small_val],?_⟩
          apply time_set_meaning out t ht sum _
          rw [sumMeaning,aMeaning,bMeaning]
          simp only [vectorCoefficient,Bool.false_eq_true,if_false,if_neg phaseZero]
          dsimp only [rational,timeRational,timeInteger]
          ring
      | true =>
        rw [if_pos rfl] at actual
        obtain ⟨negativeY,negativeCall,tail⟩ := bind_success _ _ _ actual
        have negativeValue : negativeY.val= -ny.val := by
          have checked := IScalar.tryMk_eq IScalarTy.I64 (-ny.val)
          change IScalar.tryMk IScalarTy.I64 (-ny.val)=ok negativeY at negativeCall
          rw [negativeCall] at checked
          exact checked.1
        load_flow_step a afterA firstCall tail at tail using good
        have aMeaning := signed_scale_rational ArithmeticFacts.verified ctx _ a negativeY afterA firstCall
        rw [entry_call y t ht,bind_tc_ok] at tail
        load_flow_step b afterB secondCall tail at tail using good
        have bMeaning := signed_scale_rational ArithmeticFacts.verified afterA _ b nx afterB secondCall
        load_flow_step sum afterSum sumCall tail at tail using good
        have sumMeaning := add_rational ArithmeticFacts.verified afterB a b sum afterSum sumCall
        rw [update_call out t ht sum,bind_tc_ok,add_one t (by omega),bind_tc_ok] at tail
        cases tail
        refine ⟨rfl,ht,by simp only [small_val],?_⟩
        apply time_set_meaning out t ht sum _
        rw [sumMeaning,aMeaning,bMeaning,negativeValue]
        simp only [vectorCoefficient,if_true,Int.cast_neg]
        dsimp only [rational,timeRational,timeInteger]
        ring
    · rw [if_neg active] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
      exact ⟨by scalar_tac,rfl⟩
  · cases flow with
    | cont state => exact False.elim (good trivial)
    | done result =>
      rcases result with ⟨returned,final⟩
      cases returned with
      | Ok output => exact False.elim (good trivial)
      | Err error =>
        rintro output ⟨last,same⟩
        cases same

theorem vector_load_terms_successful (ctx : Context) (x y : TimeValues) (nx ny : I64)
    (phase : Usize) (transverse : Bool) (output : TimeValues) (next : Context)
    (actual : kernel.vector_load_terms ctx x y nx ny phase transverse=ok (.Ok output,next)) :
    ∀ q,timeRational output q=vectorCoefficient x y nx ny phase transverse q := by
  unfold kernel.vector_load_terms kernel.vector_load_terms_loop at actual
  rw [row_zero_call,bind_tc_ok] at actual
  let inv := fun state : Context × Bool × TimeValues × Usize => state.2.1=transverse ∧ state.2.2.2.val≤3 ∧
    ∀ q,timeRational state.2.2.1 q=if q.val<state.2.2.2.val then vectorCoefficient x y nx ny phase transverse q else timeRational timeValueZero q
  let post := fun result : core.result.Result TimeValues Refusal × Context =>
    ∀ out final,result=(.Ok out,final) → ∀ q,timeRational out q=vectorCoefficient x y nx ny phase transverse q
  have checked : post (.Ok output,next) := LoopFacts.successful
    (fun (ctx,flag,out,t) => kernel.vector_load_terms_loop.body x y nx ny phase ctx flag out t)
    inv (fun state => 3-state.2.2.2.val) post
    (by
      rintro ⟨context,flag,array,index⟩ ⟨context1,flag1,array1,index1⟩ ⟨flagEq,within,meaning⟩ called
      change flag=transverse at flagEq
      subst flag
      obtain ⟨flagEq1,active,advanced,changed⟩ := vector_body x y nx ny phase transverse context array index
        (.cont (context1,flag1,array1,index1)) called
      refine ⟨⟨flagEq1,by change index1.val≤3; omega,?_⟩,by change 3-index1.val<3-index.val; omega⟩
      intro q
      change timeRational array1 q=(if q.val< index1.val then _ else _)
      rw [changed q]
      by_cases written : q.val=index.val
      · rw [if_pos written,if_pos (by omega)]
      · rw [if_neg written,meaning q]
        by_cases before : q.val< index.val
        · rw [if_pos before,if_pos (by omega)]
        · rw [if_neg before,if_neg (by omega)])
    (by
      rintro ⟨context,flag,array,index⟩ result ⟨flagEq,within,meaning⟩ called out final same
      subst result
      change flag=transverse at flagEq
      subst flag
      obtain ⟨finished,outEq⟩ := vector_body x y nx ny phase transverse context array index (.done (.Ok out,final)) called out ⟨final,rfl⟩
      subst out
      intro q
      have previous := meaning q
      change timeRational array q=(if q.val< index.val then _ else _) at previous
      simpa only [if_pos (by have := q.isLt; omega : q.val< index.val)] using previous)
    (ctx,transverse,timeValueZero,0#usize)
    ⟨rfl,by change 0≤3; omega,by intro q; change _=(if q.val<0 then _ else _); simp only [Nat.not_lt_zero,if_false]⟩
    (.Ok output,next) actual
  exact checked output next rfl

def waveXWord (mode : Fin 3) : I64 := ![1#i64,0#i64,1#i64] mode
def waveYWord (mode : Fin 3) : I64 := ![0#i64,2#i64,2#i64] mode

theorem wave_x_value (mode : Fin 3) : (waveXWord mode).val=waveX mode := by
  fin_cases mode <;> rfl

theorem wave_y_value (mode : Fin 3) : (waveYWord mode).val=waveY mode := by
  fin_cases mode <;> rfl

private theorem wave_x_call (mode : Fin 3) :
    (do
      let value ← Array.index_usize (entry free_surface.response.WAVES mode) 0#usize
      lift (core.convert.num.FromI64I32.from value))=ok (waveXWord mode) := by
  rw [entry_call (entry free_surface.response.WAVES mode) 0#usize (by decide),bind_tc_ok]
  have zeroIndex : (⟨(0#usize).val,by decide⟩ : Fin 2)=(0 : Fin 2) := Fin.ext (by scalar_tac)
  rw [zeroIndex]
  unfold free_surface.response.WAVES
  fin_cases mode <;> rfl

private theorem wave_y_call (mode : Fin 3) :
    (do
      let value ← Array.index_usize (entry free_surface.response.WAVES mode) 1#usize
      lift (core.convert.num.FromI64I32.from value))=ok (waveYWord mode) := by
  rw [entry_call (entry free_surface.response.WAVES mode) 1#usize (by decide),bind_tc_ok]
  have oneIndex : (⟨(1#usize).val,by decide⟩ : Fin 2)=(1 : Fin 2) := Fin.ext (by scalar_tac)
  rw [oneIndex]
  unfold free_surface.response.WAVES
  fin_cases mode <;> rfl

def vectorEndpoint (cell : CellData) (mode : Fin 3) (phase : Fin 2) (transverse : Bool) (side : Fin 2) : ℚ :=
  if transverse then -(waveY mode : ℚ)*cell.endpointLoad side mode 1 phase+
      (waveX mode : ℚ)*cell.endpointLoad side mode 2 phase else
    (if phase=0 then -1 else 1)*
      ((waveX mode : ℚ)*cell.endpointLoad side mode 1 (otherPhase phase)+
        (waveY mode : ℚ)*cell.endpointLoad side mode 2 (otherPhase phase))

theorem vector_load_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (hm : mode.val<3) (hp : phase.val<2) (transverse : Bool)
    (fractional : U32) (hF : fractional.val≤256) (output : TimeValues) (next : Context)
    (actual : kernel.vector_load ctx packet mode phase transverse fractional=ok (.Ok output,next)) :
    ∀ time,timeRational output time=shapeDenominator fractional*
      affinePowers (vectorEndpoint (OriginalWords.cellData packet dual) ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ transverse) time := by
  unfold kernel.vector_load at actual
  obtain ⟨selected,phaseCall,tail⟩ := bind_success _ _ _ actual
  have phaseMeaning : ∃ inside : selected.val<2,
      (⟨selected.val,inside⟩ : Fin 2)=if transverse then ⟨phase.val,hp⟩ else otherPhase ⟨phase.val,hp⟩ := by
    cases transverse with
    | true =>
      simp only [if_true] at phaseCall
      cases phaseCall
      exact ⟨hp,rfl⟩
    | false =>
      simp only [Bool.false_eq_true,if_false] at phaseCall
      obtain ⟨difference,subtracted,differenceValue,_⟩ := spec_imp_exists
        (Usize.sub_spec (x := 1#usize) (y := phase) (by scalar_tac))
      rw [subtracted] at phaseCall
      cases phaseCall
      have val : selected.val=1-phase.val := by scalar_tac
      refine ⟨by omega,?_⟩
      simp only [Bool.false_eq_true,if_false,otherPhase]
      split_ifs with zero
      · apply Fin.ext
        have phaseVal : phase.val=0 := congrArg Fin.val zero
        change selected.val=1
        omega
      · apply Fin.ext
        have phaseVal : phase.val≠0 := fun h => zero (Fin.ext h)
        change selected.val=0
        omega
  obtain ⟨selectedBound,selectedMeaning⟩ := phaseMeaning
  load_context_step x afterX xCall tail at tail
  have xMeaning := load_successful ctx packet dual mode selected 1#usize hm selectedBound (by decide) fractional hF x afterX xCall
  load_context_step y afterY yCall tail at tail
  have yMeaning := load_successful afterX packet dual mode selected 2#usize hm selectedBound (by decide) fractional hF y afterY yCall
  rw [entry_call free_surface.response.WAVES mode hm,bind_tc_ok] at tail
  have waveXCall := wave_x_call ⟨mode.val,hm⟩
  have waveYCall := wave_y_call ⟨mode.val,hm⟩
  obtain ⟨x32,xRead,xCast⟩ := bind_success _ _ _ waveXCall
  obtain ⟨y32,yRead,yCast⟩ := bind_success _ _ _ waveYCall
  rw [xRead,bind_tc_ok,xCast,bind_tc_ok,yRead,bind_tc_ok,yCast,bind_tc_ok] at tail
  have contact := vector_load_terms_successful afterY x y (waveXWord ⟨mode.val,hm⟩) (waveYWord ⟨mode.val,hm⟩)
    phase transverse output next tail
  have oneComponent : (⟨(1#usize).val,by decide⟩ : Fin 3)=(1 : Fin 3) := Fin.ext (by scalar_tac)
  have twoComponent : (⟨(2#usize).val,by decide⟩ : Fin 3)=(2 : Fin 3) := Fin.ext (by scalar_tac)
  have phaseZero : (phase=0#usize)↔(⟨phase.val,hp⟩ : Fin 2)=0 := by
    constructor
    · intro h
      apply Fin.ext
      change phase.val=0
      scalar_tac
    · intro h
      apply UScalar.eq_of_val_eq
      have value : phase.val=0 := congrArg (fun p : Fin 2 => p.val) h
      scalar_tac
  intro time
  rw [contact time]
  simp only [oneComponent] at xMeaning
  simp only [twoComponent] at yMeaning
  simp only [vectorCoefficient,wave_x_value,wave_y_value,xMeaning,yMeaning,selectedMeaning]
  cases transverse <;> fin_cases time <;>
    norm_num [phaseZero,affinePowers,vectorEndpoint] <;> first | (split_ifs <;> ring) | ring

private theorem q32_call : 1#u64 <<< 32#i32=ok (4294967296#u64) := by rfl

theorem left_node_bound (element : Fin 9) : nodesQ32 element.castSucc≤2^32 := by
  fin_cases element <;> norm_num [nodesQ32]

def oneMinusCoefficient (input : TimeValues) (element : Fin 9) (q : Fin 3 × Fin 10) : ℚ :=
  if q.2.val=0 then timeRational input q.1*((2 : ℚ)^32-(nodesQ32 element.castSucc : ℚ))/(2 : ℚ)^32
  else if q.2.val=1 then -timeRational input q.1*(ChartMoments.widthWord element : ℚ)/(2 : ℚ)^32 else 0

private theorem tensor_set_two_cells (out : Raw) (t : Usize) (ht : t.val<3)
    (a b : Integer 16#usize) (q : Fin 3 × Fin 10) :
    tensorRational (out.set t (((entry out ⟨t.val,ht⟩).set 0#usize a).set 1#usize b)) q=
      if q.1.val=t.val ∧ q.2.val=0 then rational a else
        if q.1.val=t.val ∧ q.2.val=1 then rational b else tensorRational out q := by
  rcases q with ⟨time,space⟩
  rw [tensor_set_row]
  dsimp only
  by_cases sameTime : time.val=t.val
  · rw [if_pos sameTime]
    have timeEq : time=⟨t.val,ht⟩ := Fin.ext sameTime
    subst time
    change rational (entry (((entry out ⟨t.val,ht⟩).set 0#usize a).set 1#usize b) space)=_
    have zero : (0#usize).val=0 := by scalar_tac
    have one : (1#usize).val=1 := by scalar_tac
    simp only [entry_set,zero,one,true_and]
    split_ifs <;> first | omega | rfl
  · rw [if_neg sameTime,if_neg (by tauto),if_neg (by tauto)]

private theorem times_one_minus_r_body (input : TimeValues) (element : Usize) (he : element.val<9)
    (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : kernel.times_one_minus_r_loop.body input element ctx out t=ok flow) :
    WriteStep tensorRational ArrayOutput (fun (j : Fin 3) (q : Fin 3 × Fin 10) => q.1.val=j.val ∧ q.2.val<2)
      (oneMinusCoefficient input ⟨element.val,he⟩) 0 out t flow := by
  by_cases good : GoodFlow flow
  · unfold kernel.times_one_minus_r_loop.body at actual
    by_cases active : t<3#usize
    · have ht : t.val<3 := by scalar_tac
      rw [if_pos active,entry_call input t ht,bind_tc_ok,q32_call,bind_tc_ok] at actual
      load_flow_step base afterBase divideCall tail at actual using good
      have division := (ReconstructionOperations.verified.divide_word ctx _ 4294967296#u64 base afterBase divideCall).2
      have baseMeaning : rational base=timeRational input ⟨t.val,ht⟩/(2 : ℚ)^32 := by
        have cast := congrArg (fun z : ℤ => (z : ℚ)) division
        apply (eq_div_iff (by norm_num : (2 : ℚ)^32≠0)).mpr
        norm_num [rational,timeRational,timeInteger] at cast ⊢
        exact cast
      rw [MomentCalls.nodes_call,bind_tc_ok,
        entry_call MomentCalls.nodes element (by change element.val<10; omega),bind_tc_ok] at tail
      have nodeMeaning : (entry MomentCalls.nodes ⟨element.val,by change element.val<10; omega⟩).val=
          nodesQ32 (⟨element.val,he⟩ : Fin 9).castSucc := MomentCalls.nodes_value _
      have nodeBound : (entry MomentCalls.nodes ⟨element.val,by change element.val<10; omega⟩).val≤(4294967296#u64).val := by
        rw [nodeMeaning]
        exact left_node_bound ⟨element.val,he⟩
      obtain ⟨left,subtracted,leftValue,_⟩ := spec_imp_exists
        (U64.sub_spec (x := 4294967296#u64) (y := entry MomentCalls.nodes ⟨element.val,by change element.val<10; omega⟩)
          (by scalar_tac))
      have leftNat : left.val=2^32-nodesQ32 (⟨element.val,he⟩ : Fin 9).castSucc := by
        rw [←nodeMeaning]
        scalar_tac
      have leftRational : (left.val : ℚ)=(2 : ℚ)^32-(nodesQ32 (⟨element.val,he⟩ : Fin 9).castSucc : ℚ) := by
        rw [leftNat,Nat.cast_sub (left_node_bound ⟨element.val,he⟩)]
        norm_num
      rw [subtracted,bind_tc_ok] at tail
      load_flow_step constant afterConstant constantCall tail at tail using good
      have constantMeaning := scale_rational ArithmeticFacts.verified afterBase base constant left afterConstant constantCall
      rw [entry_call out t ht,bind_tc_ok,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
        index_mut_call (entry out ⟨t.val,ht⟩) 0#usize (by decide),bind_tc_ok,uncurry_apply_pair,
        MomentCalls.width_call element he,bind_tc_ok] at tail
      load_flow_step slope afterSlope slopeCall tail at tail using good
      have slopeMeaning := scale_rational ArithmeticFacts.verified afterConstant base slope (MomentCalls.widthWord ⟨element.val,he⟩) afterSlope slopeCall
      obtain ⟨negativeSlope,negateCall,tail⟩ := bind_success _ _ _ tail
      have negativeMeaning : rational negativeSlope= -rational slope := by
        exact_mod_cast negate_successful slope negativeSlope negateCall
      rw [entry_call (out.set t ((entry out ⟨t.val,ht⟩).set 0#usize constant)) t ht,bind_tc_ok,
        index_mut_call (out.set t ((entry out ⟨t.val,ht⟩).set 0#usize constant)) t ht,bind_tc_ok,uncurry_apply_pair] at tail
      simp only [entry_set,↓reduceIte] at tail
      rw [update_call ((entry out ⟨t.val,ht⟩).set 0#usize constant) 1#usize (by decide) negativeSlope,bind_tc_ok,
        add_one t (by omega),bind_tc_ok,set_twice] at tail
      cases tail
      refine ⟨by omega,by omega,by simp only [small_val],?_⟩
      intro q
      rw [tensor_set_two_cells]
      rcases q with ⟨time,space⟩
      dsimp only
      by_cases sameTime : time.val=t.val
      · have timeEq : time=⟨t.val,ht⟩ := Fin.ext sameTime
        subst time
        by_cases zeroSpace : space.val=0
        · rw [if_pos (by tauto),if_pos (by change t.val=t.val-0 ∧ space.val<2; omega)]
          simp only [oneMinusCoefficient,if_pos zeroSpace]
          rw [constantMeaning,baseMeaning,leftRational]
          ring
        · by_cases oneSpace : space.val=1
          · rw [if_neg (by tauto),if_pos (by tauto),if_pos (by change t.val=t.val-0 ∧ space.val<2; omega)]
            simp only [oneMinusCoefficient,if_neg zeroSpace,if_pos oneSpace]
            rw [negativeMeaning,slopeMeaning,baseMeaning]
            have widthValue : (MomentCalls.widthWord ⟨element.val,he⟩).val=ChartMoments.widthWord ⟨element.val,he⟩ := rfl
            rw [widthValue]
            ring
          · rw [if_neg (by tauto),if_neg (by tauto),if_neg (by change ¬(t.val=t.val-0 ∧ space.val<2); omega)]
      · rw [if_neg (by tauto),if_neg (by tauto),if_neg (by omega)]
    · rw [if_neg active] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
      exact ⟨by scalar_tac,rfl⟩
  · cases flow with
    | cont state => exact False.elim (good trivial)
    | done result =>
      rcases result with ⟨returned,final⟩
      cases returned with
      | Ok output => exact False.elim (good trivial)
      | Err error =>
        rintro output ⟨last,same⟩
        cases same

theorem times_one_minus_r_coefficients_successful (ctx : Context) (input : TimeValues)
    (element : Usize) (he : element.val<9) (output : Raw) (next : Context)
    (actual : kernel.times_one_minus_r ctx input element=ok (.Ok output,next)) :
    ∀ q,tensorRational output q=oneMinusCoefficient input ⟨element.val,he⟩ q := by
  unfold kernel.times_one_minus_r kernel.times_one_minus_r_loop at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  have contact := write_loop_successful tensorRational ArrayOutput
    (fun (j : Fin 3) (q : Fin 3 × Fin 10) => q.1.val=j.val ∧ q.2.val<2)
    (oneMinusCoefficient input ⟨element.val,he⟩) 0
    (fun c a t => kernel.times_one_minus_r_loop.body input element c a t)
    (times_one_minus_r_body input element he) ctx rawZero output 0#usize rfl (.Ok output,next) actual ⟨next,rfl⟩
  intro q
  by_cases selected : q.2.val<2
  · have hit : ∃ j : Fin 3,q.1.val=j.val ∧ q.2.val<2 := ⟨q.1,rfl,selected⟩
    simpa only [if_pos hit] using contact q
  · have absent : ¬∃ j : Fin 3,q.1.val=j.val ∧ q.2.val<2 := by tauto
    simpa only [if_neg absent,raw_zero_meaning ArithmeticFacts.verified,oneMinusCoefficient,
      if_neg (by omega : q.2.val≠0),if_neg (by omega : q.2.val≠1)] using contact q

theorem times_one_minus_r_successful (ctx : Context) (input : TimeValues)
    (element : Usize) (he : element.val<9) (output : Raw) (next : Context)
    (actual : kernel.times_one_minus_r ctx input element=ok (.Ok output,next)) (time : Fin 3) :
    tensorPolynomial output time=
      Polynomial.C (timeRational input time*((2 : ℚ)^32-(nodesQ32 (⟨element.val,he⟩ : Fin 9).castSucc : ℚ))/(2 : ℚ)^32)+
      Polynomial.C (-timeRational input time*(ChartMoments.widthWord ⟨element.val,he⟩ : ℚ)/(2 : ℚ)^32)*Polynomial.X := by
  have contact := times_one_minus_r_coefficients_successful ctx input element he output next actual
  apply row_affine
  intro space
  exact contact (time,space)

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.height_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.height_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.load_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.load_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.load_scale_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.load_scale_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.surface_polynomial_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.surface_polynomial_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.vector_load_terms_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.vector_load_terms_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.vector_load_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.vector_load_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.times_one_minus_r_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.LoadCalls.times_one_minus_r_successful
