import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldCalls

/-! Original-word temporal interpolation and T9 field reconstruction from the
actual emitted calls. Stages are values at 0, 1/3, 1, never power coefficients. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction

open WordMeaning SharedArithmetic ReconstructionInterface FieldCalls
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

def temporalTerm (value : Integer 16#usize) (node time query : Fin 3) : ℚ :=
  if query=time then rational value*(temporalTable node time : ℚ) else 0

theorem temporal_terms_body (ops : Semantics) (value : Integer 16#usize)
    (node : Usize) (hn : node.val < 3) (ctx : Context) (out : TimeValues) (t : Usize)
    (flow : ControlFlow (Context × TimeValues × Usize)
      (core.result.Result Unit Refusal × Context × TimeValues))
    (actual : polynomial.temporal_terms_loop.body value node ctx out t=ok flow) :
    AddStep timeRational MutationOutput (temporalTerm value ⟨node.val,hn⟩) 0 out t flow := by
  unfold polynomial.temporal_terms_loop.body at actual
  by_cases active : t < 3#usize
  · have ht : t.val < 3 := by scalar_tac
    rw [if_pos active,entry_call polynomial.TEMPORAL node hn,bind_tc_ok,
      entry_call (entry polynomial.TEMPORAL ⟨node.val,hn⟩) t ht,bind_tc_ok] at actual
    cases scaled : arithmetic.Context.signed_scale ctx value (temporalWord ⟨node.val,hn⟩ ⟨t.val,ht⟩) with
    | fail error =>
      simp only [temporalWord] at scaled
      simp only [scaled,bind_tc_fail] at actual
      cases actual
    | div =>
      simp only [temporalWord] at scaled
      simp only [scaled,bind_tc_div] at actual
      cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [temporalWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok term =>
        have termMeaning := signed_scale_rational ops ctx value term _ ctx1 scaled
        rw [temporal_word] at termMeaning
        simp only [temporalWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        rw [entry_call out t ht,bind_tc_ok] at actual
        cases added : arithmetic.Context.add ctx1 (entry out ⟨t.val,ht⟩) term with
        | fail error => simp [added] at actual
        | div => simp [added] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [added,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            rintro output ⟨final,same⟩
            cases same
          | Ok value1 =>
            have valueMeaning := add_rational ops ctx1 _ _ value1 ctx2 added
            rw [termMeaning] at valueMeaning
            simp only [added,bind_tc_ok,uncurry_apply_pair] at actual
            rw [update_call out t ht value1,bind_tc_ok] at actual
            obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val=t.val+1 := by scalar_tac
            rw [advanced,bind_tc_ok] at actual
            cases actual
            refine ⟨by omega,by omega,nextVal,?_⟩
            intro q
            change rational (entry (out.set t value1) q)=timeRational out q+
              temporalTerm value ⟨node.val,hn⟩ ⟨t.val-0,by omega⟩ q
            rw [entry_set]
            by_cases same : q.val=t.val
            · have sameIndex : q=⟨t.val,ht⟩ := Fin.ext same
              subst q
              simpa [temporalTerm,timeRational,timeInteger] using valueMeaning
            · have ne : q≠⟨t.val-0,by omega⟩ := by
                intro h
                apply same
                simpa only [Nat.sub_zero] using congrArg Fin.val h
              simp only [if_neg same,temporalTerm,if_neg ne,add_zero]
              rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem temporal_terms_successful (ops : Semantics) (ctx : Context) (initial out : TimeValues)
    (value : Integer 16#usize) (node : Usize) (hn : node.val < 3) (next : Context)
    (actual : polynomial.temporal_terms ctx initial value node=ok (.Ok (),next,out)) :
    ∀ t,timeRational out t=timeRational initial t+rational value*(temporalTable ⟨node.val,hn⟩ t : ℚ) := by
  have meaning := add_loop_successful timeRational MutationOutput (temporalTerm value ⟨node.val,hn⟩) 0
    (fun c a t => polynomial.temporal_terms_loop.body value node c a t)
    (fun c a t flow called => temporal_terms_body ops value node hn c a t flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro t
  simpa [temporalTerm] using meaning t

theorem temporal_node_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (initial out : TimeValues) (word : U64) (node : Usize) (hn : node.val < 3)
    (fractional : U32) (hF : fractional.val ≤ 256) (next : Context)
    (actual : polynomial.temporal_node ctx initial word node fractional=ok (.Ok (),next,out)) :
    ∀ t,timeRational out t=timeRational initial t+
      (2 : ℚ)^fractional.val*OriginalWords.wordRational word*(temporalTable ⟨node.val,hn⟩ t : ℚ) := by
  unfold polynomial.temporal_node at actual
  obtain ⟨⟨returned,middle⟩,decoded,remaining⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at remaining
  cases returned with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at remaining
    cases remaining
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at remaining
    have decodedMeaning := (operations.decoded ctx word fractional hF value middle decoded).2
    have meaning := temporal_terms_successful ops middle initial out value node hn next remaining
    intro t
    simpa only [decodedMeaning] using meaning t

def nodeTerm (words : Array U64 3#usize) (fractional : U32) (node time : Fin 3) : ℚ :=
  (2 : ℚ)^fractional.val*OriginalWords.wordRational (entry words node)*(temporalTable node time : ℚ)

theorem temporal_nodes_body (ops : Semantics) (operations : Operations)
    (words : Array U64 3#usize) (fractional : U32) (hF : fractional.val ≤ 256)
    (ctx : Context) (out : TimeValues) (node : Usize)
    (flow : ControlFlow (Context × TimeValues × Usize)
      (core.result.Result TimeValues Refusal × Context))
    (actual : polynomial.temporal_nodes_loop.body words fractional ctx out node=ok flow) :
    AddStep timeRational ArrayOutput (nodeTerm words fractional) 0 out node flow := by
  unfold polynomial.temporal_nodes_loop.body at actual
  by_cases active : node < 3#usize
  · have hn : node.val < 3 := by scalar_tac
    rw [if_pos active,entry_call words node hn,bind_tc_ok] at actual
    cases nodeCall : polynomial.temporal_node ctx out (entry words ⟨node.val,hn⟩) node fractional with
    | fail error => simp only [nodeCall,bind_tc_fail] at actual; cases actual
    | div => simp only [nodeCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,middle,out1⟩
      cases returned with
      | Err error =>
        simp only [nodeCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok resultUnit =>
        cases resultUnit
        have meaning := temporal_node_successful ops operations ctx out out1 _ node hn fractional hF middle nodeCall
        simp only [nodeCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := node) (y := 1#usize) (by scalar_tac))
        have nextVal : next.val=node.val+1 := by scalar_tac
        rw [advanced,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,nextVal,?_⟩
        exact meaning
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem temporal_nodes_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (words : Array U64 3#usize) (fractional : U32) (hF : fractional.val ≤ 256)
    (out : TimeValues) (next : Context)
    (actual : polynomial.temporal_nodes ctx words fractional=ok (.Ok out,next)) :
    ∀ t,timeRational out t=∑ node,nodeTerm words fractional node t := by
  unfold polynomial.temporal_nodes at actual
  rw [row_zero_call,bind_tc_ok] at actual
  have meaning := add_loop_successful timeRational ArrayOutput (nodeTerm words fractional) 0
    (fun c a node => polynomial.temporal_nodes_loop.body words fractional c a node)
    (fun c a node flow called => temporal_nodes_body ops operations words fractional hF c a node flow called)
    ctx timeValueZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  intro t
  simpa only [row_zero_meaning ops,zero_add] using meaning t

def shapeFactor : ℚ := 590587200*(2 : ℚ)^91

theorem temporal_scale_body (ops : Semantics) (operations : Operations)
    (ctx : Context) (out : TimeValues) (t : Usize)
    (flow : ControlFlow (Context × TimeValues × Usize)
      (core.result.Result TimeValues Refusal × Context))
    (actual : polynomial.temporal_scale_loop.body ctx out t=ok flow) :
    WriteStep timeRational ArrayOutput (fun j q : Fin 3 => q.val=j.val)
      (fun q => timeRational out q*shapeFactor) 0 out t flow := by
  unfold polynomial.temporal_scale_loop.body at actual
  by_cases active : t < 3#usize
  · have ht : t.val < 3 := by scalar_tac
    rw [if_pos active,entry_call out t ht,bind_tc_ok,shape_odd_call,bind_tc_ok] at actual
    cases scaled : arithmetic.Context.scale ctx (entry out ⟨t.val,ht⟩) 590587200#u64 with
    | fail error => simp only [scaled,bind_tc_fail] at actual; cases actual
    | div => simp only [scaled,bind_tc_div] at actual; cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok value =>
        have scaleMeaning := scale_rational ops ctx _ value _ ctx1 scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        cases shifted : arithmetic.Context.shift ctx1 value.magnitude polynomial.SHAPE_SHIFT with
        | fail error => simp [shifted] at actual
        | div => simp [shifted] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [shifted,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            rintro output ⟨final,same⟩
            cases same
          | Ok magnitude =>
            have shiftMeaning := operations.shift ctx1 value.magnitude _ magnitude ctx2 shifted
            rw [shape_shift_value] at shiftMeaning
            simp only [shifted,bind_tc_ok,uncurry_apply_pair] at actual
            cases signedCall : free_surface.response.residual.arithmetic.Integer.signed magnitude value.negative with
            | fail error => simp [signedCall] at actual
            | div => simp [signedCall] at actual
            | ok signedValue =>
              have signedMeaning := signed_magnitude_scale ops value magnitude (2^91) signedValue shiftMeaning signedCall
              simp only [signedCall,bind_tc_ok] at actual
              rw [update_call out t ht signedValue,bind_tc_ok] at actual
              obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
                (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
              have nextVal : next.val=t.val+1 := by scalar_tac
              rw [advanced,bind_tc_ok] at actual
              cases actual
              refine ⟨by omega,by omega,nextVal,?_⟩
              intro q
              change rational (entry (out.set t signedValue) q)=_
              rw [entry_set]
              by_cases same : q.val=t.val
              · have sameIndex : q=⟨t.val,ht⟩ := Fin.ext same
                subst q
                rw [if_pos rfl,if_pos (by omega),signedMeaning,scaleMeaning]
                change (timeRational out ⟨t.val,ht⟩*590587200)*(2^91 : ℕ)=_
                simp only [Nat.cast_pow,Nat.cast_ofNat,shapeFactor]
                ring
              · have ne : q.val≠t.val-0 := by omega
                rw [if_neg same,if_neg ne]
                rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem temporal_scale_successful (ops : Semantics) (operations : Operations)
    (ctx : Context) (initial out : TimeValues) (next : Context)
    (actual : polynomial.temporal_scale ctx initial=ok (.Ok out,next)) :
    ∀ q,timeRational out q=timeRational initial q*shapeFactor := by
  let inv := fun state : Context × TimeValues × Usize => state.2.2.val ≤ 3 ∧
    ∀ q,timeRational state.2.1 q=if q.val < state.2.2.val then
      timeRational initial q*shapeFactor else timeRational initial q
  let post := fun result : core.result.Result TimeValues Refusal × Context =>
    ∀ output final,result=(.Ok output,final) →
      ∀ q,timeRational output q=timeRational initial q*shapeFactor
  have checked : post (.Ok out,next) := LoopFacts.successful
    (fun (c,a,t) => polynomial.temporal_scale_loop.body c a t)
    inv (fun state => 3-state.2.2.val) post
    (by
      rintro ⟨context,array,index⟩ ⟨context1,array1,index1⟩ ⟨within,meaning⟩ called
      obtain ⟨active,lower,advanced,changed⟩ := temporal_scale_body ops operations context array index
        (.cont (context1,array1,index1)) called
      refine ⟨⟨?_,?_⟩,?_⟩
      · change index1.val ≤ 3
        omega
      · intro q
        change timeRational array1 q=(if q.val < index1.val then _ else _)
        have previous := meaning q
        change timeRational array q=(if q.val < index.val then _ else _) at previous
        rw [changed q]
        by_cases same : q.val=index.val
        · rw [if_pos (by change q.val=index.val-0; omega)]
          change timeRational array q*shapeFactor=_
          rw [previous]
          simp only [if_neg (by omega : ¬q.val < index.val),if_pos (by omega : q.val < index1.val)]
        · rw [if_neg (by change ¬q.val=index.val-0; omega),previous]
          have sameGuard : (q.val < index.val)↔q.val < index1.val := by omega
          by_cases before : q.val < index.val
          · rw [if_pos before,if_pos (sameGuard.mp before)]
          · rw [if_neg before,if_neg (fun h => before (sameGuard.mpr h))]
      · change 3-index1.val < 3-index.val
        omega)
    (by
      rintro ⟨context,array,index⟩ result ⟨within,meaning⟩ called output final same
      subst result
      obtain ⟨finished,rfl⟩ := temporal_scale_body ops operations context array index
        (.done (.Ok output,final)) called output ⟨final,rfl⟩
      intro q
      have previous := meaning q
      change timeRational output q=(if q.val < index.val then _ else _) at previous
      simpa only [if_pos (by have := q.isLt; omega : q.val < index.val)] using previous)
    (ctx,initial,0#usize) ⟨by change 0≤3; omega,by intro q; change _=(if q.val < 0 then _ else _); simp only [Nat.not_lt_zero,if_false]⟩
    (.Ok out,next) actual
  exact checked out next rfl

theorem temporal_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (words : Array U64 3#usize) (fractional : U32) (hF : fractional.val ≤ 256)
    (out : TimeValues) (next : Context)
    (actual : polynomial.temporal ctx words fractional=ok (.Ok out,next)) :
    ∀ t,timeRational out t=shapeDenominator fractional*
      scalarPowers (fun node => OriginalWords.wordRational (entry words node)) t := by
  unfold polynomial.temporal at actual
  obtain ⟨⟨returned,middle⟩,nodesCall,remaining⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at remaining
  cases returned with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at remaining
    cases remaining
  | Ok values =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at remaining
    have nodesMeaning := temporal_nodes_successful ops operations ctx words fractional hF values middle nodesCall
    have scaleMeaning := temporal_scale_successful ops operations middle values out next remaining
    intro t
    rw [scaleMeaning t,nodesMeaning t]
    have sumMeaning : (∑ node,nodeTerm words fractional node t)=
        (2 : ℚ)^fractional.val*∑ node,(temporalTable node t : ℚ)*OriginalWords.wordRational (entry words node) := by
      simp only [nodeTerm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro node _
      ring
    rw [sumMeaning,temporal_interpolate]
    simp only [shapeFactor,shapeDenominator,pow_succ]
    norm_num only [show (2520^2*93 : ℚ)=590587200 by norm_num]
    ring

def selectedWord (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (node : Fin 3) (transverse correction : Bool)
    (coordinate : Fin (if correction then 72 else 54)) : U64 := by
  cases correction with
  | false =>
    let frame := entry (OriginalWords.frames packet node) mode
    exact entry (entry (if transverse then frame.transverse else frame.poloidal) coordinate) phase
  | true =>
    let frame := entry (entry dual.values node) mode
    exact entry (entry (if transverse then frame.transverse else frame.poloidal) coordinate) phase

theorem frame_call (packet : OriginalWords.CellWords) (node mode : Usize)
    (hn : node.val < 3) (hm : mode.val < 3) :
    (if node=0#usize then Array.index_usize packet.source mode else do
      let i ← node-1#usize
      let stages ← Array.index_usize packet.stages i
      Array.index_usize stages mode)=
      ok (entry (OriginalWords.frames packet ⟨node.val,hn⟩) ⟨mode.val,hm⟩) := by
  by_cases zero : node=0#usize
  · rw [if_pos zero,entry_call packet.source mode hm]
    have nodeEq : (⟨node.val,hn⟩ : Fin 3)=0 := Fin.ext (by change node.val=0; rw [zero]; rfl)
    rw [nodeEq]
    rfl
  · have positive : 0 < node.val := by
      by_contra notPositive
      have value : node.val=0 := by omega
      exact zero (UScalar.eq_imp _ _ value)
    obtain ⟨previous,subtracted,previousValue,_⟩ := spec_imp_exists
      (Usize.sub_spec (x := node) (y := 1#usize) (by scalar_tac))
    have previousVal : previous.val=node.val-1 := by scalar_tac
    have previousBound : previous.val < 2 := by omega
    rw [if_neg zero,subtracted,bind_tc_ok,entry_call packet.stages previous previousBound,
      bind_tc_ok,entry_call (entry packet.stages ⟨previous.val,previousBound⟩) mode hm]
    have either : node.val=1 ∨ node.val=2 := by omega
    rcases either with one | two
    · have nodeEq : (⟨node.val,hn⟩ : Fin 3)=1 := Fin.ext one
      have previousEq : (⟨previous.val,previousBound⟩ : Fin 2)=0 := Fin.ext (by change previous.val=0; omega)
      rw [nodeEq,previousEq]
      rfl
    · have nodeEq : (⟨node.val,hn⟩ : Fin 3)=2 := Fin.ext two
      have previousEq : (⟨previous.val,previousBound⟩ : Fin 2)=1 := Fin.ext (by change previous.val=1; omega)
      rw [nodeEq,previousEq]
      rfl

theorem field_word_call (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (node coordinate : Usize) (selected : polynomial.FieldSelection)
    (hn : node.val < 3) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (hc : coordinate.val < if selected.correction then 72 else 54) :
    polynomial.field_word packet dual node coordinate selected=
      ok (selectedWord packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        ⟨node.val,hn⟩ selected.transverse selected.correction ⟨coordinate.val,hc⟩) := by
  rcases selected with ⟨mode,phase,element,transverse,correction⟩
  dsimp only at hm hp hc ⊢
  cases correction <;> cases transverse
  · simp only [Bool.false_eq_true,if_false] at hc
    simp only [polynomial.field_word,selectedWord,Bool.false_eq_true,if_false,
      frame_call packet node mode hn hm,bind_tc_ok,
      entry_call (entry (OriginalWords.frames packet ⟨node.val,hn⟩) ⟨mode.val,hm⟩).poloidal coordinate hc,
      entry_call (entry (entry (OriginalWords.frames packet ⟨node.val,hn⟩) ⟨mode.val,hm⟩).poloidal
        ⟨coordinate.val,hc⟩) phase hp]
  · simp only [Bool.false_eq_true,if_false] at hc
    simp only [polynomial.field_word,selectedWord,Bool.false_eq_true,if_false,if_true,
      frame_call packet node mode hn hm,bind_tc_ok,
      entry_call (entry (OriginalWords.frames packet ⟨node.val,hn⟩) ⟨mode.val,hm⟩).transverse coordinate hc,
      entry_call (entry (entry (OriginalWords.frames packet ⟨node.val,hn⟩) ⟨mode.val,hm⟩).transverse
        ⟨coordinate.val,hc⟩) phase hp]
  · simp only [if_true] at hc
    simp only [polynomial.field_word,selectedWord,Bool.false_eq_true,if_false,if_true,
      entry_call dual.values node hn,bind_tc_ok,
      entry_call (entry dual.values ⟨node.val,hn⟩) mode hm,
      entry_call (entry (entry dual.values ⟨node.val,hn⟩) ⟨mode.val,hm⟩).poloidal coordinate hc,
      entry_call (entry (entry (entry dual.values ⟨node.val,hn⟩) ⟨mode.val,hm⟩).poloidal
        ⟨coordinate.val,hc⟩) phase hp]
  · simp only [if_true] at hc
    simp only [polynomial.field_word,selectedWord,if_true,
      entry_call dual.values node hn,bind_tc_ok,
      entry_call (entry dual.values ⟨node.val,hn⟩) mode hm,
      entry_call (entry (entry dual.values ⟨node.val,hn⟩) ⟨mode.val,hm⟩).transverse coordinate hc,
      entry_call (entry (entry (entry dual.values ⟨node.val,hn⟩) ⟨mode.val,hm⟩).transverse
        ⟨coordinate.val,hc⟩) phase hp]

theorem selected_primal_value (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (node : Fin 3) (transverse : Bool) (coordinate : Fin 54) :
    OriginalWords.wordRational (selectedWord packet dual mode phase node transverse false coordinate)=
      (if transverse then ((OriginalWords.cellData packet dual).states node).transverse mode phase
        else ((OriginalWords.cellData packet dual).states node).poloidal mode phase) coordinate := by
  cases transverse <;> rfl

theorem selected_dual_value (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (node : Fin 3) (transverse : Bool) (coordinate : Fin 72) :
    OriginalWords.wordRational (selectedWord packet dual mode phase node transverse true coordinate)=
      (if transverse then ((OriginalWords.cellData packet dual).dual node).transverse mode phase
        else ((OriginalWords.cellData packet dual).dual node).poloidal mode phase) coordinate := by
  cases transverse <;> rfl

def bubbleWord (j : Fin 7) (i : Fin 9) : I64 := entry (entry polynomial.BUBBLES j) i

def bubbleTable : Fin 7 → Fin 9 → ℤ :=
  ![![0,-1,1,0,0,0,0,0,0],![0,1,-3,2,0,0,0,0,0],
    ![0,-1,6,-10,5,0,0,0,0],![0,1,-10,30,-35,14,0,0,0],
    ![0,-1,15,-70,140,-126,42,0,0],![0,1,-21,140,-420,630,-462,132,0],
    ![0,-1,28,-252,1050,-2310,2772,-1716,429]]

theorem bubble_word (j : Fin 7) (i : Fin 9) : (bubbleWord j i).val=bubbleTable j i := by
  fin_cases j <;> fin_cases i <;>
    simp only [bubbleWord,polynomial.BUBBLES,entry,bubbleTable] <;> rfl

def bubbleCoefficient (j : Fin 7) (i : Fin 10) : ℚ :=
  if h : i.val < 9 then (bubbleTable j ⟨i.val,h⟩ : ℚ) else 0

def bubblePolynomial (j : Fin 7) : Polynomial ℚ :=
  ∑ i : Fin 10,Polynomial.monomial i.val (bubbleCoefficient j i)

theorem forward_sum {J : Type} (s : Finset J) (f : J → Polynomial ℚ) :
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (∑ j∈s,f j)=
      ∑ j∈s,Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_zero]
  | @insert j s outside induction =>
    simp only [Finset.sum_insert outside,Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_add,induction]

theorem bubble_polynomial (j : Fin 7) : bubblePolynomial j=bubble (j.val+1) := by
  unfold bubble legendre
  rw [forward_sum]
  fin_cases j <;> norm_num [bubblePolynomial,bubbleCoefficient,bubbleTable,
    Fin.sum_univ_succ,Finset.sum_range_succ,
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_monomial,
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_neg,
    Navier.Semantics.FreeSurfacePolynomialDenotation.forwardRat_one,Nat.choose,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] <;> ring

def bubbleContribution (value : Integer 16#usize) (j : Fin 7) (i : Fin 8) (query : Fin 10) : ℚ :=
  if query.val=i.val+1 then rational value*(bubbleTable j ⟨i.val+1,by have := i.isLt; omega⟩ : ℚ) else 0

theorem bubble_contribution_sum (value : Integer 16#usize) (j : Fin 7) (q : Fin 10) :
    (∑ i,bubbleContribution value j i q)=rational value*bubbleCoefficient j q := by
  fin_cases q <;> fin_cases j <;>
    norm_num [bubbleContribution,bubbleCoefficient,bubbleTable,Fin.sum_univ_succ,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem bubble_row_body (ops : Semantics) (value : Integer 16#usize) (j : Usize)
    (hj : j.val < 7) (ctx : Context) (out : Row 16#usize) (i : Usize) (lower : 1 ≤ i.val)
    (flow : ControlFlow (Context × Row 16#usize × Usize)
      (core.result.Result Unit Refusal × Context × Row 16#usize))
    (actual : polynomial.field_bubble_row_loop.body value j ctx out i=ok flow) :
    AddStep rowRational MutationOutput (bubbleContribution value ⟨j.val,hj⟩) 1 out i flow := by
  unfold polynomial.field_bubble_row_loop.body at actual
  by_cases active : i < 9#usize
  · have hi : i.val < 9 := by scalar_tac
    have hi10 : i.val < 10 := by omega
    have offset : i.val-1+1=i.val := Nat.sub_add_cancel lower
    rw [if_pos active,entry_call polynomial.BUBBLES j hj,bind_tc_ok,
      entry_call (entry polynomial.BUBBLES ⟨j.val,hj⟩) i hi,bind_tc_ok] at actual
    cases scaled : arithmetic.Context.signed_scale ctx value (bubbleWord ⟨j.val,hj⟩ ⟨i.val,hi⟩) with
    | fail error =>
      simp only [bubbleWord] at scaled
      simp only [scaled,bind_tc_fail] at actual
      cases actual
    | div =>
      simp only [bubbleWord] at scaled
      simp only [scaled,bind_tc_div] at actual
      cases actual
    | ok pair =>
      rcases pair with ⟨returned,ctx1⟩
      cases returned with
      | Err error =>
        simp only [bubbleWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok term =>
        have termMeaning := signed_scale_rational ops ctx value term _ ctx1 scaled
        rw [bubble_word] at termMeaning
        simp only [bubbleWord] at scaled
        simp only [scaled,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        rw [entry_call out i hi10,bind_tc_ok] at actual
        cases added : arithmetic.Context.add ctx1 (entry out ⟨i.val,hi10⟩) term with
        | fail error => simp [added] at actual
        | div => simp [added] at actual
        | ok pair =>
          rcases pair with ⟨returned,ctx2⟩
          cases returned with
          | Err error =>
            simp only [added,bind_tc_ok,uncurry_apply_pair,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            cases actual
            rintro output ⟨final,same⟩
            cases same
          | Ok result =>
            have valueMeaning := add_rational ops ctx1 _ _ result ctx2 added
            rw [termMeaning] at valueMeaning
            simp only [added,bind_tc_ok,uncurry_apply_pair] at actual
            rw [update_call out i hi10 result,bind_tc_ok] at actual
            obtain ⟨next,advanced,nextValue⟩ := spec_imp_exists
              (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have nextVal : next.val=i.val+1 := by scalar_tac
            rw [advanced,bind_tc_ok] at actual
            cases actual
            refine ⟨by omega,lower,nextVal,?_⟩
            intro q
            change rational (entry (out.set i result) q)=rowRational out q+
              bubbleContribution value ⟨j.val,hj⟩ ⟨i.val-1,by omega⟩ q
            rw [entry_set]
            by_cases same : q.val=i.val
            · have sameIndex : q=⟨i.val,hi10⟩ := Fin.ext same
              subst q
              simpa [bubbleContribution,offset,rowRational,rowInteger] using valueMeaning
            · simp only [bubbleContribution,offset,if_neg same,add_zero]
              rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem bubble_row_successful (ops : Semantics) (ctx : Context) (initial out : Row 16#usize)
    (value : Integer 16#usize) (j : Usize) (hj : j.val < 7) (next : Context)
    (actual : polynomial.field_bubble_row ctx initial value j=ok (.Ok (),next,out)) :
    ∀ q,rowRational out q=rowRational initial q+rational value*bubbleCoefficient ⟨j.val,hj⟩ q := by
  have meaning := add_loop_from_successful rowRational MutationOutput (bubbleContribution value ⟨j.val,hj⟩) 1
    (fun c a i => polynomial.field_bubble_row_loop.body value j c a i)
    (fun c a i flow lower called => bubble_row_body ops value j hj c a i lower flow called)
    ctx initial out 1#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  simpa only [bubble_contribution_sum] using meaning q

def bubbleTensorContribution (values : TimeValues) (j : Fin 7) (t : Fin 3)
    (q : Fin 3 × Fin 10) : ℚ :=
  if q.1.val=t.val then timeRational values q.1*bubbleCoefficient j q.2 else 0

theorem bubble_tensor_sum (values : TimeValues) (j : Fin 7) (q : Fin 3 × Fin 10) :
    (∑ t,bubbleTensorContribution values j t q)=timeRational values q.1*bubbleCoefficient j q.2 := by
  rcases q with ⟨t,i⟩
  fin_cases t <;> norm_num [bubbleTensorContribution,Fin.sum_univ_succ]

theorem bubble_tensor_body (ops : Semantics) (values : TimeValues) (j : Usize) (hj : j.val < 7)
    (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize)
      (core.result.Result Unit Refusal × Context × Raw))
    (actual : polynomial.field_bubble_loop.body j values ctx out t=ok flow) :
    AddStep tensorRational MutationOutput (bubbleTensorContribution values ⟨j.val,hj⟩) 0 out t flow := by
  unfold polynomial.field_bubble_loop.body at actual
  by_cases active : t < 3#usize
  · have ht : t.val < 3 := by scalar_tac
    rw [if_pos active,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
      entry_call values t ht,bind_tc_ok] at actual
    cases rowCall : polynomial.field_bubble_row ctx (entry out ⟨t.val,ht⟩) (entry values ⟨t.val,ht⟩) j with
    | fail error => simp only [rowCall,bind_tc_fail] at actual; cases actual
    | div => simp only [rowCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,next,result⟩
      cases returned with
      | Err error =>
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok resultUnit =>
        cases resultUnit
        have meaning := bubble_row_successful ops ctx (entry out ⟨t.val,ht⟩) result
          (entry values ⟨t.val,ht⟩) j hj next rowCall
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=t.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedVal,?_⟩
        rintro ⟨time,space⟩
        rw [tensor_set_row]
        by_cases same : time.val=t.val
        · have sameIndex : time=⟨t.val,ht⟩ := Fin.ext same
          subst time
          simpa [bubbleTensorContribution,tensorRational,tensorInteger,timeRational,timeInteger,rowRational]
            using meaning space
        · have ne : time.val≠t.val-0 := by omega
          simp only [if_neg same,bubbleTensorContribution,if_neg ne,add_zero]
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem bubble_tensor_successful (ops : Semantics) (ctx : Context) (initial out : Raw)
    (values : TimeValues) (j : Usize) (hj : j.val < 7) (next : Context)
    (actual : polynomial.field_bubble_loop ctx initial j values 0#usize=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+timeRational values q.1*bubbleCoefficient ⟨j.val,hj⟩ q.2 := by
  have meaning := add_loop_successful tensorRational MutationOutput (bubbleTensorContribution values ⟨j.val,hj⟩) 0
    (fun c a t => polynomial.field_bubble_loop.body j values c a t)
    (fun c a t flow called => bubble_tensor_body ops values j hj c a t flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  simpa only [bubble_tensor_sum] using meaning q

theorem bubble_tensor_polynomial (ops : Semantics) (ctx : Context) (initial out : Raw)
    (values : TimeValues) (j : Usize) (hj : j.val < 7) (next : Context)
    (actual : polynomial.field_bubble_loop ctx initial j values 0#usize=ok (.Ok (),next,out)) (t : Fin 3) :
    tensorPolynomial out t=tensorPolynomial initial t+
      Polynomial.C (timeRational values t)*bubble (j.val+1) := by
  have meaning := bubble_tensor_successful ops ctx initial out values j hj next actual
  have coefficients (i : Fin 10) : rowRational (entry out t) i=
      rowRational (entry initial t) i+timeRational values t*bubbleCoefficient ⟨j.val,hj⟩ i := meaning (t,i)
  rw [← bubble_polynomial ⟨j.val,hj⟩]
  simp only [tensorPolynomial,rowPolynomial,coefficients,bubblePolynomial,map_add,
    Finset.sum_add_distrib,Finset.mul_sum,Polynomial.C_mul_monomial]

def bubbleCount (correction : Bool) : ℕ := if correction then 7 else 5
def bubbleCountWord (correction : Bool) : Usize := if correction then 7#usize else 5#usize

theorem bubble_count_word (correction : Bool) : (bubbleCountWord correction).val=bubbleCount correction := by
  cases correction <;> rfl

theorem bubble_count_bound (correction : Bool) : bubbleCount correction ≤ 7 := by
  cases correction <;> decide

def bubbleCoordinate (selected : polynomial.FieldSelection) (he : selected.element.val < 9)
    (j : ℕ) (hj : j < bubbleCount selected.correction) : Fin (if selected.correction then 72 else 54) :=
  ⟨9+bubbleCount selected.correction*selected.element.val+j,by
    cases h : selected.correction <;> simp only [bubbleCount,h,Bool.false_eq_true,if_false,if_true] at hj ⊢ <;> omega⟩

def coordinateWords (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool)
    (coordinate : Fin (if correction then 72 else 54)) : Array U64 3#usize :=
  Array.make 3#usize [selectedWord packet dual mode phase 0 transverse correction coordinate,
    selectedWord packet dual mode phase 1 transverse correction coordinate,
    selectedWord packet dual mode phase 2 transverse correction coordinate]

theorem coordinate_words_entry (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool)
    (coordinate : Fin (if correction then 72 else 54)) (node : Fin 3) :
    entry (coordinateWords packet dual mode phase transverse correction coordinate) node=
      selectedWord packet dual mode phase node transverse correction coordinate := by
  fin_cases node <;> rfl

def coordinatePower (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool)
    (coordinate : Fin (if correction then 72 else 54)) (t : Fin 3) : ℚ :=
  scalarPowers (fun node => OriginalWords.wordRational
    (selectedWord packet dual mode phase node transverse correction coordinate)) t

theorem field_bubble_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (initial out : Raw) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256)
    (j : Usize) (hj : j.val < bubbleCount selected.correction) (next : Context)
    (actual : polynomial.field_bubble ctx initial packet dual selected fractional j=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+
      shapeDenominator fractional*coordinatePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction (bubbleCoordinate selected he j.val hj) q.1*
      bubbleCoefficient ⟨j.val,lt_of_lt_of_le hj (bubble_count_bound _)⟩ q.2 := by
  have countBound : (bubbleCountWord selected.correction).val ≤ 7 := by
    rw [bubble_count_word]
    exact bubble_count_bound _
  have productBound := Nat.mul_le_mul (show selected.element.val ≤ 8 by omega) countBound
  obtain ⟨product,multiplied,productValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := selected.element) (y := bubbleCountWord selected.correction) (by scalar_tac))
  have productVal : product.val=selected.element.val*bubbleCount selected.correction := by
    simpa only [bubble_count_word] using productValue
  obtain ⟨base,addedBase,baseValue⟩ := spec_imp_exists
    (Usize.add_spec (x := 9#usize) (y := product) (by scalar_tac))
  have baseVal : base.val=9+selected.element.val*bubbleCount selected.correction := by scalar_tac
  have hj7 : j.val < 7 := lt_of_lt_of_le hj (bubble_count_bound _)
  obtain ⟨coordinate,addedCoordinate,coordinateValue⟩ := spec_imp_exists
    (Usize.add_spec (x := base) (y := j) (by scalar_tac))
  have coordinateVal : coordinate.val=9+selected.element.val*bubbleCount selected.correction+j.val := by scalar_tac
  have coordinateBound : coordinate.val < if selected.correction then 72 else 54 := by
    rw [coordinateVal]
    cases h : selected.correction <;> simp only [bubbleCount,h,Bool.false_eq_true,if_false,if_true] at hj ⊢ <;> omega
  have coordinateEq : (⟨coordinate.val,coordinateBound⟩ : Fin (if selected.correction then 72 else 54))=
      bubbleCoordinate selected he j.val hj := Fin.ext (by
        change coordinate.val=9+bubbleCount selected.correction*selected.element.val+j.val
        rw [coordinateVal,Nat.mul_comm selected.element.val (bubbleCount selected.correction)])
  have choice : (if selected.correction then ok (true,7#usize) else ok (false,5#usize))=
      (ok (selected.correction,bubbleCountWord selected.correction) : Result (Bool × Usize)) := by
    cases selected.correction <;> rfl
  unfold polynomial.field_bubble at actual
  rw [choice,bind_tc_ok,uncurry_apply_pair,multiplied,bind_tc_ok,addedBase,bind_tc_ok,
    addedCoordinate,bind_tc_ok,
    field_word_call packet dual 0#usize coordinate selected (by decide) hm hp coordinateBound,bind_tc_ok,
    field_word_call packet dual 1#usize coordinate selected (by decide) hm hp coordinateBound,bind_tc_ok,
    field_word_call packet dual 2#usize coordinate selected (by decide) hm hp coordinateBound,bind_tc_ok] at actual
  have wordsEq : Array.make 3#usize
      [selectedWord packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        ⟨(0#usize).val,by decide⟩ selected.transverse selected.correction ⟨coordinate.val,coordinateBound⟩,
       selectedWord packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        ⟨(1#usize).val,by decide⟩ selected.transverse selected.correction ⟨coordinate.val,coordinateBound⟩,
       selectedWord packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        ⟨(2#usize).val,by decide⟩ selected.transverse selected.correction ⟨coordinate.val,coordinateBound⟩]=
      coordinateWords packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction ⟨coordinate.val,coordinateBound⟩ := by
    apply array_ext
    intro node
    fin_cases node <;> rfl
  rw [wordsEq] at actual
  cases timeCall : polynomial.temporal ctx
      (coordinateWords packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction ⟨coordinate.val,coordinateBound⟩) fractional with
  | fail error =>
    simp only [timeCall,bind_tc_fail] at actual
    cases actual
  | div =>
    simp only [timeCall,bind_tc_div] at actual
    cases actual
  | ok pair =>
    rcases pair with ⟨returned,middle⟩
    cases returned with
    | Err error =>
      simp only [timeCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
    | Ok values =>
      have timeMeaning := temporal_successful ops operations ctx _ fractional hF values middle timeCall
      simp only [coordinate_words_entry,coordinateEq] at timeMeaning
      simp only [timeCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
      have meaning := bubble_tensor_successful ops middle initial out values j hj7 next actual
      intro q
      rw [meaning q,timeMeaning q.1]
      rfl

def hatCoefficient (side : Usize) (i : Fin 10) : ℚ :=
  if side=0#usize then (if i.val=0 then 1 else if i.val=1 then -1 else 0)
  else if i.val=1 then 1 else 0

def sideTensorContribution (values : TimeValues) (side : Usize) (t : Fin 3)
    (q : Fin 3 × Fin 10) : ℚ :=
  if q.1.val=t.val then timeRational values q.1*hatCoefficient side q.2 else 0

theorem side_tensor_sum (values : TimeValues) (side : Usize) (q : Fin 3 × Fin 10) :
    (∑ t,sideTensorContribution values side t q)=timeRational values q.1*hatCoefficient side q.2 := by
  rcases q with ⟨t,i⟩
  fin_cases t <;> norm_num [sideTensorContribution,Fin.sum_univ_succ]

theorem side_tensor_body (ops : Semantics) (side : Usize) (values : TimeValues)
    (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize)
      (core.result.Result Unit Refusal × Context × Raw))
    (actual : polynomial.field_side_loop.body side values ctx out t=ok flow) :
    AddStep tensorRational MutationOutput (sideTensorContribution values side) 0 out t flow := by
  unfold polynomial.field_side_loop.body at actual
  by_cases active : t < 3#usize
  · have ht : t.val < 3 := by scalar_tac
    rw [if_pos active] at actual
    by_cases sideZero : side=0#usize
    · rw [if_pos sideZero,entry_call out t ht,bind_tc_ok,
        entry_call (entry out ⟨t.val,ht⟩) 0#usize (by decide),bind_tc_ok,
        entry_call values t ht,bind_tc_ok] at actual
      cases added : arithmetic.Context.add ctx
          (entry (entry out ⟨t.val,ht⟩) ⟨(0#usize).val,by decide⟩) (entry values ⟨t.val,ht⟩) with
      | fail error => simp only [added,bind_tc_fail] at actual; cases actual
      | div => simp only [added,bind_tc_div] at actual; cases actual
      | ok pair =>
        rcases pair with ⟨returned,ctx1⟩
        cases returned with
        | Err error =>
          simp only [added,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          cases actual
          rintro output ⟨final,same⟩
          cases same
        | Ok value0 =>
          have addMeaning := add_rational ops ctx _ _ value0 ctx1 added
          simp only [added,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
          rw [index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
            update_call (entry out ⟨t.val,ht⟩) 0#usize (by decide) value0,bind_tc_ok] at actual
          let changed0 := out.set t ((entry out ⟨t.val,ht⟩).set 0#usize value0)
          have changedRow : entry changed0 ⟨t.val,ht⟩=(entry out ⟨t.val,ht⟩).set 0#usize value0 := by
            simp [changed0]
          have readOne : entry ((entry out ⟨t.val,ht⟩).set 0#usize value0) ⟨(1#usize).val,by decide⟩=
              entry (entry out ⟨t.val,ht⟩) ⟨(1#usize).val,by decide⟩ := by
            rw [entry_set,if_neg (by decide)]
          rw [entry_call changed0 t ht,bind_tc_ok,changedRow,
            entry_call ((entry out ⟨t.val,ht⟩).set 0#usize value0) 1#usize (by decide),bind_tc_ok,readOne] at actual
          cases subtracted : arithmetic.Context.subtract ctx1
              (entry (entry out ⟨t.val,ht⟩) ⟨(1#usize).val,by decide⟩) (entry values ⟨t.val,ht⟩) with
          | fail error => simp only [subtracted,bind_tc_fail] at actual; cases actual
          | div => simp only [subtracted,bind_tc_div] at actual; cases actual
          | ok pair =>
            rcases pair with ⟨returned,ctx2⟩
            cases returned with
            | Err error =>
              simp only [subtracted,bind_tc_ok,uncurry_apply_pair,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              cases actual
              rintro output ⟨final,same⟩
              cases same
            | Ok value1 =>
              have subtractMeaning := subtract_rational ops ctx1 _ _ value1 ctx2 subtracted
              simp only [subtracted,bind_tc_ok,uncurry_apply_pair] at actual
              rw [index_mut_call changed0 t ht,bind_tc_ok,uncurry_apply_pair,
                update_call (entry changed0 ⟨t.val,ht⟩) 1#usize (by decide) value1,bind_tc_ok] at actual
              obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
                (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
              have advancedVal : advanced.val=t.val+1 := by scalar_tac
              rw [advanceCall,bind_tc_ok] at actual
              cases actual
              refine ⟨by omega,by omega,advancedVal,?_⟩
              rintro ⟨time,space⟩
              rw [tensor_set_cell,tensor_set_cell]
              by_cases sameTime : time.val=t.val
              · have timeEq : time=⟨t.val,ht⟩ := Fin.ext sameTime
                subst time
                fin_cases space
                · simpa [sideTensorContribution,hatCoefficient,sideZero,tensorRational,tensorInteger,
                    rowRational,rowInteger,timeRational,timeInteger,rational] using addMeaning
                · simpa [sideTensorContribution,hatCoefficient,sideZero,tensorRational,tensorInteger,
                    rowRational,rowInteger,timeRational,timeInteger,rational,sub_eq_add_neg] using subtractMeaning
                all_goals simp [sideTensorContribution,hatCoefficient,sideZero]
              · simp [sameTime,sideTensorContribution]
    · rw [if_neg sideZero,entry_call out t ht,bind_tc_ok,
        entry_call (entry out ⟨t.val,ht⟩) 1#usize (by decide),bind_tc_ok,
        entry_call values t ht,bind_tc_ok] at actual
      cases added : arithmetic.Context.add ctx
          (entry (entry out ⟨t.val,ht⟩) ⟨(1#usize).val,by decide⟩) (entry values ⟨t.val,ht⟩) with
      | fail error => simp only [added,bind_tc_fail] at actual; cases actual
      | div => simp only [added,bind_tc_div] at actual; cases actual
      | ok pair =>
        rcases pair with ⟨returned,next⟩
        cases returned with
        | Err error =>
          simp only [added,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          cases actual
          rintro output ⟨final,same⟩
          cases same
        | Ok value1 =>
          have addMeaning := add_rational ops ctx _ _ value1 next added
          simp only [added,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
          rw [index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
            update_call (entry out ⟨t.val,ht⟩) 1#usize (by decide) value1,bind_tc_ok] at actual
          obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
            (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
          have advancedVal : advanced.val=t.val+1 := by scalar_tac
          rw [advanceCall,bind_tc_ok] at actual
          cases actual
          refine ⟨by omega,by omega,advancedVal,?_⟩
          rintro ⟨time,space⟩
          rw [tensor_set_cell]
          by_cases sameTime : time.val=t.val
          · have timeEq : time=⟨t.val,ht⟩ := Fin.ext sameTime
            subst time
            fin_cases space
            · simp [sideTensorContribution,hatCoefficient,sideZero]
            · simpa [sideTensorContribution,hatCoefficient,sideZero,tensorRational,tensorInteger,
                rowRational,rowInteger,timeRational,timeInteger,rational] using addMeaning
            all_goals simp [sideTensorContribution,hatCoefficient,sideZero]
          · simp [sameTime,sideTensorContribution]
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem side_tensor_successful (ops : Semantics) (ctx : Context) (initial out : Raw)
    (values : TimeValues) (side : Usize) (next : Context)
    (actual : polynomial.field_side_loop ctx initial side values 0#usize=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+timeRational values q.1*hatCoefficient side q.2 := by
  have meaning := add_loop_successful tensorRational MutationOutput (sideTensorContribution values side) 0
    (fun c a t => polynomial.field_side_loop.body side values c a t)
    (fun c a t flow called => side_tensor_body ops side values c a t flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  simpa only [side_tensor_sum] using meaning q

def selectedPrimal (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse : Bool) (node : Fin 3) : Primal :=
  if transverse then ((OriginalWords.cellData packet dual).states node).transverse mode phase
  else ((OriginalWords.cellData packet dual).states node).poloidal mode phase

def selectedDual (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse : Bool) (node : Fin 3) : Dual :=
  if transverse then ((OriginalWords.cellData packet dual).dual node).transverse mode phase
  else ((OriginalWords.cellData packet dual).dual node).poloidal mode phase

def nodeValue (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool) (node : Fin 3) (physical : Fin 10) : ℚ :=
  if correction then dualNode (selectedDual packet dual mode phase transverse node) physical
  else primalNode (selectedPrimal packet dual mode phase transverse node) physical

def nodePower (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool) (physical : Fin 10) (t : Fin 3) : ℚ :=
  scalarPowers (fun node => nodeValue packet dual mode phase transverse correction node physical) t

def activeNode (correction : Bool) (physical : Fin 10) : Prop :=
  if correction then physical.val < 9 else physical.val≠0

def nodeCoordinate (correction : Bool) (physical : Fin 10) (active : activeNode correction physical) :
    Fin (if correction then 72 else 54) := by
  cases correction with
  | false => exact ⟨physical.val-1,by change physical.val-1 < 54; have := physical.isLt; omega⟩
  | true => exact ⟨physical.val,by change physical.val < 72; have := physical.isLt; omega⟩

theorem node_value_selected (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool) (node : Fin 3)
    (physical : Fin 10) (active : activeNode correction physical) :
    nodeValue packet dual mode phase transverse correction node physical=
      OriginalWords.wordRational (selectedWord packet dual mode phase node transverse correction
        (nodeCoordinate correction physical active)) := by
  cases correction with
  | false =>
    have nonzero : physical.val≠0 := active
    simp only [nodeValue,Bool.false_eq_true,if_false,primalNode,dif_neg nonzero,nodeCoordinate,
      selected_primal_value,selectedPrimal]
  | true =>
    have inside : physical.val < 9 := active
    simp only [nodeValue,if_true,dualNode,dif_pos inside,nodeCoordinate,
      selected_dual_value,selectedDual]

theorem node_power_coordinate (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool)
    (physical : Fin 10) (active : activeNode correction physical) (t : Fin 3) :
    nodePower packet dual mode phase transverse correction physical t=
      coordinatePower packet dual mode phase transverse correction (nodeCoordinate correction physical active) t := by
  unfold nodePower coordinatePower
  have point : (fun node => nodeValue packet dual mode phase transverse correction node physical)=
      (fun node => OriginalWords.wordRational (selectedWord packet dual mode phase node transverse correction
        (nodeCoordinate correction physical active))) := by
    funext node
    exact node_value_selected packet dual mode phase transverse correction node physical active
  rw [point]

theorem node_value_inactive (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool) (node : Fin 3)
    (physical : Fin 10) (inactive : ¬activeNode correction physical) :
    nodeValue packet dual mode phase transverse correction node physical=0 := by
  cases correction with
  | false =>
    have zero : physical.val=0 := by change ¬physical.val≠0 at inactive; tauto
    simp only [nodeValue,Bool.false_eq_true,if_false,primalNode,dif_pos zero]
  | true =>
    have outside : ¬physical.val < 9 := inactive
    simp only [nodeValue,if_true,dualNode,dif_neg outside]

theorem node_power_inactive (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool)
    (physical : Fin 10) (inactive : ¬activeNode correction physical) (t : Fin 3) :
    nodePower packet dual mode phase transverse correction physical t=0 := by
  have point : (fun node => nodeValue packet dual mode phase transverse correction node physical)=fun _ => 0 := by
    funext node
    exact node_value_inactive packet dual mode phase transverse correction node physical inactive
  unfold nodePower
  rw [point]
  fin_cases t <;> norm_num [scalarPowers,TensorCell.interpolate]

def sideNode (selected : polynomial.FieldSelection) (he : selected.element.val < 9) (side : Fin 2) : Fin 10 :=
  ⟨selected.element.val+side.val,by have := side.isLt; omega⟩

theorem primal_node_interpolate (a : Fin 3 → Primal) (t : Fin 3) (physical : Fin 10) :
    primalNode (TensorCell.interpolate (a 0) (a 1) (a 2) t) physical=
      scalarPowers (fun node => primalNode (a node) physical) t := by
  fin_cases t <;> by_cases zero : physical.val=0 <;>
    simp [scalarPowers,TensorCell.interpolate,primalNode,zero,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

theorem dual_node_interpolate (a : Fin 3 → Dual) (t : Fin 3) (physical : Fin 10) :
    dualNode (TensorCell.interpolate (a 0) (a 1) (a 2) t) physical=
      scalarPowers (fun node => dualNode (a node) physical) t := by
  fin_cases t <;> by_cases inside : physical.val < 9 <;>
    simp [scalarPowers,TensorCell.interpolate,dualNode,inside,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

theorem coordinate_power_primal (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse : Bool) (coordinate : Fin 54) (t : Fin 3) :
    coordinatePower packet dual mode phase transverse false coordinate t=
      (TensorCell.interpolate (selectedPrimal packet dual mode phase transverse 0)
        (selectedPrimal packet dual mode phase transverse 1)
        (selectedPrimal packet dual mode phase transverse 2) t) coordinate := by
  unfold coordinatePower
  simp only [selected_primal_value]
  change scalarPowers (fun node => selectedPrimal packet dual mode phase transverse node coordinate) t=_
  fin_cases t <;> simp [scalarPowers,TensorCell.interpolate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

theorem coordinate_power_dual (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse : Bool) (coordinate : Fin 72) (t : Fin 3) :
    coordinatePower packet dual mode phase transverse true coordinate t=
      (TensorCell.interpolate (selectedDual packet dual mode phase transverse 0)
        (selectedDual packet dual mode phase transverse 1)
        (selectedDual packet dual mode phase transverse 2) t) coordinate := by
  unfold coordinatePower
  simp only [selected_dual_value]
  change scalarPowers (fun node => selectedDual packet dual mode phase transverse node coordinate) t=_
  fin_cases t <;> simp [scalarPowers,TensorCell.interpolate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]

def nativeNodeActive (correction : Bool) (physical : Usize) : Bool :=
  if correction then physical < 9#usize else physical != 0#usize

theorem native_node_active (correction : Bool) (physical : Usize) (hp : physical.val < 10) :
    nativeNodeActive correction physical=true ↔ activeNode correction ⟨physical.val,hp⟩ := by
  cases correction <;> simp only [nativeNodeActive,activeNode,Bool.false_eq_true,if_false,if_true] <;> scalar_tac

theorem node_coordinate_call (correction : Bool) (physical : Usize) (hp : physical.val < 10)
    (active : activeNode correction ⟨physical.val,hp⟩) :
    (if correction then ok physical else physical-1#usize)=
      ok (MomentCalls.indexWord (nodeCoordinate correction ⟨physical.val,hp⟩ active)
        (by cases correction <;> decide)) := by
  cases correction with
  | false =>
    have positive : 0 < physical.val := by change physical.val≠0 at active; omega
    obtain ⟨previous,subtracted,previousValue,_⟩ := spec_imp_exists
      (Usize.sub_spec (x := physical) (y := 1#usize) (by scalar_tac))
    have previousVal : previous.val=physical.val-1 := by scalar_tac
    simp only [Bool.false_eq_true,if_false]
    rw [subtracted]
    congr 1
    apply UScalar.eq_imp
    exact previousVal
  | true =>
    simp only [if_true]
    congr 1

theorem coordinate_words_native (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) (transverse correction : Bool)
    (coordinate : Fin (if correction then 72 else 54)) :
    Array.make 3#usize
      [selectedWord packet dual mode phase ⟨(0#usize).val,by decide⟩ transverse correction coordinate,
       selectedWord packet dual mode phase ⟨(1#usize).val,by decide⟩ transverse correction coordinate,
       selectedWord packet dual mode phase ⟨(2#usize).val,by decide⟩ transverse correction coordinate]=
      coordinateWords packet dual mode phase transverse correction coordinate := by
  apply array_ext
  intro node
  fin_cases node <;> rfl

theorem field_side_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (initial out : Raw) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256)
    (side : Usize) (hs : side.val < 2) (next : Context)
    (actual : polynomial.field_side ctx initial packet dual selected fractional side=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+
      shapeDenominator fractional*nodePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction (sideNode selected he ⟨side.val,hs⟩) q.1*hatCoefficient side q.2 := by
  obtain ⟨physical,added,physicalValue⟩ := spec_imp_exists
    (Usize.add_spec (x := selected.element) (y := side) (by scalar_tac))
  have physicalVal : physical.val=selected.element.val+side.val := by scalar_tac
  have physicalBound : physical.val < 10 := by omega
  have physicalEq : (⟨physical.val,physicalBound⟩ : Fin 10)=sideNode selected he ⟨side.val,hs⟩ :=
    Fin.ext physicalVal
  have choice : ((if selected.correction then ok (true,physical < 9#usize) else ok (false,physical != 0#usize)) :
      Result (Bool × Bool))=ok (selected.correction,nativeNodeActive selected.correction physical) := by
    cases selected.correction <;> rfl
  unfold polynomial.field_side at actual
  rw [added,bind_tc_ok,choice,bind_tc_ok,uncurry_apply_pair] at actual
  by_cases active : nativeNodeActive selected.correction physical=true
  · have activeMath := (native_node_active selected.correction physical physicalBound).mp active
    let coordinate := MomentCalls.indexWord (nodeCoordinate selected.correction ⟨physical.val,physicalBound⟩ activeMath)
      (by cases selected.correction <;> decide)
    have coordinateBound : coordinate.val < if selected.correction then 72 else 54 :=
      (nodeCoordinate selected.correction ⟨physical.val,physicalBound⟩ activeMath).isLt
    have coordinateEq : (⟨coordinate.val,coordinateBound⟩ : Fin (if selected.correction then 72 else 54))=
        nodeCoordinate selected.correction ⟨physical.val,physicalBound⟩ activeMath := Fin.ext rfl
    rw [if_pos active,node_coordinate_call selected.correction physical physicalBound activeMath,bind_tc_ok,
      field_word_call packet dual 0#usize coordinate selected (by decide) hm hp coordinateBound,bind_tc_ok,
      field_word_call packet dual 1#usize coordinate selected (by decide) hm hp coordinateBound,bind_tc_ok,
      field_word_call packet dual 2#usize coordinate selected (by decide) hm hp coordinateBound,bind_tc_ok,
      coordinate_words_native] at actual
    cases timeCall : polynomial.temporal ctx
        (coordinateWords packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
          selected.transverse selected.correction ⟨coordinate.val,coordinateBound⟩) fractional with
    | fail error => simp only [timeCall,bind_tc_fail] at actual; cases actual
    | div => simp only [timeCall,bind_tc_div] at actual; cases actual
    | ok pair =>
      rcases pair with ⟨returned,middle⟩
      cases returned with
      | Err error =>
        simp only [timeCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
      | Ok values =>
        have timeMeaning := temporal_successful ops operations ctx _ fractional hF values middle timeCall
        simp only [coordinate_words_entry,coordinateEq] at timeMeaning
        simp only [timeCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        have meaning := side_tensor_successful ops middle initial out values side next actual
        intro q
        rw [meaning q,timeMeaning q.1]
        change tensorRational initial q+shapeDenominator fractional*
          coordinatePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
            selected.transverse selected.correction
            (nodeCoordinate selected.correction ⟨physical.val,physicalBound⟩ activeMath) q.1*hatCoefficient side q.2=_
        rw [← node_power_coordinate packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
          selected.transverse selected.correction ⟨physical.val,physicalBound⟩ activeMath q.1,physicalEq]
  · have inactiveMath : ¬activeNode selected.correction ⟨physical.val,physicalBound⟩ :=
      fun h => active ((native_node_active selected.correction physical physicalBound).mpr h)
    rw [if_neg active] at actual
    cases actual
    intro q
    rw [← physicalEq,node_power_inactive packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
      selected.transverse selected.correction ⟨physical.val,physicalBound⟩ inactiveMath q.1]
    ring

def sideContribution (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (side : Fin 2) (q : Fin 3 × Fin 10) : ℚ :=
  shapeDenominator fractional*nodePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
    selected.transverse selected.correction (sideNode selected he side) q.1*
    hatCoefficient (MomentCalls.indexWord side (by decide)) q.2

def fieldBubbleContribution (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (j : Fin (bubbleCount selected.correction))
    (q : Fin 3 × Fin 10) : ℚ :=
  shapeDenominator fractional*coordinatePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
    selected.transverse selected.correction (bubbleCoordinate selected he j.val j.isLt) q.1*
    bubbleCoefficient ⟨j.val,lt_of_lt_of_le j.isLt (bubble_count_bound _)⟩ q.2

theorem field_sides_body (ops : Semantics) (operations : Operations)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (selected : polynomial.FieldSelection)
    (hm : selected.mode.val < 3) (hp : selected.phase.val < 2) (he : selected.element.val < 9)
    (fractional : U32) (hF : fractional.val ≤ 256) (ctx : Context) (out : Raw) (side : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Unit Refusal × Context × Raw))
    (actual : polynomial.field_sides_loop.body packet dual selected fractional ctx out side=ok flow) :
    AddStep tensorRational MutationOutput (sideContribution packet dual selected hm hp he fractional) 0 out side flow := by
  unfold polynomial.field_sides_loop.body at actual
  by_cases active : side < 2#usize
  · have hs : side.val < 2 := by scalar_tac
    rw [if_pos active] at actual
    cases sideCall : polynomial.field_side ctx out packet dual selected fractional side with
    | fail error => simp only [sideCall,bind_tc_fail] at actual; cases actual
    | div => simp only [sideCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,next,result⟩
      cases returned with
      | Err error =>
        simp only [sideCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok resultUnit =>
        cases resultUnit
        have meaning := field_side_successful ops operations ctx out result packet dual selected hm hp he
          fractional hF side hs next sideCall
        simp only [sideCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := side) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=side.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedVal,?_⟩
        have wordEq : MomentCalls.indexWord (⟨side.val,hs⟩ : Fin 2) (by decide)=side :=
          UScalar.eq_imp _ _ rfl
        intro q
        simp only [sideContribution,Nat.sub_zero]
        rw [wordEq]
        exact meaning q
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem field_sides_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (initial out : Raw) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256) (next : Context)
    (actual : polynomial.field_sides ctx initial packet dual selected fractional=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+∑ side,sideContribution packet dual selected hm hp he fractional side q := by
  exact add_loop_successful tensorRational MutationOutput (sideContribution packet dual selected hm hp he fractional) 0
    (fun c a side => polynomial.field_sides_loop.body packet dual selected fractional c a side)
    (fun c a side flow called => field_sides_body ops operations packet dual selected hm hp he fractional hF c a side flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩

theorem field_bubbles_body (ops : Semantics) (operations : Operations)
    (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords) (selected : polynomial.FieldSelection)
    (hm : selected.mode.val < 3) (hp : selected.phase.val < 2) (he : selected.element.val < 9)
    (fractional : U32) (hF : fractional.val ≤ 256) (ctx : Context) (out : Raw) (j : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : polynomial.field_loop.body packet dual selected.mode selected.phase selected.element
      selected.transverse selected.correction fractional (bubbleCountWord selected.correction) ctx out j=ok flow) :
    AddStep tensorRational ArrayOutput (fieldBubbleContribution packet dual selected hm hp he fractional) 0 out j flow := by
  unfold polynomial.field_loop.body at actual
  by_cases active : j < bubbleCountWord selected.correction
  · have countValue := bubble_count_word selected.correction
    have hj : j.val < bubbleCount selected.correction := by scalar_tac
    have hj7 : j.val < 7 := lt_of_lt_of_le hj (bubble_count_bound _)
    rw [if_pos active] at actual
    cases bubbleCall : polynomial.field_bubble ctx out packet dual selected fractional j with
    | fail error => simp only [bubbleCall,bind_tc_fail] at actual; cases actual
    | div => simp only [bubbleCall,bind_tc_div] at actual; cases actual
    | ok triple =>
      rcases triple with ⟨returned,next,result⟩
      cases returned with
      | Err error =>
        simp only [bubbleCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok resultUnit =>
        cases resultUnit
        have meaning := field_bubble_successful ops operations ctx out result packet dual selected hm hp he fractional hF
          j hj next bubbleCall
        simp only [bubbleCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=j.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedVal,?_⟩
        intro q
        simpa only [fieldBubbleContribution,Nat.sub_zero] using meaning q
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    have countValue := bubble_count_word selected.correction
    exact ⟨by scalar_tac,rfl⟩

theorem field_bubbles_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (initial out : Raw) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256) (next : Context)
    (actual : polynomial.field_loop ctx packet dual selected.mode selected.phase selected.element
      selected.transverse selected.correction fractional initial (bubbleCountWord selected.correction) 0#usize=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=tensorRational initial q+∑ j,fieldBubbleContribution packet dual selected hm hp he fractional j q := by
  exact add_loop_successful tensorRational ArrayOutput (fieldBubbleContribution packet dual selected hm hp he fractional) 0
    (fun c a j => polynomial.field_loop.body packet dual selected.mode selected.phase selected.element
      selected.transverse selected.correction fractional (bubbleCountWord selected.correction) c a j)
    (fun c a j flow called => field_bubbles_body ops operations packet dual selected hm hp he fractional hF c a j flow called)
    ctx initial out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩

theorem field_coefficients_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (out : Raw) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256) (next : Context)
    (actual : polynomial.field ctx packet dual selected fractional=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=(∑ side,sideContribution packet dual selected hm hp he fractional side q)+
      ∑ j,fieldBubbleContribution packet dual selected hm hp he fractional j q := by
  unfold polynomial.field at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  obtain ⟨⟨returned,middle,sides⟩,sidesCall,remaining⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at remaining
  cases returned with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at remaining
    cases remaining
  | Ok resultUnit =>
    cases resultUnit
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at remaining
    have choice : (if selected.correction then ok (true,7#usize) else ok (false,5#usize))=
        (ok (selected.correction,bubbleCountWord selected.correction) : Result (Bool × Usize)) := by
      cases selected.correction <;> rfl
    rw [choice,bind_tc_ok,uncurry_apply_pair] at remaining
    have sideMeaning := field_sides_successful ops operations ctx rawZero sides packet dual selected hm hp he
      fractional hF middle sidesCall
    have bubbleMeaning := field_bubbles_successful ops operations middle sides out packet dual selected hm hp he
      fractional hF next remaining
    intro q
    rw [bubbleMeaning q,sideMeaning q]
    simp only [raw_zero_meaning ops,zero_add]

def hatPolynomial (side : Usize) : Polynomial ℚ :=
  ∑ i : Fin 10,Polynomial.monomial i.val (hatCoefficient side i)

theorem hat_polynomial_zero : hatPolynomial 0#usize=1-Polynomial.X := by
  norm_num [hatPolynomial,hatCoefficient,Fin.sum_univ_succ,Polynomial.monomial_one_one_eq_X,sub_eq_add_neg]

theorem hat_polynomial_one : hatPolynomial 1#usize=Polynomial.X := by
  have nonzero : (1#usize : Usize)≠0#usize := by scalar_tac
  norm_num [hatPolynomial,hatCoefficient,nonzero,Fin.sum_univ_succ,Polynomial.monomial_one_one_eq_X]

def meshNode (element : Fin 9) (side : Fin 2) : Fin 10 :=
  ⟨element.val+side.val,by have := element.isLt; have := side.isLt; omega⟩

theorem mesh_node_zero (element : Fin 9) : meshNode element 0=element.castSucc := Fin.ext (by simp [meshNode])
theorem mesh_node_one (element : Fin 9) : meshNode element 1=element.succ := Fin.ext (by simp [meshNode])

theorem local_shape_basis (n : ℕ) (hn : n ≤ 7) (nodal : Fin 10 → ℚ)
    (b : Fin 9 → Fin n → ℚ) (e : Fin 9) :
    localShape n nodal b e=
      (∑ side : Fin 2,Polynomial.C (nodal (meshNode e side))*
        hatPolynomial (MomentCalls.indexWord side (by decide)))+
      ∑ j : Fin n,Polynomial.C (b e j)*bubblePolynomial ⟨j.val,lt_of_lt_of_le j.isLt hn⟩ := by
  have zeroWord : MomentCalls.indexWord (0 : Fin 2) (by decide)=0#usize := UScalar.eq_imp _ _ rfl
  have oneWord : MomentCalls.indexWord (1 : Fin 2) (by decide)=1#usize := UScalar.eq_imp _ _ rfl
  have hats : (∑ side : Fin 2,Polynomial.C (nodal (meshNode e side))*
      hatPolynomial (MomentCalls.indexWord side (by decide)))=
      (1-Polynomial.X)*Polynomial.C (nodal e.castSucc)+Polynomial.X*Polynomial.C (nodal e.succ) := by
    rw [Fin.sum_univ_two,zeroWord,oneWord,hat_polynomial_zero,hat_polynomial_one,mesh_node_zero,mesh_node_one]
    ring
  rw [hats]
  simp only [localShape,bubble_polynomial]

def basisPolynomial (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (t : Fin 3) : Polynomial ℚ :=
  (∑ side : Fin 2,Polynomial.C (nodePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
      selected.transverse selected.correction (sideNode selected he side) t)*
    hatPolynomial (MomentCalls.indexWord side (by decide)))+
  ∑ j : Fin (bubbleCount selected.correction),Polynomial.C
    (coordinatePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩ selected.transverse selected.correction
      (bubbleCoordinate selected he j.val j.isLt) t)*
    bubblePolynomial ⟨j.val,lt_of_lt_of_le j.isLt (bubble_count_bound _)⟩

theorem basis_polynomial (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (t : Fin 3) :
    basisPolynomial packet dual selected hm hp he t=
      fieldPolynomial (OriginalWords.cellData packet dual) ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction t ⟨selected.element.val,he⟩ := by
  rcases selected with ⟨mode,phase,element,transverse,correction⟩
  cases correction with
  | false =>
    let a := fun node => selectedPrimal packet dual ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ transverse node
    change basisPolynomial packet dual ⟨mode,phase,element,transverse,false⟩ hm hp he t=
      primalLocal (TensorCell.interpolate (a 0) (a 1) (a 2) t) ⟨element.val,he⟩
    unfold basisPolynomial primalLocal
    rw [local_shape_basis 5 (by decide)]
    apply congrArg₂ (fun p q : Polynomial ℚ => p+q)
    · apply Finset.sum_congr rfl
      intro side _
      congr 1
      rw [primal_node_interpolate]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [coordinate_power_primal]
      rfl
  | true =>
    let a := fun node => selectedDual packet dual ⟨mode.val,hm⟩ ⟨phase.val,hp⟩ transverse node
    change basisPolynomial packet dual ⟨mode,phase,element,transverse,true⟩ hm hp he t=
      dualLocal (TensorCell.interpolate (a 0) (a 1) (a 2) t) ⟨element.val,he⟩
    unfold basisPolynomial dualLocal
    rw [local_shape_basis 7 (by decide)]
    apply congrArg₂ (fun p q : Polynomial ℚ => p+q)
    · apply Finset.sum_congr rfl
      intro side _
      congr 1
      rw [dual_node_interpolate]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [coordinate_power_dual]
      rfl

theorem weighted_monomial_sum {J : Type} [Fintype J] (weights : J → ℚ) (coefficients : J → Fin 10 → ℚ) :
    (∑ i : Fin 10,∑ j,Polynomial.monomial i.val (weights j*coefficients j i))=
      ∑ j,Polynomial.C (weights j)*(∑ i : Fin 10,Polynomial.monomial i.val (coefficients j i)) := by
  classical
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,Polynomial.C_mul_monomial]

theorem polynomial_two_sums {N : Usize} {J K : Type} [Fintype J] [Fintype K] (value : Row N)
    (a : J → ℚ) (b : K → ℚ) (f : J → Fin 10 → ℚ) (g : K → Fin 10 → ℚ)
    (meaning : ∀ i,rowRational value i=(∑ j,a j*f j i)+∑ k,b k*g k i) :
    rowPolynomial value=(∑ j,Polynomial.C (a j)*(∑ i : Fin 10,Polynomial.monomial i.val (f j i)))+
      ∑ k,Polynomial.C (b k)*(∑ i : Fin 10,Polynomial.monomial i.val (g k i)) := by
  classical
  simp only [rowPolynomial,meaning,map_add,map_sum,Finset.sum_add_distrib]
  rw [weighted_monomial_sum,weighted_monomial_sum]

theorem field_successful (ops : Semantics) (operations : Operations) (ctx : Context)
    (out : Raw) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (selected : polynomial.FieldSelection) (hm : selected.mode.val < 3) (hp : selected.phase.val < 2)
    (he : selected.element.val < 9) (fractional : U32) (hF : fractional.val ≤ 256) (next : Context)
    (actual : polynomial.field ctx packet dual selected fractional=ok (.Ok out,next)) (t : Fin 3) :
    tensorPolynomial out t=Polynomial.C (shapeDenominator fractional)*
      fieldPolynomial (OriginalWords.cellData packet dual) ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩
        selected.transverse selected.correction t ⟨selected.element.val,he⟩ := by
  let sideWeights := fun side : Fin 2 => shapeDenominator fractional*
    nodePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩ selected.transverse selected.correction
      (sideNode selected he side) t
  let bubbleWeights := fun j : Fin (bubbleCount selected.correction) => shapeDenominator fractional*
    coordinatePower packet dual ⟨selected.mode.val,hm⟩ ⟨selected.phase.val,hp⟩ selected.transverse selected.correction
      (bubbleCoordinate selected he j.val j.isLt) t
  have meaning := field_coefficients_successful ops operations ctx out packet dual selected hm hp he fractional hF next actual
  have coefficients (i : Fin 10) : rowRational (entry out t) i=
      (∑ side,sideWeights side*hatCoefficient (MomentCalls.indexWord side (by decide)) i)+
      ∑ j,bubbleWeights j*bubbleCoefficient ⟨j.val,lt_of_lt_of_le j.isLt (bubble_count_bound _)⟩ i := by
    exact meaning (t,i)
  have poly := polynomial_two_sums (entry out t) sideWeights bubbleWeights
    (fun side i => hatCoefficient (MomentCalls.indexWord side (by decide)) i)
    (fun j i => bubbleCoefficient ⟨j.val,lt_of_lt_of_le j.isLt (bubble_count_bound _)⟩ i) coefficients
  rw [← basis_polynomial packet dual selected hm hp he t]
  calc
    _=(∑ side : Fin 2,Polynomial.C (sideWeights side)*hatPolynomial (MomentCalls.indexWord side (by decide)))+
        ∑ j : Fin (bubbleCount selected.correction),Polynomial.C (bubbleWeights j)*
          bubblePolynomial ⟨j.val,lt_of_lt_of_le j.isLt (bubble_count_bound _)⟩ := poly
    _=_ := by
      simp only [sideWeights,bubbleWeights,basisPolynomial,map_mul,mul_add,Finset.mul_sum,mul_assoc]

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction.temporal_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction.temporal_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction.field_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldReconstruction.field_successful
