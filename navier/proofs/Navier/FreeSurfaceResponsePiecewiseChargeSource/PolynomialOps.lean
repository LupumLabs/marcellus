import Navier.FreeSurfaceResponsePiecewiseChargeSource.FieldCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.Moments
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ReconstructionOperations

/-! Exact meanings of the emitted polynomial operations. Derivatives in theta
contain no physical duration factor. Source arithmetic hypotheses are local
development interfaces, not runtime certificates. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps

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

@[reducible] def mapRowBody {N O : Usize}
    (calculate : Context → Integer N → Result (core.result.Result (Integer O) Refusal × Context))
    (value : Row N) (ctx : Context) (out : Row O) (i : Usize) :
    Result (ControlFlow (Context × Row O × Usize)
      (core.result.Result Unit Refusal × Context × Row O)) := do
  if i < 10#usize then
    let input ← Array.index_usize value i
    let (returned,next) ← calculate ctx input
    let branch ← core.result.Result.Insts.CoreOpsTry.branch returned
    match branch with
    | .Continue result =>
      let updated ← Array.update out i result
      let advanced ← i+1#usize
      ok (.cont (next,updated,advanced))
    | .Break residual =>
      let error ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
      ok (.done (error,next,out))
  else ok (.done (.Ok (),ctx,out))

theorem map_row_body {N O : Usize}
    (calculate : Context → Integer N → Result (core.result.Result (Integer O) Refusal × Context))
    (transform : ℚ → ℚ)
    (meaning : ∀ ctx input output next,calculate ctx input=ok (.Ok output,next) →
      rational output=transform (rational input))
    (value : Row N) (ctx : Context) (out : Row O) (i : Usize)
    (flow : ControlFlow (Context × Row O × Usize)
      (core.result.Result Unit Refusal × Context × Row O))
    (actual : mapRowBody calculate value ctx out i=ok flow) :
    WriteStep rowRational MutationOutput (fun j q : Fin 10 => q.val=j.val)
      (fun q => transform (rowRational value q)) 0 out i flow := by
  unfold mapRowBody at actual
  by_cases active : i < 10#usize
  · have hi : i.val < 10 := by scalar_tac
    rw [if_pos active,entry_call value i hi,bind_tc_ok] at actual
    cases called : calculate ctx (entry value ⟨i.val,hi⟩) with
    | fail error => simp only [called,bind_tc_fail] at actual; cases actual
    | div => simp only [called,bind_tc_div] at actual; cases actual
    | ok pair =>
      rcases pair with ⟨returned,next⟩
      cases returned with
      | Err error =>
        simp only [called,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok result =>
        have resultMeaning := meaning ctx _ result next called
        simp only [called,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        rw [update_call out i hi result,bind_tc_ok] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=i.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedVal,?_⟩
        intro q
        change rational (entry (out.set i result) q)=_
        rw [entry_set]
        by_cases same : q.val=i.val
        · have sameIndex : q=⟨i.val,hi⟩ := Fin.ext same
          subst q
          rw [if_pos rfl,if_pos (by omega)]
          exact resultMeaning
        · rw [if_neg same,if_neg (by omega : ¬q.val=i.val-0)]
          rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem map_row_successful {N O : Usize}
    (calculate : Context → Integer N → Result (core.result.Result (Integer O) Refusal × Context))
    (transform : ℚ → ℚ)
    (meaning : ∀ ctx input output next,calculate ctx input=ok (.Ok output,next) →
      rational output=transform (rational input))
    (value : Row N) (ctx : Context) (initial out : Row O) (next : Context)
    (actual : loop (fun (c,a,i) => mapRowBody calculate value c a i)
      (ctx,initial,0#usize)=ok (.Ok (),next,out)) :
    ∀ q,rowRational out q=transform (rowRational value q) := by
  have result := write_loop_successful rowRational MutationOutput
    (fun j q : Fin 10 => q.val=j.val) (fun q => transform (rowRational value q)) 0
    (fun c a i => mapRowBody calculate value c a i)
    (fun c a i flow called => map_row_body calculate transform meaning value c a i flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  simpa only [if_pos (show ∃ j : Fin 10,q.val=j.val from ⟨q,rfl⟩)] using result q

theorem promote_row_body_call (value : Row 16#usize) (ctx : Context) (out : Row 160#usize) (i : Usize) :
    polynomial.promote_row_loop.body value ctx out i=
      mapRowBody (fun c input => arithmetic.Context.widen c input) value ctx out i := by
  unfold polynomial.promote_row_loop.body mapRowBody
  split_ifs
  · congr 1
    funext input
    congr 1
    funext ⟨returned,next⟩
    simp only [uncurry_apply_pair]
    cases returned <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  · rfl

theorem promote_row_successful (ops : Semantics) (ctx : Context) (initial out : Row 160#usize)
    (value : Row 16#usize) (next : Context)
    (actual : polynomial.promote_row ctx initial value=ok (.Ok (),next,out)) :
    ∀ q,rowRational out q=rowRational value q := by
  apply map_row_successful (fun c input => arithmetic.Context.widen c input) id
    (fun c input output final called => congrArg (fun z : ℤ => (z : ℚ)) (ops.widen c input output final called))
    value ctx initial out next
  simpa only [polynomial.promote_row,polynomial.promote_row_loop,promote_row_body_call] using actual

theorem promote_body (ops : Semantics) (value : Raw) (ctx : Context) (out : Flux) (t : Usize)
    (flow : ControlFlow (Context × Flux × Usize) (core.result.Result Flux Refusal × Context))
    (actual : polynomial.promote_loop.body value ctx out t=ok flow) :
    WriteStep tensorRational ArrayOutput (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val)
      (tensorRational value) 0 out t flow := by
  unfold polynomial.promote_loop.body at actual
  by_cases active : t < 3#usize
  · have ht : t.val < 3 := by scalar_tac
    obtain ⟨⟨old,back⟩,borrowed,oldValue,backEq⟩ := spec_imp_exists
      (Array.index_mut_usize_spec out t (by simpa only [Array.length,out.property,
        show (3#usize : Usize).val=3 from rfl] using ht))
    subst back
    rw [if_pos active,borrowed,bind_tc_ok,uncurry_apply_pair,entry_call value t ht,bind_tc_ok] at actual
    cases rowCall : polynomial.promote_row ctx old (entry value ⟨t.val,ht⟩) with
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
        have meaning := promote_row_successful ops ctx old result _ next rowCall
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=t.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedVal,?_⟩
        rintro ⟨time,space⟩
        change rowRational (entry (out.set t result) time) space=_
        rw [entry_set]
        by_cases same : time.val=t.val
        · have sameIndex : time=⟨t.val,ht⟩ := Fin.ext same
          subst time
          rw [if_pos rfl,if_pos (by omega)]
          exact meaning space
        · rw [if_neg same,if_neg (by omega : ¬time.val=t.val-0)]
          rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem promote_successful (ops : Semantics) (ctx : Context) (value : Raw) (out : Flux) (next : Context)
    (actual : polynomial.promote ctx value=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=tensorRational value q := by
  unfold polynomial.promote at actual
  rw [Moments.flux_zero_call,bind_tc_ok] at actual
  have meaning := write_loop_successful tensorRational ArrayOutput
    (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val) (tensorRational value) 0
    (fun c a t => polynomial.promote_loop.body value c a t)
    (fun c a t flow called => promote_body ops value c a t flow called)
    ctx Moments.fluxZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  intro q
  simpa only [if_pos (show ∃ j : Fin 3,q.1.val=j.val from ⟨q.1,rfl⟩)] using meaning q

theorem promote_polynomial (ops : Semantics) (ctx : Context) (value : Raw) (out : Flux) (next : Context)
    (actual : polynomial.promote ctx value=ok (.Ok out,next)) (t : Fin 3) :
    tensorPolynomial out t=tensorPolynomial value t := by
  apply row_polynomial_ext
  intro i
  exact promote_successful ops ctx value out next actual (t,i)

theorem theta_row_body_call (value : Row 16#usize) (multiplier : U64)
    (ctx : Context) (out : Row 16#usize) (i : Usize) :
    polynomial.theta_derivative_row_loop.body value multiplier ctx out i=
      mapRowBody (fun c input => arithmetic.Context.scale c input multiplier) value ctx out i := by
  unfold polynomial.theta_derivative_row_loop.body mapRowBody
  split_ifs
  · congr 1
    funext input
    congr 1
    funext ⟨returned,next⟩
    simp only [uncurry_apply_pair]
    cases returned <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  · rfl

theorem theta_row_successful (ops : Semantics) (ctx : Context) (initial out value : Row 16#usize)
    (multiplier : U64) (next : Context)
    (actual : polynomial.theta_derivative_row ctx initial value multiplier=ok (.Ok (),next,out)) :
    ∀ q,rowRational out q=rowRational value q*(multiplier.val : ℚ) := by
  apply map_row_successful (fun c input => arithmetic.Context.scale c input multiplier)
    (fun x => x*(multiplier.val : ℚ))
    (fun c input output final called => scale_rational ops c input output multiplier final called)
    value ctx initial out next
  simpa only [polynomial.theta_derivative_row,polynomial.theta_derivative_row_loop,theta_row_body_call] using actual

theorem top_row_body (ops : Semantics) (value : Row 16#usize) (ctx : Context)
    (out : Integer 16#usize) (i : Usize)
    (flow : ControlFlow (Context × Integer 16#usize × Usize)
      (core.result.Result Unit Refusal × Context × Integer 16#usize))
    (actual : polynomial.top_row_loop.body value ctx out i=ok flow) :
    AddStep (fun word (_ : Unit) => rational word) MutationOutput
      (fun j (_ : Unit) => rowRational value j) 0 out i flow := by
  unfold polynomial.top_row_loop.body at actual
  by_cases active : i < 10#usize
  · have hi : i.val < 10 := by scalar_tac
    rw [if_pos active,entry_call value i hi,bind_tc_ok] at actual
    cases added : arithmetic.Context.add ctx out (entry value ⟨i.val,hi⟩) with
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
      | Ok result =>
        have meaning := add_rational ops ctx out _ result next added
        simp only [added,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=i.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        exact ⟨by omega,by omega,advancedVal,by intro q; exact meaning⟩
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem top_row_successful (ops : Semantics) (ctx : Context) (initial out : Integer 16#usize)
    (value : Row 16#usize) (next : Context)
    (actual : polynomial.top_row ctx initial value=ok (.Ok (),next,out)) :
    rational out=rational initial+∑ i,rowRational value i := by
  have meaning := add_loop_successful (fun word (_ : Unit) => rational word) MutationOutput
    (fun j (_ : Unit) => rowRational value j) 0
    (fun c a i => polynomial.top_row_loop.body value c a i)
    (fun c a i flow called => top_row_body ops value c a i flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  exact meaning ()

def topContribution (value : Raw) (t q : Fin 3) : ℚ :=
  if q=t then ∑ i,rowRational (entry value t) i else 0

theorem top_body (ops : Semantics) (value : Raw) (ctx : Context) (out : TimeValues) (t : Usize)
    (flow : ControlFlow (Context × TimeValues × Usize)
      (core.result.Result TimeValues Refusal × Context))
    (actual : polynomial.top_loop.body value ctx out t=ok flow) :
    AddStep timeRational ArrayOutput (topContribution value) 0 out t flow := by
  unfold polynomial.top_loop.body at actual
  by_cases active : t < 3#usize
  · have ht : t.val < 3 := by scalar_tac
    obtain ⟨⟨old,back⟩,borrowed,oldValue,backEq⟩ := spec_imp_exists
      (Array.index_mut_usize_spec out t (by simpa only [Array.length,out.property,
        show (3#usize : Usize).val=3 from rfl] using ht))
    have oldEq : old=entry out ⟨t.val,ht⟩ := oldValue
    subst back
    rw [if_pos active,borrowed,bind_tc_ok,uncurry_apply_pair,entry_call value t ht,bind_tc_ok] at actual
    cases rowCall : polynomial.top_row ctx old (entry value ⟨t.val,ht⟩) with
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
        have meaning := top_row_successful ops ctx old result _ next rowCall
        simp only [rowCall,bind_tc_ok,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch] at actual
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=t.val+1 := by scalar_tac
        rw [advanceCall,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedVal,?_⟩
        intro q
        change rational (entry (out.set t result) q)=timeRational out q+
          topContribution value ⟨t.val-0,by omega⟩ q
        rw [entry_set]
        by_cases same : q.val=t.val
        · have sameIndex : q=⟨t.val,ht⟩ := Fin.ext same
          subst q
          simpa [topContribution,oldEq,timeRational,timeInteger] using meaning
        · have ne : q≠⟨t.val-0,by omega⟩ := by
            intro h
            apply same
            simpa only [Nat.sub_zero] using congrArg Fin.val h
          simp only [if_neg same,topContribution,if_neg ne,add_zero]
          rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem row_polynomial_eval_one {N : Usize} (value : Row N) :
    (rowPolynomial value).eval 1=∑ i,rowRational value i := by
  simp only [rowPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one]

theorem top_successful (ops : Semantics) (ctx : Context) (value : Raw)
    (out : TimeValues) (next : Context)
    (actual : polynomial.top ctx value=ok (.Ok out,next)) :
    ∀ t,timeRational out t=(tensorPolynomial value t).eval 1 := by
  unfold polynomial.top at actual
  rw [row_zero_call,bind_tc_ok] at actual
  have meaning := add_loop_successful timeRational ArrayOutput (topContribution value) 0
    (fun c a t => polynomial.top_loop.body value c a t)
    (fun c a t flow called => top_body ops value c a t flow called)
    ctx timeValueZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  intro t
  simpa [row_zero_meaning ops,topContribution,tensorPolynomial,row_polynomial_eval_one] using meaning t

/-- The exact Q32 width returned by the emitted helper, interpreted in spatial units. -/
def actualWidth (element : Usize) : ℚ :=
  match polynomial.width element with
  | ok word => (word.val : ℚ)/4294967296
  | _ => 0

theorem actual_width_call (element : Usize) (word : U64)
    (actual : polynomial.width element=ok word) : actualWidth element=(word.val : ℚ)/4294967296 := by
  simp only [actualWidth,actual]

theorem actual_width (element : Usize) (inside : element.val<9) :
    actualWidth element=Navier.FreeSurface.PiecewiseCharge.width ⟨element.val,inside⟩ := by
  rw [actual_width_call element _ (MomentCalls.width_call element inside)]
  change (ChartMoments.widthWord ⟨element.val,inside⟩ : ℚ)/4294967296=_
  simpa only [show (2 : ℚ)^32=4294967296 by norm_num] using ChartMoments.width_word ⟨element.val,inside⟩

private theorem scalar_mul_successful {ty : UScalarTy} (a b out : UScalar ty)
    (actual : a*b=ok out) : out.val=a.val*b.val := by
  have law := UScalar.mul_equiv a b
  change UScalar.mul a b=ok out at actual
  rw [actual] at law
  exact law.2.1

private theorem divide_rational (ops : Operations) {N : Usize} (ctx : Context)
    (input output : Integer N) (divisor : U64) (next : Context)
    (actual : arithmetic.Context.divide_word ctx input divisor=ok (.Ok output,next)) :
    0<divisor.val ∧ rational output=rational input/(divisor.val : ℚ) := by
  obtain ⟨positive,meaning⟩ := ops.divide_word ctx input divisor output next actual
  refine ⟨positive,?_⟩
  apply (eq_div_iff (by exact_mod_cast Nat.ne_of_gt positive : (divisor.val : ℚ)≠0)).2
  have cast := congrArg (fun z : ℤ => (z : ℚ)) meaning
  simpa only [rational,Int.cast_mul,Int.cast_natCast] using cast

def derivativeCoefficient (value : Row 16#usize) (element : Usize) (q : Fin 10) : ℚ :=
  if h : q.val+1<10 then
    rowRational value ⟨q.val+1,h⟩*(q.val+1)/actualWidth element else 0

theorem derivative_row_body (ops : Semantics) (extra : Operations)
    (value : Row 16#usize) (element : Usize) (ctx : Context) (out : Row 16#usize) (i : Usize)
    (flow : ControlFlow (Context × Row 16#usize × Usize)
      (core.result.Result Unit Refusal × Context × Row 16#usize))
    (actual : polynomial.derivative_row_loop.body value element ctx out i=ok flow) :
    WriteStep rowRational MutationOutput (fun j : Fin 9 => fun q : Fin 10 => q.val=j.val)
      (derivativeCoefficient value element) 1 out i flow := by
  unfold polynomial.derivative_row_loop.body at actual
  by_cases active : i<10#usize
  · have hi : i.val<10 := by scalar_tac
    rw [if_pos active,entry_call value i hi,bind_tc_ok] at actual
    obtain ⟨width,widthCall,actual⟩ := bind_success _ _ _ actual
    obtain ⟨⟨divided,afterDivide⟩,divideCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases divided with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok divided =>
      have dividedMeaning := divide_rational extra ctx _ divided width afterDivide divideCall
      have castValue : (UScalar.cast .U64 i).val=i.val := by
        apply UScalar.cast_val_mod_pow_of_inBounds_eq
        change i.val<2^64
        omega
      have powerCall : (1#u64 <<< 32#i32 : Result U64)=ok 4294967296#u64 := rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok,lift,powerCall] at actual
      obtain ⟨factor,factorCall,actual⟩ := bind_success _ _ _ actual
      have factorValue : factor.val=i.val*4294967296 := by
        simpa only [castValue,show (4294967296#u64 : U64).val=4294967296 from rfl] using
          scalar_mul_successful _ _ _ factorCall
      obtain ⟨⟨scaled,afterScale⟩,scaleCall,actual⟩ := bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases scaled with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok scaled =>
        simp only [bind_tc_ok] at actual
        have scaledMeaning := scale_rational ops afterDivide divided scaled factor afterScale scaleCall
        obtain ⟨position,positionCall,actual⟩ := bind_success _ _ _ actual
        have positionLaw := UScalar.sub_equiv i 1#usize
        rw [positionCall] at positionLaw
        have lower : 1 ≤ i.val := by simpa only [show (1#usize : Usize).val=1 from rfl] using positionLaw.1
        have positionSplit : i.val=position.val+1 := by simpa only [show (1#usize : Usize).val=1 from rfl] using positionLaw.2.1
        have positionValue : position.val=i.val-1 := by omega
        rw [update_call out position (by change position.val<10; omega) scaled,bind_tc_ok] at actual
        obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
        have advanceLaw := UScalar.add_equiv i 1#usize
        rw [advanceCall] at advanceLaw
        have advancedValue : advanced.val=i.val+1 := by simpa using advanceLaw.2.1
        simp only [Result.ok.injEq] at actual
        subst flow
        refine ⟨by omega,lower,advancedValue,?_⟩
        intro q
        change rational (entry (out.set position scaled) q)=_
        rw [entry_set]
        by_cases same : q.val=position.val
        · rw [if_pos same,if_pos (by change q.val=i.val-1; omega)]
          have source : (⟨i.val,hi⟩ : Fin 10)=⟨q.val+1,by omega⟩ := Fin.ext (by change i.val=q.val+1; omega)
          rw [derivativeCoefficient,dif_pos (by omega),←source]
          change rational scaled=rational (entry value ⟨i.val,hi⟩)*(q.val+1)/actualWidth element
          have degreeEq : q.val+1=i.val := by omega
          have degreeEqQ : (q.val : ℚ)+1=(i.val : ℚ) := by exact_mod_cast degreeEq
          rw [degreeEqQ]
          rw [scaledMeaning,dividedMeaning.2,actual_width_call element width widthCall,factorValue]
          have widthNonzero : (width.val : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt dividedMeaning.1
          push_cast
          field_simp
        · rw [if_neg same,if_neg (by omega : ¬q.val=i.val-1)]
          rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem derivative_row_successful (ops : Semantics) (extra : Operations)
    (ctx : Context) (initial out value : Row 16#usize) (element : Usize) (next : Context)
    (actual : polynomial.derivative_row ctx initial value element=ok (.Ok (),next,out)) :
    ∀ q,rowRational out q=if q.val<9 then derivativeCoefficient value element q else rowRational initial q := by
  have meaning := write_loop_successful rowRational MutationOutput
    (fun j : Fin 9 => fun q : Fin 10 => q.val=j.val) (derivativeCoefficient value element) 1
    (fun c a i => polynomial.derivative_row_loop.body value element c a i)
    (fun c a i flow called => derivative_row_body ops extra value element c a i flow called)
    ctx initial out 1#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  have hit : (∃ j : Fin 9,q.val=j.val) ↔ q.val<9 := by
    constructor
    · rintro ⟨j,same⟩; omega
    · intro h; exact ⟨⟨q.val,h⟩,rfl⟩
  simpa only [hit] using meaning q

def integralCoefficient (value : Row 16#usize) (element : Usize) (q : Fin 10) : ℚ :=
  rowRational value ⟨q.val-1,by have := q.isLt; omega⟩*actualWidth element/q.val

private theorem integer_clone_call {N : Usize} (word : Integer N) :
    free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone word=ok word := by
  have same : free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone word=
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone word := rfl
  rw [same]
  exact Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.clone_spec word

theorem primitive_row_body (ops : Semantics) (extra : Operations)
    (value : Row 16#usize) (element : Usize) (ctx : Context) (out : Row 16#usize) (i : Usize)
    (flow : ControlFlow (Context × Row 16#usize × Usize)
      (core.result.Result Unit Refusal × Context × Row 16#usize))
    (actual : polynomial.primitive_row_loop.body value element ctx out i=ok flow) :
    WriteStep rowRational MutationOutput (fun j : Fin 9 => fun q : Fin 10 => q.val=j.val+1)
      (integralCoefficient value element) 0 out i flow := by
  unfold polynomial.primitive_row_loop.body at actual
  by_cases active : i<9#usize
  · have hi : i.val<9 := by scalar_tac
    have hi10 : i.val<10 := by omega
    rw [if_pos active,entry_call value i hi10,bind_tc_ok] at actual
    have powerCall : (1#u64 <<< 32#i32 : Result U64)=ok 4294967296#u64 := rfl
    rw [powerCall,bind_tc_ok] at actual
    simp only [lift,bind_tc_ok] at actual
    have castValue : (UScalar.cast .U64 i).val=i.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change i.val<2^64
      omega
    obtain ⟨degree,degreeCall,actual⟩ := bind_success _ _ _ actual
    have degreeLaw := UScalar.add_equiv (UScalar.cast .U64 i) 1#u64
    rw [degreeCall] at degreeLaw
    have degreeValue : degree.val=i.val+1 := by simpa only [castValue,show (1#u64 : U64).val=1 from rfl] using degreeLaw.2.1
    obtain ⟨factor,factorCall,actual⟩ := bind_success _ _ _ actual
    have factorValue : factor.val=4294967296*(i.val+1) := by
      simpa only [degreeValue,show (4294967296#u64 : U64).val=4294967296 from rfl] using
        scalar_mul_successful _ _ _ factorCall
    obtain ⟨⟨divided,afterDivide⟩,divideCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases divided with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok divided =>
      have dividedMeaning := divide_rational extra ctx _ divided factor afterDivide divideCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨width,widthCall,actual⟩ := bind_success _ _ _ actual
      obtain ⟨⟨scaled,afterScale⟩,scaleCall,actual⟩ := bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases scaled with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok scaled =>
        simp only [bind_tc_ok] at actual
        have scaledMeaning := scale_rational ops afterDivide divided scaled width afterScale scaleCall
        obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
        have advanceLaw := UScalar.add_equiv i 1#usize
        rw [advanceCall] at advanceLaw
        have advancedValue : advanced.val=i.val+1 := by simpa using advanceLaw.2.1
        rw [update_call out advanced (by change advanced.val<10; omega) scaled,bind_tc_ok] at actual
        cases actual
        refine ⟨by omega,by omega,advancedValue,?_⟩
        intro q
        change rational (entry (out.set advanced scaled) q)=_
        rw [entry_set]
        by_cases same : q.val=advanced.val
        · rw [if_pos same,if_pos (by change q.val=i.val-0+1; omega)]
          have degreeEq : q.val=i.val+1 := by omega
          have source : (⟨q.val-1,by have := q.isLt; omega⟩ : Fin 10)=⟨i.val,hi10⟩ := Fin.ext (by change q.val-1=i.val; omega)
          rw [integralCoefficient,source]
          change rational scaled=rational (entry value ⟨i.val,hi10⟩)*actualWidth element/q.val
          rw [scaledMeaning,dividedMeaning.2,actual_width_call element width widthCall,factorValue,degreeEq]
          have degreeNonzero : (i.val : ℚ)+1≠0 := by positivity
          push_cast
          field_simp
        · rw [if_neg same,if_neg (by omega : ¬q.val=i.val-0+1)]
          rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem primitive_row_successful (ops : Semantics) (extra : Operations)
    (ctx : Context) (initial out value : Row 16#usize) (element : Usize)
    (prefixValue : Integer 16#usize) (next : Context)
    (actual : polynomial.primitive_row ctx initial value element prefixValue=ok (.Ok (),next,out)) :
    rowRational value ⟨9,by decide⟩=0 ∧
      ∀ q,rowRational out q=if q.val=0 then rational prefixValue else integralCoefficient value element q := by
  unfold polynomial.primitive_row at actual
  rw [entry_call value 9#usize (by decide),bind_tc_ok] at actual
  obtain ⟨empty,emptyCall,actual⟩ := bind_success _ _ _ actual
  cases empty with
  | false => simp at actual
  | true =>
    simp only [↓reduceIte] at actual
    rw [integer_clone_call,bind_tc_ok,update_call initial 0#usize (by decide) prefixValue,bind_tc_ok] at actual
    have zeroMag := (ops.is_zero _ true emptyCall).mp rfl
    simp only [show (9#usize : Usize).val=9 from rfl] at zeroMag
    refine ⟨?_,?_⟩
    · have integerZero : intDenote (entry value ⟨9,by decide⟩)=0 := by
        change (if (entry value ⟨9,by decide⟩).negative then -(natDenote (entry value ⟨9,by decide⟩).magnitude : ℤ)
          else (natDenote (entry value ⟨9,by decide⟩).magnitude : ℤ))=0
        rw [zeroMag]
        split_ifs <;> rfl
      change (intDenote (entry value ⟨9,by decide⟩) : ℚ)=0
      simpa only [Int.cast_zero] using congrArg (fun z : ℤ => (z : ℚ)) integerZero
    · have meaning := write_loop_successful rowRational MutationOutput
        (fun j : Fin 9 => fun q : Fin 10 => q.val=j.val+1) (integralCoefficient value element) 0
        (fun c a i => polynomial.primitive_row_loop.body value element c a i)
        (fun c a i flow called => primitive_row_body ops extra value element c a i flow called)
        ctx (initial.set 0#usize prefixValue) out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
      intro q
      have hit : (∃ j : Fin 9,q.val=j.val+1) ↔ q.val≠0 := by
        constructor
        · rintro ⟨j,same⟩; omega
        · intro h; exact ⟨⟨q.val-1,by have := q.isLt; omega⟩,by change q.val=q.val-1+1; omega⟩
      have result := meaning q
      simp only [hit] at result
      by_cases zero : q.val=0
      · rw [if_neg (by omega)] at result
        simpa only [rowRational,rowInteger,entry_set,show (0#usize : Usize).val=0 from rfl,if_pos zero] using result
      · simpa only [if_pos zero,if_neg zero] using result

theorem tensor_row_write_step {N : Usize} {n : ℕ} (within : n≤3)
    (selected : Fin 10 → Prop) (target : Fin 3 × Fin 10 → ℚ)
    (ctx : Context) (out : Tensor N) (t advanced : Usize) (row : Row N)
    (active : t.val<n) (advancedValue : advanced.val=t.val+1)
    (rowMeaning : ∀ q,rowRational row q=if selected q then target (⟨t.val,by omega⟩,q)
      else rowRational (entry out ⟨t.val,by change t.val<3; omega⟩) q) :
    WriteStep tensorRational ArrayOutput
      (fun j : Fin n => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ selected q.2)
      target 0 out t (.cont (ctx,out.set t row,advanced)) := by
  refine ⟨by omega,by omega,advancedValue,?_⟩
  rintro ⟨time,space⟩
  rw [tensor_set_row]
  by_cases same : time.val=t.val
  · rw [if_pos same]
    have indexEq : time=⟨t.val,by omega⟩ := Fin.ext same
    rw [rowMeaning]
    by_cases applies : selected space
    · rw [if_pos applies,if_pos (by change time.val=t.val-0 ∧ selected space; exact ⟨by omega,applies⟩)]
      rw [indexEq]
    · rw [if_neg applies,if_neg (by change ¬(time.val=t.val-0 ∧ selected space); tauto)]
      change rowRational (entry out ⟨t.val,by change t.val<3; omega⟩) space=rowRational (entry out time) space
      exact congrArg (fun index : Fin 3 => rowRational (entry out index) space) indexEq.symm
  · rw [if_neg same,if_neg (by change ¬(time.val=t.val-0 ∧ selected space); omega)]

theorem derivative_body (ops : Semantics) (extra : Operations)
    (value : Raw) (element : Usize) (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : polynomial.derivative_loop.body value element ctx out t=ok flow) :
    WriteStep tensorRational ArrayOutput
      (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ q.2.val<9)
      (fun q => derivativeCoefficient (entry value q.1) element q.2) 0 out t flow := by
  unfold polynomial.derivative_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
      entry_call value t ht,bind_tc_ok] at actual
    obtain ⟨⟨returned,after,row⟩,rowCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok resultUnit =>
      cases resultUnit
      have rowMeaning := derivative_row_successful ops extra ctx _ row _ element after rowCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
      have advanceLaw := UScalar.add_equiv t 1#usize
      rw [advanceCall] at advanceLaw
      have advancedValue : advanced.val=t.val+1 := by simpa using advanceLaw.2.1
      cases actual
      exact tensor_row_write_step (by decide : 3≤3) (fun q => q.val<9)
        (fun q => derivativeCoefficient (entry value q.1) element q.2)
        after out t advanced row ht advancedValue (by
          intro q
          by_cases selected : q.val<9
          · simpa only [if_pos selected] using rowMeaning q
          · simpa only [if_neg selected] using rowMeaning q)
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem derivative_coefficients (ops : Semantics) (extra : Operations)
    (ctx : Context) (value out : Raw) (element : Usize) (next : Context)
    (actual : polynomial.derivative ctx value element=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=if q.2.val<9 then derivativeCoefficient (entry value q.1) element q.2 else 0 := by
  unfold polynomial.derivative at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  have meaning := write_loop_successful tensorRational ArrayOutput
    (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ q.2.val<9)
    (fun q => derivativeCoefficient (entry value q.1) element q.2) 0
    (fun c a t => polynomial.derivative_loop.body value element c a t)
    (fun c a t flow called => derivative_body ops extra value element c a t flow called)
    ctx rawZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  rintro ⟨time,space⟩
  have hit : (∃ j : Fin 3,time.val=j.val ∧ space.val<9) ↔ space.val<9 := by
    constructor
    · rintro ⟨_,_,h⟩; exact h
    · intro h; exact ⟨time,rfl,h⟩
  simpa only [hit,raw_zero_meaning ops] using meaning (time,space)

def primitiveCoefficient (value : Raw) (element : Usize) (prefixValues : TimeValues)
    (q : Fin 3 × Fin 10) : ℚ :=
  if q.2.val=0 then timeRational prefixValues q.1 else integralCoefficient (entry value q.1) element q.2

theorem primitive_body (ops : Semantics) (extra : Operations)
    (value : Raw) (element : Usize) (prefixValues : TimeValues) (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : polynomial.primitive_loop.body value element prefixValues ctx out t=ok flow) :
    WriteStep tensorRational ArrayOutput
      (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ True)
      (primitiveCoefficient value element prefixValues) 0 out t flow ∧
    WriteStep (fun (_ : Raw) time => tensorRational value (time,⟨9,by decide⟩)) ArrayOutput
      (fun j : Fin 3 => fun time : Fin 3 => time.val=j.val) (fun _ => 0) 0 out t flow := by
  unfold polynomial.primitive_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
      entry_call value t ht,bind_tc_ok,entry_call prefixValues t ht,bind_tc_ok] at actual
    obtain ⟨⟨returned,after,row⟩,rowCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      constructor <;> rintro output ⟨final,same⟩ <;> cases same
    | Ok resultUnit =>
      cases resultUnit
      have rowMeaning := primitive_row_successful ops extra ctx _ row _ element _ after rowCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
      have advanceLaw := UScalar.add_equiv t 1#usize
      rw [advanceCall] at advanceLaw
      have advancedValue : advanced.val=t.val+1 := by simpa using advanceLaw.2.1
      cases actual
      constructor
      · apply tensor_row_write_step (by decide : 3≤3) (fun _ => True)
          (primitiveCoefficient value element prefixValues) after out t advanced row ht advancedValue
        intro q
        simpa only [if_pos trivial,primitiveCoefficient,timeRational,timeInteger] using rowMeaning.2 q
      · refine ⟨by omega,by omega,advancedValue,?_⟩
        intro time
        by_cases same : time.val=t.val
        · rw [if_pos (by change time.val=t.val-0; omega)]
          have indexEq : time=⟨t.val,ht⟩ := Fin.ext same
          rw [indexEq]
          exact rowMeaning.1
        · rw [if_neg (by change ¬time.val=t.val-0; omega)]
  · rw [if_neg active] at actual
    cases actual
    constructor <;> rintro output ⟨final,same⟩ <;> cases same <;> exact ⟨by scalar_tac,rfl⟩

theorem primitive_coefficients (ops : Semantics) (extra : Operations)
    (ctx : Context) (value out : Raw) (element : Usize) (prefixValues : TimeValues) (next : Context)
    (actual : polynomial.primitive ctx value element prefixValues=ok (.Ok out,next)) :
    (∀ time,tensorRational value (time,⟨9,by decide⟩)=0) ∧
      ∀ q,tensorRational out q=primitiveCoefficient value element prefixValues q := by
  unfold polynomial.primitive at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  constructor
  · have meaning := write_loop_successful
      (fun (_ : Raw) time => tensorRational value (time,⟨9,by decide⟩)) ArrayOutput
      (fun j : Fin 3 => fun time : Fin 3 => time.val=j.val) (fun _ => 0) 0
      (fun c a t => polynomial.primitive_loop.body value element prefixValues c a t)
      (fun c a t flow called => (primitive_body ops extra value element prefixValues c a t flow called).2)
      ctx rawZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
    intro time
    simpa only [if_pos (show ∃ j : Fin 3,time.val=j.val from ⟨time,rfl⟩)] using meaning time
  · have meaning := write_loop_successful tensorRational ArrayOutput
      (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ True)
      (primitiveCoefficient value element prefixValues) 0
      (fun c a t => polynomial.primitive_loop.body value element prefixValues c a t)
      (fun c a t flow called => (primitive_body ops extra value element prefixValues c a t flow called).1)
      ctx rawZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
    intro q
    simpa only [if_pos (show ∃ j : Fin 3,q.1.val=j.val ∧ True from ⟨q.1,rfl,trivial⟩)] using meaning q

theorem derivative_successful (ops : Semantics) (extra : Operations)
    (ctx : Context) (value out : Raw) (element : Usize) (next : Context)
    (actual : polynomial.derivative ctx value element=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=Polynomial.C (actualWidth element)⁻¹*(tensorPolynomial value time).derivative := by
  have meaning := derivative_coefficients ops extra ctx value out element next actual
  apply Polynomial.ext
  intro n
  simp only [tensorPolynomial,Polynomial.coeff_C_mul,Polynomial.coeff_derivative]
  by_cases lower : n<9
  · have hn : n<10 := by omega
    have hn1 : n+1<10 := by omega
    rw [row_coefficient (entry out time) ⟨n,hn⟩,row_coefficient (entry value time) ⟨n+1,hn1⟩]
    have atN := meaning (time,⟨n,hn⟩)
    change rowRational (entry out time) ⟨n,hn⟩=_ at atN
    rw [atN,if_pos lower,derivativeCoefficient,dif_pos hn1]
    simp only [div_eq_mul_inv]
    ring
  · have high : 9 ≤ n := by omega
    rw [row_coefficient_outside (entry value time) (n+1) (by omega)]
    simp only [zero_mul,mul_zero]
    by_cases inside : n<10
    · rw [row_coefficient (entry out time) ⟨n,inside⟩]
      have atN := meaning (time,⟨n,inside⟩)
      change rowRational (entry out time) ⟨n,inside⟩=_ at atN
      simpa only [if_neg lower] using atN
    · exact row_coefficient_outside (entry out time) n (by omega)

theorem primitive_successful (ops : Semantics) (extra : Operations)
    (ctx : Context) (value out : Raw) (element : Usize) (prefixValues : TimeValues) (next : Context)
    (actual : polynomial.primitive ctx value element prefixValues=ok (.Ok out,next)) (time : Fin 3) :
    tensorRational value (time,⟨9,by decide⟩)=0 ∧
      (tensorPolynomial out time).derivative=Polynomial.C (actualWidth element)*tensorPolynomial value time ∧
      (tensorPolynomial out time).eval 0=timeRational prefixValues time := by
  have meaning := primitive_coefficients ops extra ctx value out element prefixValues next actual
  refine ⟨meaning.1 time,?_,?_⟩
  · apply Polynomial.ext
    intro n
    simp only [tensorPolynomial,Polynomial.coeff_C_mul,Polynomial.coeff_derivative]
    by_cases lower : n<9
    · have hn : n<10 := by omega
      have hn1 : n+1<10 := by omega
      rw [row_coefficient (entry out time) ⟨n+1,hn1⟩,row_coefficient (entry value time) ⟨n,hn⟩]
      have atN := meaning.2 (time,⟨n+1,hn1⟩)
      change rowRational (entry out time) ⟨n+1,hn1⟩=_ at atN
      rw [atN,primitiveCoefficient,if_neg (by change ¬n+1=0; omega),integralCoefficient]
      have indexEq : (⟨n+1-1,by omega⟩ : Fin 10)=⟨n,hn⟩ := Fin.ext (by change n+1-1=n; omega)
      rw [indexEq]
      have nonzero : ((n+1 : ℕ) : ℚ)≠0 := by exact_mod_cast (by omega : n+1≠0)
      push_cast
      field_simp
    · have high : 9 ≤ n := by omega
      rw [row_coefficient_outside (entry out time) (n+1) (by omega)]
      simp only [zero_mul]
      by_cases inside : n<10
      · have nEq : n=9 := by omega
        subst n
        rw [row_coefficient (entry value time) ⟨9,by decide⟩]
        change 0=actualWidth element*tensorRational value (time,⟨9,by decide⟩)
        rw [meaning.1 time,mul_zero]
      · rw [row_coefficient_outside (entry value time) n (by omega),mul_zero]
  · rw [←Polynomial.coeff_zero_eq_eval_zero]
    change (rowPolynomial (entry out time)).coeff 0=timeRational prefixValues time
    rw [row_coefficient (entry out time) ⟨0,by decide⟩]
    simpa [primitiveCoefficient,tensorRational,tensorInteger,rowRational,rowInteger] using meaning.2 (time,⟨0,by decide⟩)

def thetaCoefficient (value : Raw) (q : Fin 3 × Fin 10) : ℚ :=
  if h : q.1.val+1<3 then tensorRational value (⟨q.1.val+1,h⟩,q.2)*((q.1.val+1 : ℕ) : ℚ) else 0

theorem theta_body (ops : Semantics) (value : Raw) (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : polynomial.theta_derivative_loop.body value ctx out t=ok flow) :
    WriteStep tensorRational ArrayOutput
      (fun j : Fin 2 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ True)
      (thetaCoefficient value) 0 out t flow := by
  unfold polynomial.theta_derivative_loop.body at actual
  by_cases active : t<2#usize
  · have ht : t.val<2 := by scalar_tac
    rw [if_pos active,index_mut_call out t (by change t.val<3; omega),bind_tc_ok,uncurry_apply_pair] at actual
    obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
    have advanceLaw := UScalar.add_equiv t 1#usize
    rw [advanceCall] at advanceLaw
    have advancedValue : advanced.val=t.val+1 := by simpa using advanceLaw.2.1
    have ha : advanced.val<3 := by omega
    rw [entry_call value advanced ha,bind_tc_ok] at actual
    simp only [lift,bind_tc_ok] at actual
    have castValue : (UScalar.cast .U64 advanced).val=advanced.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      change advanced.val<2^64
      omega
    obtain ⟨⟨returned,after,row⟩,rowCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok resultUnit =>
      cases resultUnit
      have rowMeaning := theta_row_successful ops ctx _ row _ _ after rowCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      cases actual
      apply tensor_row_write_step (by decide : 2≤3) (fun _ => True)
        (thetaCoefficient value) after out t advanced row ht advancedValue
      intro q
      rw [if_pos trivial,thetaCoefficient,dif_pos (by change t.val+1<3; omega)]
      have indexEq : (⟨advanced.val,ha⟩ : Fin 3)=⟨t.val+1,by omega⟩ := Fin.ext advancedValue
      simpa only [castValue,advancedValue,indexEq,tensorRational,tensorInteger,rowRational,rowInteger] using rowMeaning q
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem theta_coefficients (ops : Semantics) (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.theta_derivative ctx value=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=thetaCoefficient value q := by
  unfold polynomial.theta_derivative at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  have meaning := write_loop_successful tensorRational ArrayOutput
    (fun j : Fin 2 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ True)
    (thetaCoefficient value) 0
    (fun c a t => polynomial.theta_derivative_loop.body value c a t)
    (fun c a t flow called => theta_body ops value c a t flow called)
    ctx rawZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  rintro ⟨time,space⟩
  have result := meaning (time,space)
  by_cases selected : time.val<2
  · simpa only [if_pos (show ∃ j : Fin 2,time.val=j.val ∧ True from ⟨⟨time.val,selected⟩,rfl,trivial⟩)] using result
  · have absent : ¬∃ j : Fin 2,time.val=j.val ∧ True := by rintro ⟨j,same,_⟩; have := j.isLt; omega
    simpa only [if_neg absent,raw_zero_meaning ops,thetaCoefficient,dif_neg (by omega : ¬time.val+1<3)] using result

/-- Differentiation in theta has no physical duration multiplier. -/
theorem theta_derivative_successful (ops : Semantics) (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.theta_derivative ctx value=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=if h : time.val+1<3 then
      Polynomial.C (((time.val+1 : ℕ) : ℚ))*tensorPolynomial value ⟨time.val+1,h⟩ else 0 := by
  have meaning := theta_coefficients ops ctx value out next actual
  by_cases selected : time.val+1<3
  · rw [dif_pos selected]
    apply Polynomial.ext
    intro n
    simp only [tensorPolynomial,Polynomial.coeff_C_mul]
    by_cases inside : n<10
    · rw [row_coefficient (entry out time) ⟨n,inside⟩,
        row_coefficient (entry value ⟨time.val+1,selected⟩) ⟨n,inside⟩]
      have atN := meaning (time,⟨n,inside⟩)
      change rowRational (entry out time) ⟨n,inside⟩=_ at atN
      rw [atN,thetaCoefficient,dif_pos selected]
      simp only [tensorRational,tensorInteger,rowRational,rowInteger]
      ring
    · rw [row_coefficient_outside (entry out time) n (by omega),
        row_coefficient_outside (entry value ⟨time.val+1,selected⟩) n (by omega),mul_zero]
  · rw [dif_neg selected]
    apply row_polynomial_zero
    intro q
    simpa only [thetaCoefficient,dif_neg selected,tensorRational,tensorInteger,rowRational,rowInteger] using meaning (time,q)

def signedMultiplier (multiplier : Register 160#usize) (negative : Bool) : ℚ :=
  if negative then -(natDenote multiplier : ℚ) else (natDenote multiplier : ℚ)

theorem signed_flux_coefficient (ops : Semantics) (input : Integer 16#usize)
    (multiplier magnitude : Register 160#usize) (negative : Bool) (output : Integer 160#usize)
    (meaning : natDenote magnitude=natDenote input.magnitude*natDenote multiplier)
    (actual : free_surface.response.residual.arithmetic.Integer.signed magnitude (input.negative != negative)=ok output) :
    rational output=signedMultiplier multiplier negative*rational input := by
  have outputMeaning := ops.signed magnitude (input.negative != negative) output actual
  have inputMeaning : intDenote input=if input.negative then -(natDenote input.magnitude : ℤ) else (natDenote input.magnitude : ℤ) := rfl
  have integerMeaning : intDenote output=
      (if negative then -(natDenote multiplier : ℤ) else (natDenote multiplier : ℤ))*intDenote input := by
    rw [outputMeaning,inputMeaning,meaning,Nat.cast_mul]
    cases input.negative <;> cases negative <;> simp <;> ring
  have cast := congrArg (fun z : ℤ => (z : ℚ)) integerMeaning
  cases negative <;> simpa [signedMultiplier,rational] using cast

def fluxRowContribution (value : Row 16#usize) (factor : ℚ) (j q : Fin 10) : ℚ :=
  if q=j then factor*rowRational value j else 0

theorem add_flux_row_body (ops : Semantics) (value : Row 16#usize)
    (multiplier : Register 160#usize) (negative : Bool) (ctx : Context) (out : Row 160#usize) (i : Usize)
    (flow : ControlFlow (Context × Row 160#usize × Usize)
      (core.result.Result Unit Refusal × Context × Row 160#usize))
    (actual : polynomial.add_flux_row_loop.body value multiplier negative ctx out i=ok flow) :
    AddStep rowRational MutationOutput (fluxRowContribution value (signedMultiplier multiplier negative)) 0 out i flow := by
  unfold polynomial.add_flux_row_loop.body at actual
  by_cases active : i<10#usize
  · have hi : i.val<10 := by scalar_tac
    rw [if_pos active,entry_call value i hi,bind_tc_ok] at actual
    obtain ⟨⟨product,afterProduct⟩,productCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases product with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok product =>
      have productMeaning := ops.mul_nat 160#usize ctx (entry value ⟨i.val,hi⟩).magnitude multiplier product afterProduct productCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨coefficient,coefficientCall,actual⟩ := bind_success _ _ _ actual
      have coefficientMeaning := signed_flux_coefficient ops _ multiplier product negative coefficient productMeaning coefficientCall
      rw [entry_call out i hi,bind_tc_ok] at actual
      obtain ⟨⟨added,afterAdd⟩,addCall,actual⟩ := bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases added with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        cases actual
        rintro output ⟨final,same⟩
        cases same
      | Ok added =>
        have addMeaning := add_rational ops afterProduct _ coefficient added afterAdd addCall
        rw [coefficientMeaning] at addMeaning
        simp only [bind_tc_ok] at actual
        rw [update_call out i hi added,bind_tc_ok] at actual
        obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
        have advanceLaw := UScalar.add_equiv i 1#usize
        rw [advanceCall] at advanceLaw
        have advancedValue : advanced.val=i.val+1 := by simpa using advanceLaw.2.1
        cases actual
        refine ⟨by omega,by omega,advancedValue,?_⟩
        intro q
        change rational (entry (out.set i added) q)=_
        rw [entry_set]
        by_cases same : q.val=i.val
        · have sameIndex : q=⟨i.val,hi⟩ := Fin.ext same
          subst q
          rw [if_pos rfl,fluxRowContribution,if_pos (by apply Fin.ext; change i.val=i.val-0; omega)]
          exact addMeaning
        · have ne : q≠⟨i.val-0,by omega⟩ := by intro equal; apply same; simpa only [Nat.sub_zero] using congrArg Fin.val equal
          rw [if_neg same,fluxRowContribution,if_neg ne,add_zero]
          rfl
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem add_flux_row_successful (ops : Semantics) (ctx : Context) (initial out : Row 160#usize)
    (value : Row 16#usize) (multiplier : Register 160#usize) (negative : Bool) (next : Context)
    (actual : polynomial.add_flux_row ctx initial value multiplier negative=ok (.Ok (),next,out)) :
    ∀ q,rowRational out q=rowRational initial q+signedMultiplier multiplier negative*rowRational value q := by
  have meaning := add_loop_successful rowRational MutationOutput
    (fluxRowContribution value (signedMultiplier multiplier negative)) 0
    (fun c a i => polynomial.add_flux_row_loop.body value multiplier negative c a i)
    (fun c a i flow called => add_flux_row_body ops value multiplier negative c a i flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  simpa [fluxRowContribution] using meaning q

def fluxContribution (value : Raw) (factor : ℚ) (j : Fin 3) (q : Fin 3 × Fin 10) : ℚ :=
  if q.1=j then factor*tensorRational value q else 0

theorem add_flux_body (ops : Semantics) (value : Raw) (multiplier : Register 160#usize) (negative : Bool)
    (ctx : Context) (out : Flux) (t : Usize)
    (flow : ControlFlow (Context × Flux × Usize) (core.result.Result Unit Refusal × Context × Flux))
    (actual : polynomial.add_flux_loop.body value multiplier negative ctx out t=ok flow) :
    AddStep tensorRational MutationOutput (fluxContribution value (signedMultiplier multiplier negative)) 0 out t flow := by
  unfold polynomial.add_flux_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
      entry_call value t ht,bind_tc_ok] at actual
    obtain ⟨⟨returned,after,row⟩,rowCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok resultUnit =>
      cases resultUnit
      have rowMeaning := add_flux_row_successful ops ctx _ row _ multiplier negative after rowCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
      have advanceLaw := UScalar.add_equiv t 1#usize
      rw [advanceCall] at advanceLaw
      have advancedValue : advanced.val=t.val+1 := by simpa using advanceLaw.2.1
      cases actual
      refine ⟨by omega,by omega,advancedValue,?_⟩
      rintro ⟨time,space⟩
      rw [tensor_set_row]
      by_cases same : time.val=t.val
      · have sameIndex : time=⟨t.val,ht⟩ := Fin.ext same
        subst time
        rw [if_pos rfl,fluxContribution,if_pos (by apply Fin.ext; change t.val=t.val-0; omega)]
        exact rowMeaning space
      · have ne : time≠⟨t.val-0,by omega⟩ := by intro equal; apply same; simpa only [Nat.sub_zero] using congrArg Fin.val equal
        rw [if_neg same,fluxContribution,if_neg ne,add_zero]
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem add_flux_successful (ops : Semantics) (ctx : Context) (initial out : Flux) (value : Raw)
    (multiplier : Register 160#usize) (negative : Bool) (next : Context)
    (actual : polynomial.add_flux ctx initial value multiplier negative=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+signedMultiplier multiplier negative*tensorRational value q := by
  have meaning := add_loop_successful tensorRational MutationOutput
    (fluxContribution value (signedMultiplier multiplier negative)) 0
    (fun c a t => polynomial.add_flux_loop.body value multiplier negative c a t)
    (fun c a t flow called => add_flux_body ops value multiplier negative c a t flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  intro q
  simpa [fluxContribution] using meaning q

theorem add_flux_polynomial (ops : Semantics) (ctx : Context) (initial out : Flux) (value : Raw)
    (multiplier : Register 160#usize) (negative : Bool) (next : Context)
    (actual : polynomial.add_flux ctx initial value multiplier negative=ok (.Ok (),next,out)) (time : Fin 3) :
    tensorPolynomial out time=tensorPolynomial initial time+
      Polynomial.C (signedMultiplier multiplier negative)*tensorPolynomial value time := by
  exact row_polynomial_add_scaled _ _ _ _ (fun q => add_flux_successful ops ctx initial out value multiplier negative next actual (time,q))

theorem endpoint_coefficient_body (ops : Semantics) (value : Raw) (i : Usize) (hi : i.val<10)
    (ctx : Context) (out : Integer 16#usize) (t : Usize)
    (flow : ControlFlow (Context × Integer 16#usize × Usize)
      (core.result.Result Unit Refusal × Context × Integer 16#usize))
    (actual : polynomial.endpoint_coefficient_loop.body value i ctx out t=ok flow) :
    AddStep (fun word (_ : Unit) => rational word) MutationOutput
      (fun j (_ : Unit) => tensorRational value (j,⟨i.val,hi⟩)) 0 out t flow := by
  unfold polynomial.endpoint_coefficient_loop.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active,entry_call value t ht,bind_tc_ok,entry_call (entry value ⟨t.val,ht⟩) i hi,bind_tc_ok] at actual
    obtain ⟨⟨added,after⟩,addCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases added with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok added =>
      have addMeaning := add_rational ops ctx out _ added after addCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
      have advanceLaw := UScalar.add_equiv t 1#usize
      rw [advanceCall] at advanceLaw
      have advancedValue : advanced.val=t.val+1 := by simpa using advanceLaw.2.1
      cases actual
      exact ⟨by omega,by omega,advancedValue,by intro q; exact addMeaning⟩
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem endpoint_coefficient_successful (ops : Semantics) (ctx : Context) (initial out : Integer 16#usize)
    (value : Raw) (i : Usize) (hi : i.val<10) (next : Context)
    (actual : polynomial.endpoint_coefficient ctx initial value i=ok (.Ok (),next,out)) :
    rational out=rational initial+∑ time,tensorRational value (time,⟨i.val,hi⟩) := by
  have meaning := add_loop_successful (fun word (_ : Unit) => rational word) MutationOutput
    (fun time (_ : Unit) => tensorRational value (time,⟨i.val,hi⟩)) 0
    (fun c a t => polynomial.endpoint_coefficient_loop.body value i c a t)
    (fun c a t flow called => endpoint_coefficient_body ops value i hi c a t flow called)
    ctx initial out 0#usize rfl (.Ok (),next,out) actual ⟨next,rfl⟩
  exact meaning ()

def endpointContribution (value : Raw) (j : Fin 10) (q : Fin 3 × Fin 10) : ℚ :=
  if q.1.val=0 ∧ q.2=j then ∑ time,tensorRational value (time,j) else 0

theorem endpoint_body (ops : Semantics) (value : Raw) (ctx : Context) (out : Raw) (i : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : polynomial.endpoint_loop.body value ctx out i=ok flow) :
    AddStep tensorRational ArrayOutput (endpointContribution value) 0 out i flow := by
  unfold polynomial.endpoint_loop.body at actual
  by_cases active : i<10#usize
  · have hi : i.val<10 := by scalar_tac
    rw [if_pos active,entry_call out 0#usize (by decide),bind_tc_ok,
      index_mut_call out 0#usize (by decide),bind_tc_ok,uncurry_apply_pair] at actual
    simp only [show (0#usize : Usize).val=0 from rfl] at actual
    rw [index_mut_call (entry out ⟨0,by decide⟩) i hi,bind_tc_ok,uncurry_apply_pair] at actual
    obtain ⟨⟨returned,after,result⟩,coefficientCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok resultUnit =>
      cases resultUnit
      have coefficientMeaning := endpoint_coefficient_successful ops ctx _ result value i hi after coefficientCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
      have advanceLaw := UScalar.add_equiv i 1#usize
      rw [advanceCall] at advanceLaw
      have advancedValue : advanced.val=i.val+1 := by simpa using advanceLaw.2.1
      cases actual
      refine ⟨by omega,by omega,advancedValue,?_⟩
      rintro ⟨time,space⟩
      have cellEffect := tensor_set_cell out 0#usize i (by decide) result (time,space)
      simp only [show (0#usize : Usize).val=0 from rfl] at cellEffect
      rw [cellEffect]
      by_cases same : time.val=0 ∧ space.val=i.val
      · have timeEq : time=⟨0,by decide⟩ := Fin.ext same.1
        have spaceEq : space=⟨i.val,hi⟩ := Fin.ext same.2
        subst time
        subst space
        rw [if_pos ⟨rfl,rfl⟩,endpointContribution,if_pos ⟨rfl,by apply Fin.ext; change i.val=i.val-0; omega⟩]
        exact coefficientMeaning
      · have absent : ¬(time.val=0 ∧ space=⟨i.val-0,by omega⟩) := by
          rintro ⟨atZero,equal⟩
          apply same
          exact ⟨atZero,by simpa only [Nat.sub_zero] using congrArg Fin.val equal⟩
        rw [if_neg same,endpointContribution,if_neg absent,add_zero]
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem endpoint_coefficients (ops : Semantics) (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.endpoint ctx value=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=if q.1.val=0 then ∑ time,tensorRational value (time,q.2) else 0 := by
  unfold polynomial.endpoint at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  have meaning := add_loop_successful tensorRational ArrayOutput (endpointContribution value) 0
    (fun c a i => polynomial.endpoint_loop.body value c a i)
    (fun c a i flow called => endpoint_body ops value c a i flow called)
    ctx rawZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  intro q
  by_cases atZero : q.1.val=0
  · simpa [endpointContribution,atZero,raw_zero_meaning ops] using meaning q
  · simpa [endpointContribution,atZero,raw_zero_meaning ops] using meaning q

theorem endpoint_successful (ops : Semantics) (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.endpoint ctx value=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=if time.val=0 then ∑ t,tensorPolynomial value t else 0 := by
  have meaning := endpoint_coefficients ops ctx value out next actual
  by_cases atZero : time.val=0
  · rw [if_pos atZero]
    apply Polynomial.ext
    intro n
    rw [Polynomial.finsetSum_coeff]
    by_cases inside : n<10
    · have coefficient (t : Fin 3) : (rowPolynomial (entry value t)).coeff n=rowRational (entry value t) ⟨n,inside⟩ :=
        row_coefficient (entry value t) ⟨n,inside⟩
      simp only [tensorPolynomial,coefficient]
      rw [row_coefficient (entry out time) ⟨n,inside⟩]
      have atN := meaning (time,⟨n,inside⟩)
      change rowRational (entry out time) ⟨n,inside⟩=_ at atN
      simpa only [if_pos atZero,tensorRational,tensorInteger,rowRational,rowInteger] using atN
    · simp only [tensorPolynomial,row_coefficient_outside _ n (by omega),Finset.sum_const_zero]
  · rw [if_neg atZero]
    apply row_polynomial_zero
    intro q
    simpa only [if_neg atZero,tensorRational,tensorInteger,rowRational,rowInteger] using meaning (time,q)

private theorem negate_value (input : Integer 16#usize) :
    ∃ output,free_surface.response.residual.arithmetic.Integer.negate input=ok output ∧ rational output= -rational input := by
  obtain ⟨output,called,meaning⟩ := spec_imp_exists
    (Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.negate_value input)
  have same : free_surface.response.residual.arithmetic.Integer.negate input=
      NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.negate input := rfl
  refine ⟨output,by rw [same]; exact called,?_⟩
  simpa only [rational,Int.cast_neg] using congrArg (fun z : ℤ => (z : ℚ)) meaning

theorem tail_inner_spec (value initial : Raw) (time : Usize) (ht : time.val<3) :
    polynomial.tail_loop0_loop0 value initial time 1#usize ⦃ output =>
      ∀ q,tensorRational output q=if q.1.val=time.val ∧ 1 ≤ q.2.val then -tensorRational value q else tensorRational initial q ⦄ := by
  unfold polynomial.tail_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_,i) => 10-i.val)
    (inv := fun (out,i) => 1 ≤ i.val ∧ i.val≤10 ∧ ∀ q,
      tensorRational out q=if q.1.val=time.val ∧ 1 ≤ q.2.val ∧ q.2.val< i.val then
        -tensorRational value q else tensorRational initial q)
    (post := fun output => ∀ q,tensorRational output q=
      if q.1.val=time.val ∧ 1 ≤ q.2.val then -tensorRational value q else tensorRational initial q)
    (body := fun (out,i) => polynomial.tail_loop0_loop0.body value time out i)
    (x := (initial,1#usize))
  · rintro ⟨out,i⟩ ⟨lower,upper,meaning⟩
    dsimp only
    by_cases active : i<10#usize
    · have hi : i.val<10 := by scalar_tac
      obtain ⟨negated,negateCall,negateMeaning⟩ := negate_value (entry (entry value ⟨time.val,ht⟩) ⟨i.val,hi⟩)
      obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have advancedValue : advanced.val=i.val+1 := by scalar_tac
      simp only [polynomial.tail_loop0_loop0.body,if_pos active,
        entry_call value time ht,bind_tc_ok,entry_call (entry value ⟨time.val,ht⟩) i hi,
        negateCall,entry_call out time ht,index_mut_call out time ht,uncurry_apply_pair,
        update_call (entry out ⟨time.val,ht⟩) i hi negated,advanceCall,spec_ok]
      refine ⟨⟨by omega,by omega,?_⟩,by omega⟩
      intro q
      rw [tensor_set_cell out time i ht negated]
      by_cases current : q.1.val=time.val ∧ q.2.val=i.val
      · rw [if_pos current,if_pos (by rw [advancedValue]; omega)]
        have timeEq : q.1=⟨time.val,ht⟩ := Fin.ext current.1
        have spaceEq : q.2=⟨i.val,hi⟩ := Fin.ext current.2
        simpa only [tensorRational,tensorInteger,rowRational,rowInteger,timeEq,spaceEq] using negateMeaning
      · rw [if_neg current,meaning q]
        have same : (q.1.val=time.val ∧ 1 ≤ q.2.val ∧ q.2.val<advanced.val) ↔
            (q.1.val=time.val ∧ 1 ≤ q.2.val ∧ q.2.val< i.val) := by rw [advancedValue]; omega
        by_cases taken : q.1.val=time.val ∧ 1 ≤ q.2.val ∧ q.2.val< i.val
        · rw [if_pos taken,if_pos (same.mpr taken)]
        · rw [if_neg taken,if_neg (mt same.mp taken)]
    · have finished : i.val=10 := by scalar_tac
      simp only [polynomial.tail_loop0_loop0.body,if_neg active,spec_ok]
      intro q
      have result := meaning q
      have same : (q.1.val=time.val ∧ 1 ≤ q.2.val ∧ q.2.val< i.val) ↔
          (q.1.val=time.val ∧ 1 ≤ q.2.val) := by rw [finished]; have := q.2.isLt; omega
      simpa only [same] using result
  · refine ⟨by decide,by decide,?_⟩
    intro q
    rw [if_neg (by change ¬(q.1.val=time.val ∧ 1 ≤ q.2.val ∧ q.2.val<1); omega)]

def tailCoefficient (value : Raw) (totals : TimeValues) (q : Fin 3 × Fin 10) : ℚ :=
  if q.2.val=0 then timeRational totals q.1-tensorRational value (q.1,⟨0,by decide⟩) else -tensorRational value q

theorem tail_body (ops : Semantics) (value : Raw) (totals : TimeValues)
    (ctx : Context) (out : Raw) (t : Usize)
    (flow : ControlFlow (Context × Raw × Usize) (core.result.Result Raw Refusal × Context))
    (actual : polynomial.tail_loop0.body value totals ctx out t=ok flow) :
    WriteStep tensorRational ArrayOutput
      (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ True)
      (tailCoefficient value totals) 0 out t flow := by
  unfold polynomial.tail_loop0.body at actual
  by_cases active : t<3#usize
  · have ht : t.val<3 := by scalar_tac
    rw [if_pos active,entry_call totals t ht,bind_tc_ok,entry_call value t ht,bind_tc_ok,
      entry_call (entry value ⟨t.val,ht⟩) 0#usize (by decide),bind_tc_ok] at actual
    obtain ⟨⟨returned,after⟩,subtractCall,actual⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      cases actual
      rintro output ⟨final,same⟩
      cases same
    | Ok difference =>
      have subtractMeaning := subtract_rational ops ctx _ _ difference after subtractCall
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      rw [entry_call out t ht,bind_tc_ok,index_mut_call out t ht,bind_tc_ok,uncurry_apply_pair,
        update_call (entry out ⟨t.val,ht⟩) 0#usize (by decide) difference,bind_tc_ok] at actual
      obtain ⟨updated,innerCall,innerMeaning⟩ := spec_imp_exists
        (tail_inner_spec value (out.set t ((entry out ⟨t.val,ht⟩).set 0#usize difference)) t ht)
      rw [innerCall,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := bind_success _ _ _ actual
      have advanceLaw := UScalar.add_equiv t 1#usize
      rw [advanceCall] at advanceLaw
      have advancedValue : advanced.val=t.val+1 := by simpa using advanceLaw.2.1
      cases actual
      refine ⟨by omega,by omega,advancedValue,?_⟩
      rintro ⟨time,space⟩
      rw [innerMeaning,tensor_set_cell out t 0#usize ht difference]
      simp only [show (0#usize : Usize).val=0 from rfl]
      by_cases same : time.val=t.val
      · conv_rhs => rw [if_pos (by change time.val=t.val-0 ∧ True; exact ⟨by omega,trivial⟩)]
        by_cases zero : space.val=0
        · rw [if_neg (by omega : ¬(time.val=t.val ∧ 1 ≤ space.val)),if_pos ⟨same,zero⟩,tailCoefficient,if_pos zero]
          have timeEq : time=⟨t.val,ht⟩ := Fin.ext same
          simpa only [tensorRational,tensorInteger,rowRational,rowInteger,timeRational,timeInteger,
            timeEq,show (0#usize : Usize).val=0 from rfl] using subtractMeaning
        · rw [if_pos ⟨same,by omega⟩,tailCoefficient,if_neg zero]
      · conv_rhs => rw [if_neg (by change ¬(time.val=t.val-0 ∧ True); omega)]
        rw [if_neg (by tauto : ¬(time.val=t.val ∧ 1 ≤ space.val)),if_neg (by tauto : ¬(time.val=t.val ∧ space.val=0))]
  · rw [if_neg active] at actual
    cases actual
    rintro output ⟨final,same⟩
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem tail_coefficients (ops : Semantics) (ctx : Context) (value out : Raw) (totals : TimeValues) (next : Context)
    (actual : polynomial.tail ctx value totals=ok (.Ok out,next)) :
    ∀ q,tensorRational out q=tailCoefficient value totals q := by
  unfold polynomial.tail at actual
  rw [raw_zero_call,bind_tc_ok] at actual
  have meaning := write_loop_successful tensorRational ArrayOutput
    (fun j : Fin 3 => fun q : Fin 3 × Fin 10 => q.1.val=j.val ∧ True)
    (tailCoefficient value totals) 0
    (fun c a t => polynomial.tail_loop0.body value totals c a t)
    (fun c a t flow called => tail_body ops value totals c a t flow called)
    ctx rawZero out 0#usize rfl (.Ok out,next) actual ⟨next,rfl⟩
  intro q
  simpa only [if_pos (show ∃ j : Fin 3,q.1.val=j.val ∧ True from ⟨q.1,rfl,trivial⟩)] using meaning q

theorem tail_successful (ops : Semantics) (ctx : Context) (value out : Raw) (totals : TimeValues) (next : Context)
    (actual : polynomial.tail ctx value totals=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=Polynomial.C (timeRational totals time)-tensorPolynomial value time := by
  have meaning := tail_coefficients ops ctx value out totals next actual
  apply Polynomial.ext
  intro n
  simp only [tensorPolynomial,Polynomial.coeff_sub,Polynomial.coeff_C]
  by_cases inside : n<10
  · rw [row_coefficient (entry out time) ⟨n,inside⟩,row_coefficient (entry value time) ⟨n,inside⟩]
    have atN := meaning (time,⟨n,inside⟩)
    change rowRational (entry out time) ⟨n,inside⟩=_ at atN
    rw [atN,tailCoefficient]
    by_cases zero : n=0
    · subst n
      rfl
    · simp only [if_neg zero,zero_sub]
      rfl
  · rw [row_coefficient_outside (entry out time) n (by omega),
      row_coefficient_outside (entry value time) n (by omega)]
    simp only [if_neg (by omega : n≠0),sub_zero]

def thetaPolynomial (value : Raw) : Polynomial (Polynomial ℚ) :=
  ∑ time : Fin 3,Polynomial.monomial time.val (tensorPolynomial value time)

theorem theta_polynomial_coefficient (value : Raw) (time : Fin 3) :
    (thetaPolynomial value).coeff time.val=tensorPolynomial value time := by
  simp only [thetaPolynomial,Polynomial.finsetSum_coeff]
  calc
    _=∑ j : Fin 3,if j=time then tensorPolynomial value j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases same : j=time
      · subst j
        simp only [Polynomial.coeff_monomial]
      · have ne : j.val≠time.val := by intro equal; exact same (Fin.ext equal)
        simp only [Polynomial.coeff_monomial,if_neg ne,if_neg same]
    _=_ := by simp

theorem theta_polynomial_coefficient_outside (value : Raw) (n : ℕ) (outside : 3 ≤ n) :
    (thetaPolynomial value).coeff n=0 := by
  simp only [thetaPolynomial,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro time _
  simp only [Polynomial.coeff_monomial,if_neg (by have := time.isLt; omega : time.val≠n)]

theorem theta_derivative_polynomial (ops : Semantics) (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.theta_derivative ctx value=ok (.Ok out,next)) :
    thetaPolynomial out=(thetaPolynomial value).derivative := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_derivative]
  by_cases lower : n<2
  · have hn : n<3 := by omega
    have hn1 : n+1<3 := by omega
    rw [theta_polynomial_coefficient out ⟨n,hn⟩,theta_polynomial_coefficient value ⟨n+1,hn1⟩]
    have meaning := theta_derivative_successful ops ctx value out next actual ⟨n,hn⟩
    rw [dif_pos hn1] at meaning
    rw [meaning]
    have cast : Polynomial.C (((n+1 : ℕ) : ℚ))=((n+1 : ℕ) : Polynomial ℚ) := by simp
    rw [cast]
    push_cast
    ring
  · rw [theta_polynomial_coefficient_outside value (n+1) (by omega),zero_mul]
    by_cases inside : n<3
    · have nEq : n=2 := by omega
      subst n
      rw [theta_polynomial_coefficient out ⟨2,by decide⟩]
      simpa only [dif_neg (by decide : ¬(2 : ℕ)+1<3)] using
        theta_derivative_successful ops ctx value out next actual ⟨2,by decide⟩
    · exact theta_polynomial_coefficient_outside out n (by omega)

/- Source-level wrappers discharge both finite-operation interfaces. -/
namespace Verified

theorem promote (ctx : Context) (value : Raw) (out : Flux) (next : Context)
    (actual : polynomial.promote ctx value=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=tensorPolynomial value time :=
  promote_polynomial ArithmeticFacts.verified ctx value out next actual time

theorem top (ctx : Context) (value : Raw) (out : TimeValues) (next : Context)
    (actual : polynomial.top ctx value=ok (.Ok out,next)) :
    ∀ time,timeRational out time=(tensorPolynomial value time).eval 1 :=
  top_successful ArithmeticFacts.verified ctx value out next actual

theorem primitive (ctx : Context) (value out : Raw) (element : Usize) (prefixValues : TimeValues) (next : Context)
    (actual : polynomial.primitive ctx value element prefixValues=ok (.Ok out,next)) (time : Fin 3) :
    tensorRational value (time,⟨9,by decide⟩)=0 ∧
      (tensorPolynomial out time).derivative=Polynomial.C (actualWidth element)*tensorPolynomial value time ∧
      (tensorPolynomial out time).eval 0=timeRational prefixValues time :=
  primitive_successful ArithmeticFacts.verified ReconstructionOperations.verified ctx value out element prefixValues next actual time

theorem primitive_t9 (ctx : Context) (value out : Raw) (element : Usize) (inside : element.val<9)
    (prefixValues : TimeValues) (next : Context)
    (actual : polynomial.primitive ctx value element prefixValues=ok (.Ok out,next)) (time : Fin 3) :
    tensorRational value (time,⟨9,by decide⟩)=0 ∧
      (tensorPolynomial out time).derivative=
        Polynomial.C (Navier.FreeSurface.PiecewiseCharge.width ⟨element.val,inside⟩)*tensorPolynomial value time ∧
      (tensorPolynomial out time).eval 0=timeRational prefixValues time := by
  simpa only [actual_width element inside] using primitive ctx value out element prefixValues next actual time

theorem derivative (ctx : Context) (value out : Raw) (element : Usize) (next : Context)
    (actual : polynomial.derivative ctx value element=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=Polynomial.C (actualWidth element)⁻¹*(tensorPolynomial value time).derivative :=
  derivative_successful ArithmeticFacts.verified ReconstructionOperations.verified ctx value out element next actual time

theorem derivative_t9 (ctx : Context) (value out : Raw) (element : Usize) (inside : element.val<9) (next : Context)
    (actual : polynomial.derivative ctx value element=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=Polynomial.C (Navier.FreeSurface.PiecewiseCharge.width ⟨element.val,inside⟩)⁻¹*
      (tensorPolynomial value time).derivative := by
  simpa only [actual_width element inside] using derivative ctx value out element next actual time

theorem theta_derivative (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.theta_derivative ctx value=ok (.Ok out,next)) :
    thetaPolynomial out=(thetaPolynomial value).derivative :=
  theta_derivative_polynomial ArithmeticFacts.verified ctx value out next actual

theorem theta_rows (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.theta_derivative ctx value=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=if h : time.val+1<3 then
      Polynomial.C (((time.val+1 : ℕ) : ℚ))*tensorPolynomial value ⟨time.val+1,h⟩ else 0 :=
  theta_derivative_successful ArithmeticFacts.verified ctx value out next actual time

theorem endpoint (ctx : Context) (value out : Raw) (next : Context)
    (actual : polynomial.endpoint ctx value=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=if time.val=0 then ∑ t,tensorPolynomial value t else 0 :=
  endpoint_successful ArithmeticFacts.verified ctx value out next actual time

theorem tail (ctx : Context) (value out : Raw) (totals : TimeValues) (next : Context)
    (actual : polynomial.tail ctx value totals=ok (.Ok out,next)) (time : Fin 3) :
    tensorPolynomial out time=Polynomial.C (timeRational totals time)-tensorPolynomial value time :=
  tail_successful ArithmeticFacts.verified ctx value out totals next actual time

theorem add_flux (ctx : Context) (initial out : Flux) (value : Raw)
    (multiplier : Register 160#usize) (negative : Bool) (next : Context)
    (actual : polynomial.add_flux ctx initial value multiplier negative=ok (.Ok (),next,out)) (time : Fin 3) :
    tensorPolynomial out time=tensorPolynomial initial time+
      Polynomial.C (signedMultiplier multiplier negative)*tensorPolynomial value time :=
  add_flux_polynomial ArithmeticFacts.verified ctx initial out value multiplier negative next actual time

theorem add_flux_coefficients (ctx : Context) (initial out : Flux) (value : Raw)
    (multiplier : Register 160#usize) (negative : Bool) (next : Context)
    (actual : polynomial.add_flux ctx initial value multiplier negative=ok (.Ok (),next,out)) :
    ∀ q,tensorRational out q=tensorRational initial q+signedMultiplier multiplier negative*tensorRational value q :=
  add_flux_successful ArithmeticFacts.verified ctx initial out value multiplier negative next actual

end Verified

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.promote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.promote

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.top

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.primitive_t9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.primitive_t9

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.derivative_t9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.derivative_t9

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.theta_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.theta_derivative

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.endpoint

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.tail

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.add_flux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PolynomialOps.Verified.add_flux
