import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Successful emitted call paths for exact mesh totals and seven shapes. -/
open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource
namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls
open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev selection (mode phase element : Usize) (transverse correction : Bool) : polynomial.FieldSelection :=
  { mode,phase,element,transverse,correction }

theorem selection_call (mode phase element : Usize) (transverse correction : Bool) :
    polynomial.selection mode phase element transverse correction=ok (selection mode phase element transverse correction) := rfl

structure ElementCalls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (position : kernel.ElementPosition) (totals : kernel.Totals) (prefixes : kernel.Prefixes)
    (shapes : kernel.ElementShapes) (next : Context) (after : kernel.Prefixes) where
  iw : Raw
  iz : Raw
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  c6 : Context
  c7 : Context
  c8 : Context
  c9 : Context
  c10 : Context
  c11 : Context
  fieldV : polynomial.field { ctx with stage := .Shapes } packet dual
    (selection position.mode position.phase position.element false false) position.fractional=ok (core.result.Result.Ok shapes.v,c1)
  primitiveV : polynomial.primitive c1 shapes.v position.element prefixes.w=ok (core.result.Result.Ok shapes.w,c2)
  topW : polynomial.top c2 shapes.w=ok (core.result.Result.Ok after.w,c3)
  primitiveW : polynomial.primitive c3 shapes.w position.element prefixes.integral_w=ok (core.result.Result.Ok iw,c4)
  topIW : polynomial.top c4 iw=ok (core.result.Result.Ok after.integral_w,c5)
  tailW : polynomial.tail c5 iw totals.integral_w=ok (core.result.Result.Ok shapes.tail_w,c6)
  fieldZ : polynomial.field c6 packet dual
    (selection position.mode position.phase position.element false true) position.fractional=ok (core.result.Result.Ok shapes.zeta,c7)
  primitiveZ : polynomial.primitive c7 shapes.zeta position.element prefixes.zeta=ok (core.result.Result.Ok iz,c8)
  topIZ : polynomial.top c8 iz=ok (core.result.Result.Ok after.zeta,c9)
  tailZ : polynomial.tail c9 iz totals.integral_zeta=ok (core.result.Result.Ok shapes.tail_z,c10)
  fieldB : polynomial.field c10 packet dual
    (selection position.mode position.phase position.element true false) position.fractional=ok (core.result.Result.Ok shapes.b,c11)
  fieldZB : polynomial.field c11 packet dual
    (selection position.mode position.phase position.element true true) position.fractional=ok (core.result.Result.Ok shapes.zb,next)

theorem reconstruct_element_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (position : kernel.ElementPosition) (totals : kernel.Totals) (prefixes : kernel.Prefixes)
    (shapes : kernel.ElementShapes) (next : Context) (after : kernel.Prefixes)
    (actual : kernel.reconstruct_element ctx packet dual position totals prefixes=ok (core.result.Result.Ok shapes,next,after)) :
    Nonempty (ElementCalls ctx packet dual position totals prefixes shapes next after) := by
  unfold kernel.reconstruct_element at actual
  simp only [polynomial.selection,bind_tc_ok] at actual
  obtain ⟨⟨returned,c1⟩,call1,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2⟩,call2,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok w =>
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3⟩,call3,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok wtop =>
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4⟩,call4,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok iw =>
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5⟩,call5,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok iwtop =>
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c6⟩,call6,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
            | Ok tailw =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c7⟩,call7,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
              | Ok zeta =>
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c8⟩,call8,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                | Ok iz =>
                  simp only [bind_tc_ok] at actual
                  obtain ⟨⟨returned,c9⟩,call9,actual⟩ := ResultFacts.bind_success _ _ _ actual
                  simp only [uncurry_apply_pair] at actual
                  cases returned with
                  | Err error =>
                    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                  | Ok ztop =>
                    simp only [bind_tc_ok] at actual
                    obtain ⟨⟨returned,c10⟩,call10,actual⟩ := ResultFacts.bind_success _ _ _ actual
                    simp only [uncurry_apply_pair] at actual
                    cases returned with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                    | Ok tailz =>
                      simp only [bind_tc_ok] at actual
                      obtain ⟨⟨returned,c11⟩,call11,actual⟩ := ResultFacts.bind_success _ _ _ actual
                      simp only [uncurry_apply_pair] at actual
                      cases returned with
                      | Err error =>
                        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                      | Ok b =>
                        simp only [bind_tc_ok] at actual
                        obtain ⟨⟨returned,c12⟩,call12,actual⟩ := ResultFacts.bind_success _ _ _ actual
                        simp only [uncurry_apply_pair] at actual
                        cases returned with
                        | Err error =>
                          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
                        | Ok zb =>
                          simp only [bind_tc_ok] at actual
                          cases actual
                          exact ⟨{
                            iw,iz,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,
                            fieldV := call1,primitiveV := call2,topW := call3,primitiveW := call4,
                            topIW := call5,tailW := call6,fieldZ := call7,primitiveZ := call8,
                            topIZ := call9,tailZ := call10,fieldB := call11,fieldZB := call12 }⟩


structure TotalsCalls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (fractional : U32) (wp integralW integralZ : TimeValues) (e : Usize)
    (next : Context) (nextWP nextIW nextIZ : TimeValues) (advanced : Usize) where
  inside : e.val < 9
  v : Raw
  w : Raw
  iw : Raw
  z : Raw
  iz : Raw
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  c6 : Context
  c7 : Context
  fieldV : polynomial.field ctx packet dual (selection mode phase e false false) fractional=ok (core.result.Result.Ok v,c1)
  primitiveV : polynomial.primitive c1 v e wp=ok (core.result.Result.Ok w,c2)
  topW : polynomial.top c2 w=ok (core.result.Result.Ok nextWP,c3)
  primitiveW : polynomial.primitive c3 w e integralW=ok (core.result.Result.Ok iw,c4)
  topIW : polynomial.top c4 iw=ok (core.result.Result.Ok nextIW,c5)
  fieldZ : polynomial.field c5 packet dual (selection mode phase e false true) fractional=ok (core.result.Result.Ok z,c6)
  primitiveZ : polynomial.primitive c6 z e integralZ=ok (core.result.Result.Ok iz,c7)
  topIZ : polynomial.top c7 iz=ok (core.result.Result.Ok nextIZ,next)
  advance : (e+1#usize : Result Usize)=ok advanced

abbrev TotalsState := Context × TimeValues × TimeValues × TimeValues × Usize
abbrev TotalsResult := core.result.Result kernel.Totals Refusal × Context

def TotalsStep (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (fractional : U32) (wp integralW integralZ : TimeValues) (e : Usize)
    (flow : ControlFlow TotalsState TotalsResult) : Prop :=
  match flow with
  | .cont (next,nextWP,nextIW,nextIZ,advanced) =>
    Nonempty (TotalsCalls ctx packet dual mode phase fractional wp integralW integralZ e next nextWP nextIW nextIZ advanced)
  | .done returned => ∀ output next,returned=(core.result.Result.Ok output,next) →
    9 ≤ e.val ∧ output={ w_top := wp,integral_w := integralW,integral_zeta := integralZ }

theorem totals_body_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode phase : Usize) (fractional : U32) (wp integralW integralZ : TimeValues) (e : Usize)
    (flow : ControlFlow TotalsState TotalsResult)
    (actual : kernel.totals_loop.body packet dual mode phase fractional ctx wp integralW integralZ e=ok flow) :
    TotalsStep ctx packet dual mode phase fractional wp integralW integralZ e flow := by
  unfold kernel.totals_loop.body at actual
  by_cases active : e<9#usize
  · have he : e.val < 9 := by scalar_tac
    rw [if_pos active] at actual
    simp only [polynomial.selection,bind_tc_ok] at actual
    obtain ⟨⟨returned,c1⟩,call1,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
      cases actual
      intro output next same
      cases same
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨⟨returned,c2⟩,call2,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
        cases actual
        intro output next same
        cases same
      | Ok w =>
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c3⟩,call3,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
          cases actual
          intro output next same
          cases same
        | Ok wtop =>
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c4⟩,call4,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
            cases actual
            intro output next same
            cases same
          | Ok iw =>
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,c5⟩,call5,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases returned with
            | Err error =>
              simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
              cases actual
              intro output next same
              cases same
            | Ok iwtop =>
              simp only [bind_tc_ok] at actual
              obtain ⟨⟨returned,c6⟩,call6,actual⟩ := ResultFacts.bind_success _ _ _ actual
              simp only [uncurry_apply_pair] at actual
              cases returned with
              | Err error =>
                simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
                cases actual
                intro output next same
                cases same
              | Ok z =>
                simp only [bind_tc_ok] at actual
                obtain ⟨⟨returned,c7⟩,call7,actual⟩ := ResultFacts.bind_success _ _ _ actual
                simp only [uncurry_apply_pair] at actual
                cases returned with
                | Err error =>
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
                  cases actual
                  intro output next same
                  cases same
                | Ok iz =>
                  simp only [bind_tc_ok] at actual
                  obtain ⟨⟨returned,c8⟩,call8,actual⟩ := ResultFacts.bind_success _ _ _ actual
                  simp only [uncurry_apply_pair] at actual
                  cases returned with
                  | Err error =>
                    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
                    cases actual
                    intro output next same
                    cases same
                  | Ok ztop =>
                    simp only [bind_tc_ok] at actual
                    obtain ⟨advanced,advance,actual⟩ := ResultFacts.bind_success _ _ _ actual
                    cases actual
                    exact ⟨{
                      inside := he,v,w,iw,z,iz,c1,c2,c3,c4,c5,c6,c7,
                      fieldV := call1,primitiveV := call2,topW := call3,primitiveW := call4,
                      topIW := call5,fieldZ := call6,primitiveZ := call7,topIZ := call8,advance }⟩
  · rw [if_neg active] at actual
    cases actual
    intro output next same
    cases same
    exact ⟨by scalar_tac,rfl⟩

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls.reconstruct_element_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls.reconstruct_element_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls.totals_body_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ShapeCalls.totals_body_calls
