import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Successful emitted element calls and the actual nine-element loop boundary. -/
open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls
open WordMeaning
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

structure ElementPath (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (prefixes : kernel.Prefixes)
    (before : kernel.Accumulated) (element : Usize) (next : Context) (afterPrefixes : kernel.Prefixes)
    (after : kernel.Accumulated) where
  shapes : kernel.ElementShapes
  a1 : kernel.Accumulated
  a2 : kernel.Accumulated
  a3 : kernel.Accumulated
  a4 : kernel.Accumulated
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  reconstruction : kernel.reconstruct_element ctx packet dual
    { fractional := chart.fractional,mode := data.index,phase := block.phase,element }
    block.totals prefixes=ok (.Ok shapes,c1,afterPrefixes)
  alpha : kernel.charge_alpha c1 shapes block data before element=ok (.Ok (),c2,a1)
  beta : kernel.charge_beta c2 shapes block data a1 element=ok (.Ok (),c3,a2)
  transverseA : kernel.charge_transverse_a c3 shapes block data a2 element=ok (.Ok (),c4,a3)
  transverseB : kernel.charge_transverse_b c4 shapes data a3 element=ok (.Ok (),c5,a4)
  endpoint : kernel.charge_endpoint_energy c5 shapes data a4 element=ok (.Ok (),next,after)

theorem evaluate_element_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (prefixes : kernel.Prefixes)
    (before : kernel.Accumulated) (element : Usize) (next : Context) (afterPrefixes : kernel.Prefixes)
    (after : kernel.Accumulated)
    (actual : kernel.evaluate_element ctx packet dual chart data block prefixes before element=
      ok (.Ok (),next,afterPrefixes,after)) :
    Nonempty (ElementPath ctx packet dual chart data block prefixes before element next afterPrefixes after) := by
  unfold kernel.evaluate_element at actual
  obtain ⟨⟨returned,c1,p1⟩,reconstruction,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok shapes =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2,a1⟩,alpha,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok successfulUnit =>
      cases successfulUnit
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3,a2⟩,beta,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok successfulUnit =>
        cases successfulUnit
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4,a3⟩,transverseA,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok successfulUnit =>
          cases successfulUnit
          simp only [bind_tc_ok] at actual
          obtain ⟨⟨returned,c5,a4⟩,transverseB,actual⟩ := ResultFacts.bind_success _ _ _ actual
          simp only [uncurry_apply_pair] at actual
          cases returned with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
          | Ok successfulUnit =>
            cases successfulUnit
            simp only [bind_tc_ok] at actual
            obtain ⟨⟨returned,final,output⟩,endpoint,actual⟩ := ResultFacts.bind_success _ _ _ actual
            simp only [uncurry_apply_pair] at actual
            cases actual
            exact ⟨{ shapes,a1,a2,a3,a4,c1,c2,c3,c4,c5,reconstruction,alpha,beta,transverseA,transverseB,endpoint }⟩

abbrev ElementsState := Context × kernel.Accumulated × kernel.Prefixes × Usize
abbrev ElementsResult := core.result.Result Unit Refusal × Context × kernel.Accumulated

def ElementsStep (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (before : kernel.Accumulated) (prefixes : kernel.Prefixes) (element : Usize)
    (flow : ControlFlow ElementsState ElementsResult) : Prop :=
  match flow with
  | .cont (next,after,afterPrefixes,advanced) => element.val < 9 ∧
    kernel.evaluate_element ctx packet dual chart data block prefixes before element=ok (.Ok (),next,afterPrefixes,after) ∧
    advanced.val=element.val+1
  | .done returned => ∀ next after,returned=(.Ok (),next,after) → 9 ≤ element.val ∧ after=before

theorem evaluate_elements_body_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (before : kernel.Accumulated) (prefixes : kernel.Prefixes) (element : Usize)
    (flow : ControlFlow ElementsState ElementsResult)
    (actual : kernel.evaluate_elements_loop.body packet dual chart data block ctx before prefixes element=ok flow) :
    ElementsStep ctx packet dual chart data block before prefixes element flow := by
  unfold kernel.evaluate_elements_loop.body at actual
  by_cases active : element<9#usize
  · have inside : element.val < 9 := by scalar_tac
    rw [if_pos active] at actual
    obtain ⟨⟨returned,middle,afterPrefixes,after⟩,called,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,bind_tc_ok] at actual
      cases actual
      intro next after same
      cases same
    | Ok successfulUnit =>
      cases successfulUnit
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
      obtain ⟨advanced,advanceCall,actual⟩ := ResultFacts.bind_success _ _ _ actual
      cases actual
      have advancedValue := UScalar.add_equiv element 1#usize
      rw [advanceCall] at advancedValue
      exact ⟨inside,called,by simpa using advancedValue.2.1⟩
  · rw [if_neg active] at actual
    cases actual
    intro next after same
    cases same
    exact ⟨by scalar_tac,rfl⟩

theorem evaluate_elements_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (before after : kernel.Accumulated) (next : Context)
    (actual : kernel.evaluate_elements ctx packet dual chart data block before=ok (.Ok (),next,after)) :
    ∃ zero,polynomial.row_zero=ok zero ∧
      kernel.evaluate_elements_loop ctx packet dual chart data block before
        { w := zero,integral_w := zero,zeta := zero } 0#usize=ok (.Ok (),next,after) := by
  unfold kernel.evaluate_elements at actual
  exact ResultFacts.bind_success _ _ _ actual

end Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls
