import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CommonCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
import Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts

/-! Actual emitted mixed scalar call paths. These records contain return
equations and their context chain, not divisibility or moment certificates. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCalls

open Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem integer_clone_successful {N : Usize} (value : Integer N) :
    free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone value=ok value := by
  rw [CommonCalls.integer_clone_call]
  change NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.Integer.Insts.CoreCloneClone.clone value=ok value
  exact Navier.FreeSurfaceResponseResidualSource.SignedArithmetic.clone_spec value

structure SplitCalls (ctx : Context) (block : kernel.BlockValues)
    (output : TimeValues) (next : Context) where
  third : Integer 16#usize
  linear : Integer 16#usize
  afterDivide : Context
  divide : arithmetic.Context.divide_word ctx (entry block.eta (2 : Fin 3)) 3#u64=
    ok (.Ok third,afterDivide)
  scale : arithmetic.Context.signed_scale afterDivide third (-4)#i64=ok (.Ok linear,next)
  outcome : output=Array.make 3#usize [third,linear,entry block.eta (2 : Fin 3)]

/-- Both checked operations must have actually returned success. The final
clone is also reduced through its actual common-function correspondence. -/
theorem split_polynomial_calls (ctx : Context) (block : kernel.BlockValues)
    (output : TimeValues) (next : Context)
    (actual : kernel.mixed.split_polynomial ctx block=ok (.Ok output,next)) :
    Nonempty (SplitCalls ctx block output next) := by
  unfold kernel.mixed.split_polynomial at actual
  simp only [entry_call block.eta 2#usize (by decide),bind_tc_ok] at actual
  obtain ⟨⟨returned,afterDivide⟩,divide,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok third =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,afterScale⟩,scale,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok linear =>
      simp only [bind_tc_ok,integer_clone_successful] at actual
      cases actual
      exact ⟨{
        third:=third,linear:=linear,afterDivide:=afterDivide,
        divide:=divide,scale:=scale,outcome:=rfl}⟩

structure NormalWeightCalls (ctx : Context) (chart : kernel.Chart) (n : U64)
    (restoring output : Register 160#usize) (next : Context) where
  squareK : Register 160#usize
  timesH : Register 160#usize
  timesWave : Register 160#usize
  squareR : Register 160#usize
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  squareK_call : arithmetic.Context.mul_nat 160#usize ctx
    (entry chart.«parameters» (5 : Fin 7)).magnitude
    (entry chart.«parameters» (5 : Fin 7)).magnitude=ok (.Ok squareK,c1)
  timesH_call : arithmetic.Context.mul_nat 160#usize c1 squareK
    (entry chart.«parameters» (0 : Fin 7)).magnitude=ok (.Ok timesH,c2)
  timesWave_call : arithmetic.Context.word_nat c2 timesH n=ok (.Ok timesWave,c3)
  squareR_call : arithmetic.Context.mul_nat 160#usize c3 restoring restoring=ok (.Ok squareR,c4)
  final_call : arithmetic.Context.mul_nat 160#usize c4 timesWave squareR=ok (.Ok output,next)

theorem normal_weight_calls (ctx : Context) (chart : kernel.Chart) (n : U64)
    (restoring output : Register 160#usize) (next : Context)
    (actual : kernel.mixed.normal_weight ctx chart n restoring=ok (.Ok output,next)) :
    Nonempty (NormalWeightCalls ctx chart n restoring output next) := by
  unfold kernel.mixed.normal_weight at actual
  simp only [entry_call chart.«parameters» 5#usize (by decide),
    entry_call chart.«parameters» 0#usize (by decide),bind_tc_ok] at actual
  obtain ⟨⟨returned,c1⟩,squareK_call,actual⟩ := ResultFacts.bind_success _ _ _ actual
  simp only [uncurry_apply_pair] at actual
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
  | Ok squareK =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at actual
    obtain ⟨⟨returned,c2⟩,timesH_call,actual⟩ := ResultFacts.bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at actual
    cases returned with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
    | Ok timesH =>
      simp only [bind_tc_ok] at actual
      obtain ⟨⟨returned,c3⟩,timesWave_call,actual⟩ := ResultFacts.bind_success _ _ _ actual
      simp only [uncurry_apply_pair] at actual
      cases returned with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
      | Ok timesWave =>
        simp only [bind_tc_ok] at actual
        obtain ⟨⟨returned,c4⟩,squareR_call,actual⟩ := ResultFacts.bind_success _ _ _ actual
        simp only [uncurry_apply_pair] at actual
        cases returned with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at actual
        | Ok squareR =>
          simp only [bind_tc_ok] at actual
          exact ⟨{
            squareK:=squareK,timesH:=timesH,timesWave:=timesWave,squareR:=squareR,
            c1:=c1,c2:=c2,c3:=c3,c4:=c4,squareK_call:=squareK_call,
            timesH_call:=timesH_call,timesWave_call:=timesWave_call,
            squareR_call:=squareR_call,final_call:=actual}⟩

/-- The exact three-call normal-charge segment inside evaluate_phase. The
phase extractor constructs this record from its successful emitted path.
All intermediate contexts are shared by the actual adjacent calls. -/
structure NormalAccumulationCalls (ctx : Context) (split : TimeValues)
    (weight initial output : Register 160#usize) (next : Context) where
  moment : Register 160#usize
  weighted : Register 160#usize
  afterMoment : Context
  afterMultiply : Context
  moment_call : polynomial.time_square ctx split=ok (.Ok moment,afterMoment)
  multiply_call : arithmetic.Context.mul_nat 160#usize afterMoment moment weight=
    ok (.Ok weighted,afterMultiply)
  positive_call : kernel.add_positive afterMultiply initial weighted=ok (.Ok (),next,output)

end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCalls
