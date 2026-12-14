import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxInterface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCalls

/-! Actual kinematic coefficient calls and the scalar tail of evaluate_phase.
The complete phase extractor below is the source composer's single boundary. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls

open WordMeaning ReconstructionInterface FieldCalls
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem mul_rational {L R : Usize} (O : Usize) (ctx : Context)
    (a : Integer L) (b : Integer R) (out : Integer O) (next : Context)
    (actual : arithmetic.Context.mul O ctx a b=ok (.Ok out,next)) :
    rational out=rational a*rational b := by
  exact_mod_cast ArithmeticFacts.verified.mul O ctx a b out next actual

theorem small_register_successful (ctx : Context) (input : Register 160#usize)
    (output : Register 16#usize) (next : Context)
    (actual : arithmetic.Context.small_register ctx input=ok (.Ok output,next)) :
    natDenote output=natDenote input := by
  unfold arithmetic.Context.small_register at actual
  obtain ⟨returned,called,tail⟩ := bind_success _ _ _ actual
  obtain ⟨mapped,mappedCall,tail⟩ := bind_success _ _ _ tail
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
  | Ok value =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
    obtain ⟨⟨noted,after⟩,_,tail⟩ := bind_success _ _ _ tail
    simp only [uncurry_apply_pair] at tail
    cases noted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at tail
    | Ok _ =>
      simp only [bind_tc_ok] at tail
      have same : value=output ∧ after=next := by
        simpa only [Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] using tail
      rw [←same.1]
      have inner := map_err_success _ returned ctx.stage value mappedCall
      rw [inner] at called
      have bodySame : free_surface.response.residual.arithmetic.widen 16#usize input=
          NavierFreeSurfaceResponseResidualSource.free_surface.response.residual.arithmetic.widen 16#usize input := rfl
      rw [bodySame] at called
      exact (Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_successful 16#usize input value called).1

private def GoodFlow {S B : Type} (flow : ControlFlow S (core.result.Result B Refusal × Context)) : Prop :=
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

syntax "kinematic_flow_step " ident ident ident ident " at " ident " using " ident : tactic
macro_rules
  | `(tactic| kinematic_flow_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident using $good:ident) =>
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

def thetaRate (values : TimeValues) (time : Fin 3) : ℚ :=
  if inside : time.val+1<3 then ((time.val+1 : ℕ) : ℚ)*timeRational values ⟨time.val+1,inside⟩ else 0

def kinematicCoefficient (chart : kernel.Chart) (block : kernel.BlockValues) (time : Fin 3) : ℚ :=
  timeRational block.totals.w_top time*rational (entry chart.«parameters» (6 : Fin 7))-
    thetaRate block.eta time*(natDenote chart.p : ℚ)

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

private theorem signed_p_value (input : Register 160#usize) (small : Register 16#usize)
    (value : Integer 16#usize) (preserved : natDenote small=natDenote input)
    (actual : free_surface.response.residual.arithmetic.Integer.signed small false=ok value) :
    rational value=(natDenote input : ℚ) := by
  have meaning := ArithmeticFacts.verified.signed small false value actual
  simp only [Bool.false_eq_true,if_false,preserved] at meaning
  change (intDenote value : ℚ)=(natDenote input : ℚ)
  exact_mod_cast meaning

private theorem kinematic_body (chart : kernel.Chart) (block : kernel.BlockValues)
    (ctx : Context) (out : TimeValues) (t : Usize)
    (flow : ControlFlow (Context × TimeValues × Usize) (core.result.Result TimeValues Refusal × Context))
    (actual : kernel.kinematic_polynomial_loop.body chart block ctx out t=ok flow) :
    WriteStep timeRational ArrayOutput (fun (j q : Fin 3) => q.val=j.val)
      (kinematicCoefficient chart block) 0 out t flow := by
  by_cases good : GoodFlow flow
  · unfold kernel.kinematic_polynomial_loop.body at actual
    by_cases active : t<3#usize
    · have ht : t.val<3 := by scalar_tac
      rw [if_pos active,entry_call block.totals.w_top t ht,bind_tc_ok,
        entry_call chart.«parameters» 6#usize (by decide),bind_tc_ok] at actual
      have six : (⟨(6#usize).val,by decide⟩ : Fin 7)=(6 : Fin 7) := Fin.ext (by scalar_tac)
      rw [six] at actual
      kinematic_flow_step first afterFirst firstCall tail at actual using good
      have firstMeaning := mul_rational 16#usize ctx _ _ first afterFirst firstCall
      by_cases rateActive : t<2#usize
      · have rateBound : t.val<2 := by scalar_tac
        obtain ⟨advanced,advanceCall,advanceValue⟩ := spec_imp_exists
          (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
        have advancedVal : advanced.val=t.val+1 := by scalar_tac
        have advancedBound : advanced.val<3 := by omega
        rw [if_pos rateActive,advanceCall,bind_tc_ok,entry_call block.eta advanced advancedBound,bind_tc_ok,
          lift,bind_tc_ok] at tail
        kinematic_flow_step rate afterRate rateCall tail at tail using good
        have rateMeaning := scale_rational ArithmeticFacts.verified afterFirst _ rate (UScalar.cast .U64 advanced) afterRate rateCall
        have castValue : (UScalar.cast .U64 advanced).val=advanced.val := by
          apply UScalar.cast_val_mod_pow_of_inBounds_eq
          scalar_tac
        have rateExact : rational rate=thetaRate block.eta ⟨t.val,ht⟩ := by
          have sameIndex : (⟨advanced.val,advancedBound⟩ : Fin 3)=⟨t.val+1,by omega⟩ := Fin.ext advancedVal
          have hasRate : (⟨t.val,ht⟩ : Fin 3).val+1<3 := by change t.val+1<3; omega
          rw [thetaRate,dif_pos hasRate,rateMeaning,castValue,sameIndex,advancedVal]
          dsimp only [rational,timeRational,timeInteger]
          ring
        kinematic_flow_step p afterP pCall tail at tail using good
        have pMeaning := small_register_successful afterRate chart.p p afterP pCall
        obtain ⟨pSmall,signedCall,tail⟩ := bind_success _ _ _ tail
        have pSmallMeaning := signed_p_value chart.p p pSmall pMeaning signedCall
        kinematic_flow_step product afterProduct productCall tail at tail using good
        have productMeaning := mul_rational 16#usize afterP rate pSmall product afterProduct productCall
        kinematic_flow_step result afterResult resultCall tail at tail using good
        have resultMeaning := subtract_rational ArithmeticFacts.verified afterProduct first product result afterResult resultCall
        rw [update_call out t ht result,bind_tc_ok] at tail
        cases tail
        refine ⟨by omega,by omega,advancedVal,?_⟩
        have valueMeaning : rational result=kinematicCoefficient chart block ⟨t.val,ht⟩ := by
          rw [resultMeaning,firstMeaning,productMeaning,rateExact,pSmallMeaning]
          rfl
        intro q
        have changed := time_set_meaning out t ht result _ valueMeaning q
        by_cases same : q.val=t.val
        · rw [if_pos (by change q.val=t.val-0; omega)]
          simpa only [if_pos same] using changed
        · rw [if_neg (by change ¬q.val=t.val-0; omega)]
          simpa only [if_neg same] using changed
      · rw [if_neg rateActive] at tail
        kinematic_flow_step p afterP pCall tail at tail using good
        have pMeaning := small_register_successful afterFirst chart.p p afterP pCall
        obtain ⟨pSmall,signedCall,tail⟩ := bind_success _ _ _ tail
        have pSmallMeaning := signed_p_value chart.p p pSmall pMeaning signedCall
        kinematic_flow_step product afterProduct productCall tail at tail using good
        have productMeaning := mul_rational 16#usize afterP _ pSmall product afterProduct productCall
        kinematic_flow_step result afterResult resultCall tail at tail using good
        have resultMeaning := subtract_rational ArithmeticFacts.verified afterProduct first product result afterResult resultCall
        rw [update_call out t ht result,bind_tc_ok,add_one t (by omega),bind_tc_ok] at tail
        cases tail
        refine ⟨by omega,by omega,by simp only [small_val],?_⟩
        have valueMeaning : rational result=kinematicCoefficient chart block ⟨t.val,ht⟩ := by
          rw [resultMeaning,firstMeaning,productMeaning,pSmallMeaning]
          have noRate : ¬t.val+1<3 := by scalar_tac
          simp only [rational,ArithmeticFacts.verified.zero,Int.cast_zero,zero_mul,
            kinematicCoefficient,thetaRate,dif_neg noRate]
          rfl
        intro q
        have changed := time_set_meaning out t ht result _ valueMeaning q
        by_cases same : q.val=t.val
        · rw [if_pos (by change q.val=t.val-0; omega)]
          simpa only [if_pos same] using changed
        · rw [if_neg (by change ¬q.val=t.val-0; omega)]
          simpa only [if_neg same] using changed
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

theorem kinematic_polynomial_successful (ctx : Context) (chart : kernel.Chart) (block : kernel.BlockValues)
    (output : TimeValues) (next : Context)
    (actual : kernel.kinematic_polynomial ctx chart block=ok (.Ok output,next)) :
    ∀ t,timeRational output t=kinematicCoefficient chart block t := by
  unfold kernel.kinematic_polynomial kernel.kinematic_polynomial_loop at actual
  rw [row_zero_call,bind_tc_ok] at actual
  have contact := write_loop_successful timeRational ArrayOutput (fun (j q : Fin 3) => q.val=j.val)
    (kinematicCoefficient chart block) 0 (fun c a t => kernel.kinematic_polynomial_loop.body chart block c a t)
    (kinematic_body chart block) ctx timeValueZero output 0#usize rfl (.Ok output,next) actual ⟨next,rfl⟩
  intro t
  simpa only [if_pos (show ∃ j : Fin 3,t.val=j.val from ⟨t,rfl⟩)] using contact t

structure ScalarTailCalls (ctx : Context) (chart : kernel.Chart) (data : kernel.ModeData)
    (block : kernel.BlockValues) (initial output : kernel.Accumulated) (next : Context) where
  values : TimeValues
  moment : Register 160#usize
  restored : Register 160#usize
  kinematicSum : Register 160#usize
  eta01 : Integer 16#usize
  etaEnd : Integer 16#usize
  etaSquare : Register 160#usize
  etaNorm : Register 160#usize
  etaEnergy : Register 160#usize
  energySum : Register 160#usize
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  c6 : Context
  c7 : Context
  c8 : Context
  c9 : Context
  kinematic : kernel.kinematic_polynomial ctx chart block=ok (.Ok values,c1)
  square : polynomial.time_square c1 values=ok (.Ok moment,c2)
  restoring : arithmetic.Context.mul_nat 160#usize c2 moment data.restoring=ok (.Ok restored,c3)
  kinematic_add : kernel.add_positive c3 initial.kinematic restored=ok (.Ok (),c4,kinematicSum)
  eta01_add : arithmetic.Context.add c4 (entry block.eta (0 : Fin 3)) (entry block.eta (1 : Fin 3))=ok (.Ok eta01,c5)
  eta_end_add : arithmetic.Context.add c5 eta01 (entry block.eta (2 : Fin 3))=ok (.Ok etaEnd,c6)
  eta_square : arithmetic.Context.mul_nat 160#usize c6 etaEnd.magnitude etaEnd.magnitude=ok (.Ok etaSquare,c7)
  norm_square : arithmetic.Context.mul_nat 160#usize c7 etaSquare chart.norm=ok (.Ok etaNorm,c8)
  energy_weight : arithmetic.Context.mul_nat 160#usize c8 etaNorm (entry data.energy_weights (3 : Fin 4))=ok (.Ok etaEnergy,c9)
  energy_add : kernel.add_positive c9 initial.energy etaEnergy=ok (.Ok (),next,energySum)
  outcome : output={initial with kinematic := kinematicSum,energy := energySum}

abbrev phaseBlock (phase : Usize) (totals : kernel.Totals)
    (eta normal longitudinal transverse : TimeValues) : kernel.BlockValues :=
  {phase,totals,eta,normal,longitudinal,transverse}

structure PhaseCalls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (initial : kernel.Accumulated) (phase : Usize)
    (output : kernel.Accumulated) (next : Context) where
  totals : kernel.Totals
  eta : TimeValues
  normal : TimeValues
  longitudinal : TimeValues
  transverse : TimeValues
  elements : kernel.Accumulated
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  c6 : Context
  totals_call : kernel.totals {ctx with stage := .Shapes} packet dual data.index phase chart.fractional=ok (.Ok totals,c1)
  height_call : kernel.height c1 packet data.index phase chart.fractional=ok (.Ok eta,c2)
  normal_call : kernel.load c2 packet data.index phase 0#usize chart.fractional=ok (.Ok normal,c3)
  longitudinal_call : kernel.vector_load c3 packet data.index phase false chart.fractional=ok (.Ok longitudinal,c4)
  transverse_call : kernel.vector_load c4 packet data.index phase true chart.fractional=ok (.Ok transverse,c5)
  elements_call : kernel.evaluate_elements c5 packet dual chart data
    (phaseBlock phase totals eta normal longitudinal transverse) initial=ok (.Ok (),c6,elements)
  scalar : ScalarTailCalls {c6 with stage := .Combine} chart data
    (phaseBlock phase totals eta normal longitudinal transverse) elements output next

abbrev PhaseCalls.block {ctx : Context} {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {chart : kernel.Chart} {data : kernel.ModeData} {initial : kernel.Accumulated} {phase : Usize}
    {output : kernel.Accumulated} {next : Context}
    (calls : PhaseCalls ctx packet dual chart data initial phase output next) : kernel.BlockValues :=
  phaseBlock phase calls.totals calls.eta calls.normal calls.longitudinal calls.transverse

private theorem converted_error_triple_impossible {A B : Type} (error : Refusal) (context : Context)
    (current : A) (value : B) (next : Context) (final : A)
    (actual : (do
      let refused ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual B
        (core.convert.FromSame Refusal) (.Err error)
      ok (refused,context,current))=ok (.Ok value,next,final)) : False := by
  change ok ((core.result.Result.Err error : core.result.Result B Refusal),context,current)=
    ok (core.result.Result.Ok value,next,final) at actual
  cases actual

private theorem zero_index : (⟨(0#usize).val,by decide⟩ : Fin 3)=(0 : Fin 3) := Fin.ext (by scalar_tac)
private theorem one_index : (⟨(1#usize).val,by decide⟩ : Fin 3)=(1 : Fin 3) := Fin.ext (by scalar_tac)
private theorem two_index : (⟨(2#usize).val,by decide⟩ : Fin 3)=(2 : Fin 3) := Fin.ext (by scalar_tac)
private theorem energy_index : (⟨(3#usize).val,by decide⟩ : Fin 4)=(3 : Fin 4) := Fin.ext (by scalar_tac)

syntax "phase_context_step " ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| phase_context_step $value:ident $context:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_triple_impossible _ _ _ _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

syntax "phase_mutation_step " ident ident ident ident ident " at " ident : tactic
macro_rules
  | `(tactic| phase_mutation_step $value:ident $context:ident $mutated:ident $called:ident $tail:ident at $actual:ident) =>
    `(tactic|
      (obtain ⟨⟨returned,$context,$mutated⟩,$called,$tail⟩ := bind_success _ _ _ $actual
       simp only [uncurry_apply_pair] at $tail:ident
       have has_value : ∃ input,returned=core.result.Result.Ok input := by
         cases returned with
         | Ok input => exact ⟨input,rfl⟩
         | Err error =>
           rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
           exact False.elim (converted_error_triple_impossible _ _ _ _ _ _ $tail)
       obtain ⟨$value,returnedEq⟩ := has_value
       rw [returnedEq] at $called:ident $tail:ident
       rw [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at $tail:ident
       dsimp! only at $tail:ident))

/-- The complete successful native phase path, including the actual returned
element accumulator and every scalar-tail call. No arithmetic is assumed. -/
theorem evaluate_phase_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (initial : kernel.Accumulated) (phase : Usize)
    (output : kernel.Accumulated) (next : Context)
    (actual : kernel.evaluate_phase ctx packet dual chart data initial phase=ok (.Ok (),next,output)) :
    Nonempty (PhaseCalls ctx packet dual chart data initial phase output next) := by
  unfold kernel.evaluate_phase at actual
  phase_context_step totals c1 totalsCall tail at actual
  phase_context_step eta c2 heightCall tail at tail
  phase_context_step normal c3 normalCall tail at tail
  phase_context_step longitudinal c4 longitudinalCall tail at tail
  phase_context_step transverse c5 transverseCall tail at tail
  phase_mutation_step elementsAccepted c6 elements elementsCall tail at tail
  cases elementsAccepted
  phase_context_step values c7 kinematicCall tail at tail
  phase_context_step moment c8 squareCall tail at tail
  phase_context_step restored c9 restoringCall tail at tail
  phase_mutation_step kinematicAccepted c10 kinematicSum kinematicAddCall tail at tail
  cases kinematicAccepted
  rw [entry_call eta 0#usize (by decide),bind_tc_ok,entry_call eta 1#usize (by decide),bind_tc_ok] at tail
  phase_context_step eta01 c11 eta01Call tail at tail
  rw [entry_call eta 2#usize (by decide),bind_tc_ok] at tail
  phase_context_step etaEnd c12 etaEndCall tail at tail
  phase_context_step etaSquare c13 etaSquareCall tail at tail
  phase_context_step etaNorm c14 normCall tail at tail
  rw [entry_call data.energy_weights 3#usize (by decide),bind_tc_ok] at tail
  phase_context_step etaEnergy c15 energyWeightCall tail at tail
  phase_mutation_step energyAccepted last energySum energyAddCall tail at tail
  cases energyAccepted
  have returned := Result.ok.inj tail
  have nextEq : last=next := congrArg (fun result => result.2.1) returned
  have outputEq : output={elements with kinematic := kinematicSum,energy := energySum} :=
    (congrArg (fun result => result.2.2) returned).symm
  rw [nextEq] at energyAddCall
  rw [zero_index,one_index] at eta01Call
  rw [two_index] at etaEndCall
  rw [energy_index] at energyWeightCall
  exact ⟨{
    totals,eta,normal,longitudinal,transverse,elements,c1,c2,c3,c4,c5,c6
    totals_call := totalsCall
    height_call := heightCall
    normal_call := normalCall
    longitudinal_call := longitudinalCall
    transverse_call := transverseCall
    elements_call := elementsCall
    scalar := {
      values,moment,restored,kinematicSum,eta01,etaEnd,etaSquare,etaNorm,etaEnergy,energySum
      c1 := c7,c2 := c8,c3 := c9,c4 := c10,c5 := c11,c6 := c12,c7 := c13,c8 := c14,c9 := c15
      kinematic := kinematicCall
      square := squareCall
      restoring := restoringCall
      kinematic_add := kinematicAddCall
      eta01_add := eta01Call
      eta_end_add := etaEndCall
      eta_square := etaSquareCall
      norm_square := normCall
      energy_weight := energyWeightCall
      energy_add := energyAddCall
      outcome := outputEq
    }
  }⟩

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls.small_register_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls.small_register_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls.kinematic_polynomial_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls.kinematic_polynomial_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls.evaluate_phase_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls.evaluate_phase_calls
