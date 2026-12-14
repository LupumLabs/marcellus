import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Funs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.WordMeaning
import Navier.FreeSurfaceResponsePiecewiseChargeSource.OriginalWords
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts
import Navier.FreeSurfaceResponsePiecewiseChargeSource.KinematicCalls

/-! Actual emitted mixed element, nine-element loop and complete phase paths.
Every record contains successful-return equations with their actual contexts. -/
open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls
open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource
open free_surface.response.piecewise_flow.charge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

structure ElementPath (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues) (prefixes : kernel.Prefixes)
    (before : kernel.mixed.MixedAccumulated) (element : Usize) (next : Context) (afterPrefixes : kernel.Prefixes)
    (after : kernel.mixed.MixedAccumulated) where
  shapes : kernel.ElementShapes
  a1 : kernel.Accumulated
  a2 : kernel.Accumulated
  a3 : kernel.Accumulated
  a4 : kernel.Accumulated
  a5 : kernel.Accumulated
  c1 : Context
  c2 : Context
  c3 : Context
  c4 : Context
  c5 : Context
  reconstruction : kernel.reconstruct_element ctx packet dual
    { fractional := chart.fractional,mode := data.index,phase := block.phase,element }
    block.totals prefixes=ok (.Ok shapes,c1,afterPrefixes)
  alpha : kernel.mixed.charge_alpha c1 shapes block split data before.base element=ok (.Ok (),c2,a1)
  beta : kernel.charge_beta c2 shapes block data a1 element=ok (.Ok (),c3,a2)
  transverseA : kernel.charge_transverse_a c3 shapes block data a2 element=ok (.Ok (),c4,a3)
  transverseB : kernel.charge_transverse_b c4 shapes data a3 element=ok (.Ok (),c5,a4)
  endpoint : kernel.charge_endpoint_energy c5 shapes data a4 element=ok (.Ok (),next,a5)
  outcome : after={before with base:=a5}

theorem evaluate_element_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues) (prefixes : kernel.Prefixes)
    (before : kernel.mixed.MixedAccumulated) (element : Usize) (next : Context) (afterPrefixes : kernel.Prefixes)
    (after : kernel.mixed.MixedAccumulated)
    (actual : kernel.mixed.evaluate_element ctx packet dual chart data block split prefixes before element=
      ok (.Ok (),next,afterPrefixes,after)) :
    Nonempty (ElementPath ctx packet dual chart data block split prefixes before element next afterPrefixes after) := by
  unfold kernel.mixed.evaluate_element at actual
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
            exact ⟨{
              shapes,a1,a2,a3,a4,c1,c2,c3,c4,c5,reconstruction,alpha,beta,transverseA,transverseB,endpoint
              a5:=output
              outcome:=rfl }⟩

abbrev ElementsState := Context × kernel.mixed.MixedAccumulated × kernel.Prefixes × Usize
abbrev ElementsResult := core.result.Result Unit Refusal × Context × kernel.mixed.MixedAccumulated

def ElementsStep (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues)
    (before : kernel.mixed.MixedAccumulated) (prefixes : kernel.Prefixes) (element : Usize)
    (flow : ControlFlow ElementsState ElementsResult) : Prop :=
  match flow with
  | .cont (next,after,afterPrefixes,advanced) => element.val < 9 ∧
    kernel.mixed.evaluate_element ctx packet dual chart data block split prefixes before element=ok (.Ok (),next,afterPrefixes,after) ∧
    advanced.val=element.val+1
  | .done returned => ∀ next after,returned=(.Ok (),next,after) → 9 ≤ element.val ∧ after=before

theorem evaluate_elements_body_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues)
    (before : kernel.mixed.MixedAccumulated) (prefixes : kernel.Prefixes) (element : Usize)
    (flow : ControlFlow ElementsState ElementsResult)
    (actual : kernel.mixed.evaluate_elements_loop.body packet dual chart data block split ctx before prefixes element=ok flow) :
    ElementsStep ctx packet dual chart data block split before prefixes element flow := by
  unfold kernel.mixed.evaluate_elements_loop.body at actual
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
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues)
    (before after : kernel.mixed.MixedAccumulated) (next : Context)
    (actual : kernel.mixed.evaluate_elements ctx packet dual chart data block split before=ok (.Ok (),next,after)) :
    ∃ zero,polynomial.row_zero=ok zero ∧
      kernel.mixed.evaluate_elements_loop ctx packet dual chart data block split before
        { w := zero,integral_w := zero,zeta := zero } 0#usize=ok (.Ok (),next,after) := by
  unfold kernel.mixed.evaluate_elements at actual
  exact ResultFacts.bind_success _ _ _ actual


abbrev phaseBlock (phase : Usize) (totals : kernel.Totals)
    (eta normal longitudinal transverse : TimeValues) : kernel.BlockValues :=
  {phase,totals,eta,normal,longitudinal,transverse}

/-- Contexts include the inserted normal charge between the kinematic and
surface-energy operations. No unchanged old scalar path is asserted here. -/
structure PhasePath (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (normalWeight : Register 160#usize)
    (initial : kernel.mixed.MixedAccumulated) (phase : Usize)
    (output : kernel.mixed.MixedAccumulated) (next : Context) where
  totals : kernel.Totals
  eta : TimeValues
  normal : TimeValues
  longitudinal : TimeValues
  transverse : TimeValues
  split : TimeValues
  elements : kernel.mixed.MixedAccumulated
  values : TimeValues
  moment : Register 160#usize
  restored : Register 160#usize
  kinematicSum : Register 160#usize
  normalMoment : Register 160#usize
  normalWeighted : Register 160#usize
  normalSum : Register 160#usize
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
  c10 : Context
  c11 : Context
  c12 : Context
  c13 : Context
  c14 : Context
  c15 : Context
  c16 : Context
  c17 : Context
  c18 : Context
  c19 : Context
  totals_call : kernel.totals {ctx with stage:=.Shapes} packet dual data.index phase chart.fractional=
    ok (.Ok totals,c1)
  height_call : kernel.height c1 packet data.index phase chart.fractional=ok (.Ok eta,c2)
  normal_call : kernel.load c2 packet data.index phase 0#usize chart.fractional=ok (.Ok normal,c3)
  longitudinal_call : kernel.vector_load c3 packet data.index phase false chart.fractional=
    ok (.Ok longitudinal,c4)
  transverse_call : kernel.vector_load c4 packet data.index phase true chart.fractional=
    ok (.Ok transverse,c5)
  split_call : kernel.mixed.split_polynomial c5 (phaseBlock phase totals eta normal longitudinal transverse)=
    ok (.Ok split,c6)
  elements_call : kernel.mixed.evaluate_elements c6 packet dual chart data
    (phaseBlock phase totals eta normal longitudinal transverse) split initial=ok (.Ok (),c7,elements)
  kinematic_call : kernel.kinematic_polynomial {c7 with stage:=.Combine} chart
    (phaseBlock phase totals eta normal longitudinal transverse)=ok (.Ok values,c8)
  kinematic_square : polynomial.time_square c8 values=ok (.Ok moment,c9)
  kinematic_restoring : arithmetic.Context.mul_nat 160#usize c9 moment data.restoring=ok (.Ok restored,c10)
  kinematic_add : kernel.add_positive c10 elements.base.kinematic restored=ok (.Ok (),c11,kinematicSum)
  normal_square : polynomial.time_square c11 split=ok (.Ok normalMoment,c12)
  normal_multiply : arithmetic.Context.mul_nat 160#usize c12 normalMoment normalWeight=
    ok (.Ok normalWeighted,c13)
  normal_add : kernel.add_positive c13 elements.normal normalWeighted=ok (.Ok (),c14,normalSum)
  eta01_add : arithmetic.Context.add c14 (entry eta (0 : Fin 3)) (entry eta (1 : Fin 3))=
    ok (.Ok eta01,c15)
  eta_end_add : arithmetic.Context.add c15 eta01 (entry eta (2 : Fin 3))=ok (.Ok etaEnd,c16)
  eta_square : arithmetic.Context.mul_nat 160#usize c16 etaEnd.magnitude etaEnd.magnitude=
    ok (.Ok etaSquare,c17)
  norm_square : arithmetic.Context.mul_nat 160#usize c17 etaSquare chart.norm=ok (.Ok etaNorm,c18)
  energy_weight : arithmetic.Context.mul_nat 160#usize c18 etaNorm (entry data.energy_weights (3 : Fin 4))=
    ok (.Ok etaEnergy,c19)
  energy_add : kernel.add_positive c19 elements.base.energy etaEnergy=ok (.Ok (),next,energySum)
  outcome : output={base:={elements.base with kinematic:=kinematicSum,energy:=energySum},normal:=normalSum}

abbrev PhasePath.block {ctx : Context} {packet : OriginalWords.CellWords} {dual : OriginalWords.DualWords}
    {chart : kernel.Chart} {data : kernel.ModeData} {normalWeight : Register 160#usize}
    {initial : kernel.mixed.MixedAccumulated} {phase : Usize}
    {output : kernel.mixed.MixedAccumulated} {next : Context}
    (calls : PhasePath ctx packet dual chart data normalWeight initial phase output next) : kernel.BlockValues :=
  phaseBlock phase calls.totals calls.eta calls.normal calls.longitudinal calls.transverse

private theorem zero_index : (⟨(0#usize).val,by decide⟩ : Fin 3)=(0 : Fin 3) := Fin.ext (by scalar_tac)
private theorem one_index : (⟨(1#usize).val,by decide⟩ : Fin 3)=(1 : Fin 3) := Fin.ext (by scalar_tac)
private theorem two_index : (⟨(2#usize).val,by decide⟩ : Fin 3)=(2 : Fin 3) := Fin.ext (by scalar_tac)
private theorem energy_index : (⟨(3#usize).val,by decide⟩ : Fin 4)=(3 : Fin 4) := Fin.ext (by scalar_tac)

/-- The complete emitted phase, including shared split and normal values,
all nine elements, and the exact inserted normal context chain. -/
theorem evaluate_phase_calls (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (normalWeight : Register 160#usize)
    (initial : kernel.mixed.MixedAccumulated) (phase : Usize)
    (output : kernel.mixed.MixedAccumulated) (next : Context)
    (actual : kernel.mixed.evaluate_phase ctx packet dual chart data normalWeight initial phase=
      ok (.Ok (),next,output)) :
    Nonempty (PhasePath ctx packet dual chart data normalWeight initial phase output next) := by
  unfold kernel.mixed.evaluate_phase at actual
  phase_context_step totals c1 totalsCall tail at actual
  phase_context_step eta c2 heightCall tail at tail
  phase_context_step normal c3 normalCall tail at tail
  phase_context_step longitudinal c4 longitudinalCall tail at tail
  phase_context_step transverse c5 transverseCall tail at tail
  phase_context_step split c6 splitCall tail at tail
  phase_mutation_step elementsAccepted c7 elements elementsCall tail at tail
  cases elementsAccepted
  phase_context_step values c8 kinematicCall tail at tail
  phase_context_step moment c9 squareCall tail at tail
  phase_context_step restored c10 restoringCall tail at tail
  phase_mutation_step kinematicAccepted c11 kinematicSum kinematicAddCall tail at tail
  cases kinematicAccepted
  phase_context_step normalMoment c12 normalSquareCall tail at tail
  phase_context_step normalWeighted c13 normalMultiplyCall tail at tail
  phase_mutation_step normalAccepted c14 normalSum normalAddCall tail at tail
  cases normalAccepted
  rw [entry_call eta 0#usize (by decide),bind_tc_ok,entry_call eta 1#usize (by decide),bind_tc_ok] at tail
  phase_context_step eta01 c15 eta01Call tail at tail
  rw [entry_call eta 2#usize (by decide),bind_tc_ok] at tail
  phase_context_step etaEnd c16 etaEndCall tail at tail
  phase_context_step etaSquare c17 etaSquareCall tail at tail
  phase_context_step etaNorm c18 normCall tail at tail
  rw [entry_call data.energy_weights 3#usize (by decide),bind_tc_ok] at tail
  phase_context_step etaEnergy c19 energyWeightCall tail at tail
  phase_mutation_step energyAccepted last energySum energyAddCall tail at tail
  cases energyAccepted
  have returned := Result.ok.inj tail
  have nextEq : last=next := congrArg (fun result => result.2.1) returned
  have outputEq : output=
      {base:={elements.base with kinematic:=kinematicSum,energy:=energySum},normal:=normalSum} :=
    (congrArg (fun result => result.2.2) returned).symm
  rw [nextEq] at energyAddCall
  rw [zero_index,one_index] at eta01Call
  rw [two_index] at etaEndCall
  rw [energy_index] at energyWeightCall
  exact ⟨{
    totals,eta,normal,longitudinal,transverse,split,elements,values,moment,restored,kinematicSum,
    normalMoment,normalWeighted,normalSum,eta01,etaEnd,etaSquare,etaNorm,etaEnergy,energySum,
    c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,
    totals_call:=totalsCall,height_call:=heightCall,normal_call:=normalCall,
    longitudinal_call:=longitudinalCall,transverse_call:=transverseCall,split_call:=splitCall,
    elements_call:=elementsCall,kinematic_call:=kinematicCall,kinematic_square:=squareCall,
    kinematic_restoring:=restoringCall,kinematic_add:=kinematicAddCall,
    normal_square:=normalSquareCall,normal_multiply:=normalMultiplyCall,normal_add:=normalAddCall,
    eta01_add:=eta01Call,eta_end_add:=etaEndCall,eta_square:=etaSquareCall,norm_square:=normCall,
    energy_weight:=energyWeightCall,energy_add:=energyAddCall,outcome:=outputEq }⟩

end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_element_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_element_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_elements_body_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_elements_body_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_elements_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_elements_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_phase_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls.evaluate_phase_calls
