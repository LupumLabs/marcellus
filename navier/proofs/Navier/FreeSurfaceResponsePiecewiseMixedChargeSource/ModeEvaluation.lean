import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ScalarCharges
import Navier.FreeSurfaceResponsePiecewiseChargeSource.ChartResults

/-! Complete two-phase accumulation after the actual mode factor setup. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning ReconstructionInterface ChartMeaning ChartResults
open FluxInterface Interface
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

def momentumPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ :=
  Interface.momentumElements c mode (cell.block mode phase) fractional
def kinematicPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ := Interface.kinematicRaw c mode (cell.block mode phase) fractional
def energyPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ := Interface.energyRaw c mode (cell.block mode phase) fractional

def normalPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ := Interface.normalRaw c mode (cell.block mode phase) fractional

abbrev PhaseState := Context × kernel.mixed.MixedAccumulated × Usize
abbrev PhaseReturn := core.result.Result Unit Refusal × Context × kernel.mixed.MixedAccumulated

private def body (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (normal : Register 160#usize) (ctx : Context)
    (before : kernel.mixed.MixedAccumulated) (phase : Usize) : Result (ControlFlow PhaseState PhaseReturn) :=
  kernel.mixed.evaluate_mode_loop.body packet dual chart data.index normal data.factors data.weights data.energy_weights
    data.restoring ctx before phase

private def phaseStep (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (mode : Fin 3) (before : kernel.mixed.MixedAccumulated) (phase : Usize) :
    ControlFlow PhaseState PhaseReturn → Prop
  | .cont (_,after,next) => ∃ inside : phase.val < 2, next.val=phase.val+1 ∧
      Increment
        (momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ⟨phase.val,inside⟩)
        (kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ⟨phase.val,inside⟩)
        (energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ⟨phase.val,inside⟩)
        (normalPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ⟨phase.val,inside⟩) before after
  | .done (returned,_,after) => returned = .Ok () → 2 ≤ phase.val ∧ after=before

private theorem phase_body_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (normal : Register 160#usize) (before : kernel.mixed.MixedAccumulated) (phase : Usize) (mode : Fin 3)
    (modeMeaning : ModeMeaning (model chart) mode data)
    (normalMeaning : (natDenote normal : ℚ)=PiecewiseMixedCharge.ChartAlgebra.normalWeight (model chart) mode) (flow : ControlFlow PhaseState PhaseReturn)
    (actual : body packet dual chart data normal ctx before phase=ok flow) :
    phaseStep packet dual chart mode before phase flow := by
  unfold body kernel.mixed.evaluate_mode_loop.body at actual
  by_cases active : phase < 2#usize
  · simp only [if_pos active] at actual
    have inside : phase.val < 2 := by scalar_tac
    obtain ⟨⟨returned,after,accumulated⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      have same : flow=.done (.Err error,after,accumulated) := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
      simp [same,phaseStep]
    | Ok token =>
      cases token
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      obtain ⟨next,advanced,tail⟩ := bind_success _ _ _ tail
      have addition := UScalar.add_equiv phase 1#usize
      rw [advanced] at addition
      have successor : next.val=phase.val+1 := by simpa using addition.2.1
      have same : flow=.cont (after,accumulated,next) := (Result.ok.inj tail).symm
      have phaseCall : kernel.mixed.evaluate_phase ctx packet dual chart data normal before phase=ok (.Ok (),after,accumulated) := called
      rw [same]
      exact ⟨inside,successor,CellEvaluation.evaluate_phase_successful ctx packet dual fractional chart original data normal before phase
        inside accumulated after mode modeMeaning normalMeaning phaseCall⟩
  · have same : flow=.done (.Ok (),ctx,before) := by
      simpa only [if_neg active,Result.ok.injEq] using actual.symm
    rw [same]
    exact fun _ => ⟨by scalar_tac,rfl⟩

theorem phases_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (normal : Register 160#usize) (before after : kernel.mixed.MixedAccumulated) (phase : Usize) (bound : phase.val ≤ 2)
    (next : Context) (mode : Fin 3) (modeMeaning : ModeMeaning (model chart) mode data)
    (normalMeaning : (natDenote normal : ℚ)=PiecewiseMixedCharge.ChartAlgebra.normalWeight (model chart) mode)
    (actual : kernel.mixed.evaluate_mode_loop ctx packet dual chart before data.index normal data.factors data.weights
      data.energy_weights data.restoring phase=ok (.Ok (),next,after)) :
    Increment
      (FieldCalls.remaining (momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      (FieldCalls.remaining (kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      (FieldCalls.remaining (energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      (FieldCalls.remaining (normalPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      before after := by
  let f := momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let g := kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let h := energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let j := normalPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let goalM := (natDenote before.base.momentum : ℚ)+FieldCalls.remaining f phase.val
  let goalK := (natDenote before.base.kinematic : ℚ)+FieldCalls.remaining g phase.val
  let goalE := (natDenote before.base.energy : ℚ)+FieldCalls.remaining h phase.val
  let goalN := (natDenote before.normal : ℚ)+FieldCalls.remaining j phase.val
  let inv := fun state : PhaseState => state.2.2.val ≤ 2 ∧
    (natDenote state.2.1.base.momentum : ℚ)+FieldCalls.remaining f state.2.2.val=goalM ∧
    (natDenote state.2.1.base.kinematic : ℚ)+FieldCalls.remaining g state.2.2.val=goalK ∧
    (natDenote state.2.1.base.energy : ℚ)+FieldCalls.remaining h state.2.2.val=goalE ∧
    (natDenote state.2.1.normal : ℚ)+FieldCalls.remaining j state.2.2.val=goalN
  let post := fun returned : PhaseReturn => ∀ next output, returned=(.Ok (),next,output) →
    Increment (FieldCalls.remaining f phase.val) (FieldCalls.remaining g phase.val) (FieldCalls.remaining h phase.val) (FieldCalls.remaining j phase.val) before output
  unfold kernel.mixed.evaluate_mode_loop at actual
  change loop (fun ((context,accumulated,index) : PhaseState) => body packet dual chart data normal context accumulated index)
    (ctx,before,phase)=ok (core.result.Result.Ok (),next,after) at actual
  have checked : post (.Ok (),next,after) := LoopFacts.successful
    (fun (context,accumulated,index) => body packet dual chart data normal context accumulated index)
    inv (fun state => 2-state.2.2.val) post
    (by
      rintro ⟨context,accumulated,index⟩ ⟨context1,accumulated1,index1⟩ ⟨upper,m,k,e,n⟩ called
      obtain ⟨inside,advanced,charges⟩ := phase_body_successful context packet dual fractional chart original data normal accumulated
        index mode modeMeaning normalMeaning (.cont (context1,accumulated1,index1)) called
      change index1.val=index.val+1 at advanced
      refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
      · change index1.val ≤ 2
        omega
      · change (natDenote accumulated1.base.momentum : ℚ)+FieldCalls.remaining f index1.val=goalM
        have changed := charges.momentum
        change (natDenote accumulated1.base.momentum : ℚ)=(natDenote accumulated.base.momentum : ℚ)+f ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step f index.val inside]
        exact m
      · change (natDenote accumulated1.base.kinematic : ℚ)+FieldCalls.remaining g index1.val=goalK
        have changed := charges.kinematic
        change (natDenote accumulated1.base.kinematic : ℚ)=(natDenote accumulated.base.kinematic : ℚ)+g ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step g index.val inside]
        exact k
      · change (natDenote accumulated1.base.energy : ℚ)+FieldCalls.remaining h index1.val=goalE
        have changed := charges.energy
        change (natDenote accumulated1.base.energy : ℚ)=(natDenote accumulated.base.energy : ℚ)+h ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step h index.val inside]
        exact e
      · change (natDenote accumulated1.normal : ℚ)+FieldCalls.remaining j index1.val=goalN
        have changed := charges.normal
        change (natDenote accumulated1.normal : ℚ)=(natDenote accumulated.normal : ℚ)+j ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step j index.val inside]
        exact n
      · change 2-index1.val < 2-index.val
        omega)
    (by
      rintro ⟨context,accumulated,index⟩ returned ⟨upper,m,k,e,n⟩ called last output success
      subst returned
      obtain ⟨finished,unchanged⟩ := phase_body_successful context packet dual fractional chart original data normal accumulated
        index mode modeMeaning normalMeaning (.done (.Ok (),last,output)) called rfl
      subst output
      refine ⟨?_,?_,?_,?_⟩
      · change (natDenote accumulated.base.momentum : ℚ)=goalM
        change (natDenote accumulated.base.momentum : ℚ)+FieldCalls.remaining f index.val=goalM at m
        simpa only [FieldCalls.remaining_end f index.val finished,add_zero] using m
      · change (natDenote accumulated.base.kinematic : ℚ)=goalK
        change (natDenote accumulated.base.kinematic : ℚ)+FieldCalls.remaining g index.val=goalK at k
        simpa only [FieldCalls.remaining_end g index.val finished,add_zero] using k
      · change (natDenote accumulated.base.energy : ℚ)=goalE
        change (natDenote accumulated.base.energy : ℚ)+FieldCalls.remaining h index.val=goalE at e
        simpa only [FieldCalls.remaining_end h index.val finished,add_zero] using e
      · change (natDenote accumulated.normal : ℚ)=goalN
        change (natDenote accumulated.normal : ℚ)+FieldCalls.remaining j index.val=goalN at n
        simpa only [FieldCalls.remaining_end j index.val finished,add_zero] using n)
    (ctx,before,phase) ⟨bound,rfl,rfl,rfl,rfl⟩ (.Ok (),next,after) actual
  exact checked next after rfl

theorem evaluate_mode_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (before after : kernel.mixed.MixedAccumulated) (mode : Usize) (hm : mode.val < 3) (next : Context)
    (actual : kernel.mixed.evaluate_mode ctx packet dual chart before mode=ok (.Ok (),next,after)) :
    Increment
      (∑ phase,momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      (∑ phase,kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      (∑ phase,energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      (∑ phase,normalPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      before after := by
  obtain ⟨calls⟩ := ModeCalls.calls_successful ctx packet dual chart before mode hm after next actual
  have modeMeaning := ModeCalls.mode_meaning hm calls
  have normalMeaning := ScalarCharges.normal_weight_mode_successful calls.c4 chart (model chart) ⟨mode.val,hm⟩
    calls.n calls.data (by intro i; rfl) calls.n_value modeMeaning calls.normal calls.c5 calls.normalCall
  have result := phases_loop_successful calls.c5 packet dual fractional chart original calls.data calls.normal before after 0#usize
    (by decide) next ⟨mode.val,hm⟩ modeMeaning normalMeaning calls.phases
  simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero] using result

def momentumMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,momentumPhase cell c fractional mode phase
def kinematicMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,kinematicPhase cell c fractional mode phase
def energyMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,energyPhase cell c fractional mode phase

def normalMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,normalPhase cell c fractional mode phase

abbrev ModeState := Context × kernel.mixed.MixedAccumulated × Usize
abbrev ModeReturn := core.result.Result kernel.mixed.MixedAccumulated Refusal × Context

private def modeStep (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (before : kernel.mixed.MixedAccumulated) (mode : Usize) :
    ControlFlow ModeState ModeReturn → Prop
  | .cont (_,after,next) => ∃ inside : mode.val < 3, next.val=mode.val+1 ∧
      Increment
        (momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩)
        (kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩)
        (energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩)
        (normalMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩) before after
  | .done (returned,_) => ∀ output, returned=.Ok output → 3 ≤ mode.val ∧ output=before

private theorem mode_body_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (before : kernel.mixed.MixedAccumulated) (mode : Usize) (flow : ControlFlow ModeState ModeReturn)
    (actual : kernel.mixed.evaluate_modes_loop.body packet dual chart ctx before mode=ok flow) :
    modeStep packet dual chart before mode flow := by
  unfold kernel.mixed.evaluate_modes_loop.body at actual
  by_cases active : mode < 3#usize
  · simp only [if_pos active] at actual
    have inside : mode.val < 3 := by scalar_tac
    obtain ⟨⟨returned,after,accumulated⟩,called,tail⟩ := bind_success _ _ _ actual
    simp only [uncurry_apply_pair] at tail
    cases returned with
    | Err error =>
      have same : flow=.done (.Err error,after) := by
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using tail.symm
      simp [same,modeStep]
    | Ok token =>
      cases token
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok] at tail
      obtain ⟨next,advanced,tail⟩ := bind_success _ _ _ tail
      have addition := UScalar.add_equiv mode 1#usize
      rw [advanced] at addition
      have successor : next.val=mode.val+1 := by simpa using addition.2.1
      have same : flow=.cont (after,accumulated,next) := (Result.ok.inj tail).symm
      rw [same]
      exact ⟨inside,successor,evaluate_mode_successful ctx packet dual fractional chart original
        before accumulated mode inside after called⟩
  · have same : flow=.done (.Ok before,ctx) := by
      simpa only [if_neg active,Result.ok.injEq] using actual.symm
    rw [same]
    intro output same
    exact ⟨by scalar_tac,(core.result.Result.Ok.inj same).symm⟩

theorem modes_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (before after : kernel.mixed.MixedAccumulated) (mode : Usize) (bound : mode.val ≤ 3) (next : Context)
    (actual : kernel.mixed.evaluate_modes_loop ctx packet dual chart before mode=ok (.Ok after,next)) :
    Increment
      (FieldCalls.remaining (momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      (FieldCalls.remaining (kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      (FieldCalls.remaining (energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      (FieldCalls.remaining (normalMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      before after := by
  let f := momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let g := kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let h := energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let j := normalMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let goalM := (natDenote before.base.momentum : ℚ)+FieldCalls.remaining f mode.val
  let goalK := (natDenote before.base.kinematic : ℚ)+FieldCalls.remaining g mode.val
  let goalE := (natDenote before.base.energy : ℚ)+FieldCalls.remaining h mode.val
  let goalN := (natDenote before.normal : ℚ)+FieldCalls.remaining j mode.val
  let inv := fun state : ModeState => state.2.2.val ≤ 3 ∧
    (natDenote state.2.1.base.momentum : ℚ)+FieldCalls.remaining f state.2.2.val=goalM ∧
    (natDenote state.2.1.base.kinematic : ℚ)+FieldCalls.remaining g state.2.2.val=goalK ∧
    (natDenote state.2.1.base.energy : ℚ)+FieldCalls.remaining h state.2.2.val=goalE ∧
    (natDenote state.2.1.normal : ℚ)+FieldCalls.remaining j state.2.2.val=goalN
  let post := fun returned : ModeReturn => ∀ output next, returned=(.Ok output,next) →
    Increment (FieldCalls.remaining f mode.val) (FieldCalls.remaining g mode.val) (FieldCalls.remaining h mode.val) (FieldCalls.remaining j mode.val) before output
  unfold kernel.mixed.evaluate_modes_loop at actual
  have checked : post (.Ok after,next) := LoopFacts.successful
    (fun (context,accumulated,index) => kernel.mixed.evaluate_modes_loop.body packet dual chart context accumulated index)
    inv (fun state => 3-state.2.2.val) post
    (by
      rintro ⟨context,accumulated,index⟩ ⟨context1,accumulated1,index1⟩ ⟨upper,m,k,e,n⟩ called
      obtain ⟨inside,advanced,charges⟩ := mode_body_successful context packet dual fractional chart original accumulated
        index (.cont (context1,accumulated1,index1)) called
      change index1.val=index.val+1 at advanced
      refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
      · change index1.val ≤ 3
        omega
      · change (natDenote accumulated1.base.momentum : ℚ)+FieldCalls.remaining f index1.val=goalM
        have changed := charges.momentum
        change (natDenote accumulated1.base.momentum : ℚ)=(natDenote accumulated.base.momentum : ℚ)+f ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step f index.val inside]
        exact m
      · change (natDenote accumulated1.base.kinematic : ℚ)+FieldCalls.remaining g index1.val=goalK
        have changed := charges.kinematic
        change (natDenote accumulated1.base.kinematic : ℚ)=(natDenote accumulated.base.kinematic : ℚ)+g ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step g index.val inside]
        exact k
      · change (natDenote accumulated1.base.energy : ℚ)+FieldCalls.remaining h index1.val=goalE
        have changed := charges.energy
        change (natDenote accumulated1.base.energy : ℚ)=(natDenote accumulated.base.energy : ℚ)+h ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step h index.val inside]
        exact e
      · change (natDenote accumulated1.normal : ℚ)+FieldCalls.remaining j index1.val=goalN
        have changed := charges.normal
        change (natDenote accumulated1.normal : ℚ)=(natDenote accumulated.normal : ℚ)+j ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step j index.val inside]
        exact n
      · change 3-index1.val < 3-index.val
        omega)
    (by
      rintro ⟨context,accumulated,index⟩ returned ⟨upper,m,k,e,n⟩ called output last success
      subst returned
      obtain ⟨finished,unchanged⟩ := mode_body_successful context packet dual fractional chart original accumulated
        index (.done (.Ok output,last)) called output rfl
      subst output
      refine ⟨?_,?_,?_,?_⟩
      · change (natDenote accumulated.base.momentum : ℚ)=goalM
        change (natDenote accumulated.base.momentum : ℚ)+FieldCalls.remaining f index.val=goalM at m
        simpa only [FieldCalls.remaining_end f index.val finished,add_zero] using m
      · change (natDenote accumulated.base.kinematic : ℚ)=goalK
        change (natDenote accumulated.base.kinematic : ℚ)+FieldCalls.remaining g index.val=goalK at k
        simpa only [FieldCalls.remaining_end g index.val finished,add_zero] using k
      · change (natDenote accumulated.base.energy : ℚ)=goalE
        change (natDenote accumulated.base.energy : ℚ)+FieldCalls.remaining h index.val=goalE at e
        simpa only [FieldCalls.remaining_end h index.val finished,add_zero] using e
      · change (natDenote accumulated.normal : ℚ)=goalN
        change (natDenote accumulated.normal : ℚ)+FieldCalls.remaining j index.val=goalN at n
        simpa only [FieldCalls.remaining_end j index.val finished,add_zero] using n)
    (ctx,before,mode) ⟨bound,rfl,rfl,rfl,rfl⟩ (.Ok after,next) actual
  exact checked after next rfl

private theorem register_zero_meaning (N : Usize) : natDenote (reference.Register.ZERO N)=0 := by
  have same : reference.Register.ZERO N=NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO N := by
    unfold reference.Register.ZERO NavierFreeSurfaceResponsePiecewiseChargeSource.reference.Register.ZERO
    rfl
  rw [same]
  exact ArithmeticFacts.verified.register_zero N

theorem evaluate_modes_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (output : kernel.mixed.MixedAccumulated) (next : Context)
    (actual : kernel.mixed.evaluate_modes ctx packet dual chart=ok (.Ok output,next)) :
    (natDenote output.base.momentum : ℚ)=∑ mode,momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ∧
    (natDenote output.base.kinematic : ℚ)=∑ mode,kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ∧
    (natDenote output.base.energy : ℚ)=∑ mode,energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ∧
    (natDenote output.normal : ℚ)=∑ mode,normalMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode := by
  unfold kernel.mixed.evaluate_modes at actual
  have charges := modes_loop_successful ctx packet dual fractional chart original _ output 0#usize (by decide) next actual
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      register_zero_meaning,Nat.cast_zero,zero_add] using charges.momentum
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      register_zero_meaning,Nat.cast_zero,zero_add] using charges.kinematic
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      register_zero_meaning,Nat.cast_zero,zero_add] using charges.energy
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      register_zero_meaning,Nat.cast_zero,zero_add] using charges.normal

/-- The constant normal correction adds no omitted high-degree coefficient. -/
theorem mixed_flux_degree (b : BlockData) (component : Fin 4) (time : Fin 3) :
    HasDegree 9 (Interface.mixedFlux b component time) := by
  fin_cases component
  · change HasDegree 9 (b.alpha time-constants (PiecewiseMixedCharge.lambdaPowers b time))
    exact (b.alpha_degree time).sub (HasDegree.constants 9 _)
  · change HasDegree 9 (b.beta time)
    exact (b.beta_degree time).mono (by decide)
  · change HasDegree 9 (b.fluxA time)
    exact (b.fluxA_degree time).mono (by decide)
  · change HasDegree 9 (b.fluxB time)
    exact (b.fluxB_degree time).mono (by decide)

theorem mixed_flux_moment (b : BlockData) (component : Fin 4) :
    (∑ element,elementSquare (Interface.mixedFlux b component) element)=
      PiecewiseMixedCharge.ChartAlgebra.mixedBlockMoments b component := by
  rw [ElementMoments.element_square_sum _ (mixed_flux_degree b component)]
  fin_cases component <;> rfl

theorem mixed_momentum_account (c : ChartAlgebra.Chart) (mode : Fin 3)
    (b : BlockData) (fractional : U32) :
    Interface.momentumElements c mode b fractional=momentumScale c fractional*
      ∑ component,ChartAlgebra.weight c mode component*PiecewiseMixedCharge.ChartAlgebra.mixedBlockMoments b component := by
  unfold Interface.momentumElements Interface.momentumElement
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro component _
  rw [←Finset.mul_sum,mixed_flux_moment]
  ring

theorem mixed_momentum_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (physical : b.physical=c.physical mode) (duration : b.duration=c.duration) :
    c.a 6*Interface.momentumElements c mode b fractional/
      ChartAlgebra.iDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=PiecewiseMixedCharge.blockIMix b := by
  let C := shapeDenominator fractional
  let N := ChartMoments.normDenominator
  let S := C^2*(ChartAlgebra.A c)^2*N
  let raw : Fin 4 → ℚ := fun component => S*PiecewiseMixedCharge.ChartAlgebra.mixedBlockMoments b component
  have nonzero : S≠0 := ne_of_gt (BlockMoments.momentum_scale_positive c valid fractional)
  have moments : ∀ component,raw component/(C^2*(ChartAlgebra.A c)^2*N)=
      PiecewiseMixedCharge.ChartAlgebra.mixedBlockMoments b component := by
    intro component
    change (S*PiecewiseMixedCharge.ChartAlgebra.mixedBlockMoments b component)/S=_
    apply (div_eq_iff nonzero).2
    ring
  have account : Interface.momentumElements c mode b fractional=∑ component,ChartAlgebra.weight c mode component*raw component := by
    rw [mixed_momentum_account,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro component _
    dsimp only [raw,S,C,N,momentumScale]
    ring
  calc
    _=ChartAlgebra.momentumRatio c C N mode raw := by rw [account]; rfl
    _=PiecewiseMixedCharge.blockIMix b :=
      PiecewiseMixedCharge.ChartAlgebra.momentum_block c valid C N mode b physical duration raw moments

theorem mixed_hilbert_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (physical : b.physical=c.physical mode) (duration : b.duration=c.duration) :
    PiecewiseMixedCharge.ChartAlgebra.jRatio c (shapeDenominator fractional)
      (Interface.kinematicRaw c mode b fractional) (Interface.normalRaw c mode b fractional)=PiecewiseMixedCharge.blockJ b := by
  let C := shapeDenominator fractional
  let raw := C^2*(c.a 6)^2*540*scalarTimeMoment b.kappa
  have nonzero : C≠0 := ne_of_gt (shapeDenominator_positive fractional)
  have nonzeroD : c.a 6≠0 := ne_of_gt (valid.2 6)
  have moment : raw/(C^2*(c.a 6)^2*540)=scalarTimeMoment b.kappa := by
    dsimp only [raw]
    field_simp [nonzero,nonzeroD]
  have rawValue : Interface.kinematicRaw c mode b fractional=ChartAlgebra.Rnum c mode*raw := by
    dsimp only [Interface.kinematicRaw,raw,C]
    ring
  rw [rawValue]
  exact PiecewiseMixedCharge.ChartAlgebra.j_block c valid C (shapeDenominator_positive fractional) mode b physical duration
    raw (C*PiecewiseMixedCharge.betaEta b) moment rfl

theorem endpoint_energy_normalized (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3)
    (b : BlockData) (fractional : U32) (physical : b.physical=c.physical mode) :
    Interface.energyRaw c mode b fractional/
      ChartAlgebra.eDenominator c (shapeDenominator fractional) ChartMoments.normDenominator=
        endpointEnergy b.physical (b.v 2) (b.B 2) (b.eta 2) :=
  BlockMoments.block_energy_normalized c valid mode b fractional physical

/-- Complete mixed I/J and unchanged physical stage2 energy from the actual
three-mode return. Every all-cross-term moment uses proved original support. -/
theorem modes_normalized (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (output : kernel.mixed.MixedAccumulated) (next : Context)
    (actual : kernel.mixed.evaluate_modes ctx packet dual chart=ok (.Ok output,next)) :
    (model chart).a 6*(natDenote output.base.momentum : ℚ)/
      ChartAlgebra.iDenominator (model chart) (shapeDenominator chart.fractional) ChartMoments.normDenominator=
        PiecewiseMixedCharge.cellIMix (Interface.cellData packet dual) ∧
    PiecewiseMixedCharge.ChartAlgebra.jRatio (model chart) (shapeDenominator chart.fractional)
      (natDenote output.base.kinematic : ℚ) (natDenote output.normal : ℚ)=
        PiecewiseMixedCharge.cellJ (Interface.cellData packet dual) ∧
    (natDenote output.base.energy : ℚ)/
      ChartAlgebra.eDenominator (model chart) (shapeDenominator chart.fractional) ChartMoments.normDenominator=
        (Interface.cellData packet dual).endpointEnergy := by
  obtain ⟨momentum,kinematic,energy,normal⟩ := evaluate_modes_successful ctx packet dual fractional chart original output next actual
  refine ⟨?_,?_,?_⟩
  · rw [momentum]
    simp only [momentumMode,momentumPhase,PiecewiseMixedCharge.cellIMix,PiecewiseMixedCharge.modeIMix,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro mode _
    apply Finset.sum_congr rfl
    intro phase _
    exact mixed_momentum_normalized (model chart) original.valid mode _ chart.fractional
      (ChartResults.physical original mode phase) original.duration.symm
  · rw [kinematic,normal]
    simp only [kinematicMode,kinematicPhase,normalMode,normalPhase]
    rw [PiecewiseMixedCharge.ChartAlgebra.j_cell_sum]
    unfold PiecewiseMixedCharge.cellJ PiecewiseMixedCharge.modeJ
    apply Finset.sum_congr rfl
    intro mode _
    apply Finset.sum_congr rfl
    intro phase _
    exact mixed_hilbert_normalized (model chart) original.valid mode _ chart.fractional
      (ChartResults.physical original mode phase) original.duration.symm
  · rw [energy]
    simp only [energyMode,energyPhase,CellData.endpointEnergy,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro mode _
    apply Finset.sum_congr rfl
    intro phase _
    exact endpoint_energy_normalized (model chart) original.valid mode _ chart.fractional
      (ChartResults.physical original mode phase)

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.phases_loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.phases_loop_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.evaluate_mode_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.evaluate_mode_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.modes_loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.modes_loop_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.evaluate_modes_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.evaluate_modes_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.mixed_flux_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.mixed_flux_moment

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.mixed_momentum_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.mixed_momentum_normalized

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.mixed_hilbert_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.mixed_hilbert_normalized

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.endpoint_energy_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.endpoint_energy_normalized

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.modes_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.ModeEvaluation.modes_normalized
