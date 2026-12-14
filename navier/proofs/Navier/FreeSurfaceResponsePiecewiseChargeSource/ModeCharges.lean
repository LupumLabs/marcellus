import Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeInputs
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges

/-! Complete two-phase accumulation after the actual mode factor setup. -/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges

open WordMeaning ReconstructionInterface ChartMeaning ChartResults
open FluxInterface PhaseCharges
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

structure Increment (momentum kinematic energy : ℚ) (before after : kernel.Accumulated) : Prop where
  momentum : (natDenote after.momentum : ℚ)=(natDenote before.momentum : ℚ)+momentum
  kinematic : (natDenote after.kinematic : ℚ)=(natDenote before.kinematic : ℚ)+kinematic
  energy : (natDenote after.energy : ℚ)=(natDenote before.energy : ℚ)+energy

def momentumPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ :=
  ElementCharges.momentumElements c mode (cell.block mode phase) fractional
def kinematicPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ := kinematicBlock c mode (cell.block mode phase) fractional
def energyPhase (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32)
    (mode : Fin 3) (phase : Fin 2) : ℚ := energyBlock c mode (cell.block mode phase) fractional

abbrev PhaseState := Context × kernel.Accumulated × Usize
abbrev PhaseReturn := core.result.Result Unit Refusal × Context × kernel.Accumulated

private def body (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (ctx : Context)
    (before : kernel.Accumulated) (phase : Usize) : Result (ControlFlow PhaseState PhaseReturn) :=
  kernel.evaluate_mode_loop.body packet dual chart data.index data.factors data.weights data.energy_weights
    data.restoring ctx before phase

private def phaseStep (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (mode : Fin 3) (before : kernel.Accumulated) (phase : Usize) :
    ControlFlow PhaseState PhaseReturn → Prop
  | .cont (_,after,next) => ∃ inside : phase.val < 2, next.val=phase.val+1 ∧
      PhaseIncrement (model chart) mode ((OriginalWords.cellData packet dual).block mode ⟨phase.val,inside⟩)
        chart.fractional before after
  | .done (returned,_,after) => returned = .Ok () → 2 ≤ phase.val ∧ after=before

private theorem body_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (before : kernel.Accumulated) (phase : Usize) (mode : Fin 3)
    (modeMeaning : ModeMeaning (model chart) mode data) (flow : ControlFlow PhaseState PhaseReturn)
    (actual : body packet dual chart data ctx before phase=ok flow) :
    phaseStep packet dual chart mode before phase flow := by
  unfold body kernel.evaluate_mode_loop.body at actual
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
      have phaseCall : kernel.evaluate_phase ctx packet dual chart data before phase=ok (.Ok (),after,accumulated) := called
      rw [same]
      exact ⟨inside,successor,evaluate_phase_successful ctx packet dual fractional chart original data before phase
        inside accumulated after mode modeMeaning phaseCall⟩
  · have same : flow=.done (.Ok (),ctx,before) := by
      simpa only [if_neg active,Result.ok.injEq] using actual.symm
    rw [same]
    exact fun _ => ⟨by scalar_tac,rfl⟩

theorem phases_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (before after : kernel.Accumulated) (phase : Usize) (bound : phase.val ≤ 2)
    (next : Context) (mode : Fin 3) (modeMeaning : ModeMeaning (model chart) mode data)
    (actual : kernel.evaluate_mode_loop ctx packet dual chart before data.index data.factors data.weights
      data.energy_weights data.restoring phase=ok (.Ok (),next,after)) :
    Increment
      (FieldCalls.remaining (momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      (FieldCalls.remaining (kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      (FieldCalls.remaining (energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode) phase.val)
      before after := by
  let f := momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let g := kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let h := energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional mode
  let goalM := (natDenote before.momentum : ℚ)+FieldCalls.remaining f phase.val
  let goalK := (natDenote before.kinematic : ℚ)+FieldCalls.remaining g phase.val
  let goalE := (natDenote before.energy : ℚ)+FieldCalls.remaining h phase.val
  let inv := fun state : PhaseState => state.2.2.val ≤ 2 ∧
    (natDenote state.2.1.momentum : ℚ)+FieldCalls.remaining f state.2.2.val=goalM ∧
    (natDenote state.2.1.kinematic : ℚ)+FieldCalls.remaining g state.2.2.val=goalK ∧
    (natDenote state.2.1.energy : ℚ)+FieldCalls.remaining h state.2.2.val=goalE
  let post := fun returned : PhaseReturn => ∀ next output, returned=(.Ok (),next,output) →
    Increment (FieldCalls.remaining f phase.val) (FieldCalls.remaining g phase.val) (FieldCalls.remaining h phase.val) before output
  unfold kernel.evaluate_mode_loop at actual
  change loop (fun ((context,accumulated,index) : PhaseState) => body packet dual chart data context accumulated index)
    (ctx,before,phase)=ok (core.result.Result.Ok (),next,after) at actual
  have checked : post (.Ok (),next,after) := LoopFacts.successful
    (fun (context,accumulated,index) => body packet dual chart data context accumulated index)
    inv (fun state => 2-state.2.2.val) post
    (by
      rintro ⟨context,accumulated,index⟩ ⟨context1,accumulated1,index1⟩ ⟨upper,m,k,e⟩ called
      obtain ⟨inside,advanced,charges⟩ := body_successful context packet dual fractional chart original data accumulated
        index mode modeMeaning (.cont (context1,accumulated1,index1)) called
      change index1.val=index.val+1 at advanced
      refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
      · change index1.val ≤ 2
        omega
      · change (natDenote accumulated1.momentum : ℚ)+FieldCalls.remaining f index1.val=goalM
        have changed := charges.momentum
        change (natDenote accumulated1.momentum : ℚ)=(natDenote accumulated.momentum : ℚ)+f ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step f index.val inside]
        exact m
      · change (natDenote accumulated1.kinematic : ℚ)+FieldCalls.remaining g index1.val=goalK
        have changed := charges.kinematic
        change (natDenote accumulated1.kinematic : ℚ)=(natDenote accumulated.kinematic : ℚ)+g ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step g index.val inside]
        exact k
      · change (natDenote accumulated1.energy : ℚ)+FieldCalls.remaining h index1.val=goalE
        have changed := charges.energy
        change (natDenote accumulated1.energy : ℚ)=(natDenote accumulated.energy : ℚ)+h ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step h index.val inside]
        exact e
      · change 2-index1.val < 2-index.val
        omega)
    (by
      rintro ⟨context,accumulated,index⟩ returned ⟨upper,m,k,e⟩ called last output success
      subst returned
      obtain ⟨finished,unchanged⟩ := body_successful context packet dual fractional chart original data accumulated
        index mode modeMeaning (.done (.Ok (),last,output)) called rfl
      subst output
      refine ⟨?_,?_,?_⟩
      · change (natDenote accumulated.momentum : ℚ)=goalM
        change (natDenote accumulated.momentum : ℚ)+FieldCalls.remaining f index.val=goalM at m
        simpa only [FieldCalls.remaining_end f index.val finished,add_zero] using m
      · change (natDenote accumulated.kinematic : ℚ)=goalK
        change (natDenote accumulated.kinematic : ℚ)+FieldCalls.remaining g index.val=goalK at k
        simpa only [FieldCalls.remaining_end g index.val finished,add_zero] using k
      · change (natDenote accumulated.energy : ℚ)=goalE
        change (natDenote accumulated.energy : ℚ)+FieldCalls.remaining h index.val=goalE at e
        simpa only [FieldCalls.remaining_end h index.val finished,add_zero] using e)
    (ctx,before,phase) ⟨bound,rfl,rfl,rfl⟩ (.Ok (),next,after) actual
  exact checked next after rfl

theorem evaluate_mode_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (before after : kernel.Accumulated) (mode : Usize) (hm : mode.val < 3) (next : Context)
    (actual : kernel.evaluate_mode ctx packet dual chart before mode=ok (.Ok (),next,after)) :
    Increment
      (∑ phase,momentumPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      (∑ phase,kinematicPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      (∑ phase,energyPhase (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,hm⟩ phase)
      before after := by
  obtain ⟨calls⟩ := ModeInputs.calls_successful ctx packet dual chart before mode hm after next actual
  have modeMeaning := ModeInputs.mode_meaning hm calls
  have result := phases_loop_successful calls.c4 packet dual fractional chart original calls.data before after 0#usize
    (by decide) next ⟨mode.val,hm⟩ modeMeaning calls.phases
  simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero] using result

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges
