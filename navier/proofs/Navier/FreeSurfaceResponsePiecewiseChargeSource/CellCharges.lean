import Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges

/-! The complete actual three-mode fold from its zero initialization. Every
summand is the original packet/dual block at its actual mode and phase.
-/

open Aeneas Aeneas.Std Result
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges

open WordMeaning ChartMeaning ChartResults ModeCharges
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

def momentumMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,momentumPhase cell c fractional mode phase
def kinematicMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,kinematicPhase cell c fractional mode phase
def energyMode (cell : CellData) (c : ChartAlgebra.Chart) (fractional : U32) (mode : Fin 3) : ℚ :=
  ∑ phase,energyPhase cell c fractional mode phase

abbrev ModeState := Context × kernel.Accumulated × Usize
abbrev ModeReturn := core.result.Result kernel.Accumulated Refusal × Context

private def modeStep (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (before : kernel.Accumulated) (mode : Usize) :
    ControlFlow ModeState ModeReturn → Prop
  | .cont (_,after,next) => ∃ inside : mode.val < 3, next.val=mode.val+1 ∧
      Increment
        (momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩)
        (kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩)
        (energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional ⟨mode.val,inside⟩) before after
  | .done (returned,_) => ∀ output, returned=.Ok output → 3 ≤ mode.val ∧ output=before

private theorem body_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (before : kernel.Accumulated) (mode : Usize) (flow : ControlFlow ModeState ModeReturn)
    (actual : kernel.evaluate_modes_loop.body packet dual chart ctx before mode=ok flow) :
    modeStep packet dual chart before mode flow := by
  unfold kernel.evaluate_modes_loop.body at actual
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
      exact ⟨inside,successor,ModeCharges.evaluate_mode_successful ctx packet dual fractional chart original
        before accumulated mode inside after called⟩
  · have same : flow=.done (.Ok before,ctx) := by
      simpa only [if_neg active,Result.ok.injEq] using actual.symm
    rw [same]
    intro output same
    exact ⟨by scalar_tac,(core.result.Result.Ok.inj same).symm⟩

theorem modes_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (before after : kernel.Accumulated) (mode : Usize) (bound : mode.val ≤ 3) (next : Context)
    (actual : kernel.evaluate_modes_loop ctx packet dual chart before mode=ok (.Ok after,next)) :
    Increment
      (FieldCalls.remaining (momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      (FieldCalls.remaining (kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      (FieldCalls.remaining (energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional) mode.val)
      before after := by
  let f := momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let g := kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let h := energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional
  let goalM := (natDenote before.momentum : ℚ)+FieldCalls.remaining f mode.val
  let goalK := (natDenote before.kinematic : ℚ)+FieldCalls.remaining g mode.val
  let goalE := (natDenote before.energy : ℚ)+FieldCalls.remaining h mode.val
  let inv := fun state : ModeState => state.2.2.val ≤ 3 ∧
    (natDenote state.2.1.momentum : ℚ)+FieldCalls.remaining f state.2.2.val=goalM ∧
    (natDenote state.2.1.kinematic : ℚ)+FieldCalls.remaining g state.2.2.val=goalK ∧
    (natDenote state.2.1.energy : ℚ)+FieldCalls.remaining h state.2.2.val=goalE
  let post := fun returned : ModeReturn => ∀ output next, returned=(.Ok output,next) →
    Increment (FieldCalls.remaining f mode.val) (FieldCalls.remaining g mode.val) (FieldCalls.remaining h mode.val) before output
  unfold kernel.evaluate_modes_loop at actual
  have checked : post (.Ok after,next) := LoopFacts.successful
    (fun (context,accumulated,index) => kernel.evaluate_modes_loop.body packet dual chart context accumulated index)
    inv (fun state => 3-state.2.2.val) post
    (by
      rintro ⟨context,accumulated,index⟩ ⟨context1,accumulated1,index1⟩ ⟨upper,m,k,e⟩ called
      obtain ⟨inside,advanced,charges⟩ := body_successful context packet dual fractional chart original accumulated
        index (.cont (context1,accumulated1,index1)) called
      change index1.val=index.val+1 at advanced
      refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
      · change index1.val ≤ 3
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
      · change 3-index1.val < 3-index.val
        omega)
    (by
      rintro ⟨context,accumulated,index⟩ returned ⟨upper,m,k,e⟩ called output last success
      subst returned
      obtain ⟨finished,unchanged⟩ := body_successful context packet dual fractional chart original accumulated
        index (.done (.Ok output,last)) called output rfl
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
    (ctx,before,mode) ⟨bound,rfl,rfl,rfl⟩ (.Ok after,next) actual
  exact checked after next rfl

theorem evaluate_modes_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (output : kernel.Accumulated) (next : Context)
    (actual : kernel.evaluate_modes ctx packet dual chart=ok (.Ok output,next)) :
    (natDenote output.momentum : ℚ)=∑ mode,momentumMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ∧
    (natDenote output.kinematic : ℚ)=∑ mode,kinematicMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode ∧
    (natDenote output.energy : ℚ)=∑ mode,energyMode (OriginalWords.cellData packet dual) (model chart) chart.fractional mode := by
  unfold kernel.evaluate_modes at actual
  have charges := modes_loop_successful ctx packet dual fractional chart original _ output 0#usize (by decide) next actual
  refine ⟨?_,?_,?_⟩
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      ArithmeticFacts.verified.register_zero,Nat.cast_zero,zero_add] using charges.momentum
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      ArithmeticFacts.verified.register_zero,Nat.cast_zero,zero_add] using charges.kinematic
  · simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
      ArithmeticFacts.verified.register_zero,Nat.cast_zero,zero_add] using charges.energy

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs.actual_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs.actual_inputs

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges.evaluate_phase_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseCharges.evaluate_phase_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges.phases_loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges.phases_loop_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges.evaluate_mode_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ModeCharges.evaluate_mode_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges.modes_loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges.modes_loop_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges.evaluate_modes_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.CellCharges.evaluate_modes_successful
