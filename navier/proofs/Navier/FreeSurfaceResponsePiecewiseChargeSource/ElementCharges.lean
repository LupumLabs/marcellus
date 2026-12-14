import Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls
import Navier.FreeSurfaceResponsePiecewiseChargeSource.FluxCharges

/-! Original-word element and complete mesh charge folds. Every reference
block is the decoded packet/dual block at the native mode and phase indices. -/
open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges
open WordMeaning ReconstructionInterface FluxInterface ShapeReconstruction
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open free_surface.response.piecewise_flow.charge
open Navier.FreeSurface.PiecewiseCharge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev originalBlock (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (mode : Fin 3) (phase : Fin 2) : BlockData := (OriginalWords.cellData packet dual).block mode phase

def momentumElement (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) (e : Fin 9) : ℚ :=
  ∑ component,ChartAlgebra.weight c mode component*momentumScale c fractional*elementSquare (blockFlux b component) e

def energyElement (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) (e : Fin 9) : ℚ :=
  energyScale fractional*∑ component : Fin 3,ChartAlgebra.energyWeight c mode ⟨component.val,by omega⟩*
    endpointSquare (ChartAlgebra.row3 b.W b.V b.rotation component) e

def momentumElements (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  ∑ e,momentumElement c mode b fractional e

def energyElements (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (fractional : U32) : ℚ :=
  ∑ e,energyElement c mode b fractional e

structure ChargeIncrement (momentum energy : ℚ) (before after : kernel.Accumulated) : Prop where
  momentum : (natDenote after.momentum : ℚ)=(natDenote before.momentum : ℚ)+momentum
  energy : (natDenote after.energy : ℚ)=(natDenote before.energy : ℚ)+energy
  kinematic : after.kinematic=before.kinematic

theorem reconstruct_original (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (mode : Fin 3) (phase : Fin 2) (modeIndex : data.index.val=mode.val) (phaseIndex : block.phase.val=phase.val)
    (hF : chart.fractional.val ≤ 256) (element : Usize) (inside : element.val < 9)
    (prefixes afterPrefixes : kernel.Prefixes) (shapes : kernel.ElementShapes) (next : Context)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (prefixMeaning : PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional element.val prefixes)
    (actual : kernel.reconstruct_element ctx packet dual
      { fractional := chart.fractional,mode := data.index,phase := block.phase,element } block.totals prefixes=
      ok (.Ok shapes,next,afterPrefixes)) :
    ShapesMeaning (originalBlock packet dual mode phase) chart.fractional ⟨element.val,inside⟩ shapes ∧
    PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional (element.val+1) afterPrefixes := by
  have hm : data.index.val < 3 := by rw [modeIndex]; exact mode.isLt
  have hp : block.phase.val < 2 := by rw [phaseIndex]; exact phase.isLt
  have modeFin : (⟨data.index.val,hm⟩ : Fin 3)=mode := Fin.ext modeIndex
  have phaseFin : (⟨block.phase.val,hp⟩ : Fin 2)=phase := Fin.ext phaseIndex
  have totalsMeaning' : TotalsMeaning ((OriginalWords.cellData packet dual).block ⟨data.index.val,hm⟩ ⟨block.phase.val,hp⟩)
      chart.fractional block.totals := by simpa only [modeFin,phaseFin] using totalsMeaning
  have prefixMeaning' : PrefixesMeaning ((OriginalWords.cellData packet dual).block ⟨data.index.val,hm⟩ ⟨block.phase.val,hp⟩)
      chart.fractional element.val prefixes := by simpa only [modeFin,phaseFin] using prefixMeaning
  have result := reconstruct_element_step ctx packet dual
    { fractional := chart.fractional,mode := data.index,phase := block.phase,element }
    hm hp inside hF block.totals prefixes shapes next afterPrefixes totalsMeaning' prefixMeaning' actual
  simpa only [modeFin,phaseFin] using result

theorem evaluate_element_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (prefixes afterPrefixes : kernel.Prefixes) (before after : kernel.Accumulated)
    (element : Usize) (inside : element.val < 9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : block.phase.val=phase.val) (hF : chart.fractional.val ≤ 256)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode (originalBlock packet dual mode phase) chart.fractional block rawS rawT)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (prefixMeaning : PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional element.val prefixes)
    (actual : kernel.evaluate_element ctx packet dual chart data block prefixes before element=
      ok (.Ok (),next,afterPrefixes,after)) :
    PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional (element.val+1) afterPrefixes ∧
    ChargeIncrement (momentumElement c mode (originalBlock packet dual mode phase) chart.fractional ⟨element.val,inside⟩)
      (energyElement c mode (originalBlock packet dual mode phase) chart.fractional ⟨element.val,inside⟩) before after := by
  obtain ⟨calls⟩ := ElementCalls.evaluate_element_calls ctx packet dual chart data block prefixes before element next afterPrefixes after actual
  have reconstruction := reconstruct_original ctx packet dual chart data block mode phase modeMeaning.index phaseIndex hF
    element inside prefixes afterPrefixes calls.shapes calls.c1 totalsMeaning prefixMeaning calls.reconstruction
  have alpha := FluxCharges.charge_alpha_successful _ _ _ _ _ _ element inside _ c valid mode _ _ rawS rawT
    modeMeaning blockMeaning reconstruction.1 calls.alpha
  have beta := FluxCharges.charge_beta_successful _ _ _ _ _ _ element inside _ c valid mode _ _ rawS rawT
    modeMeaning blockMeaning reconstruction.1 calls.beta
  have transverseA := FluxCharges.charge_transverse_a_successful _ _ _ _ _ _ element inside _ c valid mode _ _ rawS rawT
    modeMeaning blockMeaning reconstruction.1 calls.transverseA
  have transverseB := FluxCharges.charge_transverse_b_successful _ _ _ _ _ element inside _ c valid mode _ _
    blockMeaning.physical blockMeaning.duration modeMeaning reconstruction.1 calls.transverseB
  have endpoint := FluxCharges.charge_endpoint_energy_successful _ _ _ _ _ element inside _ c mode _ _
    modeMeaning reconstruction.1 calls.endpoint
  refine ⟨reconstruction.2,⟨?_,?_,?_⟩⟩
  · rw [endpoint.momentum,transverseB.momentum,transverseA.momentum,beta.momentum,alpha.momentum]
    norm_num [momentumElement,Fin.sum_univ_succ]
    simp only [show (⟨2,by decide⟩ : Fin 4)=2 by decide,
      show (⟨3,by decide⟩ : Fin 4)=Fin.succ (2 : Fin 3) by decide]
    ring
  · rw [endpoint.energy,transverseB.energy,transverseA.energy,beta.energy,alpha.energy]
    rfl
  · rw [endpoint.kinematic,transverseB.kinematic,transverseA.kinematic,beta.kinematic,alpha.kinematic]


theorem evaluate_elements_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (prefixes : kernel.Prefixes) (before after : kernel.Accumulated) (element : Usize) (bound : element.val ≤ 9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : block.phase.val=phase.val) (hF : chart.fractional.val ≤ 256)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode (originalBlock packet dual mode phase) chart.fractional block rawS rawT)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (prefixMeaning : PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional element.val prefixes)
    (actual : kernel.evaluate_elements_loop ctx packet dual chart data block before prefixes element=ok (.Ok (),next,after)) :
    ChargeIncrement
      (FieldCalls.remaining (momentumElement c mode (originalBlock packet dual mode phase) chart.fractional) element.val)
      (FieldCalls.remaining (energyElement c mode (originalBlock packet dual mode phase) chart.fractional) element.val) before after := by
  let b := originalBlock packet dual mode phase
  let f := momentumElement c mode b chart.fractional
  let g := energyElement c mode b chart.fractional
  let goalM := (natDenote before.momentum : ℚ)+FieldCalls.remaining f element.val
  let goalE := (natDenote before.energy : ℚ)+FieldCalls.remaining g element.val
  let inv := fun state : ElementCalls.ElementsState => state.2.2.2.val ≤ 9 ∧
    PrefixesMeaning b chart.fractional state.2.2.2.val state.2.2.1 ∧
    (natDenote state.2.1.momentum : ℚ)+FieldCalls.remaining f state.2.2.2.val=goalM ∧
    (natDenote state.2.1.energy : ℚ)+FieldCalls.remaining g state.2.2.2.val=goalE ∧
    state.2.1.kinematic=before.kinematic
  let post := fun returned : ElementCalls.ElementsResult => ∀ next after,returned=(.Ok (),next,after) →
    ChargeIncrement (FieldCalls.remaining f element.val) (FieldCalls.remaining g element.val) before after
  have checked : post (.Ok (),next,after) := LoopFacts.successful
    (fun (context,accumulated,prefixes,index) =>
      kernel.evaluate_elements_loop.body packet dual chart data block context accumulated prefixes index)
    inv (fun state => 9-state.2.2.2.val) post
    (by
      rintro ⟨context,accumulated,prefixes,index⟩ ⟨context1,accumulated1,prefixes1,index1⟩
        ⟨upper,prefixMeaning,momentumMeaning,energyMeaning,kinematicMeaning⟩ called
      obtain ⟨inside,elementCall,advanced⟩ := ElementCalls.evaluate_elements_body_calls context packet dual chart data block
        accumulated prefixes index (.cont (context1,accumulated1,prefixes1,index1)) called
      obtain ⟨prefixNext,charges⟩ := evaluate_element_successful context packet dual chart data block prefixes prefixes1
        accumulated accumulated1 index inside context1 c valid mode phase phaseIndex hF rawS rawT modeMeaning blockMeaning
        totalsMeaning prefixMeaning elementCall
      refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
      · change index1.val ≤ 9
        omega
      · change PrefixesMeaning b chart.fractional index1.val prefixes1
        rw [advanced]
        exact prefixNext
      · change (natDenote accumulated1.momentum : ℚ)+FieldCalls.remaining f index1.val=goalM
        have changed := charges.momentum
        change (natDenote accumulated1.momentum : ℚ)=(natDenote accumulated.momentum : ℚ)+f ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step f index.val inside]
        exact momentumMeaning
      · change (natDenote accumulated1.energy : ℚ)+FieldCalls.remaining g index1.val=goalE
        have changed := charges.energy
        change (natDenote accumulated1.energy : ℚ)=(natDenote accumulated.energy : ℚ)+g ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step g index.val inside]
        exact energyMeaning
      · change accumulated1.kinematic=before.kinematic
        rw [charges.kinematic]
        exact kinematicMeaning
      · change 9-index1.val < 9-index.val
        omega)
    (by
      rintro ⟨context,accumulated,prefixes,index⟩ returned ⟨upper,prefixMeaning,momentumMeaning,energyMeaning,kinematicMeaning⟩
        called next after success
      have finished := ElementCalls.evaluate_elements_body_calls context packet dual chart data block
        accumulated prefixes index (.done returned) called
      obtain ⟨lower,same⟩ := finished next after success
      subst after
      refine ⟨?_,?_,?_⟩
      · change (natDenote accumulated.momentum : ℚ)=goalM
        change (natDenote accumulated.momentum : ℚ)+FieldCalls.remaining f index.val=goalM at momentumMeaning
        simpa only [FieldCalls.remaining_end f index.val lower,add_zero] using momentumMeaning
      · change (natDenote accumulated.energy : ℚ)=goalE
        change (natDenote accumulated.energy : ℚ)+FieldCalls.remaining g index.val=goalE at energyMeaning
        simpa only [FieldCalls.remaining_end g index.val lower,add_zero] using energyMeaning
      · exact kinematicMeaning)
    (ctx,before,prefixes,element) ⟨bound,prefixMeaning,rfl,rfl,rfl⟩ (.Ok (),next,after) actual
  exact checked next after rfl

theorem evaluate_elements_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues)
    (before after : kernel.Accumulated) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : block.phase.val=phase.val) (hF : chart.fractional.val ≤ 256)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode (originalBlock packet dual mode phase) chart.fractional block rawS rawT)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (actual : kernel.evaluate_elements ctx packet dual chart data block before=ok (.Ok (),next,after)) :
    ChargeIncrement (momentumElements c mode (originalBlock packet dual mode phase) chart.fractional)
      (energyElements c mode (originalBlock packet dual mode phase) chart.fractional) before after := by
  obtain ⟨zero,zeroCall,loopCall⟩ := ElementCalls.evaluate_elements_calls ctx packet dual chart data block before after next actual
  have initial := prefix_row_zero (originalBlock packet dual mode phase) chart.fractional zero zeroCall
  have result := evaluate_elements_loop_successful ctx packet dual chart data block _ before after 0#usize (by decide) next
    c valid mode phase phaseIndex hF rawS rawT modeMeaning blockMeaning totalsMeaning initial loopCall
  simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,momentumElements,energyElements] using result

end
end Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls.evaluate_element_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls.evaluate_element_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls.evaluate_elements_body_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls.evaluate_elements_body_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls.evaluate_elements_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCalls.evaluate_elements_calls

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.reconstruct_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.reconstruct_original

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.evaluate_element_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.evaluate_element_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.evaluate_elements_loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.evaluate_elements_loop_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.evaluate_elements_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseChargeSource.ElementCharges.evaluate_elements_successful
