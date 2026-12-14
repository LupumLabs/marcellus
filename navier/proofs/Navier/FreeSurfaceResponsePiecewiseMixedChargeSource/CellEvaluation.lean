import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellCalls
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.AlphaCharges
import Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.Interface
import Navier.FreeSurfaceResponsePiecewiseChargeSource.PhaseInputs

/-! Actual original-word mixed element and phase folds. The phase constructs
its block, load, totals and prefix meanings from actual successful calls. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResponsePiecewiseMixedChargeSource

namespace Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation

open Navier.FreeSurfaceResponsePiecewiseChargeSource
open WordMeaning ReconstructionInterface FluxInterface ShapeReconstruction ChartMeaning ChartResults
open Navier.FreeSurfaceResponseSurfaceNormalSource
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurface
open Navier.FreeSurface.PiecewiseCharge
open free_surface.response.piecewise_flow.charge

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

abbrev originalBlock := Interface.originalBlock

/-- The primal block is definitionally decoded from the actual packet, mode
and phase; physical/load equalities alone do not identify its fields. -/
theorem evaluate_element_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues)
    (prefixes afterPrefixes : kernel.Prefixes) (before after : kernel.mixed.MixedAccumulated)
    (element : Usize) (inside : element.val<9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : block.phase.val=phase.val) (hF : chart.fractional.val≤256)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode (originalBlock packet dual mode phase) chart.fractional block rawS rawT)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (prefixMeaning : PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional element.val prefixes)
    (splitCtx splitNext : Context)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext))
    (actual : kernel.mixed.evaluate_element ctx packet dual chart data block split prefixes before element=
      ok (.Ok (),next,afterPrefixes,after)) :
    PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional (element.val+1) afterPrefixes ∧
    Interface.Increment
      (Interface.momentumElement c mode (originalBlock packet dual mode phase) chart.fractional ⟨element.val,inside⟩)
      0 (ElementCharges.energyElement c mode (originalBlock packet dual mode phase) chart.fractional ⟨element.val,inside⟩)
      0 before after := by
  obtain ⟨calls⟩ := CellCalls.evaluate_element_calls ctx packet dual chart data block split prefixes before element
    next afterPrefixes after actual
  have reconstructionCall := calls.reconstruction
  rw [CommonCalls.reconstruct_element_call] at reconstructionCall
  have reconstruction := ElementCharges.reconstruct_original ctx packet dual chart data block mode phase
    modeMeaning.index phaseIndex hF element inside prefixes afterPrefixes calls.shapes calls.c1
    totalsMeaning prefixMeaning reconstructionCall
  have alpha := AlphaCharges.charge_alpha_successful _ _ _ _ _ _ _ element inside _ c valid mode _ _ rawS rawT
    modeMeaning blockMeaning reconstruction.1 splitCtx splitNext splitCall calls.alpha
  have betaCall := calls.beta
  rw [CommonCalls.charge_beta_call] at betaCall
  have beta := FluxCharges.charge_beta_successful _ _ _ _ _ _ element inside _ c valid mode _ _ rawS rawT
    modeMeaning blockMeaning reconstruction.1 betaCall
  have transverseACall := calls.transverseA
  rw [CommonCalls.charge_transverse_a_call] at transverseACall
  have transverseA := FluxCharges.charge_transverse_a_successful _ _ _ _ _ _ element inside _ c valid mode _ _ rawS rawT
    modeMeaning blockMeaning reconstruction.1 transverseACall
  have transverseBCall := calls.transverseB
  rw [CommonCalls.charge_transverse_b_call] at transverseBCall
  have transverseB := FluxCharges.charge_transverse_b_successful _ _ _ _ _ element inside _ c valid mode _ _
    blockMeaning.physical blockMeaning.duration modeMeaning reconstruction.1 transverseBCall
  have endpointCall := calls.endpoint
  rw [CommonCalls.charge_endpoint_energy_call] at endpointCall
  have endpoint := FluxCharges.charge_endpoint_energy_successful _ _ _ _ _ element inside _ c mode _ _
    modeMeaning reconstruction.1 endpointCall
  refine ⟨reconstruction.2,?_⟩
  rw [calls.outcome]
  refine ⟨?_,?_,?_,?_⟩
  · change (natDenote calls.a5.momentum : ℚ)=_
    rw [endpoint.momentum,transverseB.momentum,transverseA.momentum,beta.momentum,alpha.1]
    norm_num [Interface.momentumElement,Interface.mixedFlux,ChartAlgebra.row4,
      blockFlux,ChartAlgebra.row4,Fin.sum_univ_succ]
    simp only [show (⟨2,by decide⟩ : Fin 4)=2 by decide,
      show (⟨3,by decide⟩ : Fin 4)=Fin.succ (2 : Fin 3) by decide]
    ring
  · change (natDenote calls.a5.kinematic : ℚ)=_
    rw [endpoint.kinematic,transverseB.kinematic,transverseA.kinematic,beta.kinematic,alpha.2.1,add_zero]
  · change (natDenote calls.a5.energy : ℚ)=_
    rw [endpoint.energy,transverseB.energy,transverseA.energy,beta.energy,alpha.2.2]
    rfl
  · simp only [add_zero]

/-- The actual nine-element loop preserves all partial primitive prefixes and
accumulates the complete finite sums. No endpoint-only prefix assumption. -/
theorem evaluate_elements_loop_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues)
    (prefixes : kernel.Prefixes) (before after : kernel.mixed.MixedAccumulated)
    (element : Usize) (bound : element.val≤9) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : block.phase.val=phase.val) (hF : chart.fractional.val≤256)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode (originalBlock packet dual mode phase) chart.fractional block rawS rawT)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (prefixMeaning : PrefixesMeaning (originalBlock packet dual mode phase) chart.fractional element.val prefixes)
    (splitCtx splitNext : Context)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext))
    (actual : kernel.mixed.evaluate_elements_loop ctx packet dual chart data block split before prefixes element=
      ok (.Ok (),next,after)) :
    Interface.Increment
      (FieldCalls.remaining (Interface.momentumElement c mode (originalBlock packet dual mode phase) chart.fractional) element.val)
      0 (FieldCalls.remaining (ElementCharges.energyElement c mode (originalBlock packet dual mode phase) chart.fractional) element.val)
      0 before after := by
  let b := originalBlock packet dual mode phase
  let f := Interface.momentumElement c mode b chart.fractional
  let g := ElementCharges.energyElement c mode b chart.fractional
  let goalM := (natDenote before.base.momentum : ℚ)+FieldCalls.remaining f element.val
  let goalE := (natDenote before.base.energy : ℚ)+FieldCalls.remaining g element.val
  let inv := fun state : CellCalls.ElementsState => state.2.2.2.val≤9 ∧
    PrefixesMeaning b chart.fractional state.2.2.2.val state.2.2.1 ∧
    (natDenote state.2.1.base.momentum : ℚ)+FieldCalls.remaining f state.2.2.2.val=goalM ∧
    (natDenote state.2.1.base.energy : ℚ)+FieldCalls.remaining g state.2.2.2.val=goalE ∧
    (natDenote state.2.1.base.kinematic : ℚ)=(natDenote before.base.kinematic : ℚ) ∧
    (natDenote state.2.1.normal : ℚ)=(natDenote before.normal : ℚ)
  let post := fun returned : CellCalls.ElementsResult => ∀ next after,returned=(.Ok (),next,after) →
    Interface.Increment (FieldCalls.remaining f element.val) 0 (FieldCalls.remaining g element.val) 0 before after
  have checked : post (.Ok (),next,after) := LoopFacts.successful
    (fun (context,accumulated,prefixes,index) =>
      kernel.mixed.evaluate_elements_loop.body packet dual chart data block split context accumulated prefixes index)
    inv (fun state => 9-state.2.2.2.val) post
    (by
      rintro ⟨context,accumulated,prefixes,index⟩ ⟨context1,accumulated1,prefixes1,index1⟩
        ⟨upper,prefixMeaning,momentumMeaning,energyMeaning,kinematicMeaning,normalMeaning⟩ called
      obtain ⟨inside,elementCall,advanced⟩ := CellCalls.evaluate_elements_body_calls context packet dual chart data block split
        accumulated prefixes index (.cont (context1,accumulated1,prefixes1,index1)) called
      obtain ⟨prefixNext,charges⟩ := evaluate_element_successful context packet dual chart data block split prefixes prefixes1
        accumulated accumulated1 index inside context1 c valid mode phase phaseIndex hF rawS rawT modeMeaning blockMeaning
        totalsMeaning prefixMeaning splitCtx splitNext splitCall elementCall
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
      · change index1.val≤9
        omega
      · change PrefixesMeaning b chart.fractional index1.val prefixes1
        rw [advanced]
        exact prefixNext
      · change (natDenote accumulated1.base.momentum : ℚ)+FieldCalls.remaining f index1.val=goalM
        have changed := charges.momentum
        change (natDenote accumulated1.base.momentum : ℚ)=(natDenote accumulated.base.momentum : ℚ)+f ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step f index.val inside]
        exact momentumMeaning
      · change (natDenote accumulated1.base.energy : ℚ)+FieldCalls.remaining g index1.val=goalE
        have changed := charges.energy
        change (natDenote accumulated1.base.energy : ℚ)=(natDenote accumulated.base.energy : ℚ)+g ⟨index.val,inside⟩ at changed
        rw [advanced,changed,add_assoc,←FieldCalls.remaining_step g index.val inside]
        exact energyMeaning
      · change (natDenote accumulated1.base.kinematic : ℚ)=(natDenote before.base.kinematic : ℚ)
        rw [charges.kinematic,add_zero]
        exact kinematicMeaning
      · change (natDenote accumulated1.normal : ℚ)=(natDenote before.normal : ℚ)
        rw [charges.normal,add_zero]
        exact normalMeaning
      · change 9-index1.val<9-index.val
        omega)
    (by
      rintro ⟨context,accumulated,prefixes,index⟩ returned
        ⟨upper,prefixMeaning,momentumMeaning,energyMeaning,kinematicMeaning,normalMeaning⟩ called next after success
      have finished := CellCalls.evaluate_elements_body_calls context packet dual chart data block split
        accumulated prefixes index (.done returned) called
      obtain ⟨lower,same⟩ := finished next after success
      subst after
      refine ⟨?_,?_,?_,?_⟩
      · change (natDenote accumulated.base.momentum : ℚ)=goalM
        change (natDenote accumulated.base.momentum : ℚ)+FieldCalls.remaining f index.val=goalM at momentumMeaning
        simpa only [FieldCalls.remaining_end f index.val lower,add_zero] using momentumMeaning
      · simpa only [add_zero] using kinematicMeaning
      · change (natDenote accumulated.base.energy : ℚ)=goalE
        change (natDenote accumulated.base.energy : ℚ)+FieldCalls.remaining g index.val=goalE at energyMeaning
        simpa only [FieldCalls.remaining_end g index.val lower,add_zero] using energyMeaning
      · simpa only [add_zero] using normalMeaning)
    (ctx,before,prefixes,element) ⟨bound,prefixMeaning,rfl,rfl,rfl,rfl⟩ (.Ok (),next,after) actual
  exact checked next after rfl

theorem evaluate_elements_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (block : kernel.BlockValues) (split : TimeValues)
    (before after : kernel.mixed.MixedAccumulated) (next : Context)
    (c : ChartAlgebra.Chart) (valid : c.Valid) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : block.phase.val=phase.val) (hF : chart.fractional.val≤256)
    (rawS rawT : Fin 2 → ℚ) (modeMeaning : ModeMeaning c mode data)
    (blockMeaning : BlockMeaning c mode (originalBlock packet dual mode phase) chart.fractional block rawS rawT)
    (totalsMeaning : TotalsMeaning (originalBlock packet dual mode phase) chart.fractional block.totals)
    (splitCtx splitNext : Context)
    (splitCall : kernel.mixed.split_polynomial splitCtx block=ok (.Ok split,splitNext))
    (actual : kernel.mixed.evaluate_elements ctx packet dual chart data block split before=ok (.Ok (),next,after)) :
    Interface.Increment (Interface.momentumElements c mode (originalBlock packet dual mode phase) chart.fractional)
      0 (ElementCharges.energyElements c mode (originalBlock packet dual mode phase) chart.fractional) 0 before after := by
  obtain ⟨zero,zeroCall,loopCall⟩ := CellCalls.evaluate_elements_calls ctx packet dual chart data block split before after next actual
  rw [CommonCalls.row_zero_call] at zeroCall
  have initial := prefix_row_zero (originalBlock packet dual mode phase) chart.fractional zero zeroCall
  have result := evaluate_elements_loop_successful ctx packet dual chart data block split _ before after 0#usize (by decide) next
    c valid mode phase phaseIndex hF rawS rawT modeMeaning blockMeaning totalsMeaning initial splitCtx splitNext splitCall loopCall
  simpa only [show (0#usize : Usize).val=0 from rfl,FieldCalls.remaining_zero,
    Interface.momentumElements,ElementCharges.energyElements] using result

/-- Original chart and actual totals/load returns construct every local
kinematic and block invariant, independently of the supplied split quality. -/
theorem actual_inputs (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (normalWeight : Register 160#usize)
    (initial : kernel.mixed.MixedAccumulated) (phaseWord : Usize)
    (output : kernel.mixed.MixedAccumulated) (next : Context) (mode : Fin 3) (phase : Fin 2)
    (phaseIndex : phaseWord.val=phase.val) (modeMeaning : ModeMeaning (model chart) mode data)
    (calls : CellCalls.PhasePath ctx packet dual chart data normalWeight initial phaseWord output next) :
    KinematicCharges.KinematicInputs (model chart) mode (originalBlock packet dual mode phase)
      chart data calls.block
      (LoadReconstruction.rawS (OriginalWords.cellData packet dual) mode phase)
      (LoadReconstruction.rawT (OriginalWords.cellData packet dual) mode phase) := by
  have hm : data.index.val<3 := by rw [modeMeaning.index]; exact mode.isLt
  have hp : phaseWord.val<2 := by rw [phaseIndex]; exact phase.isLt
  have sameMode : (⟨data.index.val,hm⟩ : Fin 3)=mode := Fin.ext modeMeaning.index
  have samePhase : (⟨phaseWord.val,hp⟩ : Fin 2)=phase := Fin.ext phaseIndex
  have bounded := PhaseInputs.native_fractional_bound original
  have totalsCall := calls.totals_call
  have heightCall := calls.height_call
  have normalCall := calls.normal_call
  have longitudinalCall := calls.longitudinal_call
  have transverseCall := calls.transverse_call
  rw [CommonCalls.totals_call] at totalsCall
  rw [CommonCalls.height_call] at heightCall
  rw [CommonCalls.load_call] at normalCall
  rw [CommonCalls.vector_load_call] at longitudinalCall transverseCall
  have totals := ShapeReconstruction.totals_successful {ctx with stage:=.Shapes} packet dual
    data.index phaseWord hm hp chart.fractional bounded calls.totals calls.c1 totalsCall
  have height := LoadReconstruction.height_successful calls.c1 packet dual data.index phaseWord hm hp
    chart.fractional bounded calls.eta calls.c2 heightCall
  have normal := LoadReconstruction.load_successful calls.c2 packet dual data.index phaseWord 0#usize hm hp
    (by decide) chart.fractional bounded calls.normal calls.c3 normalCall
  have longitudinal := LoadReconstruction.longitudinal_successful calls.c3 packet dual data.index phaseWord hm hp
    chart.fractional bounded calls.longitudinal calls.c4 longitudinalCall
  have transverse := LoadReconstruction.transverse_successful calls.c4 packet dual data.index phaseWord hm hp
    chart.fractional bounded calls.transverse calls.c5 transverseCall
  rw [sameMode,samePhase] at totals height normal longitudinal transverse
  refine {
    valid:=original.valid
    mode_meaning:=modeMeaning
    block_meaning:={
      physical:=ChartResults.physical original mode phase
      duration:=original.duration.symm
      eta:=?_
      normal:=?_
      longitudinal:=longitudinal
      transverse:=transverse
      longitudinal_contact:=?_
      transverse_contact:=?_ }
    totals:=totals
    p:=original.meaning.p
    duration_numerator:=signed_parameters original 6
    norm:=original.meaning.norm }
  · intro time
    exact height time
  · intro time
    exact normal time
  · intro side
    rw [LoadReconstruction.block_S,←PhaseInputs.longitudinal_scale original mode phase]
  · intro side
    rw [LoadReconstruction.block_gt,ChartResults.k0 original]

private theorem mul_nat_rational {L R : Usize} (ctx : Context) (left : Register L) (right : Register R)
    (output : Register 160#usize) (next : Context)
    (actual : arithmetic.Context.mul_nat 160#usize ctx left right=ok (.Ok output,next)) :
    (natDenote output : ℚ)=(natDenote left : ℚ)*(natDenote right : ℚ) := by
  rw [CommonCalls.arithmetic_mul_nat_call] at actual
  exact_mod_cast ArithmeticFacts.verified.mul_nat 160#usize ctx left right output next actual

private theorem add_rational (ctx : Context) (left right output : Integer 16#usize) (next : Context)
    (actual : arithmetic.Context.add ctx left right=ok (.Ok output,next)) :
    FieldCalls.rational output=FieldCalls.rational left+FieldCalls.rational right := by
  rw [CommonCalls.arithmetic_add_call] at actual
  exact FieldCalls.add_rational ArithmeticFacts.verified ctx left right output next actual

private theorem positive_rational (ctx : Context) (initial value output : Register 160#usize) (next : Context)
    (actual : kernel.add_positive ctx initial value=ok (.Ok (),next,output)) :
    (natDenote output : ℚ)=(natDenote initial : ℚ)+(natDenote value : ℚ) := by
  rw [CommonCalls.add_positive_call] at actual
  exact_mod_cast FluxCalls.add_positive_successful ctx initial value output next actual

/-- The three independent scalar charges use the real intervening contexts.
In particular the normal segment cannot be erased to reuse an old tail. -/
theorem scalar_increment (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (chart : kernel.Chart) (data : kernel.ModeData) (normalWeight : Register 160#usize)
    (initial : kernel.mixed.MixedAccumulated) (phase : Usize)
    (output : kernel.mixed.MixedAccumulated) (next : Context)
    (calls : CellCalls.PhasePath ctx packet dual chart data normalWeight initial phase output next)
    (c : ChartAlgebra.Chart) (mode : Fin 3) (b : BlockData) (rawS rawT : Fin 2 → ℚ)
    (inputs : KinematicCharges.KinematicInputs c mode b chart data calls.block rawS rawT)
    (normalMeaning : (natDenote normalWeight : ℚ)=PiecewiseMixedCharge.ChartAlgebra.normalWeight c mode) :
    Interface.Increment 0 (Interface.kinematicRaw c mode b chart.fractional)
      (Interface.surfaceEnergyRaw c mode b chart.fractional) (Interface.normalRaw c mode b chart.fractional)
      calls.elements output := by
  have kinematicCall := calls.kinematic_call
  have kinematicSquare := calls.kinematic_square
  rw [CommonCalls.kinematic_polynomial_call] at kinematicCall
  rw [CommonCalls.time_square_call] at kinematicSquare
  have squareValue := KinematicCharges.kinematic_time_square_successful c mode b chart data calls.block rawS rawT inputs
    {calls.c7 with stage:=.Combine} calls.values calls.c8 calls.moment calls.c9 kinematicCall kinematicSquare
  have restoringValue := mul_nat_rational calls.c9 calls.moment data.restoring calls.restored calls.c10 calls.kinematic_restoring
  rw [inputs.mode_meaning.restoring] at restoringValue
  have kinematicAdded := positive_rational calls.c10 calls.elements.base.kinematic calls.restored
    calls.kinematicSum calls.c11 calls.kinematic_add
  have normalAdded := ScalarCharges.normal_accumulation_successful calls.c11 calls.split normalWeight
    calls.elements.normal calls.normalSum calls.c14 {
      moment:=calls.normalMoment
      weighted:=calls.normalWeighted
      afterMoment:=calls.c12
      afterMultiply:=calls.c13
      moment_call:=calls.normal_square
      multiply_call:=calls.normal_multiply
      positive_call:=calls.normal_add }
  have splitMeaning := ScalarCharges.split_polynomial_block_successful c mode b chart.fractional calls.block
    rawS rawT inputs.block_meaning calls.c5 calls.split calls.c6 calls.split_call
  rw [normalMeaning,splitMeaning] at normalAdded
  have eta01Meaning := add_rational calls.c14 _ _ calls.eta01 calls.c15 calls.eta01_add
  have etaEndMeaning := add_rational calls.c15 _ _ calls.etaEnd calls.c16 calls.eta_end_add
  have etaEndpoint : FieldCalls.rational calls.etaEnd=shapeDenominator chart.fractional*∑ time,scalarPowers b.eta time := by
    rw [etaEndMeaning,eta01Meaning]
    change timeRational calls.block.eta 0+timeRational calls.block.eta 1+timeRational calls.block.eta 2=_
    simp only [inputs.block_meaning.eta]
    norm_num [scalarPowers,TensorCell.interpolate,Fin.sum_univ_succ,Fin.succ,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    ring
  have squareMagnitude : (natDenote calls.etaSquare : ℚ)=(FieldCalls.rational calls.etaEnd)^2 := by
    have product := calls.eta_square
    rw [CommonCalls.arithmetic_mul_nat_call] at product
    have multiplied := ArithmeticFacts.verified.mul_nat 160#usize calls.c16 calls.etaEnd.magnitude
      calls.etaEnd.magnitude calls.etaSquare calls.c17 product
    have magnitude := MomentCalls.magnitude_square calls.etaEnd
    have same : (natDenote calls.etaSquare : ℤ)=(intDenote calls.etaEnd)^2 := by
      rw [multiplied,Nat.cast_mul,←pow_two]
      exact magnitude
    change (natDenote calls.etaSquare : ℚ)=(intDenote calls.etaEnd : ℚ)^2
    exact_mod_cast same
  have normValue := mul_nat_rational calls.c17 calls.etaSquare chart.norm calls.etaNorm calls.c18 calls.norm_square
  rw [inputs.norm] at normValue
  have energyValue := mul_nat_rational calls.c18 calls.etaNorm (entry data.energy_weights (3 : Fin 4))
    calls.etaEnergy calls.c19 calls.energy_weight
  rw [inputs.mode_meaning.energy,normValue,squareMagnitude,etaEndpoint] at energyValue
  have energyAdded := positive_rational calls.c19 calls.elements.base.energy calls.etaEnergy calls.energySum next calls.energy_add
  refine ⟨?_,?_,?_,?_⟩
  · have value := congrArg (fun state : kernel.mixed.MixedAccumulated => state.base.momentum) calls.outcome
    simp only [value,add_zero]
  · have value := congrArg (fun state : kernel.mixed.MixedAccumulated => state.base.kinematic) calls.outcome
    rw [value]
    change (natDenote calls.kinematicSum : ℚ)=_
    rw [kinematicAdded,restoringValue,squareValue]
    unfold Interface.kinematicRaw
    ring
  · have value := congrArg (fun state : kernel.mixed.MixedAccumulated => state.base.energy) calls.outcome
    rw [value]
    change (natDenote calls.energySum : ℚ)=_
    rw [energyAdded,energyValue]
    unfold Interface.surfaceEnergyRaw
    ring
  · have value := congrArg (fun state : kernel.mixed.MixedAccumulated => state.normal) calls.outcome
    rw [value]
    exact normalAdded

/-- Complete original-word phase contact. All local block, load, primitive and
split meanings are derived here; only mode/chart graph inputs remain for the
outer actual mode producer to construct. -/
theorem evaluate_phase_successful (ctx : Context) (packet : OriginalWords.CellWords) (dual : OriginalWords.DualWords)
    (fractional : U32) (chart : kernel.Chart) (original : OriginalChart packet dual fractional chart)
    (data : kernel.ModeData) (normal : Register 160#usize) (before : kernel.mixed.MixedAccumulated)
    (phase : Usize) (inside : phase.val<2) (after : kernel.mixed.MixedAccumulated) (next : Context)
    (mode : Fin 3) (modeMeaning : ModeMeaning (model chart) mode data)
    (normalMeaning : (natDenote normal : ℚ)=PiecewiseMixedCharge.ChartAlgebra.normalWeight (model chart) mode)
    (actual : kernel.mixed.evaluate_phase ctx packet dual chart data normal before phase=ok (.Ok (),next,after)) :
    Interface.Increment
      (Interface.momentumElements (model chart) mode (originalBlock packet dual mode ⟨phase.val,inside⟩) chart.fractional)
      (Interface.kinematicRaw (model chart) mode (originalBlock packet dual mode ⟨phase.val,inside⟩) chart.fractional)
      (Interface.energyRaw (model chart) mode (originalBlock packet dual mode ⟨phase.val,inside⟩) chart.fractional)
      (Interface.normalRaw (model chart) mode (originalBlock packet dual mode ⟨phase.val,inside⟩) chart.fractional)
      before after := by
  obtain ⟨calls⟩ := CellCalls.evaluate_phase_calls ctx packet dual chart data normal before phase after next actual
  let phaseFin : Fin 2 := ⟨phase.val,inside⟩
  let b := originalBlock packet dual mode phaseFin
  let rawS := LoadReconstruction.rawS (OriginalWords.cellData packet dual) mode phaseFin
  let rawT := LoadReconstruction.rawT (OriginalWords.cellData packet dual) mode phaseFin
  have inputs := actual_inputs ctx packet dual fractional chart original data normal before phase after next mode phaseFin
    rfl modeMeaning calls
  have elements := evaluate_elements_successful calls.c6 packet dual chart data calls.block calls.split before calls.elements
    calls.c7 (model chart) original.valid mode phaseFin rfl (PhaseInputs.native_fractional_bound original)
    rawS rawT modeMeaning inputs.block_meaning inputs.totals calls.c5 calls.c6 calls.split_call calls.elements_call
  have scalar := scalar_increment ctx packet dual chart data normal before phase after next calls
    (model chart) mode b rawS rawT inputs normalMeaning
  refine ⟨?_,?_,?_,?_⟩
  · rw [scalar.momentum,elements.momentum,add_zero]
  · rw [scalar.kinematic,elements.kinematic,add_zero]
  · rw [scalar.energy,elements.energy]
    unfold Interface.energyRaw
    ring
  · rw [scalar.normal,elements.normal,add_zero]

end
end Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_element_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_element_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_elements_loop_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_elements_loop_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_elements_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_elements_successful

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.actual_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.actual_inputs

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.scalar_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.scalar_increment

/-- info: 'Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_phase_successful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponsePiecewiseMixedChargeSource.CellEvaluation.evaluate_phase_successful
