import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords
import Navier.FreeSurfaceResponseSurfaceObservationSource.EnergyValues
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! The actual checked modal squares, three-mode partition traversal, and
positive common energy denominator of the emitted source kernel. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.Energies

open SharedArithmetic
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation
open free_surface.response.residual.arithmetic
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Natural := reference.Register 96#usize
abbrev Heights := EnergyValues.Heights
abbrev State := Natural × Natural × Natural × Usize

def factor (mode : Fin 3) : U64 := ![1#u64,4#u64,5#u64] mode

theorem factor_value (mode : Fin 3) : (factor mode).val = EnergyValues.weight mode := by
  fin_cases mode <;> rfl

theorem factor_call (mode : Usize) (inside : mode.val < 3) :
    kernel.mode_factor mode = ok (factor ⟨mode.val,inside⟩) := by
  have cases : mode.val = 0 ∨ mode.val = 1 ∨ mode.val = 2 := by omega
  rcases cases with equal | equal | equal <;> simp only [kernel.mode_factor,equal] <;> rfl

local macro "extract_checked " first:term " as " value:ident ", " called:ident " at " actual:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error => simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

theorem modal_successful (heights : Heights) (mode : Usize) (inside : mode.val < 3)
    (k2 output : Natural) (k0 : ℕ) (k2Value : natDenote k2 = k0 ^ 2)
    (actual : kernel.modal_energy heights mode k2 = ok (.Ok output)) :
    natDenote output = EnergyValues.modal k0 heights ⟨mode.val,inside⟩ := by
  let m : Fin 3 := ⟨mode.val,inside⟩
  obtain ⟨double,doubled,doubleValue⟩ := spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := mode) (by scalar_tac))
  have doubleEq : double.val = 2 * mode.val := by scalar_tac
  have doubleBound : double.val < (6#usize : Usize).val := by change double.val < 6; omega
  have firstSlot : (⟨double.val,doubleBound⟩ : Fin (6#usize).val) = EnergyValues.slot m 0 := by
    apply Fin.ext
    simpa only [EnergyValues.slot,show (0 : Fin 2).val = 0 from rfl,Nat.add_zero] using doubleEq
  obtain ⟨last,advanced,lastValue⟩ := spec_imp_exists
    (Usize.add_spec (x := double) (y := 1#usize) (by scalar_tac))
  have lastEq : last.val = 2 * mode.val + 1 := by scalar_tac
  have lastBound : last.val < (6#usize : Usize).val := by change last.val < 6; omega
  have lastSlot : (⟨last.val,lastBound⟩ : Fin (6#usize).val) = EnergyValues.slot m 1 := by
    apply Fin.ext
    simpa only [EnergyValues.slot,show (1 : Fin 2).val = 1 from rfl] using lastEq
  unfold kernel.modal_energy at actual
  erw [doubled,bind_tc_ok] at actual
  simp only [entry_call heights double doubleBound,bind_tc_ok,firstSlot] at actual
  extract_checked (multiply 96#usize (entry heights (EnergyValues.slot m 0)).magnitude
    (entry heights (EnergyValues.slot m 0)).magnitude) as first,firstCall at actual
  simp only [advanced,bind_tc_ok,entry_call heights last lastBound,lastSlot] at actual
  extract_checked (multiply 96#usize (entry heights (EnergyValues.slot m 1)).magnitude
    (entry heights (EnergyValues.slot m 1)).magnitude) as second,secondCall at actual
  extract_checked (add first second) as sum,sumCall at actual
  rw [factor_call mode inside,bind_tc_ok] at actual
  extract_checked (mul_word sum (factor ⟨mode.val,inside⟩)) as weighted,weightedCall at actual
  have final := multiply_successful 96#usize weighted k2 output actual
  rw [final,mul_word_successful sum weighted _ weightedCall,SharedArithmetic.add_successful first second sum sumCall,
    multiply_successful 96#usize _ _ _ firstCall,multiply_successful 96#usize _ _ _ secondCall,
    factor_value,k2Value]
  unfold EnergyValues.modal
  ring

def prefixSum (f : Fin 3 → ℕ) (count : ℕ) : ℕ := ∑ mode, if mode.val < count then f mode else 0

private theorem prefix_zero (f : Fin 3 → ℕ) : prefixSum f 0 = 0 := by simp [prefixSum]

private theorem prefix_step (f : Fin 3 → ℕ) (index : ℕ) (inside : index < 3) :
    prefixSum f (index+1) = prefixSum f index + f ⟨index,inside⟩ := by
  have terms (i : Fin 3) : (if i.val < index+1 then f i else 0) =
      (if i.val < index then f i else 0) +
        (if i = ⟨index,inside⟩ then f ⟨index,inside⟩ else 0) := by
    by_cases same : i = ⟨index,inside⟩
    · subst i; simp
    · have different : i.val ≠ index := by intro equal; exact same (Fin.ext equal)
      by_cases before : i.val < index
      · simp [before,same,show i.val < index+1 by omega]
      · simp [before,same,show ¬i.val < index+1 by omega]
  simp only [prefixSum,terms,Finset.sum_add_distrib]
  simp

private theorem prefix_full (f : Fin 3 → ℕ) : prefixSum f 3 = ∑ mode, f mode := by
  apply Finset.sum_congr rfl
  intro mode _
  exact if_pos mode.isLt

def retainedTerm (mask : HorizontalObservationMask) (k0 : ℕ) (heights : Heights) (mode : Fin 3) : ℕ :=
  if CapturedWords.selected mask mode then EnergyValues.modal k0 heights mode else 0

def omittedTerm (mask : HorizontalObservationMask) (k0 : ℕ) (heights : Heights) (mode : Fin 3) : ℕ :=
  if !(CapturedWords.selected mask mode) then EnergyValues.modal k0 heights mode else 0

def Invariant (heights : Heights) (mask : HorizontalObservationMask) (k0 : ℕ) : State → Prop :=
  fun (full,retained,omitted,mode) => mode.val ≤ 3 ∧
    natDenote full = prefixSum (EnergyValues.modal k0 heights) mode.val ∧
    natDenote retained = prefixSum (retainedTerm mask k0 heights) mode.val ∧
    natDenote omitted = prefixSum (omittedTerm mask k0 heights) mode.val

def Transition (heights : Heights) (mask : HorizontalObservationMask) (k0 : ℕ)
    (full retained omitted : Natural) (mode : Usize) (inside : mode.val < 3) : State → Prop :=
  fun (nextFull,nextRetained,nextOmitted,next) => next.val = mode.val+1 ∧
    natDenote nextFull = natDenote full + EnergyValues.modal k0 heights ⟨mode.val,inside⟩ ∧
    natDenote nextRetained = natDenote retained + retainedTerm mask k0 heights ⟨mode.val,inside⟩ ∧
    natDenote nextOmitted = natDenote omitted + omittedTerm mask k0 heights ⟨mode.val,inside⟩

local macro "extract_flow " first:term " as " value:ident ", " called:ident " at " actual:ident " excluding " forbidden:ident : tactic =>
  `(tactic|
    (have saved := $actual
     clear $actual
     obtain ⟨reply, $called, $actual⟩ := bind_success $first _ _ saved
     clear saved
     have has_value : ∃ input, reply = core.result.Result.Ok input := by
       cases reply with
       | Ok input => exact ⟨input,rfl⟩
       | Err error =>
         simp! [core.result.Result.Insts.CoreOpsTry.branch,
           core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
           core.convert.FromSame.from] at $actual:ident
         exact False.elim ($forbidden error ($actual).symm)
     obtain ⟨$value, reply_value⟩ := has_value
     rw [reply_value] at $called:ident $actual:ident
     simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at $actual:ident))

private theorem active_calls (heights : Heights) (mask : HorizontalObservationMask)
    (k2 : Natural) (denominator : reference.NonZeroRegister 96#usize)
    (full retained omitted : Natural) (mode : Usize) (inside : mode.val < 3)
    (flow : ControlFlow State (core.result.Result kernel.EnergyTerms Capacity))
    (forbidden : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.energy_partition_loop.body heights mask k2 denominator full retained omitted mode = ok flow) :
    ∃ value fullNext next,
      kernel.modal_energy heights mode k2 = ok (.Ok value) ∧
      add full value = ok (.Ok fullNext) ∧ mode + 1#usize = ok next ∧
      ((CapturedWords.selected mask ⟨mode.val,inside⟩ = false ∧ ∃ omittedNext,
          add omitted value = ok (.Ok omittedNext) ∧ flow = .cont (fullNext,retained,omittedNext,next)) ∨
        (CapturedWords.selected mask ⟨mode.val,inside⟩ = true ∧ ∃ retainedNext,
          add retained value = ok (.Ok retainedNext) ∧ flow = .cont (fullNext,retainedNext,omitted,next))) := by
  have guard : mode < free_surface.response.MODES := by
    unfold free_surface.response.MODES
    exact inside
  unfold kernel.energy_partition_loop.body at actual
  rw [if_pos guard] at actual
  extract_flow (kernel.modal_energy heights mode k2) as value,valueCall at actual excluding forbidden
  extract_flow (add full value) as fullNext,fullNextCall at actual excluding forbidden
  have maskBound : mode.val < (3#usize : Usize).val := inside
  rw [entry_call mask.retained mode maskBound,bind_tc_ok] at actual
  have chosenValue : entry mask.retained ⟨mode.val,maskBound⟩ = CapturedWords.selected mask ⟨mode.val,inside⟩ := rfl
  rw [chosenValue] at actual
  cases chosen : CapturedWords.selected mask ⟨mode.val,inside⟩ with
  | false =>
    simp only [chosen,Bool.false_eq_true,reduceIte] at actual
    extract_flow (add omitted value) as omittedNext,omittedNextCall at actual excluding forbidden
    obtain ⟨next,advanced,actual⟩ := bind_success _ _ _ actual
    exact ⟨value,fullNext,next,valueCall,fullNextCall,advanced,Or.inl ⟨rfl,omittedNext,omittedNextCall,(Result.ok.inj actual).symm⟩⟩
  | true =>
    simp only [chosen,reduceIte] at actual
    extract_flow (add retained value) as retainedNext,retainedNextCall at actual excluding forbidden
    obtain ⟨next,advanced,actual⟩ := bind_success _ _ _ actual
    exact ⟨value,fullNext,next,valueCall,fullNextCall,advanced,Or.inr ⟨rfl,retainedNext,retainedNextCall,(Result.ok.inj actual).symm⟩⟩

private theorem index_successful (mode next : Usize) (actual : mode + 1#usize = ok next) :
    next.val = mode.val+1 := by
  have specification := UScalar.add_equiv mode 1#usize
  rw [actual] at specification
  simpa only [show (1#usize).val = 1 from rfl] using specification.2.1

private theorem active_successful (heights : Heights) (mask : HorizontalObservationMask)
    (k2 : Natural) (denominator : reference.NonZeroRegister 96#usize) (k0 : ℕ)
    (k2Value : natDenote k2 = k0 ^ 2) (full retained omitted : Natural) (mode : Usize)
    (inside : mode.val < 3)
    (flow : ControlFlow State (core.result.Result kernel.EnergyTerms Capacity))
    (forbidden : ∀ error, flow ≠ .done (.Err error))
    (actual : kernel.energy_partition_loop.body heights mask k2 denominator full retained omitted mode = ok flow) :
    ∃ next, flow = .cont next ∧ Transition heights mask k0 full retained omitted mode inside next := by
  obtain ⟨value,fullNext,next,valueCall,fullNextCall,advanced,branches⟩ :=
    active_calls heights mask k2 denominator full retained omitted mode inside flow forbidden actual
  have valueMeaning := modal_successful heights mode inside k2 value k0 k2Value valueCall
  have fullMeaning := SharedArithmetic.add_successful full value fullNext fullNextCall
  have nextEq := index_successful mode next advanced
  rcases branches with ⟨chosen,omittedNext,omittedNextCall,same⟩ | ⟨chosen,retainedNext,retainedNextCall,same⟩
  · refine ⟨(fullNext,retained,omittedNext,next),same,nextEq,?_,?_,?_⟩
    · exact fullMeaning.trans (congrArg (natDenote full + ·) valueMeaning)
    · have termZero : retainedTerm mask k0 heights ⟨mode.val,inside⟩ = 0 :=
        if_neg (by rw [chosen]; decide)
      exact ((congrArg (natDenote retained + ·) termZero).trans (Nat.add_zero _)).symm
    · have omittedMeaning := SharedArithmetic.add_successful omitted value omittedNext omittedNextCall
      have termValue : omittedTerm mask k0 heights ⟨mode.val,inside⟩ = EnergyValues.modal k0 heights ⟨mode.val,inside⟩ :=
        if_pos (by rw [chosen]; rfl)
      exact omittedMeaning.trans (congrArg (natDenote omitted + ·) (valueMeaning.trans termValue.symm))
  · refine ⟨(fullNext,retainedNext,omitted,next),same,nextEq,?_,?_,?_⟩
    · exact fullMeaning.trans (congrArg (natDenote full + ·) valueMeaning)
    · have retainedMeaning := SharedArithmetic.add_successful retained value retainedNext retainedNextCall
      have termValue : retainedTerm mask k0 heights ⟨mode.val,inside⟩ = EnergyValues.modal k0 heights ⟨mode.val,inside⟩ :=
        if_pos chosen
      exact retainedMeaning.trans (congrArg (natDenote retained + ·) (valueMeaning.trans termValue.symm))
    · have termZero : omittedTerm mask k0 heights ⟨mode.val,inside⟩ = 0 :=
        if_neg (by rw [chosen]; decide)
      exact ((congrArg (natDenote omitted + ·) termZero).trans (Nat.add_zero _)).symm

structure PartitionMeaning (heights : Heights) (mask : HorizontalObservationMask) (k0 : ℕ)
    (denominator : reference.NonZeroRegister 96#usize) (output : kernel.EnergyTerms) : Prop where
  denominator_same : output.denominator = denominator
  full_value : natDenote output.full = EnergyValues.selected (fun _ => true) k0 heights
  retained_value : natDenote output.retained = EnergyValues.selected (CapturedWords.selected mask) k0 heights
  omitted_value : natDenote output.omitted = EnergyValues.selected (fun mode => !(CapturedWords.selected mask mode)) k0 heights

theorem partition_successful (heights : Heights) (mask : HorizontalObservationMask)
    (k2 : Natural) (denominator : reference.NonZeroRegister 96#usize) (k0 : ℕ)
    (k2Value : natDenote k2 = k0 ^ 2) (output : kernel.EnergyTerms)
    (actual : kernel.energy_partition heights mask k2 denominator = ok (.Ok output)) :
    PartitionMeaning heights mask k0 denominator output := by
  unfold kernel.energy_partition kernel.energy_partition_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (full,retained,omitted,mode) => kernel.energy_partition_loop.body heights mask k2 denominator full retained omitted mode)
    (invariant := Invariant heights mask k0) (measure := fun state : State => 3-state.2.2.2.val)
    (post := fun returned : core.result.Result kernel.EnergyTerms Capacity =>
      match returned with | .Err _ => True | .Ok out => PartitionMeaning heights mask k0 denominator out)
    (preserves := ?_) (finishes := ?_)
    (state := (reference.Register.ZERO 96#usize,reference.Register.ZERO 96#usize,reference.Register.ZERO 96#usize,0#usize))
    (valid := ⟨by decide,
      (zero_nat 96#usize).trans (prefix_zero (EnergyValues.modal k0 heights)).symm,
      (zero_nat 96#usize).trans (prefix_zero (retainedTerm mask k0 heights)).symm,
      (zero_nat 96#usize).trans (prefix_zero (omittedTerm mask k0 heights)).symm⟩)
    (output := .Ok output) (actual := actual)
  · rintro ⟨full,retained,omitted,mode⟩ ⟨fullNext,retainedNext,omittedNext,next⟩ ⟨within,fullValue,retainedValue,omittedValue⟩ called
    by_cases inside : mode.val < 3
    · obtain ⟨nextState,same,advance,fullUpdate,retainedUpdate,omittedUpdate⟩ := active_successful heights mask k2 denominator k0 k2Value
        full retained omitted mode inside (.cont (fullNext,retainedNext,omittedNext,next)) (by intro error; simp) called
      cases same
      change next.val = mode.val+1 at advance
      change Invariant heights mask k0 (fullNext,retainedNext,omittedNext,next) ∧ 3-next.val < 3-mode.val
      refine ⟨⟨by omega,?_,?_,?_⟩,by omega⟩
      · rw [fullUpdate,fullValue,advance,prefix_step _ _ inside]
      · rw [retainedUpdate,retainedValue,advance,prefix_step _ _ inside]
      · rw [omittedUpdate,omittedValue,advance,prefix_step _ _ inside]
    · have guard : ¬mode < free_surface.response.MODES := by unfold free_surface.response.MODES; exact inside
      unfold kernel.energy_partition_loop.body at called
      dsimp only at called
      rw [if_neg guard] at called
      cases called
  · rintro ⟨full,retained,omitted,mode⟩ returned ⟨within,fullValue,retainedValue,omittedValue⟩ called
    cases returned with
    | Err error => trivial
    | Ok result =>
      by_cases inside : mode.val < 3
      · obtain ⟨_,impossible,_⟩ := active_successful heights mask k2 denominator k0 k2Value full retained omitted mode inside
          (.done (.Ok result)) (by intro error; simp) called
        cases impossible
      · have atEnd : mode.val = 3 := by omega
        have guard : ¬mode < free_surface.response.MODES := by unfold free_surface.response.MODES; exact inside
        unfold kernel.energy_partition_loop.body at called
        dsimp only at called
        rw [if_neg guard] at called
        cases called
        refine ⟨rfl,?_,?_,?_⟩
        · simpa only [atEnd,prefix_full,EnergyValues.selected_full] using fullValue
        · simpa only [atEnd,prefix_full,retainedTerm,EnergyValues.selected] using retainedValue
        · simpa only [atEnd,prefix_full,omittedTerm,EnergyValues.selected] using omittedValue

structure Meaning (inputs : kernel.Inputs) (heights : Heights)
    (heightDenominator : reference.NonZeroRegister 96#usize) (mask : HorizontalObservationMask)
    (output : kernel.EnergyTerms) : Prop where
  denominator_positive : 0 < natDenote output.denominator
  denominator_value : natDenote output.denominator = (natDenote inputs.scale * natDenote heightDenominator) ^ 2
  full_value : natDenote output.full = EnergyValues.selected (fun _ => true) (natDenote inputs.k0) heights
  retained_value : natDenote output.retained = EnergyValues.selected (CapturedWords.selected mask) (natDenote inputs.k0) heights
  omitted_value : natDenote output.omitted = EnergyValues.selected (fun mode => !(CapturedWords.selected mask mode)) (natDenote inputs.k0) heights

theorem successful (inputs : kernel.Inputs) (heights : Heights)
    (heightDenominator : reference.NonZeroRegister 96#usize) (mask : HorizontalObservationMask)
    (output : kernel.EnergyTerms)
    (actual : kernel.energies inputs heights heightDenominator mask = ok (.Ok output)) :
    Meaning inputs heights heightDenominator mask output := by
  unfold kernel.energies at actual
  extract_checked (multiply 96#usize inputs.k0 inputs.k0) as k2,k2Call at actual
  rw [nonzero_register_call,bind_tc_ok] at actual
  extract_checked (multiply 96#usize inputs.scale heightDenominator) as common,commonCall at actual
  extract_checked (multiply 96#usize common common) as square,squareCall at actual
  obtain ⟨option,checked,meaning⟩ := spec_imp_exists (nonzero_spec square)
  rw [checked,bind_tc_ok] at actual
  cases option with
  | none =>
    simp! [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at actual
  | some denominator =>
    simp only [core.option.Option.ok_or,bind_tc_ok] at actual
    have k2Value : natDenote k2 = natDenote inputs.k0 ^ 2 := by
      simpa only [pow_two] using multiply_successful 96#usize _ _ _ k2Call
    have partition := partition_successful heights mask k2 denominator (natDenote inputs.k0) k2Value output actual
    obtain ⟨same,positive⟩ := meaning
    refine ⟨?_,?_,partition.full_value,partition.retained_value,partition.omitted_value⟩
    · simpa only [partition.denominator_same] using positive
    · rw [partition.denominator_same,same,multiply_successful 96#usize _ _ _ squareCall,
        multiply_successful 96#usize _ _ _ commonCall,pow_two]

end Navier.FreeSurfaceResponseSurfaceObservationSource.Energies
