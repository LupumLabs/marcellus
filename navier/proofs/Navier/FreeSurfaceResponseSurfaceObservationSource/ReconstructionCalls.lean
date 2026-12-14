import Navier.FreeSurfaceResponseSurfaceObservationSource.SharedArithmetic
import Navier.FreeSurfaceResponseSurfaceObservationSource.CapturedWords
import Navier.FreeSurfaceResponseSurfaceObservationSource.EnergyValues
import Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts

/-! Every returned height slot descends from the actual original-row numerator
call in the emitted six-visit traversal. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseSurfaceObservationSource

namespace Navier.FreeSurfaceResponseSurfaceObservationSource.ReconstructionCalls

open Navier.FreeSurfaceResponseDetailSource.ArrayFacts
open Navier.FreeSurfaceResponseSurfaceNormalSource.ResultFacts
open free_surface.response.catalogue_observation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Heights := EnergyValues.Heights
abbrev Weights := Array (free_surface.response.residual.arithmetic.Integer 96#usize) 3#usize

def flatRow (words : CatalogueObservationWords) (index : Fin 6) : free_surface.response.words.RowWords :=
  CapturedWords.rows words ⟨index.val/2, by have := index.isLt; omega⟩ ⟨index.val%2, by omega⟩

theorem flat_slot (words : CatalogueObservationWords) (mode : Fin 3) (phase : Fin 2) :
    flatRow words ⟨(EnergyValues.slot mode phase).val, (EnergyValues.slot mode phase).isLt⟩ =
      CapturedWords.rows words mode phase := by
  fin_cases mode <;> fin_cases phase <;> rfl

def Stored (words : CatalogueObservationWords) (inputs : kernel.Inputs) (weights : Weights)
    (heights : Heights) (count : ℕ) : Prop :=
  ∀ index : Fin 6, index.val < count → ∃ computed,
    kernel.height_numerator (flatRow words index) inputs.fractional_bits weights = ok (.Ok computed) ∧
      entry heights ⟨index.val,index.isLt⟩ = computed

def ActiveMeaning (words : CatalogueObservationWords) (inputs : kernel.Inputs) (weights : Weights)
    (index : Usize)
    (flow : ControlFlow (Heights × Usize)
      (core.result.Result Heights free_surface.response.residual.arithmetic.Capacity)) : Prop :=
  match flow with
  | .cont next => next.2.val = index.val+1 ∧ Stored words inputs weights next.1 next.2.val
  | .done (.Err _) => True
  | .done (.Ok _) => False

theorem active_successful (words : CatalogueObservationWords) (inputs : kernel.Inputs) (weights : Weights)
    (heights : Heights) (index : Usize) (inside : index.val < 6)
    (prior : Stored words inputs weights heights index.val)
    (flow : ControlFlow (Heights × Usize)
      (core.result.Result Heights free_surface.response.residual.arithmetic.Capacity))
    (actual : kernel.reconstruct_loop.body words inputs weights heights index = ok flow) :
    ActiveMeaning words inputs weights index flow := by
  have guard : index < 6#usize := by scalar_tac
  obtain ⟨mode, divided, modeValue⟩ := spec_imp_exists (Usize.div_spec index (y := 2#usize) (by decide))
  obtain ⟨phase, reduced, phaseValue⟩ := spec_imp_exists (Usize.rem_spec index (y := 2#usize) (by decide))
  have modeEq : mode.val = index.val/2 := by scalar_tac
  have phaseEq : phase.val = index.val%2 := by scalar_tac
  have modeBound : mode.val < (3#usize : Usize).val := by change mode.val < 3; omega
  have phaseBound : phase.val < (2#usize : Usize).val := by change phase.val < 2; omega
  rw [kernel.reconstruct_loop.body, if_pos guard, divided, bind_tc_ok, reduced, bind_tc_ok,
    entry_call words.rows mode modeBound, bind_tc_ok,
    entry_call (entry words.rows ⟨mode.val,modeBound⟩) phase phaseBound, bind_tc_ok] at actual
  have rowEq : entry (entry words.rows ⟨mode.val,modeBound⟩) ⟨phase.val,phaseBound⟩ =
      flatRow words ⟨index.val,inside⟩ := by
    unfold flatRow CapturedWords.rows
    congr 2; apply Fin.ext; assumption
  rw [rowEq] at actual
  obtain ⟨returned, computedCall, actual⟩ := bind_success _ _ _ actual
  cases returned with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      bind_tc_ok] at actual
    cases actual
    trivial
  | Ok computed =>
    obtain ⟨next, advanced, nextValue⟩ := spec_imp_exists
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have nextEq : next.val = index.val+1 := by scalar_tac
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      update_call heights index inside computed, advanced] at actual
    cases actual
    refine ⟨nextEq, ?_⟩
    intro requested visited
    change requested.val < next.val at visited
    rw [nextEq] at visited
    by_cases same : requested.val = index.val
    · have equal : requested = (⟨index.val,inside⟩ : Fin 6) := Fin.ext same
      refine ⟨computed, by simpa only [equal] using computedCall, ?_⟩
      rw [entry_set, if_pos same]
    · obtain ⟨value, called, retained⟩ := prior requested (by omega)
      exact ⟨value, called, by simpa only [entry_set, if_neg same] using retained⟩

theorem successful (words : CatalogueObservationWords) (inputs : kernel.Inputs) (weights : Weights)
    (output : Heights) (actual : kernel.reconstruct words inputs weights = ok (.Ok output)) :
    Stored words inputs weights output 6 := by
  unfold kernel.reconstruct kernel.reconstruct_loop at actual
  refine Navier.FreeSurfaceResponseSurfaceNormalSource.LoopFacts.successful
    (body := fun (heights,index) => kernel.reconstruct_loop.body words inputs weights heights index)
    (invariant := fun state : Heights × Usize => state.2.val ≤ 6 ∧ Stored words inputs weights state.1 state.2.val)
    (measure := fun state : Heights × Usize => 6-state.2.val)
    (post := fun returned : core.result.Result Heights free_surface.response.residual.arithmetic.Capacity =>
      match returned with | .Err _ => True | .Ok heights => Stored words inputs weights heights 6)
    (preserves := ?_) (finishes := ?_)
    (state := (_,0#usize)) (valid := ⟨by decide, by intro index visited; change index.val < 0 at visited; omega⟩)
    (output := .Ok output) (actual := actual)
  · rintro ⟨heights,index⟩ next ⟨within,prior⟩ called
    dsimp only at *
    by_cases inside : index.val < 6
    · obtain ⟨advanced,stored⟩ := active_successful words inputs weights heights index inside prior (.cont next) called
      exact ⟨⟨by omega,stored⟩,by omega⟩
    · have guard : ¬index < 6#usize := by scalar_tac
      simp only [kernel.reconstruct_loop.body, if_neg guard] at called
      cases called
  · rintro ⟨heights,index⟩ returned ⟨within,prior⟩ called
    dsimp only at *
    cases returned with
    | Err _ => trivial
    | Ok heightsOut =>
      by_cases inside : index.val < 6
      · exact False.elim (active_successful words inputs weights heights index inside prior (.done (.Ok heightsOut)) called)
      · have guard : ¬index < 6#usize := by scalar_tac
        have atEnd : index.val = 6 := by omega
        simp only [kernel.reconstruct_loop.body, if_neg guard] at called
        cases called
        simpa only [atEnd] using prior

end Navier.FreeSurfaceResponseSurfaceObservationSource.ReconstructionCalls
