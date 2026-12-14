import Navier.PoloidalCompleteWork.MomentLoops
import Navier.PoloidalCompleteWork.TensorBuild

/-! The captured nine-entry moment loop. Its scalar prefix counts ordered
tensor entries, so both off-diagonal orientations remain in the norm. -/
namespace Navier.PoloidalCompleteWork.EntryMoments
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays
open Navier.Semantics
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def entryIndex : Fin 9 ≃ Fin 3×Fin 3 := (@finProdFinEquiv 3 3).symm
def entryTerm (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) (entry : Fin 9) : ℝ :=
  scaledSquareMoment (tensorComponent R Q U V mode (entryIndex entry).1 (entryIndex entry).2)
def modeMoment (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) : ℝ := ∑ i,∑ j,scaledSquareMoment (tensorComponent R Q U V mode i j)
def componentTerm (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) (entry : ℕ) : ℝ :=
  if inside : entry < 9 then entryTerm R Q U V mode ⟨entry,inside⟩ else 0
def componentPrefix (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) (count : ℕ) : ℝ :=
  ∑ entry ∈ Finset.range count,componentTerm R Q U V mode entry

theorem prefix_zero (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) : componentPrefix R Q U V mode 0=0 := by simp [componentPrefix]
theorem prefix_step (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) (entry : ℕ) :
    componentPrefix R Q U V mode (entry+1)=componentPrefix R Q U V mode entry+
      componentTerm R Q U V mode entry := by exact Finset.sum_range_succ _ _
theorem prefix_complete (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : Fin 7) : componentPrefix R Q U V mode 9=modeMoment R Q U V mode := by
  calc
    componentPrefix R Q U V mode 9=∑ entry,entryTerm R Q U V mode entry :=
      (Finset.sum_fin_eq_sum_range (entryTerm R Q U V mode)).symm
    _=modeMoment R Q U V mode := by
      have same := entryIndex.sum_comp (fun position : Fin 3×Fin 3 =>
        scaledSquareMoment (tensorComponent R Q U V mode position.1 position.2))
      rw [Fintype.sum_prod_type] at same
      exact same

theorem component_spec (moment : Signed) (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (acceleration : Profiles) (mode component : Std.Usize) (scales : Scales) (R Q : ℕ)
    (hm : mode.val < 7) (hc : component.val < 9) (scale_meaning : ScalesMeaning R Q scales)
    (acceleration_meaning : profilesValue acceleration=
      fun c => accelerationProfile R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ c) :
    free_surface.complete_work.poloidal.tensor.add_component_moment moment a acceleration mode component scales ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue moment:ℝ)+
        entryTerm R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ ⟨component.val,hc⟩) reply ⦄ := by
  obtain ⟨i,i_called,i_value⟩ := spec_imp_exists (Usize.div_spec (x:=component) (y:=3#usize) (by decide))
  obtain ⟨j,j_called,j_value⟩ := spec_imp_exists (Usize.rem_spec (x:=component) (y:=3#usize) (by decide))
  have hi : i.val < 3 := by scalar_tac
  have hj : j.val < 3 := by scalar_tac
  have i_index : (⟨i.val,hi⟩:Fin 3)=(entryIndex ⟨component.val,hc⟩).1 := by
    apply Fin.ext
    change i.val=component.val/3
    scalar_tac
  have j_index : (⟨j.val,hj⟩:Fin 3)=(entryIndex ⟨component.val,hc⟩).2 := by
    apply Fin.ext
    change j.val=component.val%3
    scalar_tac
  unfold free_surface.complete_work.poloidal.tensor.add_component_moment
  rw [i_called,bind_tc_ok,j_called,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (TensorBuild.component_spec a rate acceleration mode i j scales R Q
    hm hi hj scale_meaning acceleration_meaning) (by intro error; rfl) ?_
  intro tensor tensor_meaning
  refine Steps.try_spec _ _ _ _ (MomentLoops.square_moment_spec tensor) (by intro error; rfl) ?_
  intro square square_meaning
  apply spec_mono (Kernel.add_spec moment square .Moment)
  intro reply meaning
  cases reply with
  | Err error => trivial
  | Ok out =>
    change (signedValue out:ℝ)=_
    rw [meaning.2]
    simp only [Int.cast_add]
    rw [square_meaning,tensor_meaning,i_index,j_index]
    rfl

theorem loop_spec (original : Signed) (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (mode : Std.Usize) (scales : Scales) (acceleration : Profiles)
    (current : core.result.Result Signed Refusal) (component : Std.Usize) (R Q : ℕ)
    (hm : mode.val < 7) (bound : component.val≤9) (scale_meaning : ScalesMeaning R Q scales)
    (acceleration_meaning : profilesValue acceleration=
      fun c => accelerationProfile R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ c)
    (meaning : ReplyMeaning (fun value => (signedValue value:ℝ)=(signedValue original:ℝ)+
      componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ component.val) current) :
    free_surface.complete_work.poloidal.tensor.add_mode_moment_loop a mode scales acceleration current component ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue original:ℝ)+
        componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ 9) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.add_mode_moment_loop
  apply loop.spec_decr_nat
    (measure := fun state : (core.result.Result Signed Refusal)×Std.Usize => 9-state.2.val)
    (inv := fun state : (core.result.Result Signed Refusal)×Std.Usize => state.2.val≤9 ∧
      ReplyMeaning (fun value => (signedValue value:ℝ)=(signedValue original:ℝ)+
        componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ state.2.val) state.1)
    (post := fun reply => ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue original:ℝ)+
      componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ 9) reply)
    (body := fun state => free_surface.complete_work.poloidal.tensor.add_mode_moment_loop.body
      a mode scales acceleration state.1 state.2)
    (x := (current,component))
  · intro state invariant
    rcases state with ⟨reply,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤9 at inside
    change ReplyMeaning (fun value => (signedValue value:ℝ)=(signedValue original:ℝ)+
      componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ count.val) reply at current_meaning
    unfold free_surface.complete_work.poloidal.tensor.add_mode_moment_loop.body
    by_cases within : count.val < 9
    · have admitted : count < 9#usize := by scalar_tac
      obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
        (Usize.add_spec (x:=count) (y:=1#usize) (by scalar_tac))
      have next_count : next.val=count.val+1 := by scalar_tac
      rw [if_pos admitted]
      cases reply with
      | Err error =>
        change (do let next ← count+1#usize
                   ok (ControlFlow.cont ((.Err error:core.result.Result Signed Refusal),next))) ⦃ _ ⦄
        rw [advanced,bind_tc_ok]
        simp only [spec_ok,ReplyMeaning]
        exact ⟨⟨by omega,trivial⟩,by omega⟩
      | Ok working =>
        dsimp only
        obtain ⟨updated,called,update_meaning⟩ := spec_imp_exists
          (component_spec working a rate acceleration mode count scales R Q hm within scale_meaning acceleration_meaning)
        rw [called,bind_tc_ok,advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        cases updated with
        | Err error => trivial
        | Ok out =>
          change (signedValue out:ℝ)=(signedValue original:ℝ)+
            componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ next.val
          change (signedValue out:ℝ)=(signedValue working:ℝ)+
            entryTerm R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ ⟨count.val,within⟩ at update_meaning
          change (signedValue working:ℝ)=(signedValue original:ℝ)+
            componentPrefix R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ count.val at current_meaning
          rw [update_meaning,current_meaning,next_count,prefix_step]
          simp only [componentTerm,dif_pos within]
          exact add_assoc _ _ _
    · have stopped : ¬count < 9#usize := by scalar_tac
      have at_end : count.val=9 := by omega
      simp only [if_neg stopped,spec_ok]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem mode_spec (moment : Signed) (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (mode : Std.Usize) (scales : Scales) (R Q : ℕ) (hm : mode.val < 7)
    (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.add_mode_moment moment a rate mode scales ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue moment:ℝ)+
        modeMoment R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.add_mode_moment
  refine Steps.try_spec _ _ _ _ (Profiles.new_spec a rate R Q scales scale_meaning mode hm)
    (by intro error; rfl) ?_
  intro acceleration acceleration_meaning
  dsimp only
  rw [Kernel.signed_clone,bind_tc_ok]
  apply spec_mono (loop_spec moment a rate mode scales acceleration (.Ok moment) 0#usize R Q hm
    (by decide) scale_meaning acceleration_meaning (by simp [ReplyMeaning,prefix_zero]))
  intro reply meaning
  cases reply with
  | Err error => trivial
  | Ok out => simpa only [ReplyMeaning,prefix_complete] using meaning

end
end Navier.PoloidalCompleteWork.EntryMoments
