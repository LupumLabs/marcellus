import Navier.PoloidalCompleteWork.EntryMoments
import Navier.PoloidalCompleteWork.Mean

/-! The actual complete moment: seven nonzero modes, every ordered tensor
entry, and twice the retained mean square before horizontal normalization. -/
namespace Navier.PoloidalCompleteWork.CompleteMoment
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays EntryMoments
open Navier.Semantics
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
open FreeSurfacePoloidalTriadTensorMoments
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def modeTerm (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : ℕ) : ℝ :=
  if inside : mode < 7 then modeMoment R Q U V ⟨mode,inside⟩ else 0
def modePrefix (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (count : ℕ) : ℝ := ∑ mode ∈ Finset.range count,modeTerm R Q U V mode

theorem prefix_zero (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff) :
    modePrefix R Q U V 0=0 := by simp [modePrefix]
theorem prefix_step (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff)
    (mode : ℕ) : modePrefix R Q U V (mode+1)=modePrefix R Q U V mode+modeTerm R Q U V mode := by
  exact Finset.sum_range_succ _ _
theorem prefix_complete (R Q : ℝ) (U : AffineNumerators) (V : FreeSurfacePoloidalTriadAlgebra.Coeff) :
    modePrefix R Q U V 7+2*scaledSquareMoment (meanComponent R U)=completeMoment R Q U V := by
  have same : modePrefix R Q U V 7=∑ mode,modeMoment R Q U V mode :=
    (Finset.sum_fin_eq_sum_range (modeMoment R Q U V)).symm
  rw [same]
  rfl

theorem loop_spec (original current : Signed) (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (scales : Scales) (mode : Std.Usize) (R Q : ℕ) (bound : mode.val≤7)
    (scale_meaning : ScalesMeaning R Q scales)
    (meaning : (signedValue current:ℝ)=(signedValue original:ℝ)+
      modePrefix R Q (historyValue a) (rateValue rate) mode.val) :
    free_surface.complete_work.poloidal.tensor.complete_moment_loop a rate scales current mode ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue original:ℝ)+
        completeMoment R Q (historyValue a) (rateValue rate)) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.complete_moment_loop
  apply loop.spec_decr_nat
    (measure := fun state : Signed×Std.Usize => 7-state.2.val)
    (inv := fun state : Signed×Std.Usize => state.2.val≤7 ∧
      (signedValue state.1:ℝ)=(signedValue original:ℝ)+
        modePrefix R Q (historyValue a) (rateValue rate) state.2.val)
    (post := fun reply => ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue original:ℝ)+
      completeMoment R Q (historyValue a) (rateValue rate)) reply)
    (body := fun state => free_surface.complete_work.poloidal.tensor.complete_moment_loop.body
      a rate scales state.1 state.2)
    (x := (current,mode))
  · intro state invariant
    rcases state with ⟨working,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤7 at inside
    change (signedValue working:ℝ)=(signedValue original:ℝ)+
      modePrefix R Q (historyValue a) (rateValue rate) count.val at current_meaning
    unfold free_surface.complete_work.poloidal.tensor.complete_moment_loop.body
    dsimp only
    by_cases within : count.val < 7
    · have admitted : count < 7#usize := by scalar_tac
      rw [if_pos admitted]
      refine branch_spec _ _ _ _ (EntryMoments.mode_spec working a rate count scales R Q within scale_meaning)
        (by intro error; change True; trivial) ?_
      intro updated update_meaning
      dsimp only
      obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
        (Usize.add_spec (x:=count) (y:=1#usize) (by scalar_tac))
      have next_count : next.val=count.val+1 := by scalar_tac
      rw [advanced,bind_tc_ok]
      simp only [spec_ok]
      change (next.val≤7 ∧ (signedValue updated:ℝ)=(signedValue original:ℝ)+
        modePrefix R Q (historyValue a) (rateValue rate) next.val) ∧ 7-next.val < 7-count.val
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [update_meaning,current_meaning,next_count,prefix_step]
      simp only [modeTerm,dif_pos within]
      exact add_assoc _ _ _
    · have stopped : ¬count < 7#usize := by scalar_tac
      have at_end : count.val=7 := by omega
      rw [if_neg stopped]
      refine branch_spec _ _ _ _ (Mean.component_spec a scales R scale_meaning.nonlinear)
        (by intro error; change True; trivial) ?_
      intro mean mean_meaning
      refine branch_spec _ _ _ _ (MomentLoops.square_moment_spec mean)
        (by intro error; change True; trivial) ?_
      intro square square_meaning
      refine branch_spec _ _ _ _ (Kernel.scale_spec square 2#i64 (by scalar_tac) .Moment)
        (by intro error; change True; trivial) ?_
      intro doubled doubled_meaning
      dsimp only
      change Canonical doubled ∧ signedValue doubled=signedValue square*2 at doubled_meaning
      obtain ⟨reply,called,last_meaning⟩ := spec_imp_exists (Kernel.add_spec working doubled .Moment)
      rw [called,bind_tc_ok]
      simp only [spec_ok]
      cases reply with
      | Err error => trivial
      | Ok out =>
        change (signedValue out:ℝ)=(signedValue original:ℝ)+_
        rw [last_meaning.2,doubled_meaning.2]
        simp only [Int.cast_add,Int.cast_mul]
        norm_num only [Int.cast_ofNat]
        rw [square_meaning,mean_meaning,current_meaning,at_end,←prefix_complete]
        ring
  · exact ⟨bound,meaning⟩

theorem complete_moment_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (scales : Scales) (R Q : ℕ) (scale_meaning : ScalesMeaning R Q scales) :
    free_surface.complete_work.poloidal.tensor.complete_moment a rate scales ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=completeMoment R Q (historyValue a) (rateValue rate)) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.complete_moment
  apply spec_mono (loop_spec free_surface.complete_work.arithmetic.Signed.ZERO
    free_surface.complete_work.arithmetic.Signed.ZERO a rate scales 0#usize R Q
    (by decide) scale_meaning (by simp [prefix_zero]))
  intro reply meaning
  cases reply with
  | Err error => trivial
  | Ok out =>
    change (signedValue out:ℝ)=(signedValue free_surface.complete_work.arithmetic.Signed.ZERO:ℝ)+_ at meaning
    simpa only [signed_zero_value,Int.cast_zero,zero_add,ReplyMeaning] using meaning

end
end Navier.PoloidalCompleteWork.CompleteMoment
