import Navier.PoloidalCompleteWork.MomentSteps

/-! The actual441-step square-moment loop. The invariant is the exact signed
ordered-product prefix, including every cross term and the final high degree. -/
namespace Navier.PoloidalCompleteWork.MomentLoops
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays MomentIndex
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem loop_spec (self : Tensor) (original current : Signed) (pair : Std.Usize)
    (bound : pair.val≤441)
    (meaning : (signedValue current:ℝ)=(signedValue original:ℝ)+momentPrefix (tensorValue self) pair.val) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment_loop self current pair ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=(signedValue original:ℝ)+momentPrefix (tensorValue self) 441) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment_loop
  apply loop.spec_decr_nat
    (measure := fun state : Signed×Std.Usize => 441-state.2.val)
    (inv := fun state : Signed×Std.Usize => state.2.val≤441 ∧
      (signedValue state.1:ℝ)=(signedValue original:ℝ)+momentPrefix (tensorValue self) state.2.val)
    (post := fun reply => ReplyMeaning (fun out =>
      (signedValue out:ℝ)=(signedValue original:ℝ)+momentPrefix (tensorValue self) 441) reply)
    (body := fun state => free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment_loop.body
      self state.1 state.2)
    (x := (current,pair))
  · intro state invariant
    rcases state with ⟨working,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤441 at inside
    change (signedValue working:ℝ)=(signedValue original:ℝ)+momentPrefix (tensorValue self) count.val at current_meaning
    by_cases within : count.val < 441
    · apply spec_mono (MomentSteps.step_spec self working count within)
      intro outcome step_meaning
      cases outcome with
      | cont next_state =>
        rcases next_state with ⟨updated,next⟩
        change next.val=count.val+1 ∧ (signedValue updated:ℝ)=
          (signedValue working:ℝ)+momentTerm (tensorValue self) ⟨count.val,within⟩ at step_meaning
        change (next.val≤441 ∧ (signedValue updated:ℝ)=(signedValue original:ℝ)+
          momentPrefix (tensorValue self) next.val) ∧ 441-next.val < 441-count.val
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [step_meaning.2,current_meaning,step_meaning.1,prefix_step]
        simp only [pairTerm,dif_pos within]
        exact add_assoc _ _ _
      | done reply =>
        cases reply with
        | Err error => trivial
        | Ok out => exact False.elim step_meaning
    · have stopped : ¬count < 441#usize := by scalar_tac
      have at_end : count.val=441 := by omega
      unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment_loop.body
      rw [if_neg stopped]
      simp only [spec_ok,ReplyMeaning]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem square_moment_spec (self : Tensor) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment self ⦃ reply =>
      ReplyMeaning (fun out => (signedValue out:ℝ)=scaledSquareMoment (tensorValue self)) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment
  have complete := loop_spec self free_surface.complete_work.arithmetic.Signed.ZERO
    free_surface.complete_work.arithmetic.Signed.ZERO 0#usize (by decide) (by simp [prefix_zero])
  apply spec_mono complete
  intro reply meaning
  cases reply with
  | Err error => trivial
  | Ok out =>
    change (signedValue out:ℝ)=(signedValue free_surface.complete_work.arithmetic.Signed.ZERO:ℝ)+
      momentPrefix (tensorValue self) 441 at meaning
    rw [signed_zero_value,Int.cast_zero,zero_add,prefix_complete] at meaning
    exact meaning

end
end Navier.PoloidalCompleteWork.MomentLoops
