import Navier.PoloidalCompleteWork.Primitives

/-! The actual sticky-refusal primitive loop, with the exact partial coefficient
sum. Completion identifies its result with the accepted physical primitive. -/
namespace Navier.PoloidalCompleteWork.PrimitiveLoops
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays Primitives
open Navier.Semantics
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout
open Navier.Semantics.FreeSurfacePoloidalTriadStress
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem primitive_prefix_complete (p : AccelerationProfile) :
    primitivePrefix p 15=(60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive p := by
  funext t n
  change primitivePrefix p 15 t n=(60:ℝ)*primitiveCoefficients (p t) n
  rw [primitive_integer_row]
  fin_cases t <;>
    norm_num [primitivePrefix,Finset.sum_range_succ,primitiveTerm,Fin.sum_univ_succ,Fin.succ] <;> ring

theorem primitive_loop_spec (original current : Tensor) (profile : ProfileArray)
    (result : core.result.Result Unit Refusal) (coefficient : Std.Usize)
    (bound : coefficient.val≤15)
    (meaning : ReplyMeaning (fun _ => tensorValue current=tensorValue original+
      primitivePrefix (profileArrayValue profile) coefficient.val) result) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive_loop
      current profile result coefficient ⦃ out => ReplyMeaning (fun _ =>
        tensorValue out.2=tensorValue original+primitivePrefix (profileArrayValue profile) 15) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive_loop
  apply loop.spec_decr_nat
    (measure := fun state : Tensor×(core.result.Result Unit Refusal)×Std.Usize => 15-state.2.2.val)
    (inv := fun state : Tensor×(core.result.Result Unit Refusal)×Std.Usize => state.2.2.val≤15 ∧
      ReplyMeaning (fun _ => tensorValue state.1=tensorValue original+
        primitivePrefix (profileArrayValue profile) state.2.2.val) state.2.1)
    (post := fun out => ReplyMeaning (fun _ => tensorValue out.2=tensorValue original+
      primitivePrefix (profileArrayValue profile) 15) out.1)
    (body := fun state =>
      free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive_loop.body
        profile state.1 state.2.1 state.2.2)
    (x := (current,result,coefficient))
  · intro state invariant
    rcases state with ⟨working,reply,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤15 at inside
    change ReplyMeaning (fun _ => tensorValue working=tensorValue original+
      primitivePrefix (profileArrayValue profile) count.val) reply at current_meaning
    unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive_loop.body
    by_cases within : count.val < 15
    · have admitted : count < 15#usize := by scalar_tac
      obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
        (Usize.add_spec (x:=count) (y:=1#usize) (by scalar_tac))
      have next_count : next.val=count.val+1 := by scalar_tac
      rw [if_pos admitted]
      cases reply with
      | Err error =>
        change (do let next ← count+1#usize
                   ok (ControlFlow.cont (working,(.Err error:core.result.Result Unit Refusal),next))) ⦃ _ ⦄
        rw [advanced,bind_tc_ok]
        simp only [spec_ok,ReplyMeaning]
        exact ⟨⟨by omega,trivial⟩,by omega⟩
      | Ok returned =>
        cases returned
        obtain ⟨⟨inserted,updated⟩,called,insert_meaning⟩ := spec_imp_exists
          (primitive_coefficient_spec working profile count within)
        rw [called,bind_tc_ok]
        change (do let next ← count+1#usize
                   ok (ControlFlow.cont (updated,inserted,next))) ⦃ _ ⦄
        rw [advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        cases inserted with
        | Err error => trivial
        | Ok returned =>
          change tensorValue updated=tensorValue original+
            primitivePrefix (profileArrayValue profile) next.val
          change tensorValue updated=tensorValue working+
            primitiveTerm (profileArrayValue profile) count.val at insert_meaning
          change tensorValue working=tensorValue original+
            primitivePrefix (profileArrayValue profile) count.val at current_meaning
          rw [insert_meaning,current_meaning,next_count,primitive_prefix_step]
          exact add_assoc _ _ _
    · have stopped : ¬count < 15#usize := by scalar_tac
      have at_end : count.val=15 := by omega
      simp only [if_neg stopped,spec_ok]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem add_primitive_spec (self : Tensor) (profile : ProfileArray) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive self profile ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue self+
        (60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive (profileArrayValue profile)) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive
  have checked := primitive_loop_spec self self profile (.Ok ()) 0#usize (by decide)
    (by simp [ReplyMeaning,primitive_prefix_zero])
  simpa only [primitive_prefix_complete] using checked

end
end Navier.PoloidalCompleteWork.PrimitiveLoops
