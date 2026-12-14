import Navier.CompleteWorkSource.Funs

/-! Finite control-flow refinements for the actual witness loops. Numeric
meaning and capacity are proved at the leaves, never accepted as reports. -/
namespace Navier.CompleteWorkWitness.Loops
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

abbrev Reply (α : Type) := core.result.Result α free_surface.complete_work.Refusal

def boundedBody {α : Type} (limit : Std.Usize)
    (leaf : α → Std.Usize → Result (Reply α)) :
    Reply α×Std.Usize → Result (ControlFlow (Reply α×Std.Usize) (Reply α)) :=
  fun (reply,index) => do
    if index<limit then
      let updated ← match reply with
        | .Ok value => leaf value index
        | .Err _ => ok reply
      let next ← index+1#usize
      ok (.cont (updated,next))
    else ok (.done reply)

theorem bounded_loop_eq_of_step {α : Type} (limit : Std.Usize) (limit_bound : limit.val≤225)
    (leaf : α → Std.Usize → Result (Reply α)) (values : Nat → Reply α)
    (start : Std.Usize) (start_bound : start.val≤limit.val)
    (step : ∀ index : Std.Usize,index.val<limit.val →
      (match values index.val with
       | .Ok value => leaf value index
       | .Err _ => ok (values index.val))=ok (values (index.val+1))) :
    loop (boundedBody limit leaf) (values start.val,start)=ok (values limit.val) := by
  have total : loop (boundedBody limit leaf) (values start.val,start)
      ⦃ reply => reply=values limit.val ⦄ := by
    apply loop.spec_decr_nat
      (measure:=fun state => limit.val-state.2.val)
      (inv:=fun state => state.2.val≤limit.val ∧ state.1=values state.2.val)
      (post:=fun reply => reply=values limit.val)
      (body:=boundedBody limit leaf) (x:=(values start.val,start))
    · rintro ⟨reply,index⟩ ⟨bound,same⟩
      dsimp only at bound same ⊢
      dsimp only [boundedBody]
      by_cases inside : index.val<limit.val
      · have admitted : index<limit := by scalar_tac
        have index_bound : index.val<225 := by omega
        obtain ⟨next,advanced,next_value⟩:=spec_imp_exists
          (Std.Usize.add_spec (x:=index) (y:=1#usize) (by scalar_tac))
        have next_count : next.val=index.val+1 := by scalar_tac
        have update :
            (match (generalizing:=false) reply with
             | .Ok value => leaf value index
             | .Err _ => ok reply)=ok (values (index.val+1)) := by
          rw [same]
          exact step index inside
        rw (config:={transparency:=.default}) [if_pos admitted,update,bind_tc_ok,advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [next_count]
      · have stopped : ¬index<limit := by scalar_tac
        have at_limit : index.val=limit.val := by omega
        simp only [if_neg stopped,spec_ok]
        exact same.trans (congrArg values at_limit)
    · exact ⟨start_bound,rfl⟩
  obtain ⟨reply,called,correct⟩:=spec_imp_exists total
  rw [correct] at called
  exact called

theorem bilinear_body_eq (left right : free_surface.complete_work.TensorPolynomial) :
    (fun (reply,index) => free_surface.complete_work.paired_witness.bilinear_moment_loop.body
      left right reply index)=
      boundedBody 225#usize (fun value index =>
        free_surface.complete_work.paired_witness.add_bilinear_pair value left right index) := by
  funext state
  rcases state with ⟨reply,index⟩
  dsimp only [free_surface.complete_work.paired_witness.bilinear_moment_loop.body,boundedBody]
  cases reply <;> rfl

theorem bilinear_accepting_prefix
    (left right : free_surface.complete_work.TensorPolynomial)
    (values : Nat → free_surface.complete_work.arithmetic.Signed)
    (start : Std.Usize) (start_bound : start.val≤225)
    (step : ∀ index : Std.Usize,index.val<225 →
      free_surface.complete_work.paired_witness.add_bilinear_pair (values index.val) left right index=
        ok (.Ok (values (index.val+1)))) :
    free_surface.complete_work.paired_witness.bilinear_moment_loop left right
      (.Ok (values start.val)) start=ok (.Ok (values 225)) := by
  rw [free_surface.complete_work.paired_witness.bilinear_moment_loop,bilinear_body_eq]
  change loop (boundedBody 225#usize
    (fun value index => free_surface.complete_work.paired_witness.add_bilinear_pair value left right index))
      (.Ok (values start.val),start)=ok (.Ok (values 225))
  exact bounded_loop_eq_of_step 225#usize (by decide)
    (fun value index => free_surface.complete_work.paired_witness.add_bilinear_pair value left right index)
    (fun n => .Ok (values n)) start start_bound step

theorem bilinear_sticky_refusal (left right : free_surface.complete_work.TensorPolynomial)
    (error : free_surface.complete_work.Refusal) :
    free_surface.complete_work.paired_witness.bilinear_moment_loop left right (.Err error) 0#usize=
      ok (.Err error) := by
  rw [free_surface.complete_work.paired_witness.bilinear_moment_loop,bilinear_body_eq]
  change loop (boundedBody 225#usize
    (fun value index => free_surface.complete_work.paired_witness.add_bilinear_pair value left right index))
      (.Err error,0#usize)=ok (.Err error)
  exact bounded_loop_eq_of_step 225#usize (by decide) _ (fun _ => .Err error) 0#usize
    (by decide) (by intro index inside; rfl)

end Navier.CompleteWorkWitness.Loops
