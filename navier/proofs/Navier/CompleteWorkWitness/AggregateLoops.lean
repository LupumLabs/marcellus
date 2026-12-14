import Navier.CompleteWorkWitness.Loops

/-! The two outer witness loops retain the exact emitted first-refusal behavior.
No moment or capacity premise is inferred from a reported endpoint. -/
namespace Navier.CompleteWorkWitness.AggregateLoops
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource Loops
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

abbrev AffineArray := Array (Array free_surface.complete_work.arithmetic.Signed 2#usize) 3#usize
abbrev RateArray := Array free_surface.complete_work.arithmetic.Signed 3#usize
abbrev NonlinearArray := Array (Array free_surface.complete_work.arithmetic.Signed 3#usize) 2#usize
abbrev Test := free_surface.complete_work.paired_witness.LowerTestQ48
abbrev Moments := free_surface.complete_work.paired_witness.WitnessMoments
abbrev Natural := reference.Register 64#usize

theorem mode_body_eq (affine : AffineArray) (rate : RateArray) (test : Test)
    (mode : Std.Usize) (rden qden : Natural) (nonlinear : NonlinearArray) :
    (fun (reply,index) => free_surface.complete_work.paired_witness.mode_moments_loop.body
      affine rate test mode rden qden nonlinear reply index)=
      boundedBody 9#usize (fun value index =>
        free_surface.complete_work.paired_witness.component_moments
          value affine rate nonlinear test mode index rden qden) := by
  funext state
  rcases state with ⟨reply,index⟩
  dsimp only [free_surface.complete_work.paired_witness.mode_moments_loop.body,boundedBody]
  cases reply <;> rfl

theorem mode_accepting_prefix (affine : AffineArray) (rate : RateArray) (test : Test)
    (mode : Std.Usize) (rden qden : Natural) (nonlinear : NonlinearArray)
    (values : Nat → Moments) (start : Std.Usize) (start_bound : start.val≤9)
    (step : ∀ index : Std.Usize,index.val<9 →
      free_surface.complete_work.paired_witness.component_moments
        (values index.val) affine rate nonlinear test mode index rden qden=
        ok (.Ok (values (index.val+1)))) :
    free_surface.complete_work.paired_witness.mode_moments_loop affine rate test mode rden qden
      nonlinear (.Ok (values start.val)) start=ok (.Ok (values 9)) := by
  rw [free_surface.complete_work.paired_witness.mode_moments_loop,mode_body_eq]
  exact bounded_loop_eq_of_step 9#usize (by decide) _
    (fun n => .Ok (values n)) start start_bound step

theorem all_body_eq (affine : AffineArray) (rate : RateArray) (test : Test) (rden qden : Natural) :
    (fun (reply,index) => free_surface.complete_work.paired_witness.all_moments_loop.body
      affine rate test rden qden reply index)=
      boundedBody 6#usize (fun value index =>
        free_surface.complete_work.paired_witness.mode_moments value affine rate test index rden qden) := by
  funext state
  rcases state with ⟨reply,index⟩
  dsimp only [free_surface.complete_work.paired_witness.all_moments_loop.body,boundedBody]
  cases reply <;> rfl

theorem all_accepting_prefix (affine : AffineArray) (rate : RateArray) (test : Test)
    (rden qden : Natural) (values : Nat → Moments) (start : Std.Usize) (start_bound : start.val≤6)
    (step : ∀ index : Std.Usize,index.val<6 →
      free_surface.complete_work.paired_witness.mode_moments
        (values index.val) affine rate test index rden qden=ok (.Ok (values (index.val+1)))) :
    free_surface.complete_work.paired_witness.all_moments_loop affine rate test rden qden
      (.Ok (values start.val)) start=ok (.Ok (values 6)) := by
  rw [free_surface.complete_work.paired_witness.all_moments_loop,all_body_eq]
  exact bounded_loop_eq_of_step 6#usize (by decide) _
    (fun n => .Ok (values n)) start start_bound step

theorem all_sticky_refusal (affine : AffineArray) (rate : RateArray) (test : Test)
    (rden qden : Natural) (error : free_surface.complete_work.Refusal) :
    free_surface.complete_work.paired_witness.all_moments_loop affine rate test rden qden
      (.Err error) 0#usize=ok (.Err error) := by
  rw [free_surface.complete_work.paired_witness.all_moments_loop,all_body_eq]
  exact bounded_loop_eq_of_step 6#usize (by decide) _ (fun _ => .Err error) 0#usize
    (by decide) (by intro index inside; rfl)

end Navier.CompleteWorkWitness.AggregateLoops
