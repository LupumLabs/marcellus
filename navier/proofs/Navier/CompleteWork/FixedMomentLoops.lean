import Navier.CompleteWorkSource.Funs

/-! Finite control-flow refinements of the actual emitted moment loops.
The leaf equations are computational premises and carry no numeric meaning. -/
namespace Navier.CompleteWork.FixedMomentLoops

open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource

set_option autoImplicit false

local notation "S" => free_surface.complete_work.arithmetic.Signed
local notation "Reply" => core.result.Result S free_surface.complete_work.Refusal

private def bounded_body (limit : Std.Usize)
    (leaf : S → Std.Usize → Result Reply) :
    Reply × Std.Usize → Result (ControlFlow (Reply × Std.Usize) Reply) :=
  fun (reply, index) => do
    if index < limit then
      let updated ← match reply with
        | .Ok value => leaf value index
        | .Err _ => ok reply
      let next ← index + 1#usize
      ok (.cont (updated, next))
    else ok (.done reply)

private theorem bounded_loop_eq_of_step
    (limit : Std.Usize) (limit_bound : limit.val ≤ 225)
    (leaf : S → Std.Usize → Result Reply) («prefix» : Nat → Reply)
    (start : Std.Usize) (start_bound : start.val ≤ limit.val)
    (step : ∀ index : Std.Usize, index.val < limit.val →
      (match «prefix» index.val with
       | .Ok value => leaf value index
       | .Err _ => ok («prefix» index.val)) = ok («prefix» (index.val + 1))) :
    loop (bounded_body limit leaf) («prefix» start.val, start) = ok («prefix» limit.val) := by
  have total : loop (bounded_body limit leaf) («prefix» start.val, start)
      ⦃ reply => reply = «prefix» limit.val ⦄ := by
    apply loop.spec_decr_nat
      (measure := fun state => limit.val - state.2.val)
      (inv := fun state => state.2.val ≤ limit.val ∧ state.1 = «prefix» state.2.val)
      (post := fun reply => reply = «prefix» limit.val)
      (body := bounded_body limit leaf)
      (x := («prefix» start.val, start))
    · rintro ⟨reply, index⟩ ⟨bound, same⟩
      dsimp only at bound same ⊢
      dsimp only [bounded_body]
      by_cases inside : index.val < limit.val
      · have admitted : index < limit := by scalar_tac
        have index_bound : index.val < 225 := by omega
        obtain ⟨next, advanced, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val + 1 := by scalar_tac
        have update :
            (match (generalizing := false) reply with
             | .Ok value => leaf value index
             | .Err _ => ok reply) = ok («prefix» (index.val + 1)) := by
          rw [same]
          exact step index inside
        rw (config := { transparency := .default })
          [if_pos admitted, update, bind_tc_ok, advanced, bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next_count]
      · have stopped : ¬index < limit := by scalar_tac
        have at_limit : index.val = limit.val := by omega
        simp only [if_neg stopped, spec_ok]
        exact same.trans (congrArg «prefix» at_limit)
    · exact ⟨start_bound, rfl⟩
  obtain ⟨reply, called, correct⟩ := spec_imp_exists total
  rw [correct] at called
  exact called

theorem square_moment_loop_eq_of_step
    (self : free_surface.complete_work.TensorPolynomial)
    («prefix» : Nat → Reply)
    (start : Std.Usize) (start_bound : start.val ≤ 225)
    (step : ∀ index : Std.Usize, index.val < 225 →
      (match «prefix» index.val with
       | .Ok value => free_surface.complete_work.TensorPolynomial.add_square_pair self value index
       | .Err _ => ok («prefix» index.val)) = ok («prefix» (index.val + 1))) :
    free_surface.complete_work.TensorPolynomial.square_moment_loop self
      («prefix» start.val) start = ok («prefix» 225) := by
  change loop (bounded_body 225#usize
    (fun value index => free_surface.complete_work.TensorPolynomial.add_square_pair self value index))
    («prefix» start.val, start) = ok («prefix» 225)
  exact bounded_loop_eq_of_step 225#usize (by decide)
      (fun value index => free_surface.complete_work.TensorPolynomial.add_square_pair self value index)
      «prefix» start start_bound step

theorem mode_moment_loop_eq_of_step
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (mode : Std.Usize) (rden qden : reference.Register 64#usize)
    (nonlinear : Array (Array S 3#usize) 2#usize)
    («prefix» : Nat → Reply)
    (start : Std.Usize) (start_bound : start.val ≤ 9)
    (step : ∀ index : Std.Usize, index.val < 9 →
      (match «prefix» index.val with
       | .Ok value => free_surface.complete_work.add_component_moment value affine rate
           nonlinear mode index rden qden
       | .Err _ => ok («prefix» index.val)) = ok («prefix» (index.val + 1))) :
    free_surface.complete_work.mode_moment_loop affine rate mode rden qden nonlinear
      («prefix» start.val) start = ok («prefix» 9) := by
  change loop (bounded_body 9#usize
    (fun value index => free_surface.complete_work.add_component_moment value affine rate
      nonlinear mode index rden qden)) («prefix» start.val, start) = ok («prefix» 9)
  exact bounded_loop_eq_of_step 9#usize (by decide)
      (fun value index => free_surface.complete_work.add_component_moment value affine rate
        nonlinear mode index rden qden)
      «prefix» start start_bound step

theorem complete_moment_loop_eq_of_step
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (rden qden : reference.Register 64#usize)
    («prefix» : Nat → Reply)
    (start : Std.Usize) (start_bound : start.val ≤ 6)
    (step : ∀ index : Std.Usize, index.val < 6 →
      (match «prefix» index.val with
       | .Ok value => free_surface.complete_work.add_mode_moment value affine rate index rden qden
       | .Err _ => ok («prefix» index.val)) = ok («prefix» (index.val + 1))) :
    free_surface.complete_work.complete_moment_loop affine rate rden qden
      («prefix» start.val) start = ok («prefix» 6) := by
  change loop (bounded_body 6#usize
    (fun value index => free_surface.complete_work.add_mode_moment value affine rate index rden qden))
    («prefix» start.val, start) = ok («prefix» 6)
  exact bounded_loop_eq_of_step 6#usize (by decide)
      (fun value index => free_surface.complete_work.add_mode_moment value affine rate index rden qden)
      «prefix» start start_bound step

theorem square_moment_sticky_refusal_from_zero
    (self : free_surface.complete_work.TensorPolynomial)
    (error : free_surface.complete_work.Refusal) :
    free_surface.complete_work.TensorPolynomial.square_moment_loop self (.Err error) 0#usize =
      ok (.Err error) := by
  exact square_moment_loop_eq_of_step self (fun _ => .Err error) 0#usize (by decide)
    (by intro index inside; rfl)

theorem mode_moment_sticky_refusal_from_zero
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (mode : Std.Usize) (rden qden : reference.Register 64#usize)
    (nonlinear : Array (Array S 3#usize) 2#usize)
    (error : free_surface.complete_work.Refusal) :
    free_surface.complete_work.mode_moment_loop affine rate mode rden qden nonlinear
      (.Err error) 0#usize = ok (.Err error) := by
  exact mode_moment_loop_eq_of_step affine rate mode rden qden nonlinear
    (fun _ => .Err error) 0#usize (by decide) (by intro index inside; rfl)

theorem complete_moment_sticky_refusal_from_zero
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (rden qden : reference.Register 64#usize)
    (error : free_surface.complete_work.Refusal) :
    free_surface.complete_work.complete_moment_loop affine rate rden qden
      (.Err error) 0#usize = ok (.Err error) := by
  exact complete_moment_loop_eq_of_step affine rate rden qden
    (fun _ => .Err error) 0#usize (by decide) (by intro index inside; rfl)

theorem square_moment_terminal_index
    (self : free_surface.complete_work.TensorPolynomial) (reply : Reply) :
    free_surface.complete_work.TensorPolynomial.square_moment_loop self reply 225#usize =
      ok reply := by
  rw [free_surface.complete_work.TensorPolynomial.square_moment_loop, loop]
  have stopped : ¬(225#usize : Std.Usize) < 225#usize := by scalar_tac
  simp only [free_surface.complete_work.TensorPolynomial.square_moment_loop.body, if_neg stopped]

theorem mode_moment_terminal_index
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (mode : Std.Usize) (rden qden : reference.Register 64#usize)
    (nonlinear : Array (Array S 3#usize) 2#usize) (reply : Reply) :
    free_surface.complete_work.mode_moment_loop affine rate mode rden qden nonlinear
      reply 9#usize = ok reply := by
  rw [free_surface.complete_work.mode_moment_loop, loop]
  have stopped : ¬(9#usize : Std.Usize) < 9#usize := by scalar_tac
  simp only [free_surface.complete_work.mode_moment_loop.body, if_neg stopped]

theorem complete_moment_terminal_index
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (rden qden : reference.Register 64#usize) (reply : Reply) :
    free_surface.complete_work.complete_moment_loop affine rate rden qden reply 6#usize =
      ok reply := by
  rw [free_surface.complete_work.complete_moment_loop, loop]
  have stopped : ¬(6#usize : Std.Usize) < 6#usize := by scalar_tac
  simp only [free_surface.complete_work.complete_moment_loop.body, if_neg stopped]

theorem square_moment_accepting_prefix
    (self : free_surface.complete_work.TensorPolynomial) (values : Nat → S)
    (start : Std.Usize) (start_bound : start.val ≤ 225)
    (step : ∀ index : Std.Usize, index.val < 225 →
      free_surface.complete_work.TensorPolynomial.add_square_pair self (values index.val) index =
        ok (.Ok (values (index.val + 1)))) :
    free_surface.complete_work.TensorPolynomial.square_moment_loop self
      (.Ok (values start.val)) start = ok (.Ok (values 225)) := by
  exact square_moment_loop_eq_of_step self (fun index => .Ok (values index))
    start start_bound step

theorem mode_moment_accepting_prefix
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (mode : Std.Usize) (rden qden : reference.Register 64#usize)
    (nonlinear : Array (Array S 3#usize) 2#usize) (values : Nat → S)
    (start : Std.Usize) (start_bound : start.val ≤ 9)
    (step : ∀ index : Std.Usize, index.val < 9 →
      free_surface.complete_work.add_component_moment (values index.val) affine rate
        nonlinear mode index rden qden = ok (.Ok (values (index.val + 1)))) :
    free_surface.complete_work.mode_moment_loop affine rate mode rden qden nonlinear
      (.Ok (values start.val)) start = ok (.Ok (values 9)) := by
  exact mode_moment_loop_eq_of_step affine rate mode rden qden nonlinear
    (fun index => .Ok (values index)) start start_bound step

theorem complete_moment_accepting_prefix
    (affine : Array (Array S 2#usize) 3#usize) (rate : Array S 3#usize)
    (rden qden : reference.Register 64#usize) (values : Nat → S)
    (start : Std.Usize) (start_bound : start.val ≤ 6)
    (step : ∀ index : Std.Usize, index.val < 6 →
      free_surface.complete_work.add_mode_moment (values index.val) affine rate index rden qden =
        ok (.Ok (values (index.val + 1)))) :
    free_surface.complete_work.complete_moment_loop affine rate rden qden
      (.Ok (values start.val)) start = ok (.Ok (values 6)) := by
  exact complete_moment_loop_eq_of_step affine rate rden qden
    (fun index => .Ok (values index)) start start_bound step

end Navier.CompleteWork.FixedMomentLoops
