import Navier.PoloidalCompleteWork.Clock

/-! Actual four-entry validation and array access. No raw input is replaced
by a reduced ratio and no arithmetic success is treated as validation. -/
namespace Navier.PoloidalCompleteWork.Input
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning Control
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

theorem array_index {α : Type} {n : Std.Usize} (a : Array α n)
    (index : Std.Usize) (inside : index.val<n.val) :
    Array.index_usize a index=ok (arrayGet a ⟨index.val,inside⟩) := by
  obtain ⟨out,called,correct⟩ := spec_imp_exists
    (Array.index_usize_spec a index (by simpa using inside))
  have same : out=arrayGet a ⟨index.val,inside⟩ := by
    simpa only [arrayGet,List.get_eq_getElem] using correct
  simpa only [same] using called

theorem word_positive (word : Std.U64) (nonzero : word≠0#u64) : 0<word.val := by
  apply Nat.pos_of_ne_zero
  intro zero
  apply nonzero
  exact UScalar.eq_of_val_eq zero

theorem validate_initial_spec (input : Meaning.Input) :
    free_surface.complete_work.poloidal.validate_initial input ⦃ reply =>
      ReplyMeaning (fun _ => ∀ i : Fin 4,0<(initialWords input i).denominator.val) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.validate_initial
    free_surface.complete_work.poloidal.validate_initial_loop
  apply loop.spec_decr_nat
    (measure := fun index : Std.Usize => 4-index.val)
    (inv := fun index : Std.Usize => index.val≤4 ∧
      ∀ i : Fin 4,i.val < index.val → 0<(initialWords input i).denominator.val)
    (post := fun reply => ReplyMeaning (fun _ => ∀ i : Fin 4,
      0<(initialWords input i).denominator.val) reply)
    (body := free_surface.complete_work.poloidal.validate_initial_loop.body input)
    (x := 0#usize)
  · intro index invariant
    rcases invariant with ⟨bound,before⟩
    unfold free_surface.complete_work.poloidal.validate_initial_loop.body
    by_cases inside : index.val<4
    · have admitted : index<4#usize := by scalar_tac
      have read := array_index input.initial index inside
      change Array.index_usize input.initial index=
        ok (initialWords input ⟨index.val,inside⟩) at read
      rw [if_pos admitted,read,bind_tc_ok]
      by_cases zero : (initialWords input ⟨index.val,inside⟩).denominator=0#u64
      · simp only [if_pos zero,spec_ok,ReplyMeaning]
      · obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x:=index) (y:=1#usize) (by scalar_tac))
        have next_count : next.val=index.val+1 := by scalar_tac
        rw [if_neg zero,advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro i seen
        by_cases earlier : i.val < index.val
        · exact before i earlier
        · have same : i=⟨index.val,inside⟩ := by
            apply Fin.ext
            change i.val=index.val
            omega
          rw [same]
          exact word_positive _ zero
    · have stopped : ¬index<4#usize := by scalar_tac
      have at_limit : index.val=4 := by omega
      simp only [if_neg stopped,spec_ok,ReplyMeaning]
      exact fun i => before i (by omega)
  · refine ⟨by decide,?_⟩
    intro i impossible
    norm_num at impossible

theorem validate_initial_success (input : Meaning.Input)
    (actual : free_surface.complete_work.poloidal.validate_initial input=ok (.Ok ())) :
    ∀ i : Fin 4,0<(initialWords input i).denominator.val := by
  have sound := validate_initial_spec input
  rw [actual,spec_ok] at sound
  exact sound

end
end Navier.PoloidalCompleteWork.Input
