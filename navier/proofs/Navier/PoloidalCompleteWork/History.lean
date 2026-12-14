import Navier.PoloidalCompleteWork.Rates

/-! Actual affine coefficients and endpoints. The temporal coefficient uses the
original rate once; it is not a rate reevaluated at the endpoint. -/
namespace Navier.PoloidalCompleteWork.History
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

abbrev AffineArray := Array Signed 2#usize
abbrev HistoryArray := Array AffineArray 4#usize

def ComponentMeaning (initial rate : ℤ) (lift durationNum : ℕ)
    (out : AffineArray×Signed) : Prop :=
  (∀ t : Fin 2,Canonical (arrayGet out.1 t) ∧ signedValue (arrayGet out.1 t)=
    if t=0 then initial*(lift:ℤ) else rate*(durationNum:ℤ)) ∧
  Canonical out.2 ∧ signedValue out.2=initial*(lift:ℤ)+rate*(durationNum:ℤ)

theorem component_spec (initial rate : Signed) (lift : Natural)
    (duration : free_surface.complete_work.RawRatio) :
    free_surface.complete_work.poloidal.affine_endpoint initial rate lift duration ⦃ reply =>
      ReplyMeaning (ComponentMeaning (signedValue initial) (signedValue rate)
        (natValue lift) duration.numerator.val) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.affine_endpoint
  rw [←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_spec _ _ .Endpoint) (by intro e; rfl) ?_
  intro constant hc
  dsimp only
  rw [←bind_assoc_eq]
  refine Steps.try_spec _ _ _ _ (Kernel.checked_scale_word_spec _ _ .Endpoint) (by intro e; rfl) ?_
  intro temporal ht
  dsimp only
  have read0 : Array.index_usize (Array.make 2#usize [constant,temporal]) 0#usize=ok constant := rfl
  have read1 : Array.index_usize (Array.make 2#usize [constant,temporal]) 1#usize=ok temporal := rfl
  rw [read0,bind_tc_ok,read1,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (Kernel.add_spec _ _ .Endpoint) (by intro e; rfl) ?_
  intro endpoint he
  simp only [spec_ok,ReplyMeaning,ComponentMeaning]
  refine ⟨?_,he.1,?_⟩
  · intro t
    fin_cases t
    · simpa [arrayGet,Array.make] using hc
    · simpa [arrayGet,Array.make] using ht
  · rw [he.2,hc.2,ht.2]

theorem endpoints_spec (initial rate : Array Signed 4#usize) (common : Natural)
    (duration : free_surface.complete_work.RawRatio) :
    free_surface.complete_work.poloidal.affine_endpoints initial rate common duration ⦃ reply =>
      ReplyMeaning (fun out : HistoryArray×Array Signed 4#usize => ∀ i : Fin 4,
        ComponentMeaning (signedValue (arrayGet initial i)) (signedValue (arrayGet rate i))
          (natValue common*duration.denominator.val*600) duration.numerator.val
          (arrayGet out.1 i,arrayGet out.2 i)) reply ⦄ := by
  have a0 := Input.array_index initial 0#usize (by decide)
  have a1 := Input.array_index initial 1#usize (by decide)
  have a2 := Input.array_index initial 2#usize (by decide)
  have a3 := Input.array_index initial 3#usize (by decide)
  have r0 := Input.array_index rate 0#usize (by decide)
  have r1 := Input.array_index rate 1#usize (by decide)
  have r2 := Input.array_index rate 2#usize (by decide)
  have r3 := Input.array_index rate 3#usize (by decide)
  unfold free_surface.complete_work.poloidal.affine_endpoints
  simp only [a0,a1,a2,a3,r0,r1,r2,r3,bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (Kernel.times_spec _ _ .Endpoint) (by intro e; rfl) ?_
  intro product hp
  refine Steps.try_spec _ _ _ _ (Kernel.times_spec _ _ .Endpoint) (by intro e; rfl) ?_
  intro lift hl
  refine Steps.try_spec _ _ _ _ (component_spec _ _ _ _) (by intro e; rfl) ?_
  intro out0 h0
  refine Steps.try_spec _ _ _ _ (component_spec _ _ _ _) (by intro e; rfl) ?_
  intro out1 h1
  refine Steps.try_spec _ _ _ _ (component_spec _ _ _ _) (by intro e; rfl) ?_
  intro out2 h2
  refine Steps.try_spec _ _ _ _ (component_spec _ _ _ _) (by intro e; rfl) ?_
  intro out3 h3
  have lift_value : natValue lift=natValue common*duration.denominator.val*600 := by
    rw [hl,hp]
    rfl
  rw [lift_value] at h0 h1 h2 h3
  simp only [ReplyMeaning]
  intro i
  fin_cases i
  · simpa [arrayGet,Array.make] using h0
  · simpa [arrayGet,Array.make] using h1
  · simpa [arrayGet,Array.make] using h2
  · simpa [arrayGet,Array.make] using h3

end
end Navier.PoloidalCompleteWork.History
