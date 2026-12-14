import Navier.PoloidalCompleteWork.ViscousSteps

/-! Complete captured viscous loop. The time prefix retains both affine rows,
and completion gives the entire ordered-entry viscous polynomial. -/
namespace Navier.PoloidalCompleteWork.Viscous
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays ViscousSteps
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem loop_spec (original current : Tensor) (a : History.HistoryArray)
    (mode i j : Std.Usize) (scales : Scales) (time : Std.Usize)
    (hm : mode.val < 7) (hi : i.val < 3) (hj : j.val < 3) (bound : time.val≤2)
    (meaning : tensorValue current=tensorValue original+
      ViscousTable.viscousPrefix (viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩)
        (natValue scales.viscous:ℝ) time.val) :
    free_surface.complete_work.poloidal.tensor.add_viscous_loop current a mode i j scales time ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue original+
        ViscousTable.viscousPrefix (viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩)
          (natValue scales.viscous:ℝ) 2) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.add_viscous_loop
  apply loop.spec_decr_nat
    (measure := fun state : Tensor×Std.Usize => 2-state.2.val)
    (inv := fun state : Tensor×Std.Usize => state.2.val≤2 ∧
      tensorValue state.1=tensorValue original+
        ViscousTable.viscousPrefix (viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩)
          (natValue scales.viscous:ℝ) state.2.val)
    (post := fun out => ReplyMeaning (fun _ => tensorValue out.2=tensorValue original+
      ViscousTable.viscousPrefix (viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩)
        (natValue scales.viscous:ℝ) 2) out.1)
    (body := fun state => free_surface.complete_work.poloidal.tensor.add_viscous_loop.body
      a mode i j scales state.1 state.2)
    (x := (current,time))
  · intro state invariant
    rcases state with ⟨working,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤2 at inside
    change tensorValue working=tensorValue original+
      ViscousTable.viscousPrefix (viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩)
        (natValue scales.viscous:ℝ) count.val at current_meaning
    by_cases within : count.val < 2
    · apply spec_mono (step_spec a mode i j scales working count hm hi hj within)
      intro outcome step_meaning
      cases outcome with
      | cont next_state =>
        rcases next_state with ⟨updated,next⟩
        change next.val=count.val+1 ∧ tensorValue updated=tensorValue working+
          ViscousTable.row count (fun n => (natValue scales.viscous:ℝ)*
            viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩ ⟨count.val,by omega⟩ n)
          at step_meaning
        change (next.val≤2 ∧ tensorValue updated=tensorValue original+
          ViscousTable.viscousPrefix (viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩)
            (natValue scales.viscous:ℝ) next.val) ∧ 2-next.val < 2-count.val
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [step_meaning.2,current_meaning,step_meaning.1,
          ViscousTable.prefix_step _ _ count (by omega)]
        exact add_assoc _ _ _
      | done out =>
        rcases out with ⟨reply,updated⟩
        cases reply with
        | Err error => trivial
        | Ok returned => exact False.elim step_meaning
    · have stopped : ¬count < 2#usize := by scalar_tac
      have at_end : count.val=2 := by omega
      unfold free_surface.complete_work.poloidal.tensor.add_viscous_loop.body
      rw [if_neg stopped]
      simp only [spec_ok,ReplyMeaning]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem add_viscous_spec (self : Tensor) (a : History.HistoryArray) (mode i j : Std.Usize)
    (scales : Scales) (hm : mode.val < 7) (hi : i.val < 3) (hj : j.val < 3) :
    free_surface.complete_work.poloidal.tensor.add_viscous self a mode i j scales ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue self+
        (natValue scales.viscous:ℝ) • viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.add_viscous
  have complete := loop_spec self self a mode i j scales 0#usize hm hi hj (by decide)
    (by simp [ViscousTable.prefix_zero])
  simpa only [ViscousTable.prefix_complete] using complete

end
end Navier.PoloidalCompleteWork.Viscous
