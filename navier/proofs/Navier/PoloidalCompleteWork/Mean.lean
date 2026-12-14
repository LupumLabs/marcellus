import Navier.PoloidalCompleteWork.PolynomialUpdates
import Navier.PoloidalCompleteWork.ViscousTable

/-! The retained raw vertical mean, including the depth-six coefficient and
all three quadratic time coefficients. -/
namespace Navier.PoloidalCompleteWork.Mean
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays PolynomialUpdates
open Navier.Semantics
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def meanPolynomial (q : Quadratic) : Polynomial :=
  monomial ((-60:ℝ) • q) 4+monomial ((120:ℝ) • q) 5+monomial ((-60:ℝ) • q) 6

theorem mean_polynomial_physical (R : ℝ) (U : AffineNumerators) :
    meanPolynomial (scaledProduct R U 3 3)=meanComponent R U := by
  simp only [meanPolynomial,meanComponent,scaledProduct,smul_smul]

theorem mean_row (q : Quadratic) (time : Std.Usize) (within : time.val < 3) :
    ViscousTable.row time (fun n => meanPolynomial q ⟨time.val,within⟩ n)=
      coordinate time 4#usize (q ⟨time.val,within⟩*(-60))+
      coordinate time 5#usize (q ⟨time.val,within⟩*120)+
      coordinate time 6#usize (q ⟨time.val,within⟩*(-60)) := by
  funext t n
  norm_num [ViscousTable.row,coordinate,meanPolynomial,monomial,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Fin.ext_iff,-Fin.val_eq_zero_iff]
  split_ifs <;> first | omega | ring

theorem mean_time_spec (self : Tensor) (dd : Array Signed 3#usize) (time : Std.Usize)
    (within : time.val < 3) :
    free_surface.complete_work.poloidal.tensor.add_mean_time self dd time ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue self+
        ViscousTable.row time (fun n => meanPolynomial (quadraticValue dd) ⟨time.val,within⟩ n)) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.add_mean_time
  rw [Input.array_index dd time within,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ (-60)#i64 (by scalar_tac) .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled4 scaled4_meaning
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue self+
    coordinate time 4#usize (signedValue scaled4:ℝ)) _
    (insert_spec _ _ _ _ within (by decide)) (by intro error state; change True; trivial) ?_
  intro first first_meaning
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ 120#i64 (by scalar_tac) .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled5 scaled5_meaning
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue first+
    coordinate time 5#usize (signedValue scaled5:ℝ)) _
    (insert_spec _ _ _ _ within (by decide)) (by intro error state; change True; trivial) ?_
  intro second second_meaning
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ (-60)#i64 (by scalar_tac) .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled6 scaled6_meaning
  apply spec_mono (insert_spec second time 6#usize scaled6 within (by decide))
  intro out meaning
  rcases out with ⟨reply,current⟩
  cases reply with
  | Err error => trivial
  | Ok returned =>
    change tensorValue current=tensorValue second+coordinate time 6#usize (signedValue scaled6:ℝ) at meaning
    have scalar4 : (signedValue scaled4:ℝ)=quadraticValue dd ⟨time.val,within⟩*(-60) := by
      rw [scaled4_meaning.2]
      push_cast
      norm_num [quadraticValue]
    have scalar5 : (signedValue scaled5:ℝ)=quadraticValue dd ⟨time.val,within⟩*120 := by
      rw [scaled5_meaning.2]
      push_cast
      norm_num [quadraticValue]
    have scalar6 : (signedValue scaled6:ℝ)=quadraticValue dd ⟨time.val,within⟩*(-60) := by
      rw [scaled6_meaning.2]
      push_cast
      norm_num [quadraticValue]
    change tensorValue current=tensorValue self+_
    rw [meaning,second_meaning,first_meaning,mean_row (quadraticValue dd) time within,scalar4,scalar5,scalar6]
    simp only [add_assoc]

def meanPrefix (q : Quadratic) (count : ℕ) : Polynomial :=
  ViscousTable.viscousPrefix (meanPolynomial q) 1 count

theorem mean_prefix_zero (q : Quadratic) : meanPrefix q 0=0 := by
  exact ViscousTable.prefix_zero _ _
theorem mean_prefix_step (q : Quadratic) (time : Std.Usize) (within : time.val < 3) :
    meanPrefix q (time.val+1)=meanPrefix q time.val+
      ViscousTable.row time (fun n => meanPolynomial q ⟨time.val,within⟩ n) := by
  simpa only [meanPrefix,one_mul] using ViscousTable.prefix_step (meanPolynomial q) 1 time within
theorem mean_prefix_complete (q : Quadratic) : meanPrefix q 3=meanPolynomial q := by
  funext t n
  simp [meanPrefix,ViscousTable.viscousPrefix,t.isLt]

theorem mean_loop_spec (original current : Tensor) (dd : Array Signed 3#usize)
    (result : core.result.Result Unit Refusal) (time : Std.Usize) (bound : time.val≤3)
    (meaning : ReplyMeaning (fun _ => tensorValue current=tensorValue original+
      meanPrefix (quadraticValue dd) time.val) result) :
    free_surface.complete_work.poloidal.tensor.mean_component_loop dd current result time ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.1=tensorValue original+
        meanPrefix (quadraticValue dd) 3) out.2 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.mean_component_loop
  apply loop.spec_decr_nat
    (measure := fun state : Tensor×(core.result.Result Unit Refusal)×Std.Usize => 3-state.2.2.val)
    (inv := fun state : Tensor×(core.result.Result Unit Refusal)×Std.Usize => state.2.2.val≤3 ∧
      ReplyMeaning (fun _ => tensorValue state.1=tensorValue original+
        meanPrefix (quadraticValue dd) state.2.2.val) state.2.1)
    (post := fun out => ReplyMeaning (fun _ => tensorValue out.1=tensorValue original+
      meanPrefix (quadraticValue dd) 3) out.2)
    (body := fun state => free_surface.complete_work.poloidal.tensor.mean_component_loop.body
      dd state.1 state.2.1 state.2.2)
    (x := (current,result,time))
  · intro state invariant
    rcases state with ⟨working,reply,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤3 at inside
    change ReplyMeaning (fun _ => tensorValue working=tensorValue original+
      meanPrefix (quadraticValue dd) count.val) reply at current_meaning
    unfold free_surface.complete_work.poloidal.tensor.mean_component_loop.body
    by_cases within : count.val < 3
    · have admitted : count < 3#usize := by scalar_tac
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
          (mean_time_spec working dd count within)
        rw [called,bind_tc_ok]
        change (do let next ← count+1#usize
                   ok (ControlFlow.cont (updated,inserted,next))) ⦃ _ ⦄
        rw [advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        cases inserted with
        | Err error => trivial
        | Ok returned =>
          change tensorValue updated=tensorValue original+meanPrefix (quadraticValue dd) next.val
          change tensorValue updated=tensorValue working+
            ViscousTable.row count (fun n => meanPolynomial (quadraticValue dd) ⟨count.val,within⟩ n) at insert_meaning
          change tensorValue working=tensorValue original+meanPrefix (quadraticValue dd) count.val at current_meaning
          rw [insert_meaning,current_meaning,next_count,mean_prefix_step _ count within]
          exact add_assoc _ _ _
    · have stopped : ¬count < 3#usize := by scalar_tac
      have at_end : count.val=3 := by omega
      simp only [if_neg stopped,spec_ok]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem component_spec (a : History.HistoryArray) (scales : Scales) (R : ℕ)
    (nonlinear_meaning : natValue scales.nonlinear=R) :
    free_surface.complete_work.poloidal.tensor.mean_component a scales ⦃ reply =>
      ReplyMeaning (fun out => tensorValue out=meanComponent R (historyValue a)) reply ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.mean_component
  rw [Input.array_index a 3#usize (by decide),bind_tc_ok]
  refine Steps.try_spec _ _ _ _ (scaled_product_spec _ _ scales) (by intro error; rfl) ?_
  intro dd dd_meaning
  dsimp only
  rw [tensor_zero_call,bind_tc_ok]
  obtain ⟨⟨out,reply⟩,called,meaning⟩ := spec_imp_exists
    (mean_loop_spec tensorZero tensorZero dd (.Ok ()) 0#usize (by decide)
      (by simp [ReplyMeaning,mean_prefix_zero]))
  rw [called,bind_tc_ok]
  cases reply with
  | Err error =>
    change True
    trivial
  | Ok returned =>
    cases returned
    change tensorValue out=meanComponent R (historyValue a)
    change tensorValue out=tensorValue tensorZero+meanPrefix (quadraticValue dd) 3 at meaning
    rw [tensor_zero_value,zero_add,mean_prefix_complete] at meaning
    rw [meaning,dd_meaning,nonlinear_meaning]
    simpa [scaledProduct,historyValue,affineValue,arrayGet,Pi.smul_def,smul_eq_mul] using
      mean_polynomial_physical (R:ℝ) (historyValue a)

end
end Navier.PoloidalCompleteWork.Mean
