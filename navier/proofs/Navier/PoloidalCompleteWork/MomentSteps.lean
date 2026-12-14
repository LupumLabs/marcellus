import Navier.PoloidalCompleteWork.MomentIndex
import Navier.PoloidalCompleteWork.TensorArrays

/-! One actual ordered square-product step, with exact integer moment weights.
Every checked refusal remains a typed done result. -/
namespace Navier.PoloidalCompleteWork.MomentSteps
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays MomentIndex
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def StepMeaning (self : Tensor) (sum : Signed) (pair : Std.Usize) (within : pair.val < 441) :
    ControlFlow (Signed×Std.Usize) (core.result.Result Signed Refusal) → Prop
  | .cont (updated,next) => next.val=pair.val+1 ∧ (signedValue updated:ℝ)=
      (signedValue sum:ℝ)+momentTerm (tensorValue self) ⟨pair.val,within⟩
  | .done reply => ReplyMeaning (fun _ => False) reply

theorem lcm_value : free_surface.complete_work.poloidal.MOMENT_LCM.val=21621600 := by
  unfold free_surface.complete_work.poloidal.MOMENT_LCM
  rfl

theorem step_spec (self : Tensor) (sum : Signed) (pair : Std.Usize) (within : pair.val < 441) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment_loop.body self sum pair ⦃
      StepMeaning self sum pair within ⦄ := by
  obtain ⟨first,first_call,first_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=pair) (y:=21#usize) (by decide))
  obtain ⟨second,second_call,second_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=pair) (y:=21#usize) (by decide))
  obtain ⟨ti,ti_call,ti_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=first) (y:=7#usize) (by decide))
  obtain ⟨ri,ri_call,ri_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=first) (y:=7#usize) (by decide))
  obtain ⟨tj,tj_call,tj_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=second) (y:=7#usize) (by decide))
  obtain ⟨rj,rj_call,rj_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=second) (y:=7#usize) (by decide))
  change first.val=pair.val/21 at first_value
  change second.val=pair.val%21 at second_value
  change ti.val=first.val/7 at ti_value
  change ri.val=first.val%7 at ri_value
  change tj.val=second.val/7 at tj_value
  change rj.val=second.val%7 at rj_value
  have ti_bound : ti.val < 3 := by omega
  have ri_bound : ri.val < 7 := by omega
  have tj_bound : tj.val < 3 := by omega
  have rj_bound : rj.val < 7 := by omega
  let positions := orderedPairIndex ⟨pair.val,within⟩
  have ti_fin : (⟨ti.val,ti_bound⟩:Fin 3)=positions.1.1 := by
    apply Fin.ext
    change ti.val=(pair.val/21)/7
    rw [ti_value,first_value]
  have ri_fin : (⟨ri.val,ri_bound⟩:Fin 7)=positions.1.2 := by
    apply Fin.ext
    change ri.val=(pair.val/21)%7
    rw [ri_value,first_value]
  have tj_fin : (⟨tj.val,tj_bound⟩:Fin 3)=positions.2.1 := by
    apply Fin.ext
    change tj.val=(pair.val%21)/7
    rw [tj_value,second_value]
  have rj_fin : (⟨rj.val,rj_bound⟩:Fin 7)=positions.2.2 := by
    apply Fin.ext
    change rj.val=(pair.val%21)%7
    rw [rj_value,second_value]
  obtain ⟨time_sum,time_sum_call,time_sum_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=ti) (y:=tj) (by scalar_tac))
  obtain ⟨time_degree,time_degree_call,time_degree_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=time_sum) (y:=1#usize) (by scalar_tac))
  obtain ⟨depth_sum,depth_sum_call,depth_sum_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=ri) (y:=rj) (by scalar_tac))
  obtain ⟨depth_degree,depth_degree_call,depth_degree_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=depth_sum) (y:=1#usize) (by scalar_tac))
  have product_bound : time_degree.val*depth_degree.val≤65 := by
    exact Nat.mul_le_mul (by scalar_tac : time_degree.val≤5) (by scalar_tac : depth_degree.val≤13)
  have product_positive : 0<time_degree.val*depth_degree.val :=
    Nat.mul_pos (by scalar_tac) (by scalar_tac)
  obtain ⟨degree,degree_call,degree_value⟩ := spec_imp_exists
    (Usize.mul_spec (x:=time_degree) (y:=depth_degree) (by scalar_tac))
  obtain ⟨divisor,cast_call,divisor_value⟩ := spec_imp_exists
    (UScalar.cast_inBounds_spec .U64 degree (by scalar_tac))
  obtain ⟨weight,weight_call,weight_value⟩ := spec_imp_exists
    (U64.div_spec (x:=free_surface.complete_work.poloidal.MOMENT_LCM) (y:=divisor) (by scalar_tac))
  have divisor_matches : divisor.val=momentDivisor positions.1 positions.2 := by
    change divisor.val=(positions.1.1.val+positions.2.1.val+1)*(positions.1.2.val+positions.2.2.val+1)
    rw [divisor_value,degree_value,time_degree_value,depth_degree_value,time_sum_value,depth_sum_value]
    have a := congrArg Fin.val ti_fin
    have b := congrArg Fin.val ri_fin
    have c := congrArg Fin.val tj_fin
    have d := congrArg Fin.val rj_fin
    congr 1 <;> scalar_tac
  have weight_matches : weight.val=momentWeight positions.1 positions.2 := by
    rw [weight_value,lcm_value,divisor_matches]
    rfl
  have admitted : pair < 441#usize := by scalar_tac
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.square_moment_loop.body
  rw [if_pos admitted,first_call,bind_tc_ok,second_call,bind_tc_ok,ti_call,bind_tc_ok,ri_call,bind_tc_ok,
    tj_call,bind_tc_ok,rj_call,bind_tc_ok,
    Input.array_index self.coefficients ti ti_bound,bind_tc_ok,
    Input.array_index (arrayGet self.coefficients ⟨ti.val,ti_bound⟩) ri ri_bound,bind_tc_ok,
    Input.array_index self.coefficients tj tj_bound,bind_tc_ok,
    Input.array_index (arrayGet self.coefficients ⟨tj.val,tj_bound⟩) rj rj_bound,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.multiply_spec _ _ .Moment)
    (by intro error; change True; trivial) ?_
  intro product product_meaning
  have product_value : (signedValue product:ℝ)=
      tensorValue self positions.1.1 positions.1.2*tensorValue self positions.2.1 positions.2.2 := by
    rw [product_meaning.2]
    push_cast
    change tensorValue self ⟨ti.val,ti_bound⟩ ⟨ri.val,ri_bound⟩*
      tensorValue self ⟨tj.val,tj_bound⟩ ⟨rj.val,rj_bound⟩=_
    rw [ti_fin,ri_fin,tj_fin,rj_fin]
  dsimp only
  rw [time_sum_call,bind_tc_ok,time_degree_call,bind_tc_ok,depth_sum_call,bind_tc_ok,
    depth_degree_call,bind_tc_ok,degree_call,bind_tc_ok,cast_call,bind_tc_ok,weight_call,bind_tc_ok]
  rw [←bind_assoc_eq]
  refine branch_spec _ _ _ _ (Kernel.checked_scale_word_spec product weight .Moment)
    (by intro error; change True; trivial) ?_
  intro scaled scaled_meaning
  refine branch_spec _ _ _ _ (Kernel.add_spec sum scaled .Moment)
    (by intro error; change True; trivial) ?_
  intro updated updated_meaning
  dsimp only
  obtain ⟨next,advanced,next_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=pair) (y:=1#usize) (by scalar_tac))
  rw [advanced,bind_tc_ok]
  simp only [spec_ok,StepMeaning]
  refine ⟨by scalar_tac,?_⟩
  rw [updated_meaning.2,scaled_meaning.2]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [product_value,weight_matches]
  rfl

end
end Navier.PoloidalCompleteWork.MomentSteps
