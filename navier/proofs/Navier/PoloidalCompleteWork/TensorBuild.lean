import Navier.PoloidalCompleteWork.Viscous
import Navier.PoloidalCompleteWork.PrimitiveLoops
import Navier.PoloidalCompleteWork.DoublePrimitives

/-! Complete captured ordered tensor entry, with the actual viscous term and
all acceleration primitives. The profile premise is discharged by Profiles.new. -/
namespace Navier.PoloidalCompleteWork.TensorBuild
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays
open Navier.Semantics
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorCoefficients
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem index_two (word : Std.Usize) (within : word.val < 3) :
    (⟨word.val,within⟩:Fin 3)=2 ↔ word=2#usize := by
  constructor
  · intro same
    apply UScalar.eq_of_val_eq
    have value := congrArg Fin.val same
    simpa using value
  · intro same
    apply Fin.ext
    have value := congrArg UScalar.val same
    simpa using value

theorem component_spec (a : History.HistoryArray) (rate : Array Signed 4#usize)
    (acceleration : Profiles) (mode i j : Std.Usize) (scales : Scales) (R Q : ℕ)
    (hm : mode.val < 7) (hi : i.val < 3) (hj : j.val < 3)
    (scale_meaning : ScalesMeaning R Q scales)
    (acceleration_meaning : profilesValue acceleration=
      fun c => accelerationProfile R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ c) :
    free_surface.complete_work.poloidal.tensor.tensor_component a acceleration mode i j scales ⦃ reply =>
      ReplyMeaning (fun out => tensorValue out=
        tensorComponent R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩) reply ⦄ := by
  have mode_guard : ¬mode≥7#usize := by scalar_tac
  have i_guard : ¬i≥3#usize := by scalar_tac
  have j_guard : ¬j≥3#usize := by scalar_tac
  have profile_value (component : Std.Usize) (within : component.val < 3) :
      profileArrayValue (arrayGet acceleration.coefficients ⟨component.val,within⟩)=
        accelerationProfile R Q (historyValue a) (rateValue rate) ⟨mode.val,hm⟩ ⟨component.val,within⟩ := by
    change profilesValue acceleration ⟨component.val,within⟩=_
    exact congrFun acceleration_meaning ⟨component.val,within⟩
  have primitive_case (current : Tensor) (component : Std.Usize) (within : component.val < 3)
      (identity : tensorComponent R Q (historyValue a) (rateValue rate)
          ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩=
        tensorValue current+(60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive
          (profileArrayValue (arrayGet acceleration.coefficients ⟨component.val,within⟩))) :
      (do
        let row ← Array.index_usize acceleration.coefficients component
        let (reply,updated) ← free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive current row
        let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
        match branch with
        | .Continue _ => ok (.Ok updated : core.result.Result Tensor Refusal)
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Tensor (core.convert.FromSame Refusal) residual) ⦃ reply =>
        ReplyMeaning (fun out => tensorValue out=tensorComponent R Q (historyValue a) (rateValue rate)
          ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩) reply ⦄ := by
    rw [Input.array_index acceleration.coefficients component within,bind_tc_ok]
    refine mut_spec _ _ (fun state => tensorValue state=tensorValue current+
      (60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive
        (profileArrayValue (arrayGet acceleration.coefficients ⟨component.val,within⟩))) _
      (PrimitiveLoops.add_primitive_spec _ _) (by intro error state; change True; trivial) ?_
    intro updated meaning
    change tensorValue updated=_
    exact meaning.trans identity.symm
  unfold free_surface.complete_work.poloidal.tensor.tensor_component
  rw [if_neg mode_guard,if_neg i_guard,if_neg j_guard,tensor_zero_call,bind_tc_ok]
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue tensorZero+
    (natValue scales.viscous:ℝ) • viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩) _
    (Viscous.add_viscous_spec _ _ _ _ _ _ hm hi hj)
    (by intro error state; change True; trivial) ?_
  intro viscous viscous_result
  dsimp only
  have viscous_meaning : tensorValue viscous=(120*(R:ℝ)*Q) •
      viscousPolynomial (historyValue a) ⟨mode.val,hm⟩ ⟨i.val,hi⟩ ⟨j.val,hj⟩ := by
    rw [viscous_result,tensor_zero_value,zero_add,scale_meaning.viscous]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
  by_cases vertical_i : i=2#usize
  · rw [if_pos vertical_i]
    have vertical_i_fin := (index_two i hi).mpr vertical_i
    by_cases vertical_j : j=2#usize
    · rw [if_pos vertical_j,Input.array_index acceleration.coefficients 2#usize (by decide),bind_tc_ok]
      have vertical_j_fin := (index_two j hj).mpr vertical_j
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue viscous+
        (60:ℝ) • FreeSurfacePoloidalTriadTensorPolynomial.primitive
          (profileArrayValue (arrayGet acceleration.coefficients ⟨(2#usize).val,by decide⟩))) _
        (PrimitiveLoops.add_primitive_spec _ _) (by intro error state; change True; trivial) ?_
      intro first first_meaning
      dsimp only
      rw [Input.array_index acceleration.coefficients 0#usize (by decide),bind_tc_ok,
        Input.array_index free_surface.complete_work.poloidal.WAVES mode hm,bind_tc_ok,
        Input.array_index (arrayGet free_surface.complete_work.poloidal.WAVES ⟨mode.val,hm⟩) 0#usize (by decide),bind_tc_ok]
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue first+
        (60*((arrayGet (arrayGet free_surface.complete_work.poloidal.WAVES ⟨mode.val,hm⟩)
          ⟨(0#usize).val,by decide⟩).val:ℝ)) •
          FreeSurfacePoloidalTriadTensorPolynomial.doublePrimitive
            (profileArrayValue (arrayGet acceleration.coefficients ⟨(0#usize).val,by decide⟩))) _
        (DoublePrimitives.add_double_primitive_spec _ _ _) (by intro error state; change True; trivial) ?_
      intro second second_meaning
      dsimp only
      rw [Input.array_index acceleration.coefficients 1#usize (by decide),bind_tc_ok,
        Input.array_index (arrayGet free_surface.complete_work.poloidal.WAVES ⟨mode.val,hm⟩) 1#usize (by decide),bind_tc_ok]
      refine mut_spec _ _ (fun state => tensorValue state=tensorValue second+
        (60*((arrayGet (arrayGet free_surface.complete_work.poloidal.WAVES ⟨mode.val,hm⟩)
          ⟨(1#usize).val,by decide⟩).val:ℝ)) •
          FreeSurfacePoloidalTriadTensorPolynomial.doublePrimitive
            (profileArrayValue (arrayGet acceleration.coefficients ⟨(1#usize).val,by decide⟩))) _
        (DoublePrimitives.add_double_primitive_spec _ _ _) (by intro error state; change True; trivial) ?_
      intro third third_meaning
      change tensorValue third=_
      rw [third_meaning,second_meaning,first_meaning,viscous_meaning,
        profile_value 2#usize (by decide),profile_value 0#usize (by decide),profile_value 1#usize (by decide),
        Getters.generated_wavevectors_physical,Getters.generated_wavevectors_physical]
      have zero_two : (⟨(0#usize).val,by decide⟩:Fin 2)=0 := by apply Fin.ext; norm_num
      have one_two : (⟨(1#usize).val,by decide⟩:Fin 2)=1 := by apply Fin.ext; norm_num
      have zero_three : (⟨(0#usize).val,by decide⟩:Fin 3)=0 := by apply Fin.ext; norm_num
      have one_three : (⟨(1#usize).val,by decide⟩:Fin 3)=1 := by apply Fin.ext; norm_num
      have two_three : (⟨(2#usize).val,by decide⟩:Fin 3)=2 := by apply Fin.ext; norm_num
      simp only [zero_two,one_two,zero_three,one_three,two_three,tensorComponent,auxiliaryPolynomial,
        vertical_i_fin,vertical_j_fin,↓reduceIte,and_self]
      simp only [add_assoc]
    · have not_horizontal_i : ¬i < 2#usize := by scalar_tac
      simp only [if_pos vertical_i,if_neg vertical_j,if_neg not_horizontal_i,bind_tc_ok]
      apply primitive_case viscous j hj
      rw [viscous_meaning,profile_value j hj]
      have not_vertical_j_fin : (⟨j.val,hj⟩:Fin 3)≠2 := fun h => vertical_j ((index_two j hj).mp h)
      simp [tensorComponent,auxiliaryPolynomial,vertical_i_fin,not_vertical_j_fin]
  · have not_vertical_i_fin : (⟨i.val,hi⟩:Fin 3)≠2 := fun h => vertical_i ((index_two i hi).mp h)
    simp only [if_neg vertical_i]
    by_cases vertical_j : j=2#usize
    · have horizontal_i : i < 2#usize := by scalar_tac
      simp only [if_pos vertical_j,if_pos horizontal_i,bind_tc_ok]
      apply primitive_case viscous i hi
      rw [viscous_meaning,profile_value i hi]
      have vertical_j_fin := (index_two j hj).mpr vertical_j
      simp [tensorComponent,auxiliaryPolynomial,not_vertical_i_fin,vertical_j_fin]
    · simp only [if_neg vertical_j,spec_ok,ReplyMeaning]
      have not_vertical_j_fin : (⟨j.val,hj⟩:Fin 3)≠2 := fun h => vertical_j ((index_two j hj).mp h)
      rw [viscous_meaning]
      simp [tensorComponent,auxiliaryPolynomial,not_vertical_i_fin,not_vertical_j_fin]

end
end Navier.PoloidalCompleteWork.TensorBuild
