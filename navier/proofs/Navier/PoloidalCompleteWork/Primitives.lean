import Navier.PoloidalCompleteWork.PolynomialUpdates

/-! Captured top-zero primitive insertion and its bounded fifteen-step loop.
Only accepting returns carry coefficient equalities; checked refusals persist. -/
namespace Navier.PoloidalCompleteWork.Primitives
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays PolynomialUpdates
open Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial
open Navier.Semantics.FreeSurfacePoloidalTriadTensorLayout
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def primitiveTerm (p : AccelerationProfile) (k : ℕ) : Polynomial :=
  if within : k < 15 then
    fun t n => if t.val=k/5 then p t ⟨k%5,by omega⟩*
      (primitiveInsertion ⟨k%5,by omega⟩ n:ℝ) else 0
  else 0

def primitivePrefix (p : AccelerationProfile) (count : ℕ) : Polynomial :=
  ∑ k ∈ Finset.range count,primitiveTerm p k

theorem primitive_prefix_zero (p : AccelerationProfile) : primitivePrefix p 0=0 := by
  simp [primitivePrefix]
theorem primitive_prefix_step (p : AccelerationProfile) (count : ℕ) :
    primitivePrefix p (count+1)=primitivePrefix p count+primitiveTerm p count := by
  exact Finset.sum_range_succ _ _

private theorem primitive_weight (n : Fin 5) :
    Int.tdiv 60 ((n.val:ℤ)+1)=((60/(n.val+1):ℕ):ℤ) ∧
      0≤Int.tdiv 60 ((n.val:ℤ)+1) ∧ Int.tdiv 60 ((n.val:ℤ)+1)≤60 := by
  fin_cases n <;> norm_num [Int.tdiv]

private theorem primitive_term_coordinates (p : AccelerationProfile)
    (coefficient time power successor : Std.Usize) (within : coefficient.val < 15)
    (ht : time.val < 3) (hp : power.val < 5)
    (time_value : time.val=coefficient.val/5) (power_value : power.val=coefficient.val%5)
    (successor_value : successor.val=power.val+1) :
    primitiveTerm p coefficient.val=
      coordinate time 0#usize
        (p ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+1):ℕ))+
      coordinate time successor
        (-(p ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+1):ℕ))) := by
  funext t n
  simp only [primitiveTerm,dif_pos within,←time_value,←power_value,
    primitiveInsertion,Int.cast_sub,Int.cast_natCast,
    Pi.add_apply,coordinate,successor_value]
  by_cases same : t.val=time.val
  · have t_eq : t=(⟨time.val,ht⟩:Fin 3) := Fin.ext same
    subst t
    norm_num
    split_ifs <;> ring
  · simp [same]

theorem primitive_coefficient_spec (self : Tensor) (profile : ProfileArray)
    (coefficient : Std.Usize) (within : coefficient.val < 15) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive_coefficient
      self profile coefficient ⦃ out => ReplyMeaning (fun _ =>
        tensorValue out.2=tensorValue self+primitiveTerm (profileArrayValue profile) coefficient.val) out.1 ⦄ := by
  obtain ⟨time,time_call,time_value⟩ := spec_imp_exists
    (Usize.div_spec (x:=coefficient) (y:=5#usize) (by decide))
  obtain ⟨power,power_call,power_value⟩ := spec_imp_exists
    (Usize.rem_spec (x:=coefficient) (y:=5#usize) (by decide))
  change time.val=coefficient.val/5 at time_value
  change power.val=coefficient.val%5 at power_value
  have ht : time.val < 3 := by omega
  have hp : power.val < 5 := by omega
  let degree := UScalar.hcast .I64 power
  have degree_value : degree.val=(power.val:ℤ) := by
    simpa only [degree,lift,spec_ok] using
      (UScalar.hcast_inBounds_spec .I64 power (by scalar_tac))
  obtain ⟨divisor,divisor_call,divisor_value⟩ := spec_imp_exists
    (I64.add_spec (x:=degree) (y:=1#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨factor,factor_call,factor_value⟩ := spec_imp_exists
    (I64.div_spec (x:=60#i64) (y:=divisor) (by scalar_tac) (by scalar_tac))
  have factor_integer : factor.val=Int.tdiv 60 ((power.val:ℤ)+1) := by
    rw [factor_value,divisor_value,degree_value]
    norm_num
  have factor_nat : factor.val=((60/(power.val+1):ℕ):ℤ) := by
    rw [factor_integer]
    exact (primitive_weight ⟨power.val,hp⟩).1
  have factor_not_minimum : factor≠IScalar.min .I64 := by
    have bounds := (primitive_weight ⟨power.val,hp⟩).2
    rw [←factor_integer] at bounds
    scalar_tac
  obtain ⟨successor,successor_call,successor_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=power) (y:=1#usize) (by scalar_tac))
  have successor_count : successor.val=power.val+1 := by scalar_tac
  have hs : successor.val < 7 := by omega
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_primitive_coefficient
  rw [time_call,bind_tc_ok,power_call,bind_tc_ok,Input.array_index profile time ht,bind_tc_ok,
    Input.array_index (arrayGet profile ⟨time.val,ht⟩) power hp,bind_tc_ok]
  change (do
    let divisor ← degree+1#i64
    let factor ← 60#i64/divisor
    let reply ← free_surface.complete_work.poloidal.scale
      (arrayGet (arrayGet profile ⟨time.val,ht⟩) ⟨power.val,hp⟩) factor .Tensor
    let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
    _) ⦃ _ ⦄
  rw [divisor_call,bind_tc_ok,factor_call,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ factor factor_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled scaled_meaning
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue self+
    coordinate time 0#usize (signedValue scaled:ℝ)) _
    (PolynomialUpdates.insert_spec _ _ _ _ ht (by decide))
    (by intro error state; change True; trivial) ?_
  intro updated inserted
  obtain ⟨negated,negated_call,negated_meaning⟩ := spec_imp_exists (Kernel.negate_spec scaled)
  rw [successor_call,bind_tc_ok,negated_call,bind_tc_ok]
  apply spec_mono (PolynomialUpdates.insert_spec updated time successor _ ht hs)
  intro out meaning
  rcases out with ⟨reply,current⟩
  cases reply with
  | Err error => trivial
  | Ok returned =>
    change tensorValue current=tensorValue updated+
      coordinate time successor (signedValue negated:ℝ) at meaning
    have negated_value : (signedValue negated:ℝ)=
        -(signedValue scaled:ℝ) := by
      rw [negated_meaning.2]
      push_cast
      rfl
    have scalar_value : (signedValue scaled:ℝ)=
        profileArrayValue profile ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+1):ℕ) := by
      rw [scaled_meaning.2,factor_nat]
      push_cast
      rfl
    change tensorValue current=tensorValue self+primitiveTerm (profileArrayValue profile) coefficient.val
    rw [meaning,inserted,negated_value,scalar_value,
      primitive_term_coordinates _ coefficient time power successor within ht hp time_value power_value successor_count]
    exact add_assoc _ _ _

end
end Navier.PoloidalCompleteWork.Primitives
