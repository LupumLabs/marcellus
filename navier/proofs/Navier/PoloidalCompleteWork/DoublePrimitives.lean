import Navier.PoloidalCompleteWork.Primitives

/-! Actual double-depth primitive coefficients retain the horizontal wave sign
and all three top-zero correction insertions. -/
namespace Navier.PoloidalCompleteWork.DoublePrimitives
open Aeneas Aeneas.Std Result WP NavierPoloidalCompleteWorkSource
open Meaning TensorScalars TensorArrays PolynomialUpdates
open Navier.Semantics
open FreeSurfacePoloidalTriadTensorPolynomial FreeSurfacePoloidalTriadTensorLayout
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def doubleTerm (p : AccelerationProfile) (wave : ℝ) (k : ℕ) : Polynomial :=
  if within : k < 15 then
    fun t n => if t.val=k/5 then wave*p t ⟨k%5,by omega⟩*
      (doublePrimitiveInsertion ⟨k%5,by omega⟩ n:ℝ) else 0
  else 0

def doublePrefix (p : AccelerationProfile) (wave : ℝ) (count : ℕ) : Polynomial :=
  ∑ k ∈ Finset.range count,doubleTerm p wave k

theorem double_prefix_zero (p : AccelerationProfile) (wave : ℝ) : doublePrefix p wave 0=0 := by
  simp [doublePrefix]
theorem double_prefix_step (p : AccelerationProfile) (wave : ℝ) (count : ℕ) :
    doublePrefix p wave (count+1)=doublePrefix p wave count+doubleTerm p wave count := by
  exact Finset.sum_range_succ _ _

private theorem double_weights (n : Fin 5) :
    Int.tdiv 60 ((n.val:ℤ)+2)=((60/(n.val+2):ℕ):ℤ) ∧
    Int.tdiv (-60) ((n.val:ℤ)+1)= -((60/(n.val+1):ℕ):ℤ) ∧
    Int.tdiv 60 (((n.val:ℤ)+1)*((n.val:ℤ)+2))=((60/((n.val+1)*(n.val+2)):ℕ):ℤ) ∧
    0≤Int.tdiv 60 ((n.val:ℤ)+2) ∧ Int.tdiv 60 ((n.val:ℤ)+2)≤60 ∧
    -60≤Int.tdiv (-60) ((n.val:ℤ)+1) ∧ Int.tdiv (-60) ((n.val:ℤ)+1)≤0 ∧
    0≤Int.tdiv 60 (((n.val:ℤ)+1)*((n.val:ℤ)+2)) ∧
      Int.tdiv 60 (((n.val:ℤ)+1)*((n.val:ℤ)+2))≤60 := by
  fin_cases n <;> decide

private theorem double_term_coordinates (p : AccelerationProfile) (wave : ℝ)
    (coefficient time power successor : Std.Usize) (within : coefficient.val < 15)
    (ht : time.val < 3) (hp : power.val < 5)
    (time_value : time.val=coefficient.val/5) (power_value : power.val=coefficient.val%5)
    (successor_value : successor.val=power.val+2) :
    doubleTerm p wave coefficient.val=
      coordinate time 0#usize
        (wave*p ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+2):ℕ))+
      coordinate time 1#usize
        (-(wave*p ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+1):ℕ)))+
      coordinate time successor
        (wave*p ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/((power.val+1)*(power.val+2)):ℕ)) := by
  funext t n
  simp only [doubleTerm,dif_pos within,←time_value,←power_value,
    doublePrimitiveInsertion,Int.cast_add,Int.cast_sub,Int.cast_natCast,
    Pi.add_apply,coordinate,successor_value]
  by_cases same : t.val=time.val
  · have t_eq : t=(⟨time.val,ht⟩:Fin 3) := Fin.ext same
    subst t
    norm_num
    split_ifs <;> ring
  · simp [same]

theorem double_coefficient_spec (self : Tensor) (profile : ProfileArray) (wave : Std.I32)
    (coefficient : Std.Usize) (within : coefficient.val < 15) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive_coefficient
      self profile wave coefficient ⦃ out => ReplyMeaning (fun _ =>
        tensorValue out.2=tensorValue self+
          doubleTerm (profileArrayValue profile) (wave.val:ℝ) coefficient.val) out.1 ⦄ := by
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
  let wave64 := core.convert.num.FromI64I32.from wave
  have wave_value : wave64.val=wave.val := core.convert.num.FromI64I32.from_val_eq wave
  have wave_not_minimum : wave64≠IScalar.min .I64 := by scalar_tac
  obtain ⟨divisor2,divisor2_call,divisor2_value⟩ := spec_imp_exists
    (I64.add_spec (x:=degree) (y:=2#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨factor0,factor0_call,factor0_value⟩ := spec_imp_exists
    (I64.div_spec (x:=60#i64) (y:=divisor2) (by scalar_tac) (by scalar_tac))
  obtain ⟨divisor1,divisor1_call,divisor1_value⟩ := spec_imp_exists
    (I64.add_spec (x:=degree) (y:=1#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨factor1,factor1_call,factor1_value⟩ := spec_imp_exists
    (I64.div_spec (x:=(-60)#i64) (y:=divisor1) (by scalar_tac) (by scalar_tac))
  have d1 : 1≤divisor1.val ∧ divisor1.val≤5 := by constructor <;> scalar_tac
  have d2 : 2≤divisor2.val ∧ divisor2.val≤6 := by constructor <;> scalar_tac
  have prod_positive : 0<divisor1.val*divisor2.val := mul_pos (by omega) (by omega)
  have prod_upper : divisor1.val*divisor2.val≤30 := by
    calc divisor1.val*divisor2.val≤5*6 := mul_le_mul d1.2 d2.2 (by omega) (by decide)
         _=30 := by norm_num
  obtain ⟨divisor12,divisor12_call,divisor12_value⟩ := spec_imp_exists
    (I64.mul_spec (x:=divisor1) (y:=divisor2)
      (le_trans (by norm_num [I64.min_eq] : I64.min≤(0:ℤ)) prod_positive.le)
      (le_trans prod_upper (by norm_num [I64.max_eq] : (30:ℤ)≤I64.max)))
  obtain ⟨factor2,factor2_call,factor2_value⟩ := spec_imp_exists
    (I64.div_spec (x:=60#i64) (y:=divisor12) (by scalar_tac) (by scalar_tac))
  have factor0_integer : factor0.val=Int.tdiv 60 ((power.val:ℤ)+2) := by
    rw [factor0_value,divisor2_value,degree_value]
    norm_num
  have factor1_integer : factor1.val=Int.tdiv (-60) ((power.val:ℤ)+1) := by
    rw [factor1_value,divisor1_value,degree_value]
    norm_num
  have factor2_integer : factor2.val=Int.tdiv 60 (((power.val:ℤ)+1)*((power.val:ℤ)+2)) := by
    rw [factor2_value,divisor12_value,divisor1_value,divisor2_value,degree_value]
    norm_num
  have weights := double_weights ⟨power.val,hp⟩
  have factor0_nat : factor0.val=((60/(power.val+2):ℕ):ℤ) := by
    rw [factor0_integer]
    exact weights.1
  have factor1_nat : factor1.val= -((60/(power.val+1):ℕ):ℤ) := by
    rw [factor1_integer]
    exact weights.2.1
  have factor2_nat : factor2.val=((60/((power.val+1)*(power.val+2)):ℕ):ℤ) := by
    rw [factor2_integer]
    exact weights.2.2.1
  have factor0_not_minimum : factor0≠IScalar.min .I64 := by
    have bounds := weights.2.2.2.1
    rw [←factor0_integer] at bounds
    scalar_tac
  have factor1_not_minimum : factor1≠IScalar.min .I64 := by
    have lower := weights.2.2.2.2.2.1
    rw [←factor1_integer] at lower
    scalar_tac
  have factor2_not_minimum : factor2≠IScalar.min .I64 := by
    have lower := weights.2.2.2.2.2.2.2.1
    rw [←factor2_integer] at lower
    scalar_tac
  obtain ⟨successor,successor_call,successor_value⟩ := spec_imp_exists
    (Usize.add_spec (x:=power) (y:=2#usize) (by scalar_tac))
  have successor_count : successor.val=power.val+2 := by scalar_tac
  have hs : successor.val < 7 := by omega
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive_coefficient
  rw [time_call,bind_tc_ok,power_call,bind_tc_ok]
  change (do
    let row ← Array.index_usize profile time
    let value ← Array.index_usize row power
    let reply ← free_surface.complete_work.poloidal.scale value wave64 .Tensor
    let branch ← core.result.Result.Insts.CoreOpsTry.branch reply
    _) ⦃ _ ⦄
  rw [Input.array_index profile time ht,bind_tc_ok,
    Input.array_index (arrayGet profile ⟨time.val,ht⟩) power hp,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ wave64 wave_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro waved waved_meaning
  dsimp only
  rw [divisor2_call,bind_tc_ok,factor0_call,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ factor0 factor0_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled0 scaled0_meaning
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue self+
    coordinate time 0#usize (signedValue scaled0:ℝ)) _
    (PolynomialUpdates.insert_spec _ _ _ _ ht (by decide))
    (by intro error state; change True; trivial) ?_
  intro updated0 inserted0
  dsimp only
  rw [divisor1_call,bind_tc_ok,factor1_call,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ factor1 factor1_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled1 scaled1_meaning
  refine mut_spec _ _ (fun state => tensorValue state=tensorValue updated0+
    coordinate time 1#usize (signedValue scaled1:ℝ)) _
    (PolynomialUpdates.insert_spec _ _ _ _ ht (by decide))
    (by intro error state; change True; trivial) ?_
  intro updated1 inserted1
  dsimp only
  rw [successor_call,bind_tc_ok,divisor12_call,bind_tc_ok,factor2_call,bind_tc_ok]
  refine branch_spec _ _ _ _ (Kernel.scale_spec _ factor2 factor2_not_minimum .Tensor)
    (by intro error; change True; trivial) ?_
  intro scaled2 scaled2_meaning
  apply spec_mono (PolynomialUpdates.insert_spec updated1 time successor scaled2 ht hs)
  intro out meaning
  rcases out with ⟨reply,current⟩
  cases reply with
  | Err error => trivial
  | Ok returned =>
    change tensorValue current=tensorValue updated1+
      coordinate time successor (signedValue scaled2:ℝ) at meaning
    have scalar0 : (signedValue scaled0:ℝ)=(wave.val:ℝ)*
        profileArrayValue profile ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+2):ℕ) := by
      rw [scaled0_meaning.2,waved_meaning.2,factor0_nat,wave_value]
      simp only [Int.cast_mul,Int.cast_natCast]
      change (signedValue _:ℝ)*(wave.val:ℝ)*(60/(power.val+2):ℕ)=
        (wave.val:ℝ)*(signedValue _:ℝ)*(60/(power.val+2):ℕ)
      ac_rfl
    have scalar1 : (signedValue scaled1:ℝ)= -((wave.val:ℝ)*
        profileArrayValue profile ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/(power.val+1):ℕ)) := by
      rw [scaled1_meaning.2,waved_meaning.2,factor1_nat,wave_value]
      simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,mul_neg]
      change -((signedValue _:ℝ)*(wave.val:ℝ)*(60/(power.val+1):ℕ))=
        -((wave.val:ℝ)*(signedValue _:ℝ)*(60/(power.val+1):ℕ))
      congr 1; ac_rfl
    have scalar2 : (signedValue scaled2:ℝ)=(wave.val:ℝ)*
        profileArrayValue profile ⟨time.val,ht⟩ ⟨power.val,hp⟩*(60/((power.val+1)*(power.val+2)):ℕ) := by
      rw [scaled2_meaning.2,waved_meaning.2,factor2_nat,wave_value]
      simp only [Int.cast_mul,Int.cast_natCast]
      change (signedValue _:ℝ)*(wave.val:ℝ)*(60/((power.val+1)*(power.val+2)):ℕ)=
        (wave.val:ℝ)*(signedValue _:ℝ)*(60/((power.val+1)*(power.val+2)):ℕ)
      ac_rfl
    change tensorValue current=tensorValue self+
      doubleTerm (profileArrayValue profile) (wave.val:ℝ) coefficient.val
    rw [meaning,inserted1,inserted0,scalar0,scalar1,scalar2,
      double_term_coordinates _ _ coefficient time power successor within ht hp time_value power_value successor_count]
    simp only [add_assoc]

theorem double_prefix_complete (p : AccelerationProfile) (wave : ℝ) :
    doublePrefix p wave 15=(60*wave) • FreeSurfacePoloidalTriadTensorPolynomial.doublePrimitive p := by
  funext t n
  change doublePrefix p wave 15 t n=(60*wave)*FreeSurfacePoloidalTriadStress.doublePrimitiveCoefficients (p t) n
  rw [mul_comm 60 wave,mul_assoc,doublePrimitive_integer_row,Finset.mul_sum]
  fin_cases t <;>
    norm_num [doublePrefix,Finset.sum_range_succ,doubleTerm,Fin.sum_univ_succ,Fin.succ] <;> ring

theorem double_loop_spec (original current : Tensor) (profile : ProfileArray) (wave : Std.I32)
    (result : core.result.Result Unit Refusal) (coefficient : Std.Usize)
    (bound : coefficient.val≤15)
    (meaning : ReplyMeaning (fun _ => tensorValue current=tensorValue original+
      doublePrefix (profileArrayValue profile) (wave.val:ℝ) coefficient.val) result) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive_loop
      current profile wave result coefficient ⦃ out => ReplyMeaning (fun _ =>
        tensorValue out.2=tensorValue original+doublePrefix (profileArrayValue profile) (wave.val:ℝ) 15) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive_loop
  apply loop.spec_decr_nat
    (measure := fun state : Tensor×(core.result.Result Unit Refusal)×Std.Usize => 15-state.2.2.val)
    (inv := fun state : Tensor×(core.result.Result Unit Refusal)×Std.Usize => state.2.2.val≤15 ∧
      ReplyMeaning (fun _ => tensorValue state.1=tensorValue original+
        doublePrefix (profileArrayValue profile) (wave.val:ℝ) state.2.2.val) state.2.1)
    (post := fun out => ReplyMeaning (fun _ => tensorValue out.2=tensorValue original+
      doublePrefix (profileArrayValue profile) (wave.val:ℝ) 15) out.1)
    (body := fun state =>
      free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive_loop.body
        profile wave state.1 state.2.1 state.2.2)
    (x := (current,result,coefficient))
  · intro state invariant
    rcases state with ⟨working,reply,count⟩
    rcases invariant with ⟨inside,current_meaning⟩
    change count.val≤15 at inside
    change ReplyMeaning (fun _ => tensorValue working=tensorValue original+
      doublePrefix (profileArrayValue profile) (wave.val:ℝ) count.val) reply at current_meaning
    unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive_loop.body
    by_cases within : count.val < 15
    · have admitted : count < 15#usize := by scalar_tac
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
          (double_coefficient_spec working profile wave count within)
        rw [called,bind_tc_ok]
        change (do let next ← count+1#usize
                   ok (ControlFlow.cont (updated,inserted,next))) ⦃ _ ⦄
        rw [advanced,bind_tc_ok]
        simp only [spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        cases inserted with
        | Err error => trivial
        | Ok returned =>
          change tensorValue updated=tensorValue original+
            doublePrefix (profileArrayValue profile) (wave.val:ℝ) next.val
          change tensorValue updated=tensorValue working+
            doubleTerm (profileArrayValue profile) (wave.val:ℝ) count.val at insert_meaning
          change tensorValue working=tensorValue original+
            doublePrefix (profileArrayValue profile) (wave.val:ℝ) count.val at current_meaning
          rw [insert_meaning,current_meaning,next_count,double_prefix_step]
          exact add_assoc _ _ _
    · have stopped : ¬count < 15#usize := by scalar_tac
      have at_end : count.val=15 := by omega
      simp only [if_neg stopped,spec_ok]
      simpa only [at_end] using current_meaning
  · exact ⟨bound,meaning⟩

theorem add_double_primitive_spec (self : Tensor) (profile : ProfileArray) (wave : Std.I32) :
    free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive self profile wave ⦃ out =>
      ReplyMeaning (fun _ => tensorValue out.2=tensorValue self+
        (60*(wave.val:ℝ)) • FreeSurfacePoloidalTriadTensorPolynomial.doublePrimitive (profileArrayValue profile)) out.1 ⦄ := by
  unfold free_surface.complete_work.poloidal.tensor.TensorPolynomial.add_double_primitive
  have checked := double_loop_spec self self profile wave (.Ok ()) 0#usize (by decide)
    (by simp [ReplyMeaning,double_prefix_zero])
  simpa only [double_prefix_complete] using checked

end
end Navier.PoloidalCompleteWork.DoublePrimitives
