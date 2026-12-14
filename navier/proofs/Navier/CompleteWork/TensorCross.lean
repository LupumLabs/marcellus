import Navier.CompleteWork.TensorBounds
import Navier.CompleteWork.TensorWaves

/-! Exact nonzero-time cross-component tensor writes. The quadratic time
coefficient is retained, including its depth-three compensating term. -/
namespace Navier.CompleteWork.TensorCross

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def nonlinearValue (nonlinear : Fin 2 → Fin 3 → ℤ) (component : Fin 2)
    (rden : ℕ) (time : Fin 3) : ℤ := nonlinear component time*((rden*4:ℕ):ℤ)

def nonlinearUpdate (p : FreeSurfaceTriadScaling.Polynomial)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (component : Fin 2) (rden : ℕ) (time : Fin 3) :
    FreeSurfaceTriadScaling.Polynomial :=
  TensorLeaves.inserted (TensorLeaves.inserted p time 0 (nonlinearValue nonlinear component rden time))
    time 3 (-nonlinearValue nonlinear component rden time)

def velocityValue (affine : Fin 3 → Fin 2 → ℤ) (mode : Fin 6) (component : Fin 2)
    (velocity : ℕ) (time : Fin 2) : ℤ :=
  FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode component.castSucc*(velocity:ℤ)

def oneUpdate (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (component : Fin 2) (rden velocity : ℕ) :
    FreeSurfaceTriadScaling.Polynomial :=
  nonlinearUpdate (TensorLeaves.inserted p 1 0 (velocityValue affine mode component velocity 1))
    nonlinear component rden 1

def rateValue (rate : Fin 3 → ℤ) (mode : Fin 6) (component : Fin 2) (qden : ℕ) : ℤ :=
  FreeSurfaceTriadScaling.amplitude rate mode component.castSucc*((qden*qden*12:ℕ):ℤ)

def zeroUpdate (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (component : Fin 2) (rden qden velocity : ℕ) :
    FreeSurfaceTriadScaling.Polynomial :=
  let first := TensorLeaves.inserted p 0 0 (velocityValue affine mode component velocity 0)
  let second := TensorLeaves.inserted first 0 0 (rateValue rate mode component qden)
  let third := TensorLeaves.inserted second 0 2 (-rateValue rate mode component qden)
  nonlinearUpdate third nonlinear component rden 0

private theorem row_call (nonlinear : Fin 2 → Fin 3 → ℤ) (component : Fin 2) :
    Array.index_usize (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
      (ModeLeaves.wordOfFin 3#usize component.castSucc)=ok (Arrays.encode 3#usize (nonlinear component)) := by
  rw [←TensorWaves.word_castSucc]
  have inside : (ModeLeaves.wordOfFin 2#usize component).val<2 := by
    rw [ModeLeaves.wordOfFin_val]
    exact component.isLt
  have same : (⟨(ModeLeaves.wordOfFin 2#usize component).val,inside⟩ : Fin 2)=component := by
    apply Fin.ext
    exact ModeLeaves.wordOfFin_val 2#usize component
  have called := Arrays.index_ofFn 2#usize
    (fun k => Arrays.encode 3#usize (nonlinear k)) (ModeLeaves.wordOfFin 2#usize component) inside
  change Array.index_usize (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
    (ModeLeaves.wordOfFin 2#usize component)=
    ok (Arrays.encode 3#usize (nonlinear (⟨(ModeLeaves.wordOfFin 2#usize component).val,inside⟩ : Fin 2))) at called
  rw [same] at called
  exact called

theorem cross_time_two_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Array (Array Signed 2#usize) 3#usize) (rate : Array Signed 3#usize)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Std.Usize) (component : Fin 2)
    (rden : ℕ) (qden velocity : reference.Register 64#usize) (before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (n_bound : (nonlinear component 2).natAbs≤coefficient)
    (coefficient_fits : coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
    (four_rden_fits : rden*4<Navier.FreeSurface.ResidualArithmetic.capacity)
    (capacity : before+2*(coefficient*(rden*4))<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.tensor_cross_time (MomentLeaves.encodePolynomial p) affine rate
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k))) mode
      (ModeLeaves.wordOfFin 3#usize component.castSucc) (encodeNat rden) qden velocity 2#usize=
      ok (.Ok (),MomentLeaves.encodePolynomial (nonlinearUpdate p nonlinear component rden 2)) := by
  let value := nonlinearValue nonlinear component rden 2
  let increment := coefficient*(rden*4)
  have value_bound : value.natAbs ≤ increment := by
    dsimp only [value,nonlinearValue,increment]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ n_bound
  have before_fits : before<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have rden_fits : rden<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have input_fits := lt_of_le_of_lt n_bound coefficient_fits
  have value_fits : value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_of_le_of_lt value_bound (by dsimp only [increment]; omega)
  have factor := times_encoded rden 4#u64 rden_fits .Tensor
  change _=ok (naturalResult (rden*4) .Tensor) at factor
  simp only [naturalResult,if_pos four_rden_fits] at factor
  have scaled := Scalar.signed_scale_encoded (nonlinear component 2) (rden*4)
    input_fits four_rden_fits
  change _=ok (if value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned value) else .Err ()) at scaled
  simp only [if_pos value_fits] at scaled
  have entry := Arrays.index_encode 3#usize (nonlinear component) 2#usize (by decide)
  change Array.index_usize (Arrays.encode 3#usize (nonlinear component)) 2#usize=
    ok (encodeSigned (nonlinear component 2)) at entry
  have write0 := TensorBounds.insert_encoded_of_bound p 2 0 value before increment
    p_bound value_bound (by dsimp only [increment]; omega)
  have next_bound := TensorBounds.inserted_bounded p 2 0 value before increment p_bound value_bound
  have write3 := TensorBounds.insert_encoded_of_bound (TensorLeaves.inserted p 2 0 value)
    2 3 (-value) (before+increment) increment next_bound
    (by simpa only [Int.natAbs_neg] using value_bound)
    (by dsimp only [increment]; omega)
  have negated := Encoded.negate_encoded value value_fits
  have stopped : ¬(2#usize : Std.Usize)<2#usize := by scalar_tac
  have not_zero : ¬(2#usize : Std.Usize)=0#usize := by scalar_tac
  unfold free_surface.complete_work.tensor_cross_time
  rw (config := { transparency := .default }) [if_neg stopped,if_neg not_zero,factor,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [row_call nonlinear component,bind_tc_ok,entry,bind_tc_ok,scaled,bind_tc_ok]
  simp only [free_surface.complete_work.checked,bind_tc_ok]
  rw (config := { transparency := .default }) [write0,TensorBounds.continue_ok,
    negated,bind_tc_ok,write3,TensorBounds.continue_ok]
  rfl

theorem cross_time_one_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Array Signed 3#usize)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (component : Fin 2)
    (rden velocity : ℕ) (qden : reference.Register 64#usize) (before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (n_bound : (nonlinear component 1).natAbs≤coefficient)
    (twice_coefficient_fits : 2*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
    (velocity_fits : velocity<Navier.FreeSurface.ResidualArithmetic.capacity)
    (four_rden_fits : rden*4<Navier.FreeSurface.ResidualArithmetic.capacity)
    (capacity : before+2*coefficient*velocity+2*(coefficient*(rden*4))<
      Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.tensor_cross_time (MomentLeaves.encodePolynomial p)
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k))) rate
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
      (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 3#usize component.castSucc)
      (encodeNat rden) qden (encodeNat velocity) 1#usize=
      ok (.Ok (),MomentLeaves.encodePolynomial (oneUpdate p affine nonlinear mode component rden velocity)) := by
  let amplitude := FreeSurfaceTriadScaling.amplitude (fun k => affine k 1) mode component.castSucc
  let velocity_value := amplitude*(velocity:ℤ)
  let nonlinear_value := nonlinearValue nonlinear component rden 1
  let velocity_increment := 2*coefficient*velocity
  let nonlinear_increment := coefficient*(rden*4)
  have inputs_fit : ∀ k t,(affine k t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k t
    exact lt_of_le_of_lt (a_bound k t) (by omega)
  have doubles_fit : ∀ k t,(-2*affine k t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k t
    rw [Int.natAbs_mul]
    norm_num
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (a_bound k t)) twice_coefficient_fits
  have amplitude_bound : amplitude.natAbs≤2*coefficient := TensorBounds.amplitude_natAbs_le _ coefficient
    (fun k => a_bound k 1) mode component.castSucc
  have velocity_bound : velocity_value.natAbs ≤ velocity_increment := by
    dsimp only [velocity_value,velocity_increment]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ amplitude_bound
  have nonlinear_bound : nonlinear_value.natAbs ≤ nonlinear_increment := by
    dsimp only [nonlinear_value,nonlinearValue,nonlinear_increment]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ n_bound
  have velocity_value_fits : velocity_value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt velocity_bound (by dsimp only [velocity_increment]; omega)
  have nonlinear_value_fits : nonlinear_value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt nonlinear_bound (by dsimp only [nonlinear_increment]; omega)
  have av := ModeLeaves.affine_mode_encoded affine inputs_fit doubles_fit mode component.castSucc 1
  have sv := Scalar.signed_scale_encoded amplitude velocity
    (lt_of_le_of_lt amplitude_bound twice_coefficient_fits) velocity_fits
  change _=ok (if velocity_value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned velocity_value) else .Err ()) at sv
  simp only [if_pos velocity_value_fits] at sv
  have factor := times_encoded rden 4#u64 (by omega : rden<Navier.FreeSurface.ResidualArithmetic.capacity) .Tensor
  change _=ok (naturalResult (rden*4) .Tensor) at factor
  simp only [naturalResult,if_pos four_rden_fits] at factor
  have sn := Scalar.signed_scale_encoded (nonlinear component 1) (rden*4)
    (lt_of_le_of_lt n_bound (by omega : coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)) four_rden_fits
  change _=ok (if nonlinear_value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned nonlinear_value) else .Err ()) at sn
  simp only [if_pos nonlinear_value_fits] at sn
  have entry := Arrays.index_encode 3#usize (nonlinear component) 1#usize (by decide)
  change Array.index_usize (Arrays.encode 3#usize (nonlinear component)) 1#usize=
    ok (encodeSigned (nonlinear component 1)) at entry
  let p1 := TensorLeaves.inserted p 1 0 velocity_value
  let p2 := TensorLeaves.inserted p1 1 0 nonlinear_value
  have write_velocity := TensorBounds.insert_encoded_of_bound p 1 0 velocity_value before velocity_increment
    p_bound velocity_bound (by dsimp only [velocity_increment]; omega)
  have p1_bound := TensorBounds.inserted_bounded p 1 0 velocity_value before velocity_increment p_bound velocity_bound
  have write_nonlinear := TensorBounds.insert_encoded_of_bound p1 1 0 nonlinear_value
    (before+velocity_increment) nonlinear_increment p1_bound nonlinear_bound
    (by dsimp only [velocity_increment,nonlinear_increment]; omega)
  have p2_bound := TensorBounds.inserted_bounded p1 1 0 nonlinear_value
    (before+velocity_increment) nonlinear_increment p1_bound nonlinear_bound
  have write_negative := TensorBounds.insert_encoded_of_bound p2 1 3 (-nonlinear_value)
    (before+velocity_increment+nonlinear_increment) nonlinear_increment p2_bound
    (by simpa only [Int.natAbs_neg] using nonlinear_bound)
    (by dsimp only [velocity_increment,nonlinear_increment]; omega)
  have negated := Encoded.negate_encoded nonlinear_value nonlinear_value_fits
  have active : (1#usize : Std.Usize)<2#usize := by scalar_tac
  have not_zero : ¬(1#usize : Std.Usize)=0#usize := by scalar_tac
  unfold free_surface.complete_work.tensor_cross_time
  rw (config := { transparency := .default }) [if_pos active,av,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [sv,bind_tc_ok]
  simp only [free_surface.complete_work.checked,bind_tc_ok]
  rw (config := { transparency := .default }) [write_velocity,TensorBounds.continue_ok,
    if_neg not_zero,factor,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [row_call nonlinear component,bind_tc_ok,entry,bind_tc_ok,sn,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [write_nonlinear,TensorBounds.continue_ok,
    negated,bind_tc_ok,write_negative,TensorBounds.continue_ok]
  rfl

theorem cross_time_zero_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (component : Fin 2)
    (rden qden velocity before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (rate_bound : ∀ k,(rate k).natAbs≤coefficient)
    (n_bound : (nonlinear component 0).natAbs≤coefficient)
    (twice_coefficient_fits : 2*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
    (velocity_fits : velocity<Navier.FreeSurface.ResidualArithmetic.capacity)
    (qden_fits : qden<Navier.FreeSurface.ResidualArithmetic.capacity)
    (twelve_square_fits : qden*qden*12<Navier.FreeSurface.ResidualArithmetic.capacity)
    (four_rden_fits : rden*4<Navier.FreeSurface.ResidualArithmetic.capacity)
    (capacity : before+2*coefficient*velocity+2*(2*coefficient*(qden*qden*12))+
      2*(coefficient*(rden*4))<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.tensor_cross_time (MomentLeaves.encodePolynomial p)
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k))) (Arrays.encode 3#usize rate)
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
      (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 3#usize component.castSucc)
      (encodeNat rden) (encodeNat qden) (encodeNat velocity) 0#usize=
      ok (.Ok (),MomentLeaves.encodePolynomial (zeroUpdate p affine rate nonlinear mode component rden qden velocity)) := by
  let va := FreeSurfaceTriadScaling.amplitude (fun k => affine k 0) mode component.castSucc
  let da := FreeSurfaceTriadScaling.amplitude rate mode component.castSucc
  let v := va*(velocity:ℤ)
  let d := da*((qden*qden*12:ℕ):ℤ)
  let n := nonlinearValue nonlinear component rden 0
  let vmax := 2*coefficient*velocity
  let dmax := 2*coefficient*(qden*qden*12)
  let nmax := coefficient*(rden*4)
  have inputs_fit : ∀ k t,(affine k t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k t
    exact lt_of_le_of_lt (a_bound k t) (by omega)
  have doubles_fit : ∀ k t,(-2*affine k t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k t
    rw [Int.natAbs_mul]
    norm_num
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (a_bound k t)) twice_coefficient_fits
  have rate_fit : ∀ k,(rate k).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k
    exact lt_of_le_of_lt (rate_bound k) (by omega)
  have rate_doubles : ∀ k,(-2*rate k).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k
    rw [Int.natAbs_mul]
    norm_num
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (rate_bound k)) twice_coefficient_fits
  have va_bound : va.natAbs≤2*coefficient := TensorBounds.amplitude_natAbs_le _ coefficient
    (fun k => a_bound k 0) mode component.castSucc
  have da_bound : da.natAbs≤2*coefficient := TensorBounds.amplitude_natAbs_le _ coefficient
    rate_bound mode component.castSucc
  have v_bound : v.natAbs ≤ vmax := by
    dsimp only [v,vmax]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ va_bound
  have d_bound : d.natAbs ≤ dmax := by
    dsimp only [d,dmax]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ da_bound
  have n_bound' : n.natAbs ≤ nmax := by
    dsimp only [n,nonlinearValue,nmax]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ n_bound
  have vf : v.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt v_bound (by dsimp only [vmax]; omega)
  have df : d.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt d_bound (by dsimp only [dmax]; omega)
  have nf : n.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt n_bound' (by dsimp only [nmax]; omega)
  have av := ModeLeaves.affine_mode_encoded affine inputs_fit doubles_fit mode component.castSucc 0
  have dv := ModeLeaves.mode_vector_encoded rate rate_fit rate_doubles mode component.castSucc
  have sv := Scalar.signed_scale_encoded va velocity
    (lt_of_le_of_lt va_bound twice_coefficient_fits) velocity_fits
  change _=ok (if v.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned v) else .Err ()) at sv
  simp only [if_pos vf] at sv
  have square := product_encoded qden qden qden_fits qden_fits .Tensor
  have square_fits : qden*qden<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  simp only [naturalResult,if_pos square_fits] at square
  have twelve := times_encoded (qden*qden) 12#u64 square_fits .Tensor
  change _=ok (naturalResult (qden*qden*12) .Tensor) at twelve
  simp only [naturalResult,if_pos twelve_square_fits] at twelve
  have sd := Scalar.signed_scale_encoded da (qden*qden*12)
    (lt_of_le_of_lt da_bound twice_coefficient_fits) twelve_square_fits
  change _=ok (if d.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned d) else .Err ()) at sd
  simp only [if_pos df] at sd
  have four := times_encoded rden 4#u64 (by omega : rden<Navier.FreeSurface.ResidualArithmetic.capacity) .Tensor
  change _=ok (naturalResult (rden*4) .Tensor) at four
  simp only [naturalResult,if_pos four_rden_fits] at four
  have sn := Scalar.signed_scale_encoded (nonlinear component 0) (rden*4)
    (lt_of_le_of_lt n_bound (by omega : coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)) four_rden_fits
  change _=ok (if n.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned n) else .Err ()) at sn
  simp only [if_pos nf] at sn
  have entry := Arrays.index_encode 3#usize (nonlinear component) 0#usize (by decide)
  change Array.index_usize (Arrays.encode 3#usize (nonlinear component)) 0#usize=
    ok (encodeSigned (nonlinear component 0)) at entry
  let p1 := TensorLeaves.inserted p 0 0 v
  let p2 := TensorLeaves.inserted p1 0 0 d
  let p3 := TensorLeaves.inserted p2 0 2 (-d)
  let p4 := TensorLeaves.inserted p3 0 0 n
  have wv := TensorBounds.insert_encoded_of_bound p 0 0 v before vmax p_bound v_bound
    (by dsimp only [vmax]; omega)
  have p1_bound := TensorBounds.inserted_bounded p 0 0 v before vmax p_bound v_bound
  have wd := TensorBounds.insert_encoded_of_bound p1 0 0 d (before+vmax) dmax p1_bound d_bound
    (by dsimp only [vmax,dmax]; omega)
  have p2_bound := TensorBounds.inserted_bounded p1 0 0 d (before+vmax) dmax p1_bound d_bound
  have wmd := TensorBounds.insert_encoded_of_bound p2 0 2 (-d) (before+vmax+dmax) dmax p2_bound
    (by simpa only [Int.natAbs_neg] using d_bound)
    (by dsimp only [vmax,dmax]; omega)
  have p3_bound := TensorBounds.inserted_bounded p2 0 2 (-d) (before+vmax+dmax) dmax p2_bound
    (by simpa only [Int.natAbs_neg] using d_bound)
  have wn := TensorBounds.insert_encoded_of_bound p3 0 0 n (before+vmax+dmax+dmax) nmax p3_bound n_bound'
    (by dsimp only [vmax,dmax,nmax]; omega)
  have p4_bound := TensorBounds.inserted_bounded p3 0 0 n (before+vmax+dmax+dmax) nmax p3_bound n_bound'
  have wmn := TensorBounds.insert_encoded_of_bound p4 0 3 (-n) (before+vmax+dmax+dmax+nmax) nmax p4_bound
    (by simpa only [Int.natAbs_neg] using n_bound')
    (by dsimp only [vmax,dmax,nmax]; omega)
  have negate_d := Encoded.negate_encoded d df
  have negate_n := Encoded.negate_encoded n nf
  have active : (0#usize : Std.Usize)<2#usize := by scalar_tac
  unfold free_surface.complete_work.tensor_cross_time
  rw (config := { transparency := .default }) [if_pos active,av,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [sv,bind_tc_ok]
  simp only [free_surface.complete_work.checked,bind_tc_ok]
  rw (config := { transparency := .default }) [wv,TensorBounds.continue_ok,if_true,square,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [twelve,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [dv,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [sd,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [wd,TensorBounds.continue_ok,negate_d,bind_tc_ok,
    wmd,TensorBounds.continue_ok,four,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [row_call nonlinear component,bind_tc_ok,entry,bind_tc_ok,sn,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [wn,TensorBounds.continue_ok,negate_n,bind_tc_ok,
    wmn,TensorBounds.continue_ok]
  rfl

end
end Navier.CompleteWork.TensorCross
