import Navier.CompleteWork.TensorBounds
import Navier.CompleteWork.TensorWaves

/-! The three exact depth writes in the vertical normal component. Bounds
are sufficient finite arithmetic premises and do not alter the checker. -/
namespace Navier.CompleteWork.TensorVertical

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def normalValue (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (rden : ℕ)
    (time : Fin 3) : ℤ :=
  (nonlinear 0 time*FreeSurfaceTriadAlgebra.wave mode 0+
    nonlinear 1 time*FreeSurfaceTriadAlgebra.wave mode 1)*(rden:ℤ)

def update (p : FreeSurfaceTriadScaling.Polynomial)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (rden : ℕ) (time : Fin 3) :
    FreeSurfaceTriadScaling.Polynomial :=
  let value := normalValue nonlinear mode rden time
  TensorLeaves.inserted
    (TensorLeaves.inserted (TensorLeaves.inserted p time 0 (value*3)) time 1 (value*(-4)))
    time 4 value

private theorem index_encoded_word (count : Std.Usize) (value : Fin count.val → ℤ)
    (index : Fin count.val) :
    Array.index_usize (Arrays.encode count value) (ModeLeaves.wordOfFin count index)=
      ok (encodeSigned (value index)) := by
  have bound : (ModeLeaves.wordOfFin count index).val<count.val := by
    rw [ModeLeaves.wordOfFin_val]
    exact index.isLt
  have same : (⟨(ModeLeaves.wordOfFin count index).val,bound⟩ : Fin count.val)=index := by
    apply Fin.ext
    exact ModeLeaves.wordOfFin_val count index
  simpa only [same] using Arrays.index_encode count value (ModeLeaves.wordOfFin count index) bound

theorem vertical_time_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (rden : ℕ) (time : Fin 3)
    (before coefficient : ℕ) (p_bound : TensorBounds.Bounded p before)
    (n_bound : ∀ i t,(nonlinear i t).natAbs≤coefficient)
    (before_fits : before<Navier.FreeSurface.ResidualArithmetic.capacity)
    (coefficient_fits : coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
    (rden_fits : rden<Navier.FreeSurface.ResidualArithmetic.capacity)
    (weighted_fits : 8*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
    (capacity : before+32*coefficient*rden<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.tensor_vertical_time (MomentLeaves.encodePolynomial p)
      (Arrays.ofFn 2#usize (fun i => Arrays.encode 3#usize (nonlinear i)))
      (ModeLeaves.wordOfFin 6#usize mode) (encodeNat rden) (ModeLeaves.wordOfFin 3#usize time)=
      ok (.Ok (),MomentLeaves.encodePolynomial (update p nonlinear mode rden time)) := by
  let x := nonlinear 0 time*(TensorWaves.wave64 mode 0).val
  let y := nonlinear 1 time*(TensorWaves.wave64 mode 1).val
  let value := (x+y)*(rden:ℤ)
  have x_bound : x.natAbs≤4*coefficient := by
    dsimp only [x]
    rw [Int.natAbs_mul]
    calc
      _ ≤ coefficient*4 := Nat.mul_le_mul (n_bound 0 time) (TensorWaves.wave64_natAbs_le_four mode 0)
      _ = _ := by omega
  have y_bound : y.natAbs≤4*coefficient := by
    dsimp only [y]
    rw [Int.natAbs_mul]
    calc
      _ ≤ coefficient*4 := Nat.mul_le_mul (n_bound 1 time) (TensorWaves.wave64_natAbs_le_four mode 1)
      _ = _ := by omega
  have sum_bound : (x+y).natAbs≤8*coefficient := by
    exact le_trans (Int.natAbs_add_le x y) (by omega)
  have smaller : 8*coefficient*rden≤32*coefficient*rden :=
    Nat.mul_le_mul_right rden (by omega)
  have middle : 24*coefficient*rden≤32*coefficient*rden :=
    Nat.mul_le_mul_right rden (by omega)
  have available : 32*coefficient*rden<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have value_bound : value.natAbs≤8*coefficient*rden := by
    dsimp only [value]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right rden sum_bound
  have triple_bound : (value*3).natAbs≤24*coefficient*rden := by
    rw [Int.natAbs_mul]
    norm_num
    nlinarith
  have quadruple_bound : (value*(-4)).natAbs≤32*coefficient*rden := by
    rw [Int.natAbs_mul]
    norm_num
    nlinarith
  have nx := lt_of_le_of_lt (n_bound 0 time) coefficient_fits
  have ny := lt_of_le_of_lt (n_bound 1 time) coefficient_fits
  have xf : x.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt x_bound (by omega)
  have yf : y.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt y_bound (by omega)
  have sf : (x+y).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt sum_bound weighted_fits
  have vf : value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt (le_trans value_bound smaller) available
  have tf : (value*3).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt (le_trans triple_bound middle) available
  have qf : (value*(-4)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt quadruple_bound available
  have row0 := Arrays.index_ofFn 2#usize (fun i => Arrays.encode 3#usize (nonlinear i)) 0#usize (by decide)
  have row1 := Arrays.index_ofFn 2#usize (fun i => Arrays.encode 3#usize (nonlinear i)) 1#usize (by decide)
  change Array.index_usize (Arrays.ofFn 2#usize (fun i => Arrays.encode 3#usize (nonlinear i))) 0#usize=
    ok (Arrays.encode 3#usize (nonlinear 0)) at row0
  change Array.index_usize (Arrays.ofFn 2#usize (fun i => Arrays.encode 3#usize (nonlinear i))) 1#usize=
    ok (Arrays.encode 3#usize (nonlinear 1)) at row1
  have entry0 := index_encoded_word 3#usize (nonlinear 0) time
  have entry1 := index_encoded_word 3#usize (nonlinear 1) time
  have sx := Scalar.scale_encoded (nonlinear 0 time) nx (TensorWaves.wave64 mode 0)
    (TensorWaves.wave64_not_minimum mode 0) .Tensor
  change _=ok (signedResult x .Tensor) at sx
  simp only [signedResult,if_pos xf] at sx
  have sy := Scalar.scale_encoded (nonlinear 1 time) ny (TensorWaves.wave64 mode 1)
    (TensorWaves.wave64_not_minimum mode 1) .Tensor
  change _=ok (signedResult y .Tensor) at sy
  simp only [signedResult,if_pos yf] at sy
  have sa := add_encoded x y xf yf .Tensor
  simp only [signedResult,if_pos sf] at sa
  have sr := Scalar.signed_scale_encoded (x+y) rden sf rden_fits
  change _=ok (if value.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned value) else .Err ()) at sr
  simp only [if_pos vf] at sr
  have st := Scalar.scale_encoded value vf 3#i64 (by scalar_tac) .Tensor
  change _=ok (signedResult (value*3) .Tensor) at st
  simp only [signedResult,if_pos tf] at st
  have sq := Scalar.scale_encoded value vf (-4)#i64 (by scalar_tac) .Tensor
  change _=ok (signedResult (value*(-4)) .Tensor) at sq
  simp only [signedResult,if_pos qf] at sq
  let p1 := TensorLeaves.inserted p time 0 (value*3)
  let p2 := TensorLeaves.inserted p1 time 1 (value*(-4))
  have write0 := TensorLeaves.insert_encoded p time 0 (value*3)
    (lt_of_le_of_lt (p_bound time 0) before_fits) tf
    (lt_of_le_of_lt (le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (p_bound time 0) (le_trans triple_bound middle))) capacity)
  have at1 : p1 time 1=p time 1 := TensorBounds.inserted_other_depth p time 0 1 (value*3) (by decide)
  have at4 : p2 time 4=p time 4 := by
    dsimp only [p2]
    rw [TensorBounds.inserted_other_depth p1 time 1 4 (value*(-4)) (by decide)]
    exact TensorBounds.inserted_other_depth p time 0 4 (value*3) (by decide)
  have write1 := TensorLeaves.insert_encoded p1 time 1 (value*(-4))
    (by rw [at1]; exact lt_of_le_of_lt (p_bound time 1) before_fits) qf
    (by
      rw [at1]
      exact lt_of_le_of_lt
        (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (p_bound time 1) quadruple_bound)) capacity)
  have write4 := TensorLeaves.insert_encoded p2 time 4 value
    (by rw [at4]; exact lt_of_le_of_lt (p_bound time 4) before_fits) vf
    (by
      rw [at4]
      exact lt_of_le_of_lt (le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add (p_bound time 4) (le_trans value_bound smaller))) capacity)
  unfold free_surface.complete_work.tensor_vertical_time
  rw (config := { transparency := .default }) [row0,bind_tc_ok,entry0,bind_tc_ok,TensorWaves.wave_row,bind_tc_ok,
    TensorWaves.wave_entry mode 0,bind_tc_ok,TensorWaves.wave_lift mode 0,bind_tc_ok,sx,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [row1,bind_tc_ok,entry1,bind_tc_ok,TensorWaves.wave_entry mode 1,bind_tc_ok,
    TensorWaves.wave_lift mode 1,bind_tc_ok,sy,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [sa,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [sr,bind_tc_ok]
  simp only [free_surface.complete_work.checked,bind_tc_ok]
  rw (config := { transparency := .default }) [st,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [write0,bind_tc_ok]
  change (do
    let reply ← free_surface.complete_work.scale (encodeSigned value) (-4)#i64 .Tensor
    let control ← core.result.Result.Insts.CoreOpsTry.branch reply
    match control with
    | core.ops.control_flow.ControlFlow.Continue next => do
      let (reply,current) ← free_surface.complete_work.TensorPolynomial.insert
        (MomentLeaves.encodePolynomial p1) (ModeLeaves.wordOfFin 3#usize time) 1#usize next
      let control ← core.result.Result.Insts.CoreOpsTry.branch reply
      match control with
      | core.ops.control_flow.ControlFlow.Continue _ =>
          free_surface.complete_work.TensorPolynomial.insert current (ModeLeaves.wordOfFin 3#usize time) 4#usize (encodeSigned value)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let reply ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame free_surface.complete_work.Refusal) residual
        ok (reply,current)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let reply ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame free_surface.complete_work.Refusal) residual
      ok (reply,MomentLeaves.encodePolynomial p1))=
    ok (.Ok (),MomentLeaves.encodePolynomial (update p nonlinear mode rden time))
  rw (config := { transparency := .default }) [sq,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [write1,bind_tc_ok]
  change free_surface.complete_work.TensorPolynomial.insert (MomentLeaves.encodePolynomial p2)
    (ModeLeaves.wordOfFin 3#usize time) 4#usize (encodeSigned value)=_
  rw (config := { transparency := .default }) [write4]
  have same : value=normalValue nonlinear mode rden time := by
    simp only [value,x,y,normalValue,TensorWaves.wave64_value]
  simp only [update,p1,p2,same]

end
end Navier.CompleteWork.TensorVertical
