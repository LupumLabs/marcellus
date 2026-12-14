import Navier.CompleteWork.TensorBounds
import Navier.CompleteWork.TensorWaves

/-! The emitted horizontal tensor coefficient uses both derivative terms.
The wave catalog retains the factor two in the y derivative. -/
namespace Navier.CompleteWork.TensorHorizontal

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

def value (affine : Fin 3 → Fin 2 → ℤ) (mode : Fin 6) (i j : Fin 2)
    (velocity : ℕ) (time : Fin 2) : ℤ :=
  (FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode j.castSucc*
      FreeSurfaceTriadAlgebra.wave mode i+
    FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode i.castSucc*
      FreeSurfaceTriadAlgebra.wave mode j)*(velocity:ℤ)

theorem horizontal_time_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (mode : Fin 6) (i j : Fin 2)
    (velocity : ℕ) (time : Fin 2) (before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (before_fits : before<Navier.FreeSurface.ResidualArithmetic.capacity)
    (weighted_fits : 16*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
    (velocity_fits : velocity<Navier.FreeSurface.ResidualArithmetic.capacity)
    (capacity : before+16*coefficient*velocity<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.tensor_horizontal_time (MomentLeaves.encodePolynomial p)
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k)))
      (ModeLeaves.wordOfFin 6#usize mode)
      (ModeLeaves.wordOfFin 3#usize i.castSucc) (ModeLeaves.wordOfFin 3#usize j.castSucc)
      (encodeNat velocity) (ModeLeaves.wordOfFin 2#usize time)=
      ok (.Ok (),MomentLeaves.encodePolynomial
        (TensorLeaves.inserted p time.castSucc 1 (value affine mode i j velocity time))) := by
  let ai := FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode i.castSucc
  let aj := FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode j.castSucc
  let x := aj*(TensorWaves.wave64 mode i).val
  let y := ai*(TensorWaves.wave64 mode j).val
  let total := (x+y)*(velocity:ℤ)
  have inputs_fit : ∀ k t,(affine k t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k t
    exact lt_of_le_of_lt (a_bound k t) (by omega)
  have doubles_fit : ∀ k t,(-2*affine k t).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity := by
    intro k t
    rw [Int.natAbs_mul]
    norm_num
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (a_bound k t)) (by omega)
  have ai_bound : ai.natAbs≤2*coefficient := TensorBounds.amplitude_natAbs_le _ coefficient
    (fun k => a_bound k time) mode i.castSucc
  have aj_bound : aj.natAbs≤2*coefficient := TensorBounds.amplitude_natAbs_le _ coefficient
    (fun k => a_bound k time) mode j.castSucc
  have x_bound : x.natAbs≤8*coefficient := by
    dsimp only [x]
    rw [Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul aj_bound (TensorWaves.wave64_natAbs_le_four mode i)) (by omega)
  have y_bound : y.natAbs≤8*coefficient := by
    dsimp only [y]
    rw [Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul ai_bound (TensorWaves.wave64_natAbs_le_four mode j)) (by omega)
  have sum_bound : (x+y).natAbs≤16*coefficient :=
    le_trans (Int.natAbs_add_le x y) (by omega)
  have total_bound : total.natAbs≤16*coefficient*velocity := by
    dsimp only [total]
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_right velocity sum_bound
  have aif := lt_of_le_of_lt ai_bound (by omega : 2*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
  have ajf := lt_of_le_of_lt aj_bound (by omega : 2*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
  have xf := lt_of_le_of_lt x_bound (by omega : 8*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
  have yf := lt_of_le_of_lt y_bound (by omega : 8*coefficient<Navier.FreeSurface.ResidualArithmetic.capacity)
  have sf := lt_of_le_of_lt sum_bound weighted_fits
  have tf := lt_of_le_of_lt total_bound (by omega : 16*coefficient*velocity<Navier.FreeSurface.ResidualArithmetic.capacity)
  have aj_call := ModeLeaves.affine_mode_encoded affine inputs_fit doubles_fit mode j.castSucc time
  have ai_call := ModeLeaves.affine_mode_encoded affine inputs_fit doubles_fit mode i.castSucc time
  have sx := Scalar.scale_encoded aj ajf (TensorWaves.wave64 mode i)
    (TensorWaves.wave64_not_minimum mode i) .Tensor
  change _=ok (signedResult x .Tensor) at sx
  simp only [signedResult,if_pos xf] at sx
  have sy := Scalar.scale_encoded ai aif (TensorWaves.wave64 mode j)
    (TensorWaves.wave64_not_minimum mode j) .Tensor
  change _=ok (signedResult y .Tensor) at sy
  simp only [signedResult,if_pos yf] at sy
  have sa := add_encoded x y xf yf .Tensor
  simp only [signedResult,if_pos sf] at sa
  have sv := Scalar.signed_scale_encoded (x+y) velocity sf velocity_fits
  change _=ok (if total.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity
    then core.result.Result.Ok (encodeSigned total) else .Err ()) at sv
  simp only [if_pos tf] at sv
  have write := TensorLeaves.insert_encoded p time.castSucc 1 total
    (lt_of_le_of_lt (p_bound time.castSucc 1) before_fits) tf
    (lt_of_le_of_lt (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (p_bound time.castSucc 1) total_bound)) capacity)
  have active : ModeLeaves.wordOfFin 2#usize time<2#usize := by
    have inside := time.isLt
    have same := ModeLeaves.wordOfFin_val 2#usize time
    scalar_tac
  unfold free_surface.complete_work.tensor_horizontal_time
  rw (config := { transparency := .default }) [if_pos active,aj_call,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [TensorWaves.wave_row,bind_tc_ok,TensorWaves.wave_entry_horizontal mode i,bind_tc_ok,
    TensorWaves.wave_lift mode i,bind_tc_ok,sx,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [ai_call,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [TensorWaves.wave_entry_horizontal mode j,bind_tc_ok,TensorWaves.wave_lift mode j,bind_tc_ok,sy,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [sa,bind_tc_ok]
  simp only [bind_tc_ok]
  rw (config := { transparency := .default }) [sv,bind_tc_ok]
  simp only [free_surface.complete_work.checked,bind_tc_ok]
  rw (config := { transparency := .default }) [TensorWaves.word_castSucc,write,bind_tc_ok]
  change ok (core.result.Result.Ok (),MomentLeaves.encodePolynomial
    (TensorLeaves.inserted p time.castSucc 1 total))=_
  have same : total=value affine mode i j velocity time := by
    simp only [total,x,y,ai,aj,value,TensorWaves.wave64_value]
  rw (config := { transparency := .default }) [same]

theorem quadratic_time_noop (out : free_surface.complete_work.TensorPolynomial)
    (affine : Array (Array Signed 2#usize) 3#usize) (mode i j : Std.Usize)
    (velocity : reference.Register 64#usize) :
    free_surface.complete_work.tensor_horizontal_time out affine mode i j velocity 2#usize=
      ok (.Ok (),out) := by
  have stopped : ¬(2#usize : Std.Usize)<2#usize := by scalar_tac
  simp only [free_surface.complete_work.tensor_horizontal_time,if_neg stopped]

end
end Navier.CompleteWork.TensorHorizontal
