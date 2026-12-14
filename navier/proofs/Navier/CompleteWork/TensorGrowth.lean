import Navier.CompleteWork.TensorModel
import Navier.CompleteWork.TensorUniversalBounds

/-! Bounds on every serial tensor update. The step majorant is sufficient
finite arithmetic evidence; all signed terms and all three time rows remain. -/
namespace Navier.CompleteWork.TensorGrowth

open Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

def stepIncrement (coefficient rden qden : ℕ) : ℕ :=
  16*coefficient*(rden*qden*24)+64*coefficient*rden+
    4*coefficient*(qden*qden*12)+2*coefficient*(rden*4)

theorem bounded_mono (p : FreeSurfaceTriadScaling.Polynomial) (before after : ℕ)
    (bounded : TensorBounds.Bounded p before) (larger : before≤after) :
    TensorBounds.Bounded p after := fun t d => le_trans (bounded t d) larger

theorem wave_natAbs_le (mode : Fin 6) (axis : Fin 2) :
    (FreeSurfaceTriadAlgebra.wave mode axis).natAbs≤4 := by
  rw [←TensorWaves.wave64_value]
  exact TensorWaves.wave64_natAbs_le_four mode axis

theorem horizontal_value_le (affine : Fin 3 → Fin 2 → ℤ) (mode : Fin 6)
    (i j : Fin 2) (velocity coefficient : ℕ) (time : Fin 2)
    (bounded : ∀ k t,(affine k t).natAbs≤coefficient) :
    (TensorHorizontal.value affine mode i j velocity time).natAbs≤16*coefficient*velocity := by
  have ai := TensorBounds.amplitude_natAbs_le (fun k => affine k time) coefficient
    (fun k => bounded k time) mode i.castSucc
  have aj := TensorBounds.amplitude_natAbs_le (fun k => affine k time) coefficient
    (fun k => bounded k time) mode j.castSucc
  have x : (FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode j.castSucc*
      FreeSurfaceTriadAlgebra.wave mode i).natAbs≤8*coefficient := by
    rw [Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul aj (wave_natAbs_le mode i)) (by omega)
  have y : (FreeSurfaceTriadScaling.amplitude (fun k => affine k time) mode i.castSucc*
      FreeSurfaceTriadAlgebra.wave mode j).natAbs≤8*coefficient := by
    rw [Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul ai (wave_natAbs_le mode j)) (by omega)
  unfold TensorHorizontal.value
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right velocity (le_trans (Int.natAbs_add_le _ _) (by omega))

theorem normal_value_le (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6)
    (rden coefficient : ℕ) (time : Fin 3)
    (bounded : ∀ i t,(nonlinear i t).natAbs≤coefficient) :
    (TensorVertical.normalValue nonlinear mode rden time).natAbs≤8*coefficient*rden := by
  have x : (nonlinear 0 time*FreeSurfaceTriadAlgebra.wave mode 0).natAbs≤4*coefficient := by
    rw [Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul (bounded 0 time) (wave_natAbs_le mode 0)) (by omega)
  have y : (nonlinear 1 time*FreeSurfaceTriadAlgebra.wave mode 1).natAbs≤4*coefficient := by
    rw [Int.natAbs_mul]
    exact le_trans (Nat.mul_le_mul (bounded 1 time) (wave_natAbs_le mode 1)) (by omega)
  unfold TensorVertical.normalValue
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right rden (le_trans (Int.natAbs_add_le _ _) (by omega))

theorem velocity_value_le (affine : Fin 3 → Fin 2 → ℤ) (mode : Fin 6)
    (component : Fin 2) (velocity coefficient : ℕ) (time : Fin 2)
    (bounded : ∀ k t,(affine k t).natAbs≤coefficient) :
    (TensorCross.velocityValue affine mode component velocity time).natAbs≤2*coefficient*velocity := by
  unfold TensorCross.velocityValue
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right velocity (TensorBounds.amplitude_natAbs_le
    (fun k => affine k time) coefficient (fun k => bounded k time) mode component.castSucc)

theorem rate_value_le (rate : Fin 3 → ℤ) (mode : Fin 6) (component : Fin 2)
    (qden coefficient : ℕ) (bounded : ∀ k,(rate k).natAbs≤coefficient) :
    (TensorCross.rateValue rate mode component qden).natAbs≤2*coefficient*(qden*qden*12) := by
  unfold TensorCross.rateValue
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ (TensorBounds.amplitude_natAbs_le rate coefficient bounded mode component.castSucc)

theorem nonlinear_value_le (nonlinear : Fin 2 → Fin 3 → ℤ) (component : Fin 2)
    (rden coefficient : ℕ) (time : Fin 3) (bounded : (nonlinear component time).natAbs≤coefficient) :
    (TensorCross.nonlinearValue nonlinear component rden time).natAbs≤coefficient*(rden*4) := by
  unfold TensorCross.nonlinearValue
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ bounded

theorem vertical_update_bounded (p : FreeSurfaceTriadScaling.Polynomial)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (rden : ℕ) (time : Fin 3)
    (before coefficient : ℕ) (p_bound : TensorBounds.Bounded p before)
    (n_bound : ∀ i t,(nonlinear i t).natAbs≤coefficient) :
    TensorBounds.Bounded (TensorVertical.update p nonlinear mode rden time) (before+64*coefficient*rden) := by
  let value := TensorVertical.normalValue nonlinear mode rden time
  have value_bound : value.natAbs≤8*coefficient*rden := normal_value_le nonlinear mode rden coefficient time n_bound
  have triple : (value*3).natAbs≤24*coefficient*rden := by
    rw [Int.natAbs_mul]
    norm_num
    nlinarith
  have quadruple : (value*(-4)).natAbs≤32*coefficient*rden := by
    rw [Int.natAbs_mul]
    norm_num
    nlinarith
  have first := TensorBounds.inserted_bounded p time 0 (value*3) before (24*coefficient*rden) p_bound triple
  have second := TensorBounds.inserted_bounded _ time 1 (value*(-4))
    (before+24*coefficient*rden) (32*coefficient*rden) first quadruple
  have last := TensorBounds.inserted_bounded _ time 4 value
    (before+24*coefficient*rden+32*coefficient*rden) (8*coefficient*rden) second value_bound
  have same : before+24*coefficient*rden+32*coefficient*rden+8*coefficient*rden=
      before+64*coefficient*rden := by ring
  rw [same] at last
  exact last

theorem nonlinear_update_bounded (p : FreeSurfaceTriadScaling.Polynomial)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (component : Fin 2) (rden : ℕ) (time : Fin 3)
    (before coefficient : ℕ) (p_bound : TensorBounds.Bounded p before)
    (n_bound : (nonlinear component time).natAbs≤coefficient) :
    TensorBounds.Bounded (TensorCross.nonlinearUpdate p nonlinear component rden time)
      (before+2*(coefficient*(rden*4))) := by
  have value_bound := nonlinear_value_le nonlinear component rden coefficient time n_bound
  have first := TensorBounds.inserted_bounded p time 0 _ before _ p_bound value_bound
  have last := TensorBounds.inserted_bounded _ time 3 (-TensorCross.nonlinearValue nonlinear component rden time) (before+coefficient*(rden*4))
    (coefficient*(rden*4)) first (by simpa only [Int.natAbs_neg] using value_bound)
  have same : before+coefficient*(rden*4)+coefficient*(rden*4)=
      before+2*(coefficient*(rden*4)) := by ring
  rw [same] at last
  exact last

theorem one_update_bounded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (component : Fin 2) (rden velocity before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (n_bound : (nonlinear component 1).natAbs≤coefficient) :
    TensorBounds.Bounded (TensorCross.oneUpdate p affine nonlinear mode component rden velocity)
      (before+2*coefficient*velocity+2*(coefficient*(rden*4))) := by
  have first := TensorBounds.inserted_bounded p 1 0 _ before _ p_bound
    (velocity_value_le affine mode component velocity coefficient 1 a_bound)
  exact nonlinear_update_bounded _ nonlinear component rden 1
    (before+2*coefficient*velocity) coefficient first n_bound

theorem zero_update_bounded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (component : Fin 2) (rden qden velocity before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (rate_bound : ∀ k,(rate k).natAbs≤coefficient)
    (n_bound : (nonlinear component 0).natAbs≤coefficient) :
    TensorBounds.Bounded (TensorCross.zeroUpdate p affine rate nonlinear mode component rden qden velocity)
      (before+2*coefficient*velocity+4*coefficient*(qden*qden*12)+2*(coefficient*(rden*4))) := by
  have first := TensorBounds.inserted_bounded p 0 0 _ before _ p_bound
    (velocity_value_le affine mode component velocity coefficient 0 a_bound)
  have value_bound := rate_value_le rate mode component qden coefficient rate_bound
  have second := TensorBounds.inserted_bounded _ 0 0 _ (before+2*coefficient*velocity)
    (2*coefficient*(qden*qden*12)) first value_bound
  have third := TensorBounds.inserted_bounded _ 0 2 (-TensorCross.rateValue rate mode component qden)
    (before+2*coefficient*velocity+2*coefficient*(qden*qden*12))
    (2*coefficient*(qden*qden*12)) second (by simpa only [Int.natAbs_neg] using value_bound)
  have last := nonlinear_update_bounded _ nonlinear component rden 0
    (before+2*coefficient*velocity+2*coefficient*(qden*qden*12)+2*coefficient*(qden*qden*12)) coefficient third n_bound
  have same : before+2*coefficient*velocity+2*coefficient*(qden*qden*12)+2*coefficient*(qden*qden*12)+
      2*(coefficient*(rden*4))=
      before+2*coefficient*velocity+4*coefficient*(qden*qden*12)+2*(coefficient*(rden*4)) := by ring
  rw [same] at last
  exact last

theorem time_update_bounded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) (time : Fin 3) (before coefficient : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (rate_bound : ∀ k,(rate k).natAbs≤coefficient)
    (n_bound : ∀ k t,(nonlinear k t).natAbs≤coefficient) :
    TensorBounds.Bounded (TensorModel.timeUpdate p affine rate nonlinear mode i j rden qden time)
      (before+stepIncrement coefficient rden qden) := by
  have horizontal (i' j' : Fin 2) (t : Fin 2) :
      TensorBounds.Bounded (TensorLeaves.inserted p t.castSucc 1
        (TensorHorizontal.value affine mode i' j' (rden*qden*24) t))
        (before+stepIncrement coefficient rden qden) := by
    exact bounded_mono _ _ _ (TensorBounds.inserted_bounded p t.castSucc 1 _ before _ p_bound
      (horizontal_value_le affine mode i' j' (rden*qden*24) coefficient t a_bound))
      (by unfold stepIncrement; simp only [Nat.mul_assoc]; omega)
  have cross (component : Fin 2) :
      TensorBounds.Bounded (TensorModel.crossUpdate p affine rate nonlinear mode component rden qden (rden*qden*24) time)
        (before+stepIncrement coefficient rden qden) := by
    rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl
    · exact bounded_mono _ _ _ (zero_update_bounded p affine rate nonlinear mode component
        rden qden (rden*qden*24) before coefficient p_bound a_bound rate_bound (n_bound component 0))
        (by unfold stepIncrement; simp only [Nat.mul_assoc]; omega)
    · exact bounded_mono _ _ _ (one_update_bounded p affine nonlinear mode component
        rden (rden*qden*24) before coefficient p_bound a_bound (n_bound component 1))
        (by unfold stepIncrement; simp only [Nat.mul_assoc]; omega)
    · exact bounded_mono _ _ _ (nonlinear_update_bounded p nonlinear component rden 2
        before coefficient p_bound (n_bound component 2)) (by unfold stepIncrement; simp only [Nat.mul_assoc]; omega)
  unfold TensorModel.timeUpdate
  split
  · split
    · rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl
      · exact horizontal _ _ 0
      · exact horizontal _ _ 1
      · exact bounded_mono _ _ _ p_bound (by omega)
    · exact cross _
  · split
    · exact cross _
    · exact bounded_mono _ _ _ (vertical_update_bounded p nonlinear mode rden time before coefficient p_bound n_bound)
        (by unfold stepIncrement; simp only [Nat.mul_assoc]; omega)

theorem stepIncrement_lt_stepBound (rden qden : ℕ) (r_small : rden<2^389) (q_small : qden<2^453) :
    stepIncrement (2^918) rden qden<TensorUniversalBounds.tensorStepBound := by
  have velocity : rden*qden*24<2^847 := by
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
      TensorUniversalBounds.velocityFactor_lt_pow847 rden qden r_small q_small
  have square := TensorUniversalBounds.mul_lt_pow_add qden qden 453 453 q_small q_small
  have square_scale : qden*qden*12<2^910 :=
    TensorUniversalBounds.mul_lt_pow_add _ _ 906 4 square (by decide +kernel)
  have four_rden : rden*4<2^391 := by
    calc
      _<2^389*4 := Nat.mul_lt_mul_of_pos_right r_small (by decide)
      _=_ := by norm_num
  have c_small : (2:ℕ)^918<2^919 := by norm_num
  have h := TensorUniversalBounds.mul_lt_pow_add _ _ 5 919 (by decide +kernel : 16<2^5) c_small
  have horizontal := TensorUniversalBounds.mul_lt_pow_add _ _ 924 847 h velocity
  have v := TensorUniversalBounds.mul_lt_pow_add _ _ 7 919 (by decide +kernel : 64<2^7) c_small
  have vertical := TensorUniversalBounds.mul_lt_pow_add _ _ 926 389 v r_small
  have d := TensorUniversalBounds.mul_lt_pow_add _ _ 3 919 (by decide +kernel : 4<2^3) c_small
  have derivative := TensorUniversalBounds.mul_lt_pow_add _ _ 922 910 d square_scale
  have n := TensorUniversalBounds.mul_lt_pow_add _ _ 2 919 (by decide +kernel : 2<2^2) c_small
  have nonlinear := TensorUniversalBounds.mul_lt_pow_add _ _ 921 391 n four_rden
  have hh : 16*2^918*(rden*qden*24)<2^1832 := lt_of_lt_of_le horizontal (by norm_num)
  have hv : 64*2^918*rden<2^1832 := lt_of_lt_of_le vertical (by norm_num)
  have hd : 4*2^918*(qden*qden*12)<2^1832 := derivative
  have hn : 2*2^918*(rden*4)<2^1832 := lt_of_lt_of_le nonlinear (by norm_num)
  unfold stepIncrement TensorUniversalBounds.tensorStepBound
  -- Three small terms consume less than one additional dominant-term budget.
  have hh' : 16*2^918*(rden*qden*24)<2^1800 := lt_of_lt_of_le horizontal (by norm_num)
  have hv' : 64*2^918*rden<2^1800 := lt_of_lt_of_le vertical (by norm_num)
  have hn' : 2*2^918*(rden*4)<2^1800 := lt_of_lt_of_le nonlinear (by norm_num)
  have room : 3*(2:ℕ)^1800+2^1832≤2^1833 := by norm_num
  omega

theorem component_bounded (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (i j : Fin 3) (rden qden coefficient : ℕ)
    (a_bound : ∀ k t,(affine k t).natAbs≤coefficient)
    (rate_bound : ∀ k,(rate k).natAbs≤coefficient)
    (n_bound : ∀ k t,(nonlinear k t).natAbs≤coefficient) :
    TensorBounds.Bounded (TensorModel.component affine rate nonlinear mode i j rden qden)
      (3*stepIncrement coefficient rden qden) := by
  have first : TensorBounds.Bounded
      (TensorModel.timeUpdate (fun _ _ => 0) affine rate nonlinear mode i j rden qden 0)
      (stepIncrement coefficient rden qden) := by
    simpa only [Nat.zero_add] using time_update_bounded (fun _ _ => 0) affine rate nonlinear mode i j rden qden 0 0 coefficient
      (by intro t d; simp) a_bound rate_bound n_bound
  have second := time_update_bounded _ affine rate nonlinear mode i j rden qden 1
    (stepIncrement coefficient rden qden) coefficient first a_bound rate_bound n_bound
  have last := time_update_bounded _ affine rate nonlinear mode i j rden qden 2
    (stepIncrement coefficient rden qden+stepIncrement coefficient rden qden) coefficient second a_bound rate_bound n_bound
  have same : stepIncrement coefficient rden qden+stepIncrement coefficient rden qden+
      stepIncrement coefficient rden qden=3*stepIncrement coefficient rden qden := by ring
  rw [same] at last
  exact last

theorem component_bounded_universal (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ)
    (a_bound : ∀ k t,(affine k t).natAbs≤2^918)
    (rate_bound : ∀ k,(rate k).natAbs≤2^918)
    (n_bound : ∀ k t,(nonlinear k t).natAbs≤2^918)
    (r_small : rden<2^389) (q_small : qden<2^453) :
    TensorBounds.Bounded (TensorModel.component affine rate nonlinear mode i j rden qden)
      TensorUniversalBounds.tensorCoefficientBound := by
  have bounded := component_bounded affine rate nonlinear mode i j rden qden (2^918) a_bound rate_bound n_bound
  have increment := stepIncrement_lt_stepBound rden qden r_small q_small
  have room := TensorUniversalBounds.tensor_step_capacity
  exact bounded_mono _ _ _ bounded (by omega)

end Navier.CompleteWork.TensorGrowth
