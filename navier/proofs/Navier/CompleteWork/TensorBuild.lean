import Navier.CompleteWork.TensorGrowth

/-! Composition of the actual emitted tensor constructor. Universal bounds
are arithmetic consequences of the raw U64 surface, separate from physics. -/
namespace Navier.CompleteWork.TensorBuild

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Kernel Representation Navier.Semantics
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

theorem tensor_time_encoded (p : FreeSurfaceTriadScaling.Polynomial)
    (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ) (nonlinear : Fin 2 → Fin 3 → ℤ)
    (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ) (time : Fin 3) (before : ℕ)
    (p_bound : TensorBounds.Bounded p before)
    (before_bound : before≤3*TensorUniversalBounds.tensorStepBound)
    (a_bound : ∀ k t,(affine k t).natAbs≤2^918)
    (rate_bound : ∀ k,(rate k).natAbs≤2^918)
    (n_bound : ∀ k t,(nonlinear k t).natAbs≤2^918)
    (r_small : rden<2^389) (q_small : qden<2^453) :
    free_surface.complete_work.tensor_time (MomentLeaves.encodePolynomial p)
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k))) (Arrays.encode 3#usize rate)
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
      (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j)
      (encodeNat rden) (encodeNat qden) (ModeLeaves.wordOfFin 3#usize time)=
      ok (.Ok (),MomentLeaves.encodePolynomial (TensorModel.timeUpdate p affine rate nonlinear mode i j rden qden time)) := by
  let velocity := rden*qden*24
  let increment := TensorGrowth.stepIncrement (2^918) rden qden
  have increment_bound : increment<TensorUniversalBounds.tensorStepBound :=
    TensorGrowth.stepIncrement_lt_stepBound rden qden r_small q_small
  have step_capacity := TensorUniversalBounds.tensor_step_capacity
  have capacity : before+increment<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have before_fits : before<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have weighted_fits : 16*(2:ℕ)^918<Navier.FreeSurface.ResidualArithmetic.capacity := by
    norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix]
  have coefficient_fits : (2:ℕ)^918<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have twice_fits : 2*(2:ℕ)^918<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have eight_fits : 8*(2:ℕ)^918<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have rden_fits : rden<Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_trans r_small (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  have qden_fits : qden<Navier.FreeSurface.ResidualArithmetic.capacity := by
    exact lt_trans q_small (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  have velocity_small : velocity<2^847 := by
    simpa only [velocity,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
      TensorUniversalBounds.velocityFactor_lt_pow847 rden qden r_small q_small
  have velocity_fits : velocity<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_trans velocity_small (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  have product_fits : rden*qden<Navier.FreeSurface.ResidualArithmetic.capacity := by
    dsimp only [velocity] at velocity_fits
    omega
  have four_fits : rden*4<Navier.FreeSurface.ResidualArithmetic.capacity := by
    have h : rden*4<2^391 := by
      calc
        _<2^389*4 := Nat.mul_lt_mul_of_pos_right r_small (by decide)
        _=_ := by norm_num
    exact lt_trans h (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  have square := TensorUniversalBounds.mul_lt_pow_add qden qden 453 453 q_small q_small
  have twelve_small : qden*qden*12<2^910 :=
    TensorUniversalBounds.mul_lt_pow_add _ _ 906 4 square (by decide +kernel)
  have twelve_fits : qden*qden*12<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_trans twelve_small (by norm_num [Navier.FreeSurface.ResidualArithmetic.capacity,Navier.SourceProofs.Inventory.radix])
  have horizontal_capacity : before+16*2^918*velocity<Navier.FreeSurface.ResidualArithmetic.capacity := by
    apply lt_of_le_of_lt _ capacity
    dsimp only [increment,TensorGrowth.stepIncrement,velocity]
    omega
  have vertical_capacity : before+32*2^918*rden<Navier.FreeSurface.ResidualArithmetic.capacity := by
    apply lt_of_le_of_lt _ capacity
    dsimp only [increment,TensorGrowth.stepIncrement]
    omega
  have zero_capacity : before+2*2^918*velocity+2*(2*2^918*(qden*qden*12))+2*(2^918*(rden*4))<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    apply lt_of_le_of_lt _ capacity
    dsimp only [increment,TensorGrowth.stepIncrement,velocity]
    nlinarith
  have one_capacity : before+2*2^918*velocity+2*(2^918*(rden*4))<
      Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have two_capacity : before+2*(2^918*(rden*4))<Navier.FreeSurface.ResidualArithmetic.capacity := by omega
  have horizontal_call (ii jj : Fin 2) :
      free_surface.complete_work.tensor_horizontal_time (MomentLeaves.encodePolynomial p)
        (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k)))
        (ModeLeaves.wordOfFin 6#usize mode)
        (ModeLeaves.wordOfFin 3#usize ii.castSucc) (ModeLeaves.wordOfFin 3#usize jj.castSucc)
        (encodeNat velocity) (ModeLeaves.wordOfFin 3#usize time)=
        ok (.Ok (),MomentLeaves.encodePolynomial (TensorModel.horizontalUpdate p affine mode ii jj velocity time)) := by
    rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl
    · exact TensorHorizontal.horizontal_time_encoded p affine mode ii jj velocity 0 before (2^918)
        p_bound a_bound before_fits weighted_fits velocity_fits horizontal_capacity
    · exact TensorHorizontal.horizontal_time_encoded p affine mode ii jj velocity 1 before (2^918)
        p_bound a_bound before_fits weighted_fits velocity_fits horizontal_capacity
    · exact TensorHorizontal.quadratic_time_noop _ _ _ _ _ _
  have cross_call (component : Fin 2) :
      free_surface.complete_work.tensor_cross_time (MomentLeaves.encodePolynomial p)
        (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k))) (Arrays.encode 3#usize rate)
        (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
        (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 3#usize component.castSucc)
        (encodeNat rden) (encodeNat qden) (encodeNat velocity) (ModeLeaves.wordOfFin 3#usize time)=
        ok (.Ok (),MomentLeaves.encodePolynomial
          (TensorModel.crossUpdate p affine rate nonlinear mode component rden qden velocity time)) := by
    rcases (show time=0 ∨ time=1 ∨ time=2 from by omega) with rfl|rfl|rfl
    · exact TensorCross.cross_time_zero_encoded p affine rate nonlinear mode component rden qden velocity before (2^918)
        p_bound a_bound rate_bound (n_bound component 0) twice_fits velocity_fits qden_fits twelve_fits four_fits zero_capacity
    · exact TensorCross.cross_time_one_encoded p affine (Arrays.encode 3#usize rate) nonlinear mode component rden velocity
        (encodeNat qden) before (2^918) p_bound a_bound (n_bound component 1) twice_fits velocity_fits four_fits one_capacity
    · exact TensorCross.cross_time_two_encoded p _ _ nonlinear _ component rden _ _ before (2^918)
        p_bound (n_bound component 2) coefficient_fits four_fits two_capacity
  have product := product_encoded rden qden rden_fits qden_fits .Tensor
  simp only [naturalResult,if_pos product_fits] at product
  have scaled := times_encoded (rden*qden) 24#u64 product_fits .Tensor
  change _=ok (naturalResult velocity .Tensor) at scaled
  simp only [naturalResult,if_pos velocity_fits] at scaled
  unfold free_surface.complete_work.tensor_time
  rw (config := { transparency := .default }) [product,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [scaled,bind_tc_ok]
  simp only [bind_tc_ok]
  have small_cast (k : Fin 3) (inside : k.val<2) : (⟨k.val,inside⟩ : Fin 2).castSucc=k := by
    apply Fin.ext
    rfl
  by_cases hi : i.val<2
  · have i_small : ModeLeaves.wordOfFin 3#usize i<2#usize := by
      have same := ModeLeaves.wordOfFin_val 3#usize i
      scalar_tac
    have i_not_two : ModeLeaves.wordOfFin 3#usize i≠2#usize := by
      have same := ModeLeaves.wordOfFin_val 3#usize i
      scalar_tac
    rw [if_pos i_small]
    by_cases hj : j.val<2
    · have j_small : ModeLeaves.wordOfFin 3#usize j<2#usize := by
        have same := ModeLeaves.wordOfFin_val 3#usize j
        scalar_tac
      rw [if_pos j_small]
      have called := horizontal_call ⟨i.val,hi⟩ ⟨j.val,hj⟩
      rw [small_cast i hi,small_cast j hj] at called
      simpa only [TensorModel.timeUpdate,dif_pos hi,dif_pos hj,velocity] using called
    · have j_large : ¬ModeLeaves.wordOfFin 3#usize j<2#usize := by
        have same := ModeLeaves.wordOfFin_val 3#usize j
        scalar_tac
      rw [if_neg j_large,if_neg i_not_two,if_pos i_small,bind_tc_ok]
      have called := cross_call ⟨i.val,hi⟩
      rw [small_cast i hi] at called
      simpa only [TensorModel.timeUpdate,dif_pos hi,dif_neg hj,velocity] using called
  · have i_two : i=2 := by apply Fin.ext; omega
    subst i
    have i_large : ¬ModeLeaves.wordOfFin 3#usize (2 : Fin 3)<2#usize := by decide +kernel
    have i_same : ModeLeaves.wordOfFin 3#usize (2 : Fin 3)=2#usize := by rfl
    rw [if_neg i_large,if_pos i_same]
    by_cases hj : j.val<2
    · have j_not_two : ModeLeaves.wordOfFin 3#usize j≠2#usize := by
        have same := ModeLeaves.wordOfFin_val 3#usize j
        scalar_tac
      rw [if_neg j_not_two,if_neg i_large,bind_tc_ok]
      have called := cross_call ⟨j.val,hj⟩
      rw [small_cast j hj] at called
      simpa only [TensorModel.timeUpdate,dif_neg (show ¬(2:Fin 3).val<2 from by decide),dif_pos hj,velocity] using called
    · have j_two : j=2 := by apply Fin.ext; omega
      subst j
      rw [if_pos i_same]
      simpa only [TensorModel.timeUpdate,dif_neg (show ¬(2:Fin 3).val<2 from by decide)] using
        TensorVertical.vertical_time_encoded p nonlinear mode rden time before (2^918)
          p_bound n_bound before_fits coefficient_fits rden_fits eight_fits vertical_capacity

theorem tensor_component_encoded (affine : Fin 3 → Fin 2 → ℤ) (rate : Fin 3 → ℤ)
    (nonlinear : Fin 2 → Fin 3 → ℤ) (mode : Fin 6) (i j : Fin 3) (rden qden : ℕ)
    (a_bound : ∀ k t,(affine k t).natAbs≤2^918)
    (rate_bound : ∀ k,(rate k).natAbs≤2^918)
    (n_bound : ∀ k t,(nonlinear k t).natAbs≤2^918)
    (r_small : rden<2^389) (q_small : qden<2^453) :
    free_surface.complete_work.tensor_component
      (Arrays.ofFn 3#usize (fun k => Arrays.encode 2#usize (affine k))) (Arrays.encode 3#usize rate)
      (Arrays.ofFn 2#usize (fun k => Arrays.encode 3#usize (nonlinear k)))
      (ModeLeaves.wordOfFin 6#usize mode) (ModeLeaves.wordOfFin 3#usize i) (ModeLeaves.wordOfFin 3#usize j)
      (encodeNat rden) (encodeNat qden)=
      ok (.Ok (MomentLeaves.encodePolynomial (TensorModel.component affine rate nonlinear mode i j rden qden))) := by
  let step := TensorGrowth.stepIncrement (2^918) rden qden
  have step_bound : step<TensorUniversalBounds.tensorStepBound :=
    TensorGrowth.stepIncrement_lt_stepBound rden qden r_small q_small
  have zero_bound : TensorBounds.Bounded (fun _ _ => 0) 0 := by intro t d; simp
  have first := tensor_time_encoded (fun _ _ => 0) affine rate nonlinear mode i j rden qden 0 0 zero_bound
    (by omega) a_bound rate_bound n_bound r_small q_small
  have first_bound : TensorBounds.Bounded
      (TensorModel.timeUpdate (fun _ _ => 0) affine rate nonlinear mode i j rden qden 0) step := by
    simpa only [Nat.zero_add] using TensorGrowth.time_update_bounded (fun _ _ => 0) affine rate nonlinear mode i j rden qden 0
      0 (2^918) zero_bound a_bound rate_bound n_bound
  have second := tensor_time_encoded _ affine rate nonlinear mode i j rden qden 1 step first_bound
    (by omega) a_bound rate_bound n_bound r_small q_small
  have second_bound := TensorGrowth.time_update_bounded _ affine rate nonlinear mode i j rden qden 1
    step (2^918) first_bound a_bound rate_bound n_bound
  have last := tensor_time_encoded _ affine rate nonlinear mode i j rden qden 2 (step+step) second_bound
    (by omega) a_bound rate_bound n_bound r_small q_small
  unfold free_surface.complete_work.tensor_component
  rw (config := { transparency := .default }) [TensorLeaves.zero_encoded,bind_tc_ok,
    first,TensorBounds.continue_ok_polynomial,second,TensorBounds.continue_ok_polynomial,
    last,TensorBounds.continue_ok_polynomial]
  rfl

end
end Navier.CompleteWork.TensorBuild
