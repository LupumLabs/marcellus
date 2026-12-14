import Navier.CompleteWorkWitness.MomentCalls
import Navier.CompleteWorkWitness.AggregateLoops
import Navier.CompleteWork.CellSourceLeaves

/-! The emitted component call advances the same three signed serial sums.
The trace branch is the actual normal-normal component, not a separately
provided stress or a separately reported scalar bound. -/
namespace Navier.CompleteWorkWitness.ComponentCalls
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 4096
noncomputable section

theorem add_exact (a b : ℤ)
    (ha : a.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hb : b.natAbs<Navier.FreeSurface.ResidualArithmetic.capacity)
    (hs : (a+b).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity) :
    free_surface.complete_work.add (encodeSigned a) (encodeSigned b) .Moment=
      ok (.Ok (encodeSigned (a+b))) := by
  rw [add_encoded a b ha hb]
  simp only [signedResult,if_pos hs]

theorem component_call (input : free_surface.complete_work.TriadCellInput)
    (test : SourceInput.SourceTest) (m : Fin 6) (c : Fin 9) :
    free_surface.complete_work.paired_witness.component_moments
      (RawMoments.state input test (m.val*9+c.val))
      (MomentCalls.affineArray input) (MomentCalls.rateArray input) (MomentCalls.nonlinearArray input m)
      test (ModeLeaves.wordOfFin 6#usize m) (ModeLeaves.wordOfFin 9#usize c)
      (encodeNat (CellBudget.rateDen input)) (encodeNat (CellBudget.affineDen input))=
      ok (.Ok (RawMoments.state input test (m.val*9+c.val+1))) := by
  let P:=RawMoments.candidate input
  let Q:=RawMoments.testTensor test
  let n:=m.val*9+c.val
  have old:=RawMoments.prefix_bounds input test n (by dsimp [n]; omega)
  have next:=RawMoments.prefix_bounds input test (n+1) (by dsimp [n]; omega)
  have trace_small:=CellSourceLeaves.below_capacity old.1 (by decide : 3712≤4096)
  have action_small:=CellSourceLeaves.below_capacity old.2.1 (by decide : 1942≤4096)
  have strain_small:=CellSourceLeaves.below_capacity old.2.2 (by decide : 172≤4096)
  have cc_small : (Moments.bilinear (P m c) (P m c)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt (AggregateModel.bilinear_bound _ _ (2^1840) (2^1840)
      (RawMoments.candidate_bound input m c) (RawMoments.candidate_bound input m c)) MomentCalls.capacity.2.2.1
  have ce_small : (Moments.bilinear (P m c) (Q m c)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt (AggregateModel.bilinear_bound _ _ (2^1840) (2^70)
      (RawMoments.candidate_bound input m c) (RawMoments.test_bound test m c)) MomentCalls.capacity.2.2.2.1
  have ee_small : (Moments.bilinear (Q m c) (Q m c)).natAbs<Navier.FreeSurface.ResidualArithmetic.capacity :=
    lt_of_le_of_lt (AggregateModel.bilinear_bound _ _ (2^70) (2^70)
      (RawMoments.test_bound test m c) (RawMoments.test_bound test m c)) MomentCalls.capacity.2.2.2.2
  have action_sum : (AggregateModel.action P Q n+Moments.bilinear (P m c) (Q m c)).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    rw [←RawMoments.action_step]
    exact CellSourceLeaves.below_capacity next.2.1 (by decide)
  have strain_sum : (AggregateModel.strain Q n+Moments.bilinear (Q m c) (Q m c)).natAbs<
      Navier.FreeSurface.ResidualArithmetic.capacity := by
    rw [←RawMoments.strain_step]
    exact CellSourceLeaves.below_capacity next.2.2 (by decide)
  have action_add:=add_exact _ _ action_small ce_small action_sum
  have strain_add:=add_exact _ _ strain_small ee_small strain_sum
  dsimp only [P,Q,n] at action_add strain_add
  obtain ⟨quotient,quotient_call,quotient_value⟩:=spec_imp_exists
    (Usize.div_spec (x:=ModeLeaves.wordOfFin 9#usize c) (y:=3#usize) (by scalar_tac))
  obtain ⟨remainder,remainder_call,remainder_value⟩:=spec_imp_exists
    (Usize.rem_spec (x:=ModeLeaves.wordOfFin 9#usize c) (y:=3#usize) (by scalar_tac))
  have quotient_same : quotient=ModeLeaves.wordOfFin 3#usize (TensorMomentIndex.componentChart c).1 := by
    apply UScalar.eq_of_val_eq
    rw [ModeLeaves.wordOfFin_val,quotient_value,ModeLeaves.wordOfFin_val]
    exact (TensorMomentIndex.componentChart_values c).1.symm
  have remainder_same : remainder=ModeLeaves.wordOfFin 3#usize (TensorMomentIndex.componentChart c).2 := by
    apply UScalar.eq_of_val_eq
    rw [ModeLeaves.wordOfFin_val,remainder_value,ModeLeaves.wordOfFin_val]
    exact (TensorMomentIndex.componentChart_values c).2.symm
  rw [quotient_same] at quotient_call
  rw [remainder_same] at remainder_call
  have condition : ModeLeaves.wordOfFin 9#usize c=8#usize ↔ c=8 := by
    constructor
    · intro same
      apply Fin.ext
      have values:=congrArg (fun w : Std.Usize => w.val) same
      change c.val=8 at values
      change c.val=8
      exact values
    · intro same
      subst c
      rfl
  unfold free_surface.complete_work.paired_witness.component_moments
  rw (config := { transparency := .default }) [quotient_call,bind_tc_ok,remainder_call,bind_tc_ok,
    MomentCalls.candidate_call,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  rw (config := { transparency := .default }) [MomentCalls.test_call,bind_tc_ok]
  simp only [bind_tc_ok]
  simp only [RawMoments.state]
  by_cases last : c=8
  · have trace_sum : (AggregateModel.trace P n+Moments.bilinear (P m c) (P m c)).natAbs<
        Navier.FreeSurface.ResidualArithmetic.capacity := by
      have step:=RawMoments.trace_step P m c
      rw [if_pos last] at step
      rw [←step]
      exact CellSourceLeaves.below_capacity next.1 (by decide)
    have trace_add:=add_exact _ _ trace_small cc_small trace_sum
    dsimp only [P,n] at trace_add
    rw [if_pos (condition.mpr last)]
    rw (config := { transparency := .default }) [MomentCalls.square_call,bind_tc_ok]
    simp only [bind_tc_ok]
    rw [trace_add,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := { transparency := .default }) [MomentCalls.action_call,bind_tc_ok]
    simp only [bind_tc_ok]
    rw [action_add,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := { transparency := .default }) [MomentCalls.strain_call,bind_tc_ok]
    simp only [bind_tc_ok]
    rw [strain_add,bind_tc_ok]
    simp only [bind_tc_ok]
    simp only [RawMoments.trace_step,if_pos last,RawMoments.action_step,RawMoments.strain_step]
  · rw [if_neg (fun eq => last (condition.mp eq))]
    rw (config := { transparency := .default }) [MomentCalls.action_call,bind_tc_ok]
    simp only [bind_tc_ok]
    rw [action_add,bind_tc_ok]
    simp only [bind_tc_ok]
    rw (config := { transparency := .default }) [MomentCalls.strain_call,bind_tc_ok]
    simp only [bind_tc_ok]
    rw [strain_add,bind_tc_ok]
    simp only [bind_tc_ok]
    simp only [RawMoments.trace_step,if_neg last,add_zero,
      RawMoments.action_step,RawMoments.strain_step]

end
end Navier.CompleteWorkWitness.ComponentCalls
