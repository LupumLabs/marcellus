import Navier.CompleteWorkWitness.ComponentCalls

/-! All54 component calls use the same candidate and the copied24-word test.
The source loops have exactly these prefix states, without dropping signed
cross terms or clamping any intermediate action. -/
namespace Navier.CompleteWorkWitness.AllCalls
open Aeneas Aeneas.Std Result WP NavierCompleteWorkSource
open Navier.CompleteWork Navier.CompleteWork.Representation
set_option autoImplicit false
set_option maxHeartbeats 8000000
noncomputable section

theorem mode_call (input : free_surface.complete_work.TriadCellInput)
    (test : SourceInput.SourceTest) (m : Fin 6) :
    free_surface.complete_work.paired_witness.mode_moments
      (RawMoments.state input test (m.val*9))
      (MomentCalls.affineArray input) (MomentCalls.rateArray input) test
      (ModeLeaves.wordOfFin 6#usize m) (encodeNat (CellBudget.rateDen input))
      (encodeNat (CellBudget.affineDen input))=
      ok (.Ok (RawMoments.state input test (m.val*9+9))) := by
  unfold free_surface.complete_work.paired_witness.mode_moments
  rw [MomentCalls.convection_call,bind_tc_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_ok]
  apply AggregateLoops.mode_accepting_prefix _ _ _ _ _ _ _
    (fun count => RawMoments.state input test (m.val*9+count)) 0#usize (by decide)
  intro index inside
  let c : Fin 9:=⟨index.val,inside⟩
  have same : ModeLeaves.wordOfFin 9#usize c=index := by
    apply UScalar.eq_of_val_eq
    exact ModeLeaves.wordOfFin_val _ _
  simpa only [same,Nat.add_assoc] using ComponentCalls.component_call input test m c

theorem initial_state (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    RawMoments.state input test 0=
      { trace:=free_surface.complete_work.arithmetic.Signed.ZERO,
        action:=free_surface.complete_work.arithmetic.Signed.ZERO,
        strain:=free_surface.complete_work.arithmetic.Signed.ZERO } := by
  simp only [RawMoments.state,AggregateModel.trace,AggregateModel.action,AggregateModel.strain,
    AggregateModel.prefix_zero,Arrays.zero_encoded]

theorem all_call (input : free_surface.complete_work.TriadCellInput) (test : SourceInput.SourceTest) :
    free_surface.complete_work.paired_witness.all_moments
      (MomentCalls.affineArray input) (MomentCalls.rateArray input) test
      (encodeNat (CellBudget.rateDen input)) (encodeNat (CellBudget.affineDen input))=
      ok (.Ok (RawMoments.state input test 54)) := by
  unfold free_surface.complete_work.paired_witness.all_moments
  rw [←initial_state input test]
  apply AggregateLoops.all_accepting_prefix _ _ _ _ _
    (fun count => RawMoments.state input test (count*9)) 0#usize (by decide)
  intro index inside
  let m : Fin 6:=⟨index.val,inside⟩
  have same : ModeLeaves.wordOfFin 6#usize m=index := by
    apply UScalar.eq_of_val_eq
    exact ModeLeaves.wordOfFin_val _ _
  simpa only [same,Nat.add_mul,Nat.one_mul] using mode_call input test m

end
end Navier.CompleteWorkWitness.AllCalls
