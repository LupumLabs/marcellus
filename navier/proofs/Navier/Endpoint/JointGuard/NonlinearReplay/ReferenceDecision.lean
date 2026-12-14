import Navier.Endpoint.JointGuard.NonlinearReplay.CheckedReference
import Navier.Endpoint.JointGuard.NonlinearReplay.SymmetricIsolation

/-! The checked 88-cell route covers the physical bracket and both sides of its cut. -/

namespace Navier.Endpoint.JointGuard.NonlinearReplay.ReferenceDecision

open Set CheckedReference
open scoped NNReal

noncomputable section

def affineLeadingAllowance : ℝ≥0 := ⟨1 / 1000, by norm_num⟩

theorem targets : MeetsBracketTargets blocks := (bracket_targets_iff 11).mpr le_rfl

def query (k : Fin 55) (elapsed : Icc (0 : ℝ) (replayWindow blocks)) :
    SymmetricIsolation.Query blocks (tickTime blocks k.val + (elapsed : ℝ)) :=
  let window := referenceWindow k
  .window window.replay window.step elapsed

private theorem offset_covered {t : ℝ} (within : t ∈ Icc (3 / 8) (5 / 8)) :
    ∃ (k : Fin 55) (elapsed : Icc (0 : ℝ) (replayWindow blocks)),
      tickTime blocks k.val + (elapsed : ℝ) = t := by
  obtain ⟨k, _, withinPrefix, kWindow⟩ := SymmetricIsolation.window_at_88 within
  have before : tickTime blocks k.val ≤ t := kWindow.1
  have after : t ≤ tickTime blocks k.val + replayWindow blocks := by
    change t ≤ ((k.val : ℝ) / 88) + 1 / 88
    linarith only [kWindow.2]
  exact ⟨⟨k.val, withinPrefix⟩, ⟨t - tickTime blocks k.val, sub_nonneg.mpr before, by linarith only [after]⟩,
    by simp⟩

def row (k : Fin 55) (elapsed : Icc (0 : ℝ) (replayWindow blocks))
    (within : tickTime blocks k.val + (elapsed : ℝ) ∈ Icc (3 / 8) (5 / 8)) :
    SymmetricIsolation.Row blocks affineLeadingAllowance where
  time := tickTime blocks k.val + (elapsed : ℝ)
  within := within
  query := query k elapsed
  affineLeading := (abs_le.mp (window_affine_bounds k elapsed).2).2
  affineGap := (window_affine_bounds k elapsed).1

theorem covers :
    ∀ t ∈ Icc (3 / 8) (5 / 8), ∃ witness : SymmetricIsolation.Row blocks affineLeadingAllowance,
      witness.time = t := by
  intro t within
  obtain ⟨k, elapsed, clock⟩ := offset_covered within
  exact ⟨row k elapsed (clock.symm ▸ within), clock⟩

def leftTrace : SymmetricIsolation.Row blocks affineLeadingAllowance :=
  row 43 ⟨replayWindow blocks, (replayWindow_pos blocks).le, le_rfl⟩ (by
    change (43 / 88 : ℝ) + 1 / 88 ∈ Icc (3 / 8) (5 / 8)
    norm_num)

def rightTrace : SymmetricIsolation.Row blocks affineLeadingAllowance :=
  row 44 ⟨0, le_rfl, (replayWindow_pos blocks).le⟩ (by
    change (44 / 88 : ℝ) + 0 ∈ Icc (3 / 8) (5 / 8)
    norm_num)

theorem cut_traces (h : SymmetricPhysical.History) :
    (referenceWindow 44).step.partialStates ⟨0, le_rfl, (replayWindow_pos blocks).le⟩ =
        ((referenceWindow 43).step.partialStates ⟨replayWindow blocks, (replayWindow_pos blocks).le, le_rfl⟩).remap ∧
      leftTrace.time = 1 / 2 ∧ rightTrace.time = 1 / 2 ∧
      bracketLowerGap blocks ≤ leftTrace.query.gap ∧ bracketLowerGap blocks ≤ rightTrace.query.gap ∧
      leftTrace.query.leading - SymmetricPhysical.leading h (1 / 2) ≤ SymmetricIsolation.leadingAllowance affineLeadingAllowance ∧
      rightTrace.query.leading - SymmetricPhysical.leading h (1 / 2) ≤ SymmetricIsolation.leadingAllowance affineLeadingAllowance ∧
      leftTrace.query.gap - (SymmetricPhysical.leading h (1 / 2) - SymmetricPhysical.companion h (1 / 2)) ≤
        bracketUpperError blocks ∧
      rightTrace.query.gap - (SymmetricPhysical.leading h (1 / 2) - SymmetricPhysical.companion h (1 / 2)) ≤
        bracketUpperError blocks := by
  have leftClock : leftTrace.time = 1 / 2 := by change (43 / 88 : ℝ) + 1 / 88 = 1 / 2; norm_num
  have rightClock : rightTrace.time = 1 / 2 := by change (44 / 88 : ℝ) + 0 = 1 / 2; norm_num
  have left := leftTrace.query.signed_bounds h leftTrace.within _ leftTrace.affineLeading leftTrace.affineGap
  have right := rightTrace.query.signed_bounds h rightTrace.within _ rightTrace.affineLeading rightTrace.affineGap
  refine ⟨?_, leftClock, rightClock, left.2.1, right.2.1,
    by simpa only [leftClock] using left.1, by simpa only [rightClock] using right.1,
    by simpa only [leftClock] using left.2.2, by simpa only [rightClock] using right.2.2⟩
  simpa only [AcceptedStep.partialStates_zero, AcceptedStep.partialStates_full] using reference_switch

theorem first_contact (h : SymmetricPhysical.History) :
    ∃ t ∈ Icc (3 / 8) (5 / 8), FirstContact (SymmetricPhysical.guard h) 0 t ∧
      SymmetricPhysical.guard h t 0 = 0 ∧ contactLabels (SymmetricPhysical.guard h) t = {0} := by
  obtain ⟨t, within, first, _, zero, labels⟩ :=
    SymmetricIsolation.first_contact (reference := h) affineLeadingAllowance targets covers h (mem_univ h)
  exact ⟨t, within, first, zero, labels⟩

end

end Navier.Endpoint.JointGuard.NonlinearReplay.ReferenceDecision
