import Navier.Endpoint.JointGuard.BenchmarkContact
import Navier.Endpoint.JointGuard.BenchmarkReplay

/-! The checked 160-cell replay supplies the companion margin for first contact at a remesh. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

open Set
open scoped NNReal

noncomputable section

/-- With the first parameter fixed at zero, the second still ranges over the full box. -/
def zeroAReplayFamily : ReferenceFamily ℝ (0 : ℝ) where
  members := {b | |b| ≤ 1 / 100}
  reference_mem := by norm_num

/-- Each replay window contributes its own closed interval in physical time. -/
def replayCover160 : ClosedCover 160 0 1 where
  left c := (c.val : ℝ) / 160
  right c := ((c.val : ℝ) + 1) / 160
  covers := by
    intro t inRoute
    have boundA : |(0 : ℝ)| ≤ 1 / 20 := by norm_num
    have boundB : |(0 : ℝ)| ≤ 1 / 100 := by norm_num
    obtain ⟨s, _, _, time⟩ := Sample.covers_route (N := 160) (positive := by decide) boundA boundB inRoute
    refine ⟨s.window.cast (windows_length 160 (by decide)), ?_⟩
    change t ∈ Icc ((s.window.val : ℝ) / 160) (((s.window.val : ℝ) + 1) / 160)
    rw [← time, Sample.time]
    exact ⟨div_le_div_of_nonneg_right (by linarith only [s.phaseBound.1]) (by norm_num),
      div_le_div_of_nonneg_right (by linarith only [s.phaseBound.2]) (by norm_num)⟩

private def replayIndex160 (c : Fin 160) : Fin (windows 160 (by decide)).length :=
  c.cast (windows_length 160 (by decide)).symm

private abbrev WindowSample160 (c : Fin 160) :=
  {s : Sample 160 (by decide) // s.window = replayIndex160 c ∧ s.a = 0}

private theorem covers_closed_window160 (c : Fin 160) {b t : ℝ} (bBound : |b| ≤ 1 / 100)
    (inCell : t ∈ Icc (replayCover160.left c) (replayCover160.right c)) :
    ∃ row : WindowSample160 c, row.val.b = b ∧ row.val.time = t := by
  have boundA : |(0 : ℝ)| ≤ 1 / 20 := by norm_num
  obtain ⟨s, window, sameA, sameB, time⟩ := Sample.covers_window (replayIndex160 c) boundA bBound inCell
  exact ⟨⟨s, window, sameA⟩, sameB, time⟩

private theorem selected_guard_at_zero_a (b t : ℝ) :
    physicalGuardPair 0 b t 0 = (t - 1 / 2) / 12 := by
  change physicalGuardOne 0 b t = _
  simp only [physical_guard_one, zero_div, add_zero]

/-- The checked minimum after one outward charge. -/
def replayReserve160 : ℝ := (12943391999 : ℝ) / 1310720000000 - directionalBudget 160

theorem replayReserve160_pos : 0 < replayReserve160 := by
  norm_num [replayReserve160, directionalBudget]

/-- The selected guard is evaluated at its exact physical value. The companion gap comes
from the finite-volume reconstruction on the same window and parameter pair. -/
def replayGapCertificate160 : StoredGapCertificate zeroAReplayFamily (physicalGuardPair 0) 0
    replayCover160 (fun _ _ => replayReserve160) where
  Row := WindowSample160
  storedK _ row := (row.val.time - 1 / 2) / 12
  storedGap _ row _ := row.val.numericalGap
  etaK _ := 0
  etaGap _ _ := ⟨directionalBudget 160, by norm_num [directionalBudget]⟩
  positive _ _ _ := replayReserve160_pos
  interpreted := by
    intro c b member t inCell
    obtain ⟨row, sameB, time⟩ := covers_closed_window160 c member inCell
    refine ⟨row, ?_, ?_⟩
    · change |physicalGuardPair 0 b t 0 - (row.val.time - 1 / 2) / 12| ≤ 0
      simp only [selected_guard_at_zero_a, time, sub_self, abs_zero, le_refl]
    · intro i different
      have upper := (abs_le.mp (rate_160 row.val)).2
      have sameGap : row.val.physicalGap =
          physicalGuardOne 0 b t - physicalGuardTwo 0 b t := by
        rw [Sample.physicalGap, row.property.2, sameB, time]
      fin_cases i
      · exact (different rfl).elim
      · change row.val.numericalGap - directionalBudget 160 ≤
          physicalGuardOne 0 b t - physicalGuardTwo 0 b t
        rw [← sameGap]
        linarith only [upper]
  checked := by
    intro c row _ i _
    change replayReserve160 + directionalBudget 160 ≤ row.val.numericalGap
    rw [replayReserve160, sub_add_cancel]
    exact numerical_lower_160 row.val

/-- At the remesh, the old finish of window 79 and the new start of window 80 each
give a checked sample and companion exclusion for the same physical history. -/
theorem replay_join_companion_160 (b : ℝ) (bBound : |b| ≤ 1 / 100) (afterJoin : Bool) :
    ∃ s : Sample 160 (by decide), s.window.val = (if afterJoin then 80 else 79) ∧
      s.phase = (if afterJoin then 0 else 1) ∧ s.a = 0 ∧ s.b = b ∧ s.time = 1 / 2 ∧
      replayReserve160 + directionalBudget 160 ≤ s.numericalGap ∧
      |s.numericalGap - s.physicalGap| ≤ directionalBudget 160 ∧
      physicalGuardPair 0 b (1 / 2) 1 ≤ -replayReserve160 := by
  let c : Fin 160 := if afterJoin then 80 else 79
  have inCell : (1 / 2 : ℝ) ∈ Icc (replayCover160.left c) (replayCover160.right c) := by
    cases afterJoin <;> norm_num [mem_Icc, replayCover160, c]
  obtain ⟨row, sameB, time⟩ := covers_closed_window160 c bBound inCell
  have index : row.val.window.val = (if afterJoin then 80 else 79) := by
    rw [row.property.1]
    cases afterJoin <;> rfl
  have phase : row.val.phase = (if afterJoin then (0 : ℝ) else 1) := by
    have equation := time
    change ((row.val.window.val : ℝ) + row.val.phase) / 160 = 1 / 2 at equation
    rw [index] at equation
    cases afterJoin <;> norm_num at equation ⊢ <;> linarith only [equation]
  have storedAntecedent : replayGapCertificate160.storedK c row ≤ replayGapCertificate160.etaK c := by
    change (row.val.time - 1 / 2) / 12 ≤ 0
    rw [time]
    norm_num
  have checked := replayGapCertificate160.checked c row storedAntecedent 1 (by decide)
  have antecedent : physicalGuardPair 0 b (1 / 2) 0 ≤ 0 := by
    rw [selected_guard_at_zero_a]
    norm_num
  have companion := replayGapCertificate160.isolates.companion c b bBound (1 / 2) inCell
    antecedent 1 (by decide)
  exact ⟨row.val, index, phase, row.property.2, sameB, time, checked, rate_160 row.val, companion⟩

/-- The replay certificate excludes the companion on the earlier prefix and at the
inclusive remesh time, yielding first reach and the complete first set. -/
theorem replay_first_contact_at_join_160 (b : ℝ) (bBound : |b| ≤ 1 / 100) :
    FirstContact (physicalGuardPair 0 b) 0 (1 / 2) ∧
      FirstReach.IsFirstReach (fun t => physicalGuardPair 0 b t 0) 0 (1 / 2) ∧
      physicalGuardPair 0 b (1 / 2) 0 = 0 ∧ contactLabels (physicalGuardPair 0 b) (1 / 2) = {0} := by
  let isolation := replayGapCertificate160.isolates
  have zero : physicalGuardPair 0 b (1 / 2) 0 = 0 := by
    rw [selected_guard_at_zero_a]
    norm_num
  have first : FirstContact (physicalGuardPair 0 b) 0 (1 / 2) := by
    refine ⟨by norm_num, ⟨0, zero.ge⟩, ?_⟩
    intro t earlier i
    have lead : physicalGuardPair 0 b t 0 < 0 := by
      rw [selected_guard_at_zero_a]
      exact div_neg_of_neg_of_pos (sub_neg.mpr earlier.2) (by norm_num)
    by_cases selected : i = 0
    · simpa only [selected] using lead
    · have inRoute : t ∈ Icc (0 : ℝ) 1 := ⟨earlier.1, earlier.2.le.trans (by norm_num)⟩
      obtain ⟨c, inCell⟩ := replayCover160.covers t inRoute
      exact (isolation.companion c b bBound t inCell lead.le i selected).trans_lt
        (neg_neg_of_pos (isolation.positive c i selected))
  exact ⟨first, isolation.refineAt bBound (by norm_num [mem_Icc]) first zero.le⟩

end

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
