import Navier.FirstGateTransferSource.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact controls for guard uncertainty, terminal priority and physical holds. -/

namespace Navier.FirstGateTransferSource

open Aeneas.Std NavierFirstGateTransferSource
open Navier.SourceProofs.Handoff.Rounding Set

private def finishWindow : GuardWindow :=
  ⟨0x3fe8000000000000#u64, 0x3ff4000000000000#u64, 2#u8⟩

private def tickWindow : GuardWindow :=
  ⟨0x3ff0000000000000#u64, 0x3ff8000000000000#u64, 5#u8⟩

theorem overlapping_windows_refused :
    check_guard_before finishWindow tickWindow = .ok false := by rfl

theorem touching_nonsingleton_refused :
    check_guard_before
      ⟨0x3fe8000000000000#u64, 0x3ff0000000000000#u64, 2#u8⟩ tickWindow =
      .ok false := by rfl

private theorem finish_lower_finite : FiniteWord finishWindow.lower := by unfold FiniteWord; decide
private theorem finish_upper_finite : FiniteWord finishWindow.upper := by unfold FiniteWord; decide
private theorem tick_lower_finite : FiniteWord tickWindow.lower := by unfold FiniteWord; decide
private theorem tick_upper_finite : FiniteWord tickWindow.upper := by unfold FiniteWord; decide

/-- The same outward windows admit a finish before the hold or after it. -/
theorem overlapping_windows_allow_both_orders :
    ∃ first last tick : Root, first.kind = .finish ∧ last.kind = .finish ∧ tick.kind = .hold ∧
      WindowEncloses finishWindow first.time ∧ WindowEncloses finishWindow last.time ∧
      WindowEncloses tickWindow tick.time ∧ first.time < tick.time ∧ tick.time < last.time := by
  have early := seconds_strict finish_lower_finite tick_lower_finite (by decide)
  have late := seconds_strict tick_lower_finite finish_upper_finite (by decide)
  have endTick := seconds_strict tick_lower_finite tick_upper_finite (by decide)
  refine ⟨⟨seconds finishWindow.lower, .finish⟩, ⟨seconds finishWindow.upper, .finish⟩,
    ⟨seconds tickWindow.lower, .hold⟩, rfl, rfl, rfl, ?_, ?_, ?_, early, late⟩
  · exact ⟨finish_lower_finite, Or.inl finish_upper_finite, by decide,
      le_rfl, fun _ => (early.trans late).le⟩
  · exact ⟨finish_lower_finite, Or.inl finish_upper_finite, by decide,
      (early.trans late).le, fun _ => le_rfl⟩
  · exact ⟨tick_lower_finite, Or.inl tick_upper_finite, by decide,
      le_rfl, fun _ => endTick.le⟩

private def instant (priority : U8) : GuardWindow :=
  ⟨0x3ff0000000000000#u64, 0x3ff0000000000000#u64, priority⟩

theorem exact_tie_priorities :
    check_guard_before (instant 0#u8) (instant 2#u8) = .ok true ∧
    check_guard_before (instant 2#u8) (instant 4#u8) = .ok true ∧
    check_guard_before (instant 2#u8) (instant 5#u8) = .ok true ∧
    check_guard_before (instant 5#u8) (instant 5#u8) = .ok false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

namespace ClockControl

noncomputable section

/-- Start at `(0,-1/2)`, with unit lateral command until `switch`
and negative unit command thereafter. Ambient lateral velocity is zero. -/
def lateral (switch t : ℝ) : ℝ :=
  if t ≤ switch then t - 1 / 2 else 2 * switch - 1 / 2 - t

/-- Axial ambient velocity is one below the transverse interface and two
above it. The indicated crossing times are the zeros of `lateral`. -/
def axial (switch t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t
  else if t ≤ 2 * switch - 1 / 2 then 2 * t - 1 / 2
  else t + (2 * switch - 1)

theorem upper_sector {switch t : ℝ} (hs : 1 / 2 < switch) :
    0 < lateral switch t ↔ 1 / 2 < t ∧ t < 2 * switch - 1 / 2 := by
  by_cases before : t ≤ switch
  · rw [lateral, if_pos before]
    constructor
    · intro positive
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨above, _⟩
      linarith
  · rw [lateral, if_neg before]
    constructor
    · intro positive
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, below⟩
      linarith

theorem axial_in_upper_sector {switch t : ℝ}
    (lower : 1 / 2 ≤ t) (upper : t ≤ 2 * switch - 1 / 2) :
    axial switch t = 2 * t - 1 / 2 := by
  by_cases atLower : t ≤ 1 / 2
  · rw [axial, if_pos atLower]
    linarith
  · rw [axial, if_neg atLower, if_pos upper]

theorem axial_after_return {switch t : ℝ} (hs : 1 / 2 < switch)
    (after : 2 * switch - 1 / 2 ≤ t) : axial switch t = t + (2 * switch - 1) := by
  have pastEntry : ¬ t ≤ 1 / 2 := by linarith
  rw [axial, if_neg pastEntry]
  split <;> linarith

private def FirstSection (switch time : ℝ) : Prop :=
  axial switch time = 7 / 4 ∧ ∀ t ∈ Ico 0 time, axial switch t < 7 / 4

/-- The constant unit-speed reference switches at X = 1. The test reaches
that section at physical time 3/4, and reaches its own switch at X = 3/2. -/
theorem switch_sections_differ :
    axial 1 (3 / 4) = 1 ∧ axial (3 / 4) (3 / 4) = 1 ∧
      axial 1 1 = 3 / 2 ∧ (3 / 4 : ℝ) < 1 := by
  norm_num [axial]

theorem physical_clock_hits :
    FirstSection 1 (9 / 8) ∧ lateral 1 (9 / 8) = 3 / 8 ∧
      lateral 1 (9 / 8) ∈ Icc (5 / 16) (7 / 16) := by
  refine ⟨⟨by norm_num [axial], ?_⟩, by norm_num [lateral], by norm_num [lateral, mem_Icc]⟩
  intro t live
  have before := live.2
  unfold axial
  split_ifs <;> linarith

theorem copied_switch_section_misses :
    FirstSection (3 / 4) (5 / 4) ∧ lateral (3 / 4) (5 / 4) = -1 / 4 ∧
      lateral (3 / 4) (5 / 4) < 5 / 16 := by
  refine ⟨⟨by norm_num [axial], ?_⟩, by norm_num [lateral], by norm_num [lateral]⟩
  intro t live
  have before := live.2
  unfold axial
  split_ifs <;> linarith

end

end ClockControl

end Navier.FirstGateTransferSource
