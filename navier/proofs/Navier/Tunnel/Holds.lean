import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact kinematics of finitely many held lateral commands. -/

namespace Navier.Tunnel

set_option autoImplicit false

noncomputable section

structure Hold where
  duration : ℝ
  command : ℝ

namespace Hold

def durationSum (holds : List Hold) : ℝ := (holds.map Hold.duration).sum

def displacement (holds : List Hold) : ℝ :=
  (holds.map fun hold => hold.command * hold.duration).sum

def effort (holds : List Hold) : ℝ :=
  (holds.map fun hold => |hold.command| * hold.duration).sum

def DurationsNonneg (holds : List Hold) : Prop := ∀ hold ∈ holds, 0 ≤ hold.duration

def CommandsSatisfy (accept : ℝ → Prop) (holds : List Hold) : Prop :=
  ∀ hold ∈ holds, accept hold.command

/-- Use only the duration up to `remaining`. Zero durations after the event add no motion. -/
def clip (remaining : ℝ) : List Hold → List Hold
  | [] => []
  | hold :: rest =>
    let used := min hold.duration remaining
    { hold with duration := used } :: clip (remaining - used) rest

theorem durationSum_nonneg {holds : List Hold} (hd : DurationsNonneg holds) :
    0 ≤ durationSum holds := by
  induction holds with
  | nil => simp [durationSum]
  | cons hold rest ih =>
    exact add_nonneg (hd hold (by simp)) (ih fun h hh => hd h (by simp [hh]))

theorem durationSum_clip {holds : List Hold} (hd : DurationsNonneg holds)
    {t : ℝ} (ht : 0 ≤ t) : durationSum (clip t holds) = min t (durationSum holds) := by
  induction holds generalizing t with
  | nil => simp [clip, durationSum, min_eq_right ht]
  | cons hold rest ih =>
    have hrest : DurationsNonneg rest := fun h hh => hd h (by simp [hh])
    change min hold.duration t + durationSum (clip (t - min hold.duration t) rest) =
      min t (hold.duration + durationSum rest)
    rw [ih hrest (sub_nonneg.mpr (min_le_right _ _))]
    by_cases h : t ≤ hold.duration
    · rw [min_eq_right h, sub_self, min_eq_left (durationSum_nonneg hrest), add_zero,
        min_eq_left (h.trans (le_add_of_nonneg_right (durationSum_nonneg hrest)))]
    · rw [min_eq_left (le_of_not_ge h), add_min, add_sub_cancel]

theorem durationsNonneg_clip {holds : List Hold} (hd : DurationsNonneg holds)
    {t : ℝ} (ht : 0 ≤ t) : DurationsNonneg (clip t holds) := by
  induction holds generalizing t with
  | nil => simp [clip, DurationsNonneg]
  | cons hold rest ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact le_min (hd hold (by simp)) ht
    · exact ih (fun k hk => hd k (by simp [hk])) (sub_nonneg.mpr (min_le_right _ _)) h hh

theorem commandsSatisfy_clip {holds : List Hold} {accept : ℝ → Prop}
    (ha : CommandsSatisfy accept holds) (t : ℝ) : CommandsSatisfy accept (clip t holds) := by
  induction holds generalizing t with
  | nil => simp [clip, CommandsSatisfy]
  | cons hold rest ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact ha hold (by simp)
    · exact ih (fun k hk => ha k (by simp [hk])) _ h hh

theorem abs_displacement_le_effort {holds : List Hold} (hd : DurationsNonneg holds) :
    |displacement holds| ≤ effort holds := by
  induction holds with
  | nil => simp [displacement, effort]
  | cons hold rest ih =>
    change |hold.command * hold.duration + displacement rest| ≤
      |hold.command| * hold.duration + effort rest
    calc
      _ ≤ |hold.command * hold.duration| + |displacement rest| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (hd hold (by simp))]
        exact add_le_add_right (ih fun h hh => hd h (by simp [hh])) _

theorem effort_le {holds : List Hold} {v : ℝ} (hd : DurationsNonneg holds)
    (ha : CommandsSatisfy (fun c => |c| ≤ v) holds) :
    effort holds ≤ v * durationSum holds := by
  induction holds with
  | nil => simp [effort, durationSum]
  | cons hold rest ih =>
    change |hold.command| * hold.duration + effort rest ≤ v * (hold.duration + durationSum rest)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (ha hold (by simp)) (hd hold (by simp)))
      (ih (fun h hh => hd h (by simp [hh])) (fun h hh => ha h (by simp [hh])))

def constant (durations : List ℝ) (command : ℝ) : List Hold :=
  durations.map fun d => ⟨d, command⟩

@[simp] theorem map_duration_constant (durations : List ℝ) (command : ℝ) :
    (constant durations command).map Hold.duration = durations := by
  simp [constant, List.map_map, Function.comp_def]

theorem durationsNonneg_constant {durations : List ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (command : ℝ) :
    DurationsNonneg (constant durations command) := by
  intro hold hh
  have h := List.mem_map_of_mem (f := Hold.duration) hh
  rw [map_duration_constant] at h
  exact hd hold.duration h

theorem commandsSatisfy_constant {accept : ℝ → Prop} {command : ℝ}
    (hc : accept command) (durations : List ℝ) :
    CommandsSatisfy accept (constant durations command) := by
  intro hold hh
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hh
  exact hc

private theorem constant_totals {holds : List Hold} {command : ℝ}
    (hc : CommandsSatisfy (· = command) holds) :
    displacement holds = command * durationSum holds ∧
      effort holds = |command| * durationSum holds := by
  induction holds with
  | nil => simp [displacement, effort, durationSum]
  | cons hold rest ih =>
    obtain ⟨hdisp, heffort⟩ := ih fun h hh => hc h (by simp [hh])
    have hhead := hc hold (by simp)
    constructor
    · change hold.command * hold.duration + displacement rest =
        command * (hold.duration + durationSum rest)
      rw [hhead, hdisp, mul_add]
    · change |hold.command| * hold.duration + effort rest =
        |command| * (hold.duration + durationSum rest)
      rw [hhead, heffort, mul_add]

theorem constant_clip_totals {durations : List ℝ} (hd : ∀ d ∈ durations, 0 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (command : ℝ) :
    displacement (clip t (constant durations command)) = command * min t durations.sum ∧
      effort (clip t (constant durations command)) = |command| * min t durations.sum := by
  have hclock := durationSum_clip (durationsNonneg_constant hd command) ht
  have h := constant_totals (commandsSatisfy_clip (commandsSatisfy_constant
    (accept := (· = command)) rfl durations) t)
  rw [hclock] at h
  simpa [durationSum] using h

end Hold

end

end Navier.Tunnel

/-- info: 'Navier.Tunnel.Hold.durationSum_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Hold.durationSum_clip

/-- info: 'Navier.Tunnel.Hold.abs_displacement_le_effort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Hold.abs_displacement_le_effort

/-- info: 'Navier.Tunnel.Hold.effort_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Hold.effort_le
