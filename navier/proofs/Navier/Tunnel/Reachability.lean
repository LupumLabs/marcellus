import Navier.Tunnel.Holds
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Empty-tunnel lateral probe

Exact real specification for constant ambient velocity `(wind, 0, 0)`. The
probe adds a bounded signed Y velocity and starts in the open lateral interval,
at a fixed interior Z. The finish plane is `distance` downstream of the start.
-/

namespace Navier.Tunnel

set_option autoImplicit false

noncomputable section

structure EmptyProbe where
  wind : ℝ
  distance : ℝ
  maxSpeed : ℝ
  startY : ℝ
  lowerWall : ℝ
  upperWall : ℝ
  horizon : ℝ
  wind_pos : 0 < wind
  distance_pos : 0 < distance
  maxSpeed_nonneg : 0 ≤ maxSpeed
  lower_lt_start : lowerWall < startY
  start_lt_upper : startY < upperWall
  horizon_pos : 0 < horizon

namespace EmptyProbe

def residenceTime (p : EmptyProbe) : ℝ := p.distance / p.wind

def axialProgress (p : EmptyProbe) (t : ℝ) : ℝ := p.wind * t

def lateralAt (p : EmptyProbe) (holds : List Hold) (t : ℝ) : ℝ :=
  p.startY + Hold.displacement (Hold.clip t holds)

def Inside (p : EmptyProbe) (y : ℝ) : Prop := p.lowerWall < y ∧ y < p.upperWall

def ClearUntil (p : EmptyProbe) (holds : List Hold) (t : ℝ) : Prop :=
  ∀ s, 0 ≤ s → s ≤ t → p.Inside (p.lateralAt holds s)

def FirstPlaneAt (p : EmptyProbe) (t : ℝ) : Prop :=
  0 ≤ t ∧ p.axialProgress t = p.distance ∧
    ∀ s, 0 ≤ s → s < t → p.axialProgress s < p.distance

/-- A simultaneous wall contact defeats the finish. A simultaneous horizon does not. -/
structure FirstFinishAt (p : EmptyProbe) (holds : List Hold) (t y : ℝ) : Prop where
  plane : p.FirstPlaneAt t
  scheduled : t ≤ Hold.durationSum holds
  before_horizon : t ≤ p.horizon
  clear : p.ClearUntil holds t
  position : p.lateralAt holds t = y

structure FirstWallAt (p : EmptyProbe) (holds : List Hold) (t y : ℝ) : Prop where
  time_nonneg : 0 ≤ t
  scheduled : t ≤ Hold.durationSum holds
  before_horizon : t ≤ p.horizon
  before_or_at_plane : p.axialProgress t ≤ p.distance
  earlier_clear : ∀ s, 0 ≤ s → s < t → p.Inside (p.lateralAt holds s)
  position : p.lateralAt holds t = y
  contact : y = p.lowerWall ∨ y = p.upperWall

def Reachable (p : EmptyProbe) (durations : List ℝ) (y : ℝ) : Prop :=
  ∃ holds : List Hold, holds.map Hold.duration = durations ∧
    Hold.CommandsSatisfy (fun c => |c| ≤ p.maxSpeed) holds ∧
    ∃ t, p.FirstFinishAt holds t y

def commandFor (p : EmptyProbe) (y : ℝ) : ℝ := (y - p.startY) / p.residenceTime

theorem residenceTime_pos (p : EmptyProbe) : 0 < p.residenceTime :=
  div_pos p.distance_pos p.wind_pos

theorem progress_at_residenceTime (p : EmptyProbe) :
    p.axialProgress p.residenceTime = p.distance := by
  rw [axialProgress, mul_comm, residenceTime, div_mul_cancel₀ _ p.wind_pos.ne']

theorem firstPlaneAt_iff (p : EmptyProbe) (t : ℝ) :
    p.FirstPlaneAt t ↔ t = p.residenceTime := by
  constructor
  · intro h
    apply (eq_div_iff p.wind_pos.ne').2
    simpa [axialProgress, mul_comm] using h.2.1
  · rintro rfl
    refine ⟨p.residenceTime_pos.le, p.progress_at_residenceTime, ?_⟩
    intro s _ hs
    rw [← p.progress_at_residenceTime]
    exact mul_lt_mul_of_pos_left hs p.wind_pos

theorem positive_axial_progress (p : EmptyProbe) {t : ℝ} (ht : 0 < t) :
    0 < p.axialProgress t := mul_pos p.wind_pos ht

theorem start_inside (p : EmptyProbe) : p.Inside p.startY :=
  ⟨p.lower_lt_start, p.start_lt_upper⟩

theorem inside_interpolate (p : EmptyProbe) {y a : ℝ}
    (hy : p.lowerWall ≤ y ∧ y ≤ p.upperWall) (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    p.Inside (p.startY + a * (y - p.startY)) := by
  constructor
  · have h := mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr p.lower_lt_start)
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hy.1)]
  · have h := mul_pos (sub_pos.mpr ha₁) (sub_pos.mpr p.start_lt_upper)
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr hy.2)]

theorem constant_lateralAt (p : EmptyProbe) {durations : List ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ durations.sum)
    (command : ℝ) :
    p.lateralAt (Hold.constant durations command) t = p.startY + command * t := by
  rw [lateralAt, (Hold.constant_clip_totals hd ht command).1, min_eq_left hs]

theorem firstWall_on_constant (p : EmptyProbe) {durations : List ℝ} {t command : ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (ht : 0 < t) (hs : t ≤ durations.sum)
    (hh : t ≤ p.horizon) (hp : t ≤ p.residenceTime)
    (hw : p.startY + command * t = p.lowerWall ∨ p.startY + command * t = p.upperWall) :
    p.FirstWallAt (Hold.constant durations command) t (p.startY + command * t) := by
  refine ⟨ht.le, by simpa [Hold.durationSum] using hs, hh, ?_, ?_,
    p.constant_lateralAt hd ht.le hs command, hw⟩
  · rw [← p.progress_at_residenceTime]
    exact mul_le_mul_of_nonneg_left hp p.wind_pos.le
  · intro s hs₀ hst
    have hwall : p.lowerWall ≤ p.startY + command * t ∧
        p.startY + command * t ≤ p.upperWall := by
      have hlohi := p.lower_lt_start.le.trans p.start_lt_upper.le
      rcases hw with h | h <;> simp [h, hlohi]
    rw [p.constant_lateralAt hd hs₀ (hst.le.trans hs) command]
    have hline : p.startY + command * s =
        p.startY + (s / t) * ((p.startY + command * t) - p.startY) := by
      field_simp [ht.ne']; ring
    rw [hline]
    exact p.inside_interpolate hwall (div_nonneg hs₀ ht.le) ((div_lt_one ht).2 hst)

theorem FirstFinishAt.excludes_wall {p : EmptyProbe} {holds : List Hold} {t y s z : ℝ}
    (hf : p.FirstFinishAt holds t y) : ¬ p.FirstWallAt holds s z := by
  intro hw
  have hprog : p.axialProgress s ≤ p.axialProgress t :=
    hf.plane.2.1 ▸ hw.before_or_at_plane
  have hst : s ≤ t := le_of_mul_le_mul_left hprog p.wind_pos
  have hi := hf.clear s hw.time_nonneg hst
  rw [hw.position] at hi
  rcases hw.contact with h | h
  · exact (ne_of_gt hi.1) h
  · exact (ne_of_lt hi.2) h

theorem FirstFinishAt.effort_lower {p : EmptyProbe} {holds : List Hold} {t y : ℝ}
    (hf : p.FirstFinishAt holds t y) (hd : Hold.DurationsNonneg holds) :
    |y - p.startY| ≤ Hold.effort (Hold.clip t holds) := by
  rw [← hf.position, lateralAt, add_sub_cancel_left]
  exact Hold.abs_displacement_le_effort (Hold.durationsNonneg_clip hd hf.plane.1)

theorem FirstFinishAt.endpoint_bound {p : EmptyProbe} {holds : List Hold} {t y : ℝ}
    (hf : p.FirstFinishAt holds t y) (hd : Hold.DurationsNonneg holds)
    (ha : Hold.CommandsSatisfy (fun c => |c| ≤ p.maxSpeed) holds) :
    |y - p.startY| ≤ p.maxSpeed * p.residenceTime := by
  have hclock := Hold.durationSum_clip hd hf.plane.1
  rw [min_eq_left hf.scheduled] at hclock
  have heffort := Hold.effort_le (Hold.durationsNonneg_clip hd hf.plane.1)
    (Hold.commandsSatisfy_clip ha t)
  rw [hclock] at heffort
  calc
    _ ≤ p.maxSpeed * t := (hf.effort_lower hd).trans heffort
    _ = _ := by rw [(p.firstPlaneAt_iff t).1 hf.plane]

theorem constant_command_witness (p : EmptyProbe) {durations : List ℝ} {y : ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (hs : p.residenceTime ≤ durations.sum)
    (hh : p.residenceTime ≤ p.horizon) (hb : |y - p.startY| ≤ p.maxSpeed * p.residenceTime)
    (hy : p.Inside y) :
    |p.commandFor y| ≤ p.maxSpeed ∧
      p.FirstFinishAt (Hold.constant durations (p.commandFor y)) p.residenceTime y ∧
      Hold.effort (Hold.clip p.residenceTime (Hold.constant durations (p.commandFor y))) =
        |y - p.startY| := by
  have ht := p.residenceTime_pos
  have hland : p.commandFor y * p.residenceTime = y - p.startY :=
    div_mul_cancel₀ _ ht.ne'
  refine ⟨?_, ⟨(p.firstPlaneAt_iff _).2 rfl, by simpa [Hold.durationSum] using hs,
    hh, ?_, ?_⟩, ?_⟩
  · rw [commandFor, abs_div, abs_of_pos ht]
    exact (div_le_iff₀ ht).2 hb
  · intro s hs₀ hst
    rw [p.constant_lateralAt hd hs₀ (hst.trans hs)]
    rcases hst.lt_or_eq with hst | rfl
    · have hline : p.commandFor y * s = (s / p.residenceTime) * (y - p.startY) := by
        unfold commandFor
        ring
      rw [hline]
      exact p.inside_interpolate ⟨hy.1.le, hy.2.le⟩ (div_nonneg hs₀ ht.le)
        ((div_lt_one ht).2 hst)
    · rw [hland, add_sub_cancel]
      exact hy
  · rw [p.constant_lateralAt hd ht.le hs, hland, add_sub_cancel]
  · calc
      _ = |p.commandFor y| * p.residenceTime := by
        rw [(Hold.constant_clip_totals hd ht.le _).2, min_eq_left hs]
      _ = |p.commandFor y * p.residenceTime| := by rw [abs_mul, abs_of_pos ht]
      _ = _ := by rw [hland]

theorem reachable_iff (p : EmptyProbe) {durations : List ℝ} {y : ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) :
    p.Reachable durations y ↔ p.residenceTime ≤ durations.sum ∧
      p.residenceTime ≤ p.horizon ∧ |y - p.startY| ≤ p.maxSpeed * p.residenceTime ∧
      p.Inside y := by
  constructor
  · rintro ⟨holds, hschedule, ha, t, hf⟩
    have hd' : Hold.DurationsNonneg holds := by
      intro hold hh
      exact hd hold.duration (hschedule ▸ List.mem_map_of_mem hh)
    have ht := (p.firstPlaneAt_iff t).1 hf.plane
    have hs := hf.scheduled
    rw [ht, Hold.durationSum, hschedule] at hs
    exact ⟨hs, ht ▸ hf.before_horizon, hf.endpoint_bound hd' ha,
      hf.position ▸ hf.clear t hf.plane.1 le_rfl⟩
  · rintro ⟨hs, hh, hb, hy⟩
    obtain ⟨hc, hf, _⟩ := p.constant_command_witness hd hs hh hb hy
    exact ⟨Hold.constant durations (p.commandFor y), Hold.map_duration_constant _ _,
      Hold.commandsSatisfy_constant (accept := fun c => |c| ≤ p.maxSpeed) hc _,
      p.residenceTime, hf⟩

theorem reachable_endpoint_interval (p : EmptyProbe) {durations : List ℝ}
    (hd : ∀ d ∈ durations, 0 ≤ d) (hs : p.residenceTime ≤ durations.sum)
    (hh : p.residenceTime ≤ p.horizon) :
    {y | p.Reachable durations y} =
      Set.Icc (p.startY - p.maxSpeed * p.residenceTime)
        (p.startY + p.maxSpeed * p.residenceTime) ∩ Set.Ioo p.lowerWall p.upperWall := by
  ext y
  change p.Reachable durations y ↔
    ((p.startY - p.maxSpeed * p.residenceTime ≤ y ∧
      y ≤ p.startY + p.maxSpeed * p.residenceTime) ∧ p.Inside y)
  rw [p.reachable_iff hd]
  simp only [hs, hh, true_and, abs_le]
  constructor <;> rintro ⟨⟨hlo, hhi⟩, hin⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hin⟩

theorem reachable_fixed_tick_iff (p : EmptyProbe) {tick y : ℝ} (htick : 0 < tick) :
    (∃ n : ℕ, p.Reachable (List.replicate n tick) y) ↔
      p.residenceTime ≤ p.horizon ∧ |y - p.startY| ≤ p.maxSpeed * p.residenceTime ∧
      p.Inside y := by
  have hd (n : ℕ) : ∀ d ∈ List.replicate n tick, 0 ≤ d := by
    intro d hm
    rw [List.eq_of_mem_replicate hm]
    exact htick.le
  constructor
  · rintro ⟨n, h⟩
    exact ((p.reachable_iff (hd n)).1 h).2
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_ge (p.residenceTime / tick)
    refine ⟨n, (p.reachable_iff (hd n)).2 ⟨?_, h⟩⟩
    simpa [List.sum_replicate, nsmul_eq_mul] using (div_le_iff₀ htick).1 hn

end EmptyProbe

end

end Navier.Tunnel

/-- info: 'Navier.Tunnel.EmptyProbe.firstPlaneAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.firstPlaneAt_iff

/-- info: 'Navier.Tunnel.EmptyProbe.firstWall_on_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.firstWall_on_constant

/-- info: 'Navier.Tunnel.EmptyProbe.FirstFinishAt.excludes_wall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.FirstFinishAt.excludes_wall

/-- info: 'Navier.Tunnel.EmptyProbe.FirstFinishAt.endpoint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.FirstFinishAt.endpoint_bound

/-- info: 'Navier.Tunnel.EmptyProbe.constant_command_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.constant_command_witness

/-- info: 'Navier.Tunnel.EmptyProbe.reachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.reachable_iff

/-- info: 'Navier.Tunnel.EmptyProbe.reachable_endpoint_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.reachable_endpoint_interval

/-- info: 'Navier.Tunnel.EmptyProbe.reachable_fixed_tick_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.EmptyProbe.reachable_fixed_tick_iff
