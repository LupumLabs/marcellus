import Navier.Tunnel.Scoring

/-! Exact regression fixtures for the empty-tunnel probe. -/

namespace Navier.Tunnel.Examples

set_option autoImplicit false

noncomputable section

open EmptyProbe

def decimalProbe : EmptyProbe where
  wind := 2
  distance := 356 / 1000
  maxSpeed := 1 / 2
  startY := 0
  lowerWall := -1
  upperWall := 1
  horizon := 1
  wind_pos := by norm_num
  distance_pos := by norm_num
  maxSpeed_nonneg := by norm_num
  lower_lt_start := by norm_num
  start_lt_upper := by norm_num
  horizon_pos := by norm_num

def decimalSchedule : List ℝ := [1 / 10, 1 / 10]

private theorem decimalSchedule_nonneg : ∀ d ∈ decimalSchedule, 0 ≤ d := by
  intro d hd
  have he : d = 1 / 10 := by simpa [decimalSchedule] using hd
  rw [he]
  norm_num

theorem decimal_exit_time : decimalProbe.residenceTime = 178 / 1000 := by
  norm_num [decimalProbe, residenceTime]

theorem decimal_final_tick_clipped :
    (Hold.clip decimalProbe.residenceTime (Hold.constant decimalSchedule (1 / 2))).map
      Hold.duration = [1 / 10, 78 / 1000] := by
  norm_num [decimal_exit_time, Hold.clip, Hold.constant, decimalSchedule, min_def]

theorem decimal_reachable_iff (y : ℝ) :
    decimalProbe.Reachable decimalSchedule y ↔ |y| ≤ 89 / 1000 := by
  rw [decimalProbe.reachable_iff decimalSchedule_nonneg, decimal_exit_time]
  norm_num [decimalProbe, decimalSchedule, Inside]
  intro h
  have hb := abs_le.mp h
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

theorem decimal_held_command_lands :
    decimalProbe.FirstFinishAt (Hold.constant decimalSchedule (1 / 2))
      (178 / 1000) (89 / 1000) ∧
    Hold.effort (Hold.clip (178 / 1000) (Hold.constant decimalSchedule (1 / 2))) = 89 / 1000 := by
  have hc : decimalProbe.commandFor (89 / 1000) = 1 / 2 := by
    rw [commandFor, decimal_exit_time]
    norm_num [decimalProbe]
  obtain ⟨_, hf, he⟩ := decimalProbe.constant_command_witness (y := 89 / 1000)
    decimalSchedule_nonneg (by norm_num [decimal_exit_time, decimalSchedule])
    (by rw [decimal_exit_time]; norm_num [decimalProbe])
    (by rw [decimal_exit_time]; norm_num [decimalProbe]) (by norm_num [Inside, decimalProbe])
  rw [hc, decimal_exit_time] at hf he
  exact ⟨hf, by norm_num [decimalProbe] at he ⊢; exact he⟩

theorem axial_stationkeeping_impossible :
    decimalProbe.maxSpeed < decimalProbe.wind ∧
      (∀ t : ℝ, 0 < t → decimalProbe.axialProgress t ≠ 0) ∧
      decimalProbe.Reachable decimalSchedule 0 := by
  refine ⟨by norm_num [decimalProbe], ?_, (decimal_reachable_iff 0).2 (by norm_num)⟩
  exact fun _ ht => (decimalProbe.positive_axial_progress ht).ne'

theorem full_ticks_overshoot_plane :
    decimalProbe.axialProgress decimalSchedule.sum = 2 / 5 ∧
      decimalProbe.lateralAt (Hold.constant decimalSchedule (1 / 2)) decimalSchedule.sum =
        1 / 10 ∧ ¬ decimalProbe.Reachable decimalSchedule (1 / 10) := by
  refine ⟨by norm_num [axialProgress, decimalProbe, decimalSchedule], ?_, ?_⟩
  · rw [decimalProbe.constant_lateralAt decimalSchedule_nonneg
      (by norm_num [decimalSchedule]) le_rfl]
    norm_num [decimalProbe, decimalSchedule]
  · rw [decimal_reachable_iff]
    norm_num

theorem over_limit_command_would_escape_interval :
    decimalProbe.lateralAt (Hold.constant decimalSchedule 1) decimalProbe.residenceTime =
      178 / 1000 ∧ ¬ decimalProbe.Reachable decimalSchedule (178 / 1000) := by
  constructor
  · rw [decimalProbe.constant_lateralAt decimalSchedule_nonneg decimalProbe.residenceTime_pos.le
      (by norm_num [decimal_exit_time, decimalSchedule]), decimal_exit_time]
    norm_num [decimalProbe]
  · rw [decimal_reachable_iff]
    norm_num

def binaryProbe : EmptyProbe where
  wind := 2
  distance := 1 / 2
  maxSpeed := 1 / 2
  startY := 0
  lowerWall := -1
  upperWall := 1
  horizon := 1 / 4
  wind_pos := by norm_num
  distance_pos := by norm_num
  maxSpeed_nonneg := by norm_num
  lower_lt_start := by norm_num
  start_lt_upper := by norm_num
  horizon_pos := by norm_num

def binarySchedule : List ℝ := [1 / 8, 1 / 8]

private theorem binarySchedule_nonneg : ∀ d ∈ binarySchedule, 0 ≤ d := by
  intro d hd
  have he : d = 1 / 8 := by simpa [binarySchedule] using hd
  rw [he]
  norm_num

theorem binary_gate_includes_edge_on_horizon :
    binaryProbe.GateReachable binarySchedule (3 / 16) (1 / 16) ∧
      ¬ binaryProbe.GateReachable binarySchedule (7 / 32) (1 / 16) := by
  constructor
  · rw [binaryProbe.gate_reachable_of_interior_target binarySchedule_nonneg
      (by norm_num [binaryProbe, Inside]) (by norm_num)]
    norm_num [binaryProbe, binarySchedule, residenceTime]
  · rw [binaryProbe.gate_reachable_of_interior_target binarySchedule_nonneg
      (by norm_num [binaryProbe, Inside]) (by norm_num)]
    norm_num [binaryProbe, binarySchedule, residenceTime]

def wallTieProbe : EmptyProbe :=
  { binaryProbe with
    upperWall := 1 / 8
    start_lt_upper := by norm_num [binaryProbe] }

theorem wall_tie_beats_finish :
    wallTieProbe.FirstWallAt (Hold.constant binarySchedule (1 / 2)) (1 / 4) (1 / 8) ∧
      ¬ wallTieProbe.FirstFinishAt (Hold.constant binarySchedule (1 / 2)) (1 / 4) (1 / 8) ∧
      ¬ wallTieProbe.Reachable binarySchedule (1 / 8) := by
  have hw := wallTieProbe.firstWall_on_constant (command := 1 / 2) (t := 1 / 4)
    binarySchedule_nonneg (by norm_num) (by norm_num [binarySchedule])
    (by norm_num [wallTieProbe, binaryProbe])
    (by norm_num [wallTieProbe, binaryProbe, residenceTime])
    (by norm_num [wallTieProbe, binaryProbe])
  have hy : wallTieProbe.startY + (1 / 2) * (1 / 4) = 1 / 8 := by
    norm_num [wallTieProbe, binaryProbe]
  rw [hy] at hw
  exact ⟨hw, fun hf => hf.excludes_wall hw,
    fun hr => (lt_irrefl (1 / 8 : ℝ)) ((wallTieProbe.reachable_iff binarySchedule_nonneg).1 hr).2.2.2.2⟩

def retreatProbe : EmptyProbe :=
  { binaryProbe with
    upperWall := 1 / 16
    start_lt_upper := by norm_num [binaryProbe] }

def retreatHolds : List Hold := [⟨1 / 8, 1 / 2⟩, ⟨1 / 8, -1 / 2⟩]

theorem retreat_endpoint_is_not_finish :
    retreatProbe.lateralAt retreatHolds (1 / 4) = 0 ∧
      ¬ retreatProbe.FirstFinishAt retreatHolds (1 / 4) 0 := by
  constructor
  · norm_num [retreatProbe, binaryProbe, retreatHolds, lateralAt, Hold.clip,
      Hold.displacement, min_def]
  · intro hf
    have htouch : retreatProbe.lateralAt retreatHolds (1 / 8) = 1 / 16 := by
      norm_num [retreatProbe, binaryProbe, retreatHolds, lateralAt, Hold.clip,
        Hold.displacement, min_def]
    have hclear := hf.clear (1 / 8) (by norm_num) (by norm_num)
    rw [htouch] at hclear
    exact lt_irrefl _ hclear.2

end

end Navier.Tunnel.Examples

/-- info: 'Navier.Tunnel.Examples.decimal_final_tick_clipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.decimal_final_tick_clipped

/-- info: 'Navier.Tunnel.Examples.decimal_reachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.decimal_reachable_iff

/-- info: 'Navier.Tunnel.Examples.decimal_held_command_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.decimal_held_command_lands

/-- info: 'Navier.Tunnel.Examples.axial_stationkeeping_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.axial_stationkeeping_impossible

/-- info: 'Navier.Tunnel.Examples.full_ticks_overshoot_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.full_ticks_overshoot_plane

/-- info: 'Navier.Tunnel.Examples.over_limit_command_would_escape_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.over_limit_command_would_escape_interval

/-- info: 'Navier.Tunnel.Examples.binary_gate_includes_edge_on_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.binary_gate_includes_edge_on_horizon

/-- info: 'Navier.Tunnel.Examples.wall_tie_beats_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.wall_tie_beats_finish

/-- info: 'Navier.Tunnel.Examples.retreat_endpoint_is_not_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Tunnel.Examples.retreat_endpoint_is_not_finish
