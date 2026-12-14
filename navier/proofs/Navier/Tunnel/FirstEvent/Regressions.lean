import Navier.Tunnel.FirstEvent.EmptyCorridor

/-! Exact examples for prolongation, interior exclusion, gate classification and segment joins. -/

noncomputable section

namespace Navier.Tunnel.FirstEvent.Regressions

open Set

theorem early_cutoff_without_prolongation :
    let p := EmptyCorridor.uniformPath (1 / 10)
    p.Follows EmptyCorridor.certificate ∧ ¬ p.Prolongs EmptyCorridor.geometry EmptyCorridor.certificate ∧
      ¬ ∃ τ, FirstFinish EmptyCorridor.geometry EmptyCorridor.certificate p .gateHit τ := by
  let p := EmptyCorridor.uniformPath (1 / 10)
  have follows : p.Follows EmptyCorridor.certificate := EmptyCorridor.uniform_follows (by norm_num)
  have end_before : p.endTime < EmptyCorridor.certificate.earliest := by
    norm_num [p, EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate]
  have no_finish : ¬ ∃ τ, FirstFinish EmptyCorridor.geometry EmptyCorridor.certificate p .gateHit τ := by
    rintro ⟨_, result⟩
    exact end_before.not_ge (result.time_bounds.1.trans result.time_available)
  refine ⟨follows, ?_, no_finish⟩
  intro prolongs
  have end_window : p.endTime ≤ EmptyCorridor.certificate.latest := end_before.le.trans EmptyCorridor.arithmetic.time_order
  have safe := safe_through_window EmptyCorridor.arithmetic EmptyCorridor.coverage follows
    ⟨follows.end_nonneg, le_min le_rfl end_window⟩
  have event := prolongs (end_window.trans_lt EmptyCorridor.arithmetic.before_horizon)
  have finish := safe.finish_of_event event
  norm_num [p, EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate,
    Point.withLateralCommand, Point.xyz] at finish

private def grazingSolid : Set Point :=
  {p | (p .x - 429 / 2000) ^ 2 + (p .z - 143 / 2000) ^ 2 ≤ (1 / 100 : ℝ) ^ 2}

private def grazingGeometry : Geometry :=
  { EmptyCorridor.geometry with
    occupied := grazingSolid
    activeFluid := EmptyCorridor.geometry.activeFluid \ grazingSolid }

private theorem grazing_time (stop t : ℝ) :
    grazingGeometry.SolidContact ((EmptyCorridor.uniformPath stop).position t) ↔ t = 1 / 10 := by
  have closed : IsClosed grazingSolid :=
    isClosed_le
      ((((continuous_apply Axis.x).sub continuous_const).pow 2).add
        (((continuous_apply Axis.z).sub continuous_const).pow 2)) continuous_const
  change (EmptyCorridor.uniformPath stop).position t ∈ closure grazingSolid ↔ _
  rw [closed.closure_eq]
  change ((EmptyCorridor.uniformPath stop).position t .x - 429 / 2000) ^ 2 +
    ((EmptyCorridor.uniformPath stop).position t .z - 143 / 2000) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 ↔ _
  constructor
  · intro h
    norm_num [EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate,
      Point.withLateralCommand, Point.xyz] at h
    linarith only [h]
  · rintro rfl
    norm_num [EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate,
      Point.withLateralCommand, Point.xyz]

private def grazingStopped : StoppedPath grazingGeometry EmptyCorridor.certificate where
  path := EmptyCorridor.uniformPath (1 / 10)
  follows := EmptyCorridor.uniform_follows (by norm_num)
  prolongs := by
    intro _
    exact Or.inr (Or.inl ((grazing_time (1 / 10) (1 / 10)).mpr rfl))
  end_le_horizon := by norm_num [EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate]
  live_before := by
    intro t ht event
    have pre_contact : t < (1 : ℝ) / 10 := ht.2
    have by_latest : t ≤ EmptyCorridor.certificate.latest := pre_contact.le.trans (by norm_num [EmptyCorridor.certificate])
    have safe := safe_through_window EmptyCorridor.arithmetic EmptyCorridor.coverage
      (EmptyCorridor.uniform_follows (t := 1 / 10) (by norm_num)) ⟨ht.1, le_min ht.2.le by_latest⟩
    rcases event with wall | solid | finish | openEnd
    · exact safe.noWall wall
    · exact pre_contact.ne ((grazing_time (1 / 10) t).mp solid)
    · norm_num [EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate,
        Point.withLateralCommand, Point.xyz] at finish
      linarith only [pre_contact, finish]
    · exact safe.noOpenEnd openEnd

/-- The straight trajectory continuing to the proposed finish has both sampled endpoints
clear of the solid. Its physically stopped prefix grazes the solid before the bracket. -/
theorem endpoints_clear_but_first_event_is_grazing :
    ¬ grazingGeometry.SolidContact (EmptyCorridor.reference.path.position 0) ∧
      ¬ grazingGeometry.SolidContact (EmptyCorridor.reference.path.position EmptyCorridor.reference.path.endTime) ∧
      grazingGeometry.SolidContact (grazingStopped.path.position grazingStopped.path.endTime) ∧
      grazingStopped.path.endTime < EmptyCorridor.certificate.earliest ∧
      ¬ ∃ τ, FirstFinish grazingGeometry EmptyCorridor.certificate grazingStopped.path .gateHit τ := by
  have early : grazingStopped.path.endTime < EmptyCorridor.certificate.earliest := by
    norm_num [grazingStopped, EmptyCorridor.uniformPath, Path.straight, EmptyCorridor.certificate]
  refine ⟨?_, ?_, (grazing_time (1 / 10) (1 / 10)).mpr rfl, early, ?_⟩
  · intro solid
    have impossible := (grazing_time (89 / 500) 0).mp solid
    norm_num at impossible
  · intro solid
    have impossible := (grazing_time (89 / 500) (89 / 500)).mp solid
    norm_num at impossible
  · rintro ⟨_, result⟩
    exact early.not_ge (result.time_bounds.1.trans result.time_available)

private def mixed : Certificate where
  start := Point.xyz 0 0 0
  corridor := ⟨Point.xyz (-1) (-3) (-1), Point.xyz 5 3 1⟩
  velocityLower := Point.xyz 1 (-1) 0
  velocityUpper := Point.xyz 2 1 0
  finish := 2
  gateLower := 2
  gateUpper := 3
  earliest := 1
  latest := 2
  horizon := 3

private theorem mixed_arithmetic : mixed.Arithmetic := by
  constructor
  all_goals try (intro i; cases i)
  all_goals norm_num [mixed, Point.xyz, min_def, max_def]

theorem mixed_sign_terminal_window : mixed.terminalLower = -2 ∧ mixed.terminalUpper = 2 := by
  norm_num [Certificate.terminalLower, Certificate.terminalUpper, mixed, Point.xyz, min_def, max_def]

private def mixedGeometry : Geometry := ⟨mixed.corridor, ∅, {p | mixed.corridor.Contains p}⟩

private theorem mixed_coverage : mixedGeometry.Covers mixed :=
  ⟨id, id, by simp [mixedGeometry, Geometry.SolidContact]⟩

private def mixedPath : Path := Path.straight mixed.start (Point.xyz 1 0 0) 1 2

private theorem mixed_follows : mixedPath.Follows mixed := by
  apply Path.straight_follows (by norm_num)
  intro i
  cases i <;> norm_num [mixed, Point.xyz, Point.withLateralCommand]

private def mixedStopped : StoppedPath mixedGeometry mixed where
  path := mixedPath
  follows := mixed_follows
  prolongs := by
    intro _
    right; right; left
    norm_num [mixedPath, Path.straight, mixed, Point.xyz, Point.withLateralCommand]
  end_le_horizon := by norm_num [mixedPath, Path.straight, mixed]
  live_before := by
    intro t ht event
    have avail : t ∈ Icc 0 (min mixedPath.endTime mixed.latest) := ⟨ht.1, le_min ht.2.le ht.2.le⟩
    have hx := (safe_through_window mixed_arithmetic mixed_coverage mixed_follows avail).finish_of_event event
    have incoming : t < (2 : ℝ) := ht.2
    norm_num [mixedPath, Path.straight, mixed, Point.xyz, Point.withLateralCommand] at hx
    exact incoming.ne hx

/-- A non-strict miss test would accept although an admissible first finish lies
on the inclusive gate endpoint. Both signs of the lateral speed are allowed. -/
theorem gate_equality_refutes_nonstrict_miss :
    mixed.terminalUpper ≤ mixed.gateLower ∧ ¬ mixed.Certifies .gateMiss ∧
      mixed.IsGateHit (mixedStopped.path.position mixedStopped.path.endTime .y) := by
  norm_num [Certificate.IsGateHit, Certificate.Certifies, Certificate.terminalLower,
    Certificate.terminalUpper, mixed, mixedStopped, mixedPath, Path.straight,
    Point.xyz, Point.withLateralCommand, min_def, max_def]

theorem strict_miss_over_mixed_sign_window :
    ({ mixed with gateLower := 3, gateUpper := 4 } : Certificate).Certifies .gateMiss := by
  norm_num [Certificate.Certifies, Certificate.terminalLower, Certificate.terminalUpper,
    mixed, Point.xyz, min_def, max_def]

private def lateralReset (t : ℝ) : ℝ := if t < 1 / 10 then 0 else 1 / 200

private def resetPath : Path :=
  { EmptyCorridor.reference.path with
    position := fun t i => EmptyCorridor.reference.path.position t i + Point.xyz 0 (lateralReset t) 0 i }

private theorem reset_not_continuous : ¬ ContinuousOn resetPath.position (Icc 0 resetPath.endTime) := by
  intro continuous_reset
  let joinTime : ℝ := 1 / 10
  have positive : (0 : ℝ) < joinTime := by norm_num [joinTime]
  have before_finish : joinTime ≤ resetPath.endTime := by
    norm_num [joinTime, resetPath, EmptyCorridor.reference, EmptyCorridor.uniformPath, Path.straight]
  have continuous_delta : ContinuousOn
      (fun t => resetPath.position t .y - EmptyCorridor.reference.path.position t .y) (Icc 0 joinTime) :=
    (((continuous_apply Axis.y).comp_continuousOn continuous_reset).sub
      ((continuous_apply Axis.y).comp_continuousOn EmptyCorridor.reference.follows.continuous_path)).mono
      (Icc_subset_Icc le_rfl before_finish)
  have at_join : joinTime ∈ closure (Ico 0 joinTime) := by
    rw [closure_Ico positive.ne]
    exact ⟨positive.le, le_rfl⟩
  have before_join : ∀ t ∈ Ico 0 joinTime,
      resetPath.position t .y - EmptyCorridor.reference.path.position t .y ≤ 0 := by
    intro t ht
    have before : t < (1 : ℝ) / 10 := ht.2
    simp only [resetPath, Point.xyz, lateralReset, if_pos before, add_zero, sub_self, le_refl]
  have at_join_le := le_on_closure before_join
    (by simpa only [closure_Ico positive.ne] using continuous_delta) continuousOn_const at_join
  norm_num [joinTime, resetPath, lateralReset, Point.xyz, add_sub_cancel_left] at at_join_le

/-- Resetting only Y by 5 mm at 100 ms changes the first finish from hit to miss.
Each segment keeps the reference's affine displacement and the entire path stays in the corridor. -/
theorem lateral_reset_breaks_segment_only_certificate :
    let c := EmptyCorridor.certificate
    let p := resetPath
    c.Arithmetic ∧ c.Certifies .gateHit ∧ p.position 0 = c.start ∧
      (∀ t i, c.velocityLower i ≤ p.velocity t i ∧ p.velocity t i ≤ c.velocityUpper i) ∧
      (∀ s t, (s < 1 / 10 ∧ t < 1 / 10) ∨ (1 / 10 ≤ s ∧ 1 / 10 ≤ t) →
        ∀ i, p.position t i - p.position s i = p.velocity s i * (t - s)) ∧
      (∀ t ∈ Icc 0 p.endTime, c.corridor.Contains (p.position t)) ∧
      (∀ t ∈ Ico 0 p.endTime, p.position t .x < c.finish) ∧
      p.position p.endTime .x = c.finish ∧ c.gateUpper < p.position p.endTime .y ∧
      ¬ p.Follows c := by
  refine ⟨EmptyCorridor.arithmetic, EmptyCorridor.gate_hit, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h => reset_not_continuous h.continuous_path⟩
  · ext i
    rw [show resetPath.position 0 i = EmptyCorridor.reference.path.position 0 i by
      cases i <;> norm_num [resetPath, Point.xyz, lateralReset]]
    exact congrFun EmptyCorridor.reference.follows.normalized i
  · intro _ i
    cases i <;> norm_num [resetPath, EmptyCorridor.reference, EmptyCorridor.uniformPath, Path.straight,
      EmptyCorridor.certificate, Point.xyz, Path.velocity, Point.withLateralCommand]
  · intro s t same_segment i
    have same_shift : lateralReset s = lateralReset t := by
      rcases same_segment with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · simp only [lateralReset, if_pos hs, if_pos ht]
      · simp only [lateralReset, if_neg hs.not_gt, if_neg ht.not_gt]
    cases i <;> simp [resetPath, EmptyCorridor.reference, EmptyCorridor.uniformPath, Path.straight,
      EmptyCorridor.certificate, Point.xyz, Path.velocity, Point.withLateralCommand, same_shift] <;> ring
  · intro t ht i
    have nonneg : 0 ≤ t := ht.1
    have before_finish : t ≤ (89 : ℝ) / 500 := ht.2
    cases i <;> by_cases before : t < 1 / 10 <;>
      norm_num [resetPath, EmptyCorridor.reference, EmptyCorridor.uniformPath, Path.straight,
        EmptyCorridor.certificate, Point.xyz, Point.withLateralCommand, lateralReset, before] <;>
      constructor <;> linarith only [nonneg, before_finish]
  · intro t ht
    have before_finish : t < (89 : ℝ) / 500 := ht.2
    norm_num [resetPath, EmptyCorridor.reference, EmptyCorridor.uniformPath, Path.straight,
      EmptyCorridor.certificate, Point.xyz, Point.withLateralCommand]
    linarith only [before_finish]
  all_goals norm_num [resetPath, EmptyCorridor.reference, EmptyCorridor.uniformPath, Path.straight,
    EmptyCorridor.certificate, Point.xyz, Point.withLateralCommand, lateralReset]

end Navier.Tunnel.FirstEvent.Regressions
