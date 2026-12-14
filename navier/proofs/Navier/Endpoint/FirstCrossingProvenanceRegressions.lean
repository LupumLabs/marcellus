import Navier.Endpoint.FirstCrossingProvenance
import Navier.Endpoint.FirstReachRegressions

/-! Exact positive-rate examples for enlarging the source and swapping a staged endpoint. -/

namespace Navier.Endpoint.FirstCrossingProvenanceRegressions

set_option autoImplicit false

open Set GuardedEpisode FirstCrossingProvenance FirstReachRegressions
open scoped NNReal

noncomputable section

private def circle : Spatial.Domain := ⟨1, by norm_num⟩
private abbrev Cut := Hybrid.Cut symmetricRing circle
private def cut (value : State symmetricRing) : Cut := .present value 0
private def policy : GuardedEpisode.Policy symmetricRing := cellPolicy 0 (13 / 4)

private theorem cut_delay (value : State symmetricRing) (time : ℝ≥0) :
    (cut value).delay 0 time = cut (symmetricRing.endpoint time value) := by
  simp [cut, Hybrid.Cut.delay, Hybrid.advect]

private theorem active_at (reference : Cut) (time : ℝ≥0) :
    policy.Active (reference.delay 0 time) ↔
      13 / 4 ≤ symmetricRing.endpoint time (field reference) 0 := by
  simp [GuardedEpisode.Policy.Active, policy, cellPolicy, field_delay]

private theorem singleton_absent {value : State symmetricRing} {duration : ℝ≥0}
    (below : ∀ time : ℝ≥0, time ≤ duration → symmetricRing.endpoint time value 0 < 13 / 4) :
    policy.Absent {cut value} 0 duration := by
  intro reference member time within active
  obtain rfl := Set.mem_singleton_iff.mp member
  exact (not_le.mpr (below time within)) ((active_at (cut value) time).mp active)

private def center : State symmetricRing := fun _ => 3

private theorem center_touch_distance : distance center touchSource = 4 := by
  rw [touchSource_values, distance, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  change |(3 : ℝ) - 3| + (|3 - 4| + (|3 - 1| + |3 - 4|)) = 4
  norm_num

private theorem exp_decay_lt_half {time : ℝ} (later : 1 ≤ time) :
    Real.exp (-2 * time) < 1 / 2 := by
  rw [show -2 * time = -(2 * time) by ring, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (2 * time)])

private theorem center_clear (time : ℝ) : symmetricRing.endpoint time center 0 < 13 / 4 := by
  rw [show symmetricRing.endpoint time center = center from symmetricRing.endpoint_constant time 3]
  norm_num [center]

/-- The second admitted state has a positive interior contact. Both states are
strictly clear at the origin and from the recentered cut onward, and the added
state is inside the recentered grade. The old history cannot cover the larger family. -/
theorem enclosing_grade_cannot_extend_history :
    policy.Absent {cut center} 0 1 ∧
    Hybrid.Related (cut center) ((cut touchSource).delay 0 1) (.present 4 0) ∧
    policy.InitiallyClear {cut center, cut touchSource} ∧
    (∀ duration : ℝ≥0, policy.Absent
      ((fun reference : Cut => reference.delay 0 1) '' {cut center, cut touchSource}) 0 duration) ∧
    ∃ touch : ℝ≥0, 0 < touch ∧ touch < 1 ∧
      field ((cut touchSource).delay 0 touch) 0 = 13 / 4 ∧
      ¬policy.Absent {cut center, cut touchSource} 0 1 := by
  have positive : 0 < touchTime := by
    apply lt_of_le_of_ne touch_first_reach.1.1
    intro atOrigin
    have active := (touch_isolated 0).mpr atOrigin
    norm_num [touch_guard] at active
  have earlier : touchTime < 1 := touch_first_reach.1.2.trans_lt (by norm_num)
  refine ⟨singleton_absent (fun time _ => center_clear time), ?_, ?_, ?_, ?_⟩
  · rw [cut_delay]
    refine ⟨?_, by simp⟩
    have contracts := symmetricRing.endpoint_contracts 1 (by norm_num) center touchSource
    rwa [show symmetricRing.endpoint 1 center = center from symmetricRing.endpoint_constant 1 3,
      center_touch_distance] at contracts
  · intro reference member active
    have observed := (active_at reference 0).mp
      ((policy.active_delay_zero reference 0).mpr active)
    rcases Set.mem_insert_iff.mp member with rfl | member
    · exact (not_le.mpr (center_clear 0)) observed
    · obtain rfl := Set.mem_singleton_iff.mp member
      exact positive.ne ((touch_isolated 0).mp (sub_nonneg.mpr observed))
  · intro duration reference member time _ active
    obtain ⟨initial, original, rfl⟩ := member
    rw [← cut_delay_add] at active
    have observed := (active_at initial (1 + time)).mp active
    rcases Set.mem_insert_iff.mp original with rfl | original
    · exact (not_le.mpr (center_clear _)) observed
    · obtain rfl := Set.mem_singleton_iff.mp original
      have later : (1 : ℝ) ≤ ((1 + time : ℝ≥0) : ℝ) := by
        simp only [NNReal.coe_add, NNReal.coe_one]
        exact le_add_of_nonneg_right time.property
      have contact := (touch_isolated (1 + time : ℝ≥0)).mp (sub_nonneg.mpr observed)
      exact earlier.not_ge (contact ▸ later)
  · let touch : ℝ≥0 := ⟨touchTime, positive.le⟩
    have contact : field ((cut touchSource).delay 0 touch) 0 = 13 / 4 := by
      have atMost : guard touchSource touchTime ≤ 0 := by
        rw [touch_guard]
        exact neg_nonpos.mpr (sq_nonneg _)
      rw [field_delay]
      exact sub_eq_zero.mp (atMost.antisymm touch_first_reach.2.1.nonnegative)
    refine ⟨touch, positive, earlier, contact, ?_⟩
    intro history
    apply history (cut touchSource) (by simp) touch earlier.le
    exact (active_at (cut touchSource) touch).mpr (by simpa only [field_delay] using contact.ge)

private def reached : State symmetricRing := fun _ => 4
private def rising : State symmetricRing := reached - slowMode
private def replacement : State symmetricRing := ![4, 6, 4, 2]

private theorem rising_flow (time : ℝ) :
    symmetricRing.endpoint time rising = reached - Real.exp (-2 * time) • slowMode := by
  change (NormedSpace.exp (time • symmetricRing.generator)) (reached - slowMode) = _
  rw [map_sub]
  change symmetricRing.endpoint time reached - symmetricRing.endpoint time slowMode = _
  rw [show symmetricRing.endpoint time reached = reached from symmetricRing.endpoint_constant time 4,
    slowMode_endpoint]

private theorem rising_clear {time : ℝ≥0} (before : time ≤ 3 / 32) :
    symmetricRing.endpoint time rising 0 < 13 / 4 := by
  rw [rising_flow]
  change 4 - Real.exp (-2 * (time : ℝ)) * 1 < 13 / 4
  have bound : (time : ℝ) ≤ 3 / 32 := by exact_mod_cast before
  linarith [Real.add_one_le_exp (-2 * (time : ℝ))]

private theorem rising_distance (left right : ℝ) :
    distance (reached - left • slowMode) (reached - right • slowMode) = 2 * |left - right| := by
  rw [distance, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change |(4 - left * 1) - (4 - right * 1)| + (|4 - left * 0 - (4 - right * 0)| +
      (|4 - left * (-1) - (4 - right * (-1))| + |4 - left * 0 - (4 - right * 0)|)) = _
  simp only [mul_one, mul_zero, sub_zero, sub_self, abs_zero, add_zero, zero_add]
  rw [show 4 - left - (4 - right) = -(left - right) by ring,
    show 4 - left * (-1) - (4 - right * (-1)) = left - right by ring, abs_neg, two_mul]

private theorem recenter_accuracy : DelayAccuracy (cut rising) (cut rising) 0 (1 / 16) (1 / 4) 0 := by
  constructor
  · change distance (reached - slowMode) (symmetricRing.endpoint ((1 / 16 : ℝ≥0) : ℝ) rising) ≤ _
    rw [rising_flow, show (-2 : ℝ) * ((1 / 16 : ℝ≥0) : ℝ) = -(1 / 8) by norm_num]
    have bound := rising_distance 1 (Real.exp (-(1 / 8)))
    rw [one_smul] at bound
    rw [bound, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))]
    norm_num
    linarith [Real.add_one_le_exp (-(1 / 8))]
  · simp [Hybrid.advect]

private theorem staged_accuracy : DelayAccuracy (cut rising) (cut reached) 0 1 1 0 := by
  constructor
  · change distance reached (symmetricRing.endpoint 1 rising) ≤ 1
    rw [rising_flow]
    have bound := rising_distance 0 (Real.exp (-2 * 1))
    rw [zero_smul, sub_zero] at bound
    rw [bound, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_decay_lt_half (time := 1) le_rfl).le
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num)
  · simp [Hybrid.advect]

private theorem replacement_separated (time : ℝ) :
    2 ≤ distance replacement (symmetricRing.endpoint time rising) := by
  have cellBound := Finset.single_le_sum
    (f := fun cell => |replacement cell - symmetricRing.endpoint time rising cell|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (1 : Fin symmetricRing.cells))
  change |replacement 1 - symmetricRing.endpoint time rising 1| ≤
    distance replacement (symmetricRing.endpoint time rising) at cellBound
  have seen : symmetricRing.endpoint time rising 1 = 4 := by
    rw [rising_flow]
    change 4 - Real.exp (-2 * time) * 0 = 4
    ring
  rw [seen] at cellBound
  change |(6 : ℝ) - 4| ≤ _ at cellBound
  norm_num at cellBound
  exact cellBound

private def risingFamily : SourceFamily (cut rising) (.present 0 0) where
  members := {cut rising}
  nonempty := ⟨cut rising, by simp⟩
  related := by
    intro reference member
    obtain rfl := Set.mem_singleton_iff.mp member
    exact (cut rising).related_zero

private theorem attained_with_audited_candidate :
    Hybrid.Related (cut reached) ((cut rising).delay 0 (17 / 16)) (.present (5 / 4) 0) ∧
    ∃ time ∈ Ioc (3 / 32 : ℝ) (17 / 16 : ℝ),
      FirstReach.IsFirstReach (FirstReach.cellGuard symmetricRing 0 (13 / 4) rising) 0 time ∧
      symmetricRing.endpoint time rising 0 = 13 / 4 := by
  have clear : policy.Absent risingFamily.members 0 (1 / 16) :=
    singleton_absent fun _ within => rising_clear
      (within.trans (by exact_mod_cast (by norm_num : (1 / 16 : ℝ) ≤ 3 / 32)))
  have start : History policy risingFamily.members 0 0 risingFamily :=
    History.start (policy.absent_initiallyClear _ _ _ clear)
  let current := risingFamily.afterDelay 0 (1 / 16) (1 / 4) 0 recenter_accuracy
  have elapsed : History policy risingFamily.members 0 (1 / 16) current := by
    simpa only [zero_add] using start.advance clear recenter_accuracy
  have localBelow : policy.Absent current.members 0 (1 / 32) := by
    rintro reference ⟨original, member, rfl⟩ time within active
    obtain rfl := Set.mem_singleton_iff.mp member
    rw [← cut_delay_add] at active
    have throughLower : (1 / 16 : ℝ≥0) + time ≤ 3 / 32 := calc
      _ ≤ (1 / 16 : ℝ≥0) + 1 / 32 := add_le_add le_rfl within
      _ = _ := by apply Subtype.ext; norm_num
    exact (not_le.mpr (rising_clear throughLower)) ((active_at (cut rising) _).mp active)
  have localUpper : ∀ reference ∈ current.members, policy.Active (reference.delay 0 1) := by
    rintro reference ⟨original, member, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp member
    rw [← cut_delay_add, active_at]
    change 13 / 4 ≤ symmetricRing.endpoint ((1 / 16 : ℝ≥0) + 1) rising 0
    rw [rising_flow]
    let firing : ℝ := ((1 / 16 : ℝ≥0) + 1 : ℝ≥0)
    change 13 / 4 ≤ 4 - Real.exp (-2 * firing) * 1
    have late : 1 ≤ firing := by norm_num [firing]
    linarith [exp_decay_lt_half late]
  have result := elapsed.firstReach (eligible := fun time => time = (17 / 16 : ℝ)) elapsed.sourceMap
    localBelow localUpper staged_accuracy (by norm_num) (cut rising) (by simp [risingFamily])
  have zeroMotion : Hybrid.capPosition circle 0 0 = 0 := by
    apply Subtype.ext
    change min (1 / 2 : ℝ) (0 + 0) = 0
    norm_num
  have firingElapsed : (1 / 16 : ℝ≥0) + 1 = 17 / 16 := by
    apply Subtype.ext
    norm_num
  have firingReal : ((17 / 16 : ℝ≥0) : ℝ) = 17 / 16 := by norm_num
  have lowerReal : (((1 / 16 : ℝ≥0) + 1 / 32 : ℝ≥0) : ℝ) = 3 / 32 := by norm_num
  have carriedGrade : ((Hybrid.Grade.present 0 0).delay circle (1 / 4) 0).delay circle 1 0 =
      .present (5 / 4) 0 := by
    simp only [Hybrid.Grade.delay, zero_add, zeroMotion]
    congr 1
    apply Subtype.ext
    norm_num
  rw [firingElapsed, firingReal, lowerReal, carriedGrade] at result
  exact result

/-- At the audited firing time both stages display the same guarded amount and
carry the same total and packet position. Replacing the stage breaks the existing
field audit even though the exact first reach and the scalar evidence still hold. -/
theorem same_guard_readout_cannot_bind_a_replacement :
    (∃ time ∈ Ioc (3 / 32 : ℝ) (17 / 16 : ℝ),
      FirstReach.IsFirstReach (FirstReach.cellGuard symmetricRing 0 (13 / 4) rising) 0 time ∧
      symmetricRing.endpoint time rising 0 = 13 / 4) ∧
    field (cut reached) 0 = field (cut replacement) 0 ∧
    (∑ cell, field (cut reached) cell) = ∑ cell, field (cut replacement) cell ∧
    DelayAccuracy (cut rising) (cut reached) 0 1 1 0 ∧
    Hybrid.Related (cut reached) ((cut rising).delay 0 (17 / 16)) (.present (5 / 4) 0) ∧
    ¬Hybrid.Related (cut replacement) ((cut rising).delay 0 (17 / 16)) (.present (5 / 4) 0) ∧
    ¬DelayAccuracy (cut rising) (cut replacement) 0 1 1 0 := by
  refine ⟨attained_with_audited_candidate.2, rfl, ?_, staged_accuracy,
    attained_with_audited_candidate.1, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (4 : ℝ) + (4 + (4 + 4)) = 4 + (6 + (4 + 2))
    norm_num
  · rw [cut_delay]
    intro accurate
    have impossible := (replacement_separated ((17 / 16 : ℝ≥0) : ℝ)).trans accurate.1
    norm_num at impossible
  · intro accurate
    have impossible := (replacement_separated 1).trans accurate.1
    norm_num at impossible

end
end Navier.Endpoint.FirstCrossingProvenanceRegressions

/-! Exact axiom reports for the public regressions. -/

/-- info: 'Navier.Endpoint.FirstCrossingProvenanceRegressions.enclosing_grade_cannot_extend_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenanceRegressions.enclosing_grade_cannot_extend_history

/-- info: 'Navier.Endpoint.FirstCrossingProvenanceRegressions.same_guard_readout_cannot_bind_a_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.FirstCrossingProvenanceRegressions.same_guard_readout_cannot_bind_a_replacement
