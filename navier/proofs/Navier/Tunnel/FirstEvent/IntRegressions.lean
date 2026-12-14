import Navier.Tunnel.FirstEvent.ReferenceTransfer
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact paths testing the integrated event contract. -/

noncomputable section

namespace Navier.Tunnel.FirstEvent.Integrated.Regressions

open Set MeasureTheory

private def emptyGeometry (box : OpenBox) : Geometry := ⟨box, ∅, {q | box.Contains q}⟩

private theorem interior_empty {box : OpenBox} {q : Point} (inside : box.Contains q) :
    Interior (emptyGeometry box) q :=
  ⟨inside, inside, by simp [Geometry.SolidContact, emptyGeometry]⟩

private theorem coverage_empty (c : Certificate) : (emptyGeometry c.corridor).Covers c.toCourse :=
  ⟨id, id, by simp [Geometry.SolidContact, emptyGeometry]⟩

private theorem law_of_derivative (p : Path) (i : Axis) {t : ℝ} (ht : 0 ≤ t)
    (derivative : ∀ u, HasDerivAt (fun s => p.position s i) (p.velocity u i) u)
    (continuous_velocity : Continuous (fun u => p.velocity u i)) :
    IntervalIntegrable (fun u => p.velocity u i) volume 0 t ∧
      p.position t i - p.position 0 i = ∫ u in 0..t, p.velocity u i := by
  have integrable : IntervalIntegrable (fun u => p.velocity u i) volume 0 t :=
    continuous_velocity.continuousOn.intervalIntegrable_of_Icc ht
  exact ⟨integrable,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => derivative u) integrable).symm⟩

private def sweep : Certificate where
  start := Point.xyz 0 0 0
  corridor := ⟨Point.xyz (-1) (-1) (-1), Point.xyz 2 (1 / 2) 1⟩
  velocity := Point.xyz 1 0 0
  radius := Point.xyz 0 0 0
  finish := 1
  gateLower := -1 / 2
  gateUpper := 1 / 2
  earliest := 1 / 2
  latest := 1
  horizon := 2

private def sweepGeometry : Geometry :=
  emptyGeometry ⟨sweep.corridor.lower, Point.xyz 2 1 1⟩

private def sweepPath : Path where
  position t := Point.xyz t (4 * t * (1 - t)) 0
  ambientVelocity t := Point.xyz 1 (4 - 8 * t) 0
  lateralCommand _ := 0
  endTime := 1

private theorem sweep_law (i : Axis) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => sweepPath.velocity u i) volume 0 t ∧
      sweepPath.position t i - sweepPath.position 0 i = ∫ u in 0..t, sweepPath.velocity u i := by
  apply law_of_derivative sweepPath i ht
  · intro u
    cases i with
    | x => exact hasDerivAt_id u
    | y =>
      have derivative := ((hasDerivAt_id' u).const_mul (4 : ℝ)).fun_mul
        ((hasDerivAt_id' u).const_sub (1 : ℝ))
      rw [show 4 * 1 * (1 - u) + 4 * u * (-1) = 4 - 8 * u by ring] at derivative
      simpa only [sweepPath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero] using derivative
    | z => exact hasDerivAt_const u 0
  · cases i
    · exact continuous_const
    · simpa only [sweepPath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero] using
        (continuous_const.sub (continuous_const.mul continuous_id) : Continuous (fun u : ℝ => 4 - 8 * u))
    · exact continuous_const

private theorem sweep_dynamics : Dynamics sweepPath sweep where
  normalized := by ext i; cases i <;> norm_num [sweepPath, sweep, Point.xyz]
  end_nonneg := by norm_num [sweepPath]
  continuous_path := (continuous_pi fun i => by
    cases i with
    | x => exact continuous_id
    | y => exact (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    | z => exact continuous_const).continuousOn
  integral_law i _ ht _ _ _ := sweep_law i ht

private theorem sweep_arithmetic : sweep.Arithmetic := by
  constructor
  all_goals try (intro i; cases i)
  all_goals norm_num [sweep, Certificate.nominal, Point.xyz, min_def, max_def]

private theorem sweep_claim : sweep.Certifies .gateHit := by
  norm_num [Certificate.Certifies, Certificate.terminalLower, Certificate.terminalUpper,
    Certificate.nominal, sweep, Point.xyz]

private theorem sweep_inside {q : Point} (inside : sweep.corridor.Contains q) :
    sweepGeometry.tunnel.Contains q := by
  intro i
  have hi := inside i
  cases i with
  | x => exact hi
  | y => exact ⟨hi.1, hi.2.trans (by norm_num [sweep, sweepGeometry, emptyGeometry, Point.xyz])⟩
  | z => exact hi

private theorem sweep_coverage : sweepGeometry.Covers sweep.toCourse where
  interior := sweep_inside
  active := sweep_inside
  empty := by simp [Geometry.SolidContact, sweepGeometry, emptyGeometry]

private theorem sweep_first_wall :
    sweepGeometry.WallContact (sweepPath.position (1 / 2)) ∧
      ∀ t ∈ Ico 0 (1 / 2), ¬ sweepGeometry.PhysicalEvent sweep.toCourse (sweepPath.position t) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro i
      cases i <;> norm_num [sweepGeometry, emptyGeometry, sweep, sweepPath, Point.xyz]
    · right; left
      norm_num [sweepGeometry, emptyGeometry, sweepPath, Point.xyz]
  · intro t ht event
    have inside : sweepGeometry.tunnel.Contains (sweepPath.position t) := by
      have hy0 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht.1)
        (by linarith only [ht.2] : 0 ≤ 1 - t)
      have near_wall : 0 < (2 * t - 1) ^ 2 := sq_pos_of_ne_zero (by linarith only [ht.2])
      intro i
      cases i <;> norm_num [sweep, sweepGeometry, emptyGeometry, sweepPath, Point.xyz]
      · exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      · exact ⟨by linarith only [hy0], by nlinarith only [near_wall]⟩
    have safe := (interior_empty inside).safe (c := sweep) (by
      change t < 2
      linarith only [ht.2])
    have plane := safe.finish_of_event event
    change t = 1 at plane
    linarith only [ht.2, plane]

/-- Endpoint clearance and zero final signed velocity error accept the full path, even
though its first physical event is a wall contact halfway to the sampled finish. -/
theorem final_net_and_endpoints_miss_wall :
    sweep.Arithmetic ∧ sweep.Certifies .gateHit ∧ sweepGeometry.Covers sweep.toCourse ∧
    Dynamics sweepPath sweep ∧ Available sweepPath sweepGeometry sweep ∧
    (∀ i, (∫ t in 0..sweep.latest, sweepPath.velocity t i - sweep.velocity i) = 0) ∧
    sweep.corridor.Contains (sweepPath.position 0) ∧
    sweep.corridor.Contains (sweepPath.position sweep.latest) ∧
    sweepPath.position sweep.latest .x = sweep.finish ∧
    sweep.toCourse.IsGateHit (sweepPath.position sweep.latest .y) ∧
    sweepGeometry.WallContact (sweepPath.position (1 / 2)) ∧
    (∀ t ∈ Ico 0 (1 / 2), ¬ sweepGeometry.PhysicalEvent sweep.toCourse (sweepPath.position t)) ∧
    ¬ ∃ τ, FirstFinish sweepGeometry sweep sweepPath .gateHit τ := by
  refine ⟨sweep_arithmetic, sweep_claim, sweep_coverage, sweep_dynamics, Or.inl le_rfl,
    ?_, ?_, ?_, rfl, ?_, sweep_first_wall.1, sweep_first_wall.2, ?_⟩
  · intro i
    have ⟨integrable, law⟩ := sweep_law i (by norm_num : (0 : ℝ) ≤ 1)
    change (∫ t in (0 : ℝ)..1, sweepPath.velocity t i - sweep.velocity i) = 0
    rw [intervalIntegral.integral_sub integrable intervalIntegrable_const, ← law,
      intervalIntegral.integral_const, smul_eq_mul]
    cases i <;> norm_num [sweep, sweepPath, Point.xyz]
  · intro i
    cases i <;> norm_num [sweep, sweepPath, Point.xyz]
  · intro i
    cases i <;> norm_num [sweep, sweepPath, Point.xyz]
  · norm_num [FirstEvent.Certificate.IsGateHit, Certificate.toCourse, sweep, sweepPath, Point.xyz]
  · rintro ⟨τ, first⟩
    have plane : τ = 1 := first.at_finish.on_plane
    subst τ
    exact first.noEventBefore (t := 1 / 2) (by norm_num) (Or.inl sweep_first_wall.1)

private def turn : Certificate where
  start := Point.xyz (-2) 0 0
  corridor := ⟨Point.xyz (-20) (-1) (-1), Point.xyz 20 4 1⟩
  velocity := Point.xyz 1 1 0
  radius := Point.xyz 0 0 0
  finish := 1
  gateLower := 2
  gateUpper := 3
  earliest := 1
  latest := 3
  horizon := 3

private def turnPath : Path where
  position t := Point.xyz (1 + (t - 1) ^ 2 * (t - 3)) t 0
  ambientVelocity t := Point.xyz (2 * (t - 1) * (t - 3) + (t - 1) ^ 2) 1 0
  lateralCommand _ := 0
  endTime := 3

private theorem turn_interior {t : ℝ} (ht : t ∈ Icc 0 3) :
    Interior (emptyGeometry turn.corridor) (turnPath.position t) := by
  apply interior_empty
  have x_term : |(t - 1) ^ 2 * (t - 3)| ≤ 12 := by
    rw [abs_mul, abs_pow]
    have ha : |t - 1| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hb : |t - 3| ≤ 3 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    calc
      _ ≤ (2 : ℝ) ^ 2 * 3 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hb
        (abs_nonneg _) (by norm_num)
      _ = 12 := by norm_num
  have bound := abs_le.mp x_term
  intro i
  cases i <;> norm_num [turn, turnPath, Point.xyz]
  · exact ⟨by linarith only [bound.1], by linarith only [bound.2]⟩
  · exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

private theorem turn_dynamics : Dynamics turnPath turn where
  normalized := by ext i; cases i <;> norm_num [turnPath, turn, Point.xyz]
  end_nonneg := by norm_num [turnPath]
  continuous_path := (continuous_pi fun i => by
    cases i with
    | x => exact continuous_const.add (((continuous_id.sub continuous_const).pow 2).mul
        (continuous_id.sub continuous_const))
    | y => exact continuous_id
    | z => exact continuous_const).continuousOn
  integral_law i t ht _ _ _ := by
    apply law_of_derivative turnPath i ht
    · intro u
      cases i with
      | x =>
        change HasDerivAt (fun s : ℝ => 1 + (s - 1) ^ 2 * (s - 3))
          (2 * (u - 1) * (u - 3) + (u - 1) ^ 2) u
        have derivative := (((hasDerivAt_id' u).sub_const (1 : ℝ)).fun_pow 2).fun_mul
          ((hasDerivAt_id' u).sub_const (3 : ℝ))
        norm_num at derivative
        exact derivative.const_add 1
      | y => simpa only [turnPath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero]
          using hasDerivAt_id' u
      | z => exact hasDerivAt_const u 0
    · cases i with
      | x => exact (((continuous_const.mul (continuous_id.sub continuous_const)).mul
          (continuous_id.sub continuous_const)).add ((continuous_id.sub continuous_const).pow 2))
      | y => change Continuous (fun _ : ℝ => 1 + 0); exact continuous_const
      | z => exact continuous_const

private theorem turn_first_miss : FirstFinish (emptyGeometry turn.corridor) turn turnPath .gateMiss 1 := by
  refine ⟨by norm_num [turn], by norm_num [turnPath],
    ⟨turn_interior (by norm_num), by norm_num [turn, turnPath, Point.xyz], by norm_num [turn]⟩,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    have square : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (by linarith only [ht.2])
    have negative := mul_neg_of_pos_of_neg square (by linarith only [ht.2] : t - 3 < 0)
    change 1 + (t - 1) ^ 2 * (t - 3) < 1
    linarith only [negative]
  · intro t ht
    exact turn_interior ⟨ht.1, ht.2.trans (by norm_num)⟩
  · norm_num [Certificate.terminalLower, Certificate.terminalUpper, Certificate.nominal,
      turn, turnPath, Point.xyz, min_def, max_def]
  · norm_num [FirstEvent.Certificate.HasClass, FirstEvent.Certificate.IsGateHit,
      Certificate.toCourse, turn, turnPath, Point.xyz]

/-- An early tangency misses the gate. After a reversal the deadline contact is an
inclusive hit and has priority over timeout, while the first contact remains a miss. -/
theorem early_touch_precedes_later_hit :
    Dynamics turnPath turn ∧
    FirstFinish (emptyGeometry turn.corridor) turn turnPath .gateMiss 1 ∧
    turnPath.position 2 .x < turnPath.position 1 .x ∧
    FinishAt (emptyGeometry turn.corridor) turn (turnPath.position 3) 3 ∧
    turn.toCourse.IsGateHit (turnPath.position 3 .y) ∧
    ¬ TimeoutAt (emptyGeometry turn.corridor) turn (turnPath.position 3) 3 ∧
    ¬ FirstFinish (emptyGeometry turn.corridor) turn turnPath .gateHit 3 := by
  have deadline : FinishAt (emptyGeometry turn.corridor) turn (turnPath.position 3) 3 :=
    ⟨turn_interior (by norm_num), by norm_num [turnPath, turn, Point.xyz], le_rfl⟩
  refine ⟨turn_dynamics, turn_first_miss, ?_, deadline, ?_, deadline.noTimeout, ?_⟩
  · norm_num [turnPath, Point.xyz]
  · norm_num [FirstEvent.Certificate.IsGateHit, Certificate.toCourse, turn, turnPath, Point.xyz]
  · intro first
    have incoming := first.incoming_before 1 (by norm_num)
    norm_num [turnPath, turn, Point.xyz] at incoming

private def grazingCourse : Certificate where
  start := Point.xyz 0 0 0
  corridor := ⟨Point.xyz (-1) (-1) (-1), Point.xyz 2 1 1⟩
  velocity := Point.xyz 1 0 0
  radius := Point.xyz (2048 / 3645) 0 0
  finish := 7 / 10
  gateLower := 0
  gateUpper := 0
  earliest := 1 / 8
  latest := 4 / 3
  horizon := 2

private def grazingDeficit (t : ℝ) : ℝ := t ^ 4 * (4 - 3 * t)

private def grazingLoss (t : ℝ) : ℝ := (4 / 5) * t ^ 5 - (1 / 2) * t ^ 6

private theorem grazing_loss_deriv (t : ℝ) :
    HasDerivAt grazingLoss (grazingDeficit t) t := by
  have derivative := (((hasDerivAt_id' t).fun_pow 5).const_mul (4 / 5 : ℝ)).sub
    (((hasDerivAt_id' t).fun_pow 6).const_mul (1 / 2 : ℝ))
  have rate : (4 / 5 : ℝ) * (5 * t ^ 4 * 1) - (1 / 2 : ℝ) * (6 * t ^ 5 * 1) =
      grazingDeficit t := by
    unfold grazingDeficit
    ring
  have h : HasDerivAt grazingLoss ((4 / 5 : ℝ) * (5 * t ^ 4 * 1) -
      (1 / 2 : ℝ) * (6 * t ^ 5 * 1)) t := derivative
  rwa [rate] at h

private theorem grazing_deficit_continuous : Continuous grazingDeficit :=
  (continuous_id.pow 4).mul (continuous_const.sub (continuous_const.mul continuous_id))

private theorem grazing_deficit_nonneg {t : ℝ} (ht : 0 ≤ t) (horizon : t ≤ grazingCourse.latest) :
    0 ≤ grazingDeficit t := by
  change t ≤ 4 / 3 at horizon
  exact mul_nonneg (pow_nonneg ht 4) (by linarith only [horizon])

private def grazingPath : Path where
  position t := Point.xyz (t - grazingLoss t) 0 0
  ambientVelocity t := Point.xyz (1 - grazingDeficit t) 0 0
  lateralCommand _ := 0
  endTime := grazingCourse.latest

private theorem grazing_dynamics : Dynamics grazingPath grazingCourse where
  normalized := by ext i; cases i <;> norm_num [grazingPath, grazingCourse, grazingLoss, Point.xyz]
  end_nonneg := by norm_num [grazingPath, grazingCourse]
  continuous_path := (continuous_pi fun i => by
    cases i with
    | x =>
      exact continuous_id.sub
        ((continuous_const.mul (continuous_id.pow 5)).sub (continuous_const.mul (continuous_id.pow 6)))
    | y | z => exact continuous_const).continuousOn
  integral_law i t ht _ _ _ := by
    apply law_of_derivative grazingPath i ht
    · intro u
      cases i with
      | x => exact (hasDerivAt_id' u).sub (grazing_loss_deriv u)
      | y | z => simpa only [grazingPath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero]
          using hasDerivAt_const u (0 : ℝ)
    · cases i with
      | x => exact continuous_const.sub grazing_deficit_continuous
      | y | z => simpa only [grazingPath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero]
          using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

private def grazingBudget : Budget grazingCourse.latest grazingCourse.radius where
  rate t := Point.xyz (grazingDeficit t) 0 0
  integrable i := by
    cases i with
    | x => exact grazing_deficit_continuous.intervalIntegrable ..
    | y | z => exact intervalIntegrable_const
  nonneg i := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 grazingCourse.latest) measurableSet_Ioc]
      with t ht
    cases i with
    | x => exact grazing_deficit_nonneg ht.1.le ht.2
    | y | z => exact le_rfl
  total_le i := by
    cases i with
    | x =>
      change (∫ t in 0..grazingCourse.latest, grazingDeficit t) ≤ 2048 / 3645
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => grazing_loss_deriv t)
        (grazing_deficit_continuous.intervalIntegrable 0 grazingCourse.latest)]
      norm_num [grazingLoss, grazingCourse]
    | y | z => simp [grazingCourse, Point.xyz]

private theorem grazing_enclosure : grazingBudget.Encloses grazingPath := by
  intro i
  apply ae_of_all
  intro t ht0 _ ht _
  cases i with
  | x =>
    change |1 - grazingDeficit t - 1| ≤ grazingDeficit t
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (grazing_deficit_nonneg ht0 ht)]
  | y | z => norm_num [grazingBudget, grazingPath, grazingCourse, Path.velocity,
      Point.withLateralCommand, Point.xyz]

private theorem grazing_incoming {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    grazingPath.position t .x < grazingCourse.finish := by
  have gap : grazingCourse.finish - grazingPath.position t .x =
      (1 - t) ^ 2 * (7 * (1 - t ^ 3) + 4 * t + t ^ 2 + 5 * t ^ 3 * (1 - t)) / 10 := by
    unfold grazingCourse grazingPath grazingLoss Point.xyz
    ring
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have h3 : 0 < 1 - t ^ 3 := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ ht ht0 (by decide : (3 : ℕ) ≠ 0))
  have positive : 0 < 7 * (1 - t ^ 3) + 4 * t + t ^ 2 + 5 * t ^ 3 * (1 - t) := by
    have last := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (pow_nonneg ht0 3)) h1.le
    linarith only [h3, ht0, sq_nonneg t, last]
  apply sub_pos.mp
  rw [gap]
  exact div_pos (mul_pos (sq_pos_of_pos h1) positive) (by norm_num)

/-- An integral error budget admits a first tangency strictly within the finish window. -/
theorem certified_grazing_precedes_later_return :
    FirstFinish (emptyGeometry grazingCourse.corridor) grazingCourse grazingPath .gateHit 1 ∧
    grazingCourse.earliest < 1 ∧ 1 < grazingCourse.latest ∧
    grazingPath.velocity 1 .x = 0 ∧ grazingPath.velocity (11 / 10) .x < 0 ∧
    grazingPath.position (11 / 10) .x < grazingCourse.finish ∧
    ∃ later ∈ Ioo (11 / 10) (6 / 5), grazingPath.position later .x = grazingCourse.finish := by
  have arithmetic : grazingCourse.Arithmetic := by
    constructor
    all_goals try (intro i; cases i)
    all_goals norm_num [grazingCourse, Certificate.nominal, Point.xyz, min_def, max_def]
  have gate : grazingCourse.Certifies .gateHit := by
    norm_num [Certificate.Certifies, Certificate.terminalLower, Certificate.terminalUpper,
      Certificate.nominal, grazingCourse, Point.xyz]
  obtain ⟨τ, first⟩ := firstFinish arithmetic gate (coverage_empty grazingCourse) grazing_dynamics
    grazingBudget grazing_enclosure (Or.inl le_rfl)
  have at_one : grazingPath.position 1 .x = grazingCourse.finish := by
    norm_num [grazingPath, grazingCourse, grazingLoss, Point.xyz]
  have at_or_before : τ ≤ 1 := by
    by_contra! later
    exact (first.incoming_before 1 ⟨by norm_num, later⟩).ne at_one
  have at_or_after : 1 ≤ τ := by
    by_contra! earlier
    exact (grazing_incoming (arithmetic.earliest_nonneg.trans first.time_bounds.1) earlier).ne
      first.at_finish.on_plane
  have contact := le_antisymm at_or_before at_or_after
  subst τ
  have below : grazingPath.position (11 / 10) .x < grazingCourse.finish := by
    norm_num [grazingPath, grazingCourse, grazingLoss, Point.xyz]
  have above : grazingCourse.finish < grazingPath.position (6 / 5) .x := by
    norm_num [grazingPath, grazingCourse, grazingLoss, Point.xyz]
  have continuous_x : ContinuousOn (fun t => grazingPath.position t .x) (Icc (11 / 10) (6 / 5)) :=
    ((continuous_apply Axis.x).comp_continuousOn grazing_dynamics.continuous_path).mono
      (Icc_subset_Icc (by norm_num) (by norm_num [grazingPath, grazingCourse]))
  obtain ⟨later, hl, plane⟩ := intermediate_value_Icc (by norm_num) continuous_x ⟨below.le, above.le⟩
  refine ⟨first, by norm_num [grazingCourse], by norm_num [grazingCourse], ?_, ?_, below, later, ⟨?_, ?_⟩,
    plane⟩
  · norm_num [grazingPath, grazingDeficit, Path.velocity, Point.withLateralCommand, Point.xyz]
  · norm_num [grazingPath, grazingDeficit, Path.velocity, Point.withLateralCommand, Point.xyz]
  · exact hl.1.lt_of_ne (by rintro rfl; exact below.ne plane)
  · exact hl.2.lt_of_ne (by rintro rfl; exact above.ne plane.symm)

private def reverseCourse : Certificate where
  start := Point.xyz 0 0 0
  corridor := ⟨Point.xyz (-1) (-1) (-1), Point.xyz 2 1 1⟩
  velocity := Point.xyz 1 0 0
  radius := Point.xyz (1 / 8) 0 0
  finish := 1 / 2
  gateLower := 0
  gateUpper := 1
  earliest := 1 / 4
  latest := 3 / 4
  horizon := 1

private def reversePath : Path where
  position t := Point.xyz (t + (1 / 8) * (Real.exp (-16 * t) - 1)) 0 0
  ambientVelocity t := Point.xyz (1 - 2 * Real.exp (-16 * t)) 0 0
  lateralCommand _ := 0
  endTime := 3 / 4

private theorem decay_continuous : Continuous (fun t : ℝ => Real.exp (-16 * t)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private theorem decay_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-16 * u)) (-16 * Real.exp (-16 * t)) t := by
  have derivative := ((hasDerivAt_id' t).const_mul (-16 : ℝ)).exp
  rw [show Real.exp (-16 * t) * (-16 * 1) = -16 * Real.exp (-16 * t) by ring] at derivative
  exact derivative

private theorem reverse_dynamics : Dynamics reversePath reverseCourse where
  normalized := by ext i; cases i <;> norm_num [reversePath, reverseCourse, Point.xyz, Real.exp_zero]
  end_nonneg := by norm_num [reversePath]
  continuous_path := (continuous_pi fun i => by
    cases i with
    | x => exact continuous_id.add (continuous_const.mul (decay_continuous.sub continuous_const))
    | y => exact continuous_const
    | z => exact continuous_const).continuousOn
  integral_law i t ht _ _ _ := by
    apply law_of_derivative reversePath i ht
    · intro u
      cases i with
      | x =>
        change HasDerivAt (fun t : ℝ => t + (1 / 8) * (Real.exp (-16 * t) - 1))
          (1 - 2 * Real.exp (-16 * u)) u
        have derivative := (hasDerivAt_id' u).fun_add (((decay_deriv u).sub_const (1 : ℝ)).const_mul
          (1 / 8 : ℝ))
        rw [show 1 + (1 / 8) * (-16 * Real.exp (-16 * u)) = 1 - 2 * Real.exp (-16 * u) by ring]
          at derivative
        exact derivative
      | y => simpa only [reversePath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero]
          using (hasDerivAt_const u (0 : ℝ))
      | z => exact hasDerivAt_const u 0
    · cases i with
      | x => exact continuous_const.sub (continuous_const.mul decay_continuous)
      | y => simpa only [reversePath, Path.velocity, Point.withLateralCommand, Point.xyz, add_zero]
          using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
      | z => exact continuous_const

private def reverseBudget : Budget reverseCourse.latest reverseCourse.radius where
  rate t := Point.xyz (2 * Real.exp (-16 * t)) 0 0
  integrable i := by
    cases i with
    | x => exact (continuous_const.mul decay_continuous).continuousOn.intervalIntegrable
    | y => exact intervalIntegrable_const
    | z => exact intervalIntegrable_const
  nonneg i := ae_of_all _ fun t => by
    cases i with
    | x => exact mul_nonneg (by norm_num) (Real.exp_pos _).le
    | y => exact le_rfl
    | z => exact le_rfl
  total_le i := by
    cases i with
    | x =>
      have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (-1 / 8) * Real.exp (-16 * t))
        (f' := fun t => 2 * Real.exp (-16 * t)) (a := 0) (b := 3 / 4)
        (fun t _ => by
          have derivative := (decay_deriv t).const_mul (-1 / 8 : ℝ)
          rw [show (-1 / 8) * (-16 * Real.exp (-16 * t)) = 2 * Real.exp (-16 * t) by ring] at derivative
          exact derivative)
        (continuous_const.mul decay_continuous).continuousOn.intervalIntegrable
      change (∫ t in (0 : ℝ)..3 / 4, 2 * Real.exp (-16 * t)) ≤ 1 / 8
      rw [integral]
      norm_num [Real.exp_zero]
      linarith only [Real.exp_pos (-12)]
    | y => simp [reverseCourse, Point.xyz]
    | z => simp [reverseCourse, Point.xyz]

private theorem reverse_enclosure : reverseBudget.Encloses reversePath := by
  intro i
  apply ae_of_all
  intro t _ _ _ _
  cases i with
  | x =>
    change |1 - 2 * Real.exp (-16 * t) - 1| ≤ 2 * Real.exp (-16 * t)
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg]
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  | y => norm_num [reverseBudget, reversePath, reverseCourse, Path.velocity, Point.withLateralCommand,
      Point.xyz]
  | z => norm_num [reverseBudget, reversePath, reverseCourse, Path.velocity, Point.withLateralCommand,
      Point.xyz]

private theorem reverse_arithmetic : reverseCourse.Arithmetic := by
  constructor
  all_goals try (intro i; cases i)
  all_goals norm_num [reverseCourse, Certificate.nominal, Point.xyz, min_def, max_def]

private theorem reverse_hit : reverseCourse.Certifies .gateHit := by
  norm_num [Certificate.Certifies, Certificate.terminalLower, Certificate.terminalUpper,
    Certificate.nominal, reverseCourse, Point.xyz]

/-- The theorem certifies a first hit on the inclusive edge for a smooth path that
initially travels strictly upstream. -/
theorem reversal_within_budget_is_certified :
    reversePath.position (1 / 32) .x < reversePath.position 0 .x ∧
    ∃ τ, FirstFinish (emptyGeometry reverseCourse.corridor) reverseCourse reversePath .gateHit τ ∧
      reversePath.position τ .y = reverseCourse.gateLower := by
  constructor
  · have exponential := Real.add_one_le_exp (1 / 2)
    have product : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num [Real.exp_zero]
    have upper := mul_le_mul_of_nonneg_left exponential (Real.exp_pos (-(1 / 2 : ℝ))).le
    rw [product] at upper
    norm_num [reversePath, Point.xyz, Real.exp_zero]
    linarith only [upper]
  · obtain ⟨τ, first⟩ := firstFinish reverse_arithmetic reverse_hit (coverage_empty reverseCourse)
      reverse_dynamics reverseBudget reverse_enclosure (Or.inl le_rfl)
    exact ⟨τ, first, rfl⟩

private def uncertain : Certificate := { reverseCourse with radius := Point.xyz (1 / 8) (1 / 2) 0 }

private theorem uncertain_arithmetic : uncertain.Arithmetic := by
  constructor
  all_goals try (intro i; cases i)
  all_goals norm_num [uncertain, reverseCourse, Certificate.nominal, Point.xyz, min_def, max_def]

private theorem uncertain_witness {cls : FinishClass} (slope : ℝ) (hs : |slope| ≤ 1 / 4)
    (label : uncertain.toCourse.HasClass (slope * (1 / 2)) cls) :
    ∃ (p : Path) (e : Budget uncertain.latest uncertain.radius),
      Dynamics p uncertain ∧ e.Encloses p ∧ Available p (emptyGeometry uncertain.corridor) uncertain ∧
      FirstFinish (emptyGeometry uncertain.corridor) uncertain p cls (1 / 2) := by
  let p := Path.straight uncertain.start (Point.xyz 1 slope 0) 0 uncertain.latest
  let e : Budget uncertain.latest uncertain.radius :=
    { rate := fun _ => Point.xyz 0 |slope| 0
      integrable := fun _ => intervalIntegrable_const
      nonneg := fun i => ae_of_all _ fun _ => by
        cases i <;> simp [Point.xyz, abs_nonneg]
      total_le := fun i => by
        cases i <;> norm_num [uncertain, reverseCourse, Point.xyz, intervalIntegral.integral_const,
          smul_eq_mul]
        linarith only [hs] }
  have dynamics : Dynamics p uncertain :=
    { normalized := by ext i; simp [p, Path.straight]
      end_nonneg := by norm_num [p, Path.straight, uncertain, reverseCourse]
      continuous_path := (continuous_pi fun _ =>
        continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      integral_law := fun i t _ _ _ _ => by
        have integrable : IntervalIntegrable (fun _ : ℝ =>
            (Point.xyz 1 slope 0).withLateralCommand 0 i) volume 0 t := intervalIntegrable_const
        refine ⟨integrable, ?_⟩
        simp only [p, Path.straight, Path.velocity, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, mul_zero, add_zero]
        ring }
  have encloses : e.Encloses p := fun i => ae_of_all _ fun _ _ _ _ _ => by
    cases i <;> simp [p, e, Path.straight, Path.velocity, Point.withLateralCommand, uncertain,
      reverseCourse, Point.xyz]
  have half_le : (1 / 2 : ℝ) ≤ min p.endTime uncertain.latest := by
    norm_num [p, Path.straight, uncertain, reverseCourse]
  have interior : ∀ t ∈ Icc 0 (1 / 2), Interior (emptyGeometry uncertain.corridor) (p.position t) :=
    fun _ ht => interior_empty (dynamics.stays_in_corridor uncertain_arithmetic e encloses
      ⟨ht.1, ht.2.trans half_le⟩)
  have at_half : (1 / 2 : ℝ) ∈ Icc uncertain.earliest uncertain.latest := by
    norm_num [uncertain, reverseCourse]
  have lateral := Certificate.terminal_bounds at_half
    (dynamics.tube uncertain_arithmetic e encloses ⟨by norm_num, half_le⟩)
  refine ⟨p, e, dynamics, encloses, Or.inl le_rfl, at_half, half_le.trans (min_le_left ..),
    ⟨interior _ (by norm_num), ?_, by norm_num [uncertain, reverseCourse]⟩, ?_, interior, lateral, ?_⟩
  · norm_num [p, Path.straight, uncertain, reverseCourse, Point.withLateralCommand, Point.xyz]
  · intro t ht
    simpa [p, Path.straight, uncertain, reverseCourse, Point.withLateralCommand, Point.xyz] using ht.2
  · simpa only [p, Path.straight, uncertain, reverseCourse, Point.withLateralCommand, Point.xyz,
      add_zero, zero_add] using label

/-- The same admissible envelope contains physical first finishes of both classes
when the lateral window straddles an inclusive gate edge. -/
theorem inconclusive_allows_either_class :
    uncertain.Arithmetic ∧ ¬ uncertain.Certifies .gateHit ∧ ¬ uncertain.Certifies .gateMiss ∧
    ∀ cls, ∃ (p : Path) (e : Budget uncertain.latest uncertain.radius),
      Dynamics p uncertain ∧ e.Encloses p ∧ Available p (emptyGeometry uncertain.corridor) uncertain ∧
      FirstFinish (emptyGeometry uncertain.corridor) uncertain p cls (1 / 2) := by
  refine ⟨uncertain_arithmetic, ?_, ?_, ?_⟩
  · norm_num [Certificate.Certifies, Certificate.terminalLower, Certificate.terminalUpper,
      Certificate.nominal, uncertain, reverseCourse, Point.xyz]
  · norm_num [Certificate.Certifies, Certificate.terminalLower, Certificate.terminalUpper,
      Certificate.nominal, uncertain, reverseCourse, Point.xyz]
  · intro cls
    cases cls with
    | gateHit =>
      apply uncertain_witness 0 (by norm_num)
      norm_num [FirstEvent.Certificate.HasClass, FirstEvent.Certificate.IsGateHit,
        Certificate.toCourse, uncertain, reverseCourse]
    | gateMiss =>
      apply uncertain_witness (-1 / 4) (by norm_num)
      norm_num [FirstEvent.Certificate.HasClass, FirstEvent.Certificate.IsGateHit,
        Certificate.toCourse, uncertain, reverseCourse]

end Navier.Tunnel.FirstEvent.Integrated.Regressions
