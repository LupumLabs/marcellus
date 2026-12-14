import Navier.Semantics.FreeSurfaceExposureCovarianceRegressions
import Navier.Semantics.FreeSurfaceExposureCovarianceBall

/-! Exact witnesses against unsound enclosures: the ball with `v_lo` or without `max`,
interval evaluation taken for the hull, lower-end Cauchy-Schwarz cuts, independent bounding,
the four-moment witness in place of a generator class, and arithmetic shortcuts. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions

open Set FreeSurfaceExposureCovariance FreeSurfaceExposureCovarianceRegressions
open scoped BigOperators

set_option autoImplicit false

noncomputable section

def unitRetained : Fin 2 → ℝ := ![-1, 1]

theorem unitRetained_mean : U2.mean unitRetained = 0 := by
  simp only [U2_mean, unitRetained, Matrix.cons_val]
  norm_num

theorem unitRetained_energy : U2.cov unitRetained unitRetained = 1 := by
  simp only [Weights.cov, U2_mean, unitRetained, Matrix.cons_val]
  norm_num

/-- `s = λ r` on `U2` with `r = (-1, 1)`: `v = 1`, `m = λ`, `t = λ²`, `ΔV = 2 λ + λ²`. -/
theorem scaled_moments (c : ℝ) :
    U2.cov unitRetained (fun i => c * unitRetained i) = c ∧
      U2.cov (fun i => c * unitRetained i) (fun i => c * unitRetained i) = c ^ 2 ∧
      U2.change unitRetained (fun i => c * unitRetained i) = 2 * c + c ^ 2 := by
  simp only [Weights.change, Weights.cov, U2_mean, unitRetained, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring⟩

theorem sqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-! ### S5: the ball needs `v_hi` at both ends and the `max` -/

theorem lower_retained_ball :
    ballLower (1 / 4) (1 / 10) = -9 / 100 ∧ ballUpper (1 / 4) (1 / 10) = 11 / 100 := by
  simp only [ballLower, ballUpper, sqrt_quarter]
  rw [max_eq_right (by norm_num)]
  norm_num

theorem upper_retained_ball :
    ballLower 1 (1 / 10) = -19 / 100 ∧ ballUpper 1 (1 / 10) = 21 / 100 := by
  simp only [ballLower, ballUpper, Real.sqrt_one]
  rw [max_eq_right (by norm_num)]
  norm_num

theorem lower_retained_ball_is_not_upper_bound :
    ¬ ∀ r s : Fin 2 → ℝ, 1 / 4 ≤ U2.cov r r → U2.cov r r ≤ 1 → U2.cov s s ≤ (1 / 10) ^ 2 →
      U2.change r s ≤ ballUpper (1 / 4) (1 / 10) := by
  intro h
  obtain ⟨_, ht, hc⟩ := scaled_moments (1 / 10)
  have := h unitRetained _ (by rw [unitRetained_energy]; norm_num) unitRetained_energy.le
    ht.le
  rw [hc, lower_retained_ball.2] at this
  norm_num at this

theorem lower_retained_ball_accepts_violating_source :
    verdict (ballLower (1 / 4) (1 / 10)) (ballUpper (1 / 4) (1 / 10)) (3 / 20) = .accept ∧
      3 / 20 < U2.change unitRetained (fun i => (1 / 10) * unitRetained i) := by
  rw [lower_retained_ball.1, lower_retained_ball.2, (scaled_moments (1 / 10)).2.2]
  exact ⟨verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
    by norm_num⟩

/-- Necessity witness: the source sits on the upper end of the `v_hi` ball. -/
theorem upper_retained_ball_attained :
    U2.change unitRetained (fun i => (1 / 10) * unitRetained i) = ballUpper 1 (1 / 10) := by
  rw [(scaled_moments (1 / 10)).2.2, upper_retained_ball.2]
  norm_num

def ballLowerWithoutMax (V B : ℝ) : ℝ := (Real.sqrt V - B) ^ 2 - V

theorem ball_without_max_is_not_lower_bound :
    ¬ ∀ r s : Fin 2 → ℝ, U2.cov r r ≤ 1 → U2.cov s s ≤ 3 ^ 2 →
      ballLowerWithoutMax 1 3 ≤ U2.change r s := by
  intro h
  obtain ⟨_, ht, hc⟩ := scaled_moments (-1)
  have := h unitRetained _ unitRetained_energy.le (by rw [ht]; norm_num)
  rw [hc, ballLowerWithoutMax, Real.sqrt_one] at this
  norm_num at this

theorem ball_without_max_false_violation :
    verdict (ballLowerWithoutMax 1 3) (ballUpper 1 3) 2 = .violation ∧
      |U2.change unitRetained (fun i => (-1) * unitRetained i)| ≤ 2 := by
  rw [(scaled_moments (-1)).2.2, ballLowerWithoutMax, ballUpper, Real.sqrt_one]
  refine ⟨verdict_violation_iff.mpr ⟨⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩, ?_⟩
  rw [abs_le]
  constructor <;> norm_num

/-! ### S6: interval evaluation is sound but not the hull; lower-end cuts are unsound -/

def dependentBox : MomentBox := ⟨1, 1, -5 / 4, -3 / 4, -25 / 16, -25 / 16, 17 / 8, 17 / 8⟩

theorem dependentBox_interval :
    dependentBox.lower = -17 / 16 ∧ dependentBox.upper = 15 / 16 := by
  norm_num [MomentBox.lower, MomentBox.upper, MomentBox.crossLower, MomentBox.crossUpper,
    MomentBox.omittedLower, MomentBox.omittedUpper, dependentBox, productLower, productUpper,
    squareLower, squareUpper, max_def, min_def]

/-- `E s` occurs twice: every consistent change is `-(1 + E s)²`. -/
theorem dependentBox_change {er es ers ess : ℝ} (h : dependentBox.Encloses er es ers ess) :
    2 * (ers - er * es) + (ess - es ^ 2) = -(1 + es) ^ 2 := by
  obtain ⟨hr, _, hrs, hss⟩ := h
  have er1 : er = 1 := le_antisymm hr.2 hr.1
  have ers1 : ers = -25 / 16 := le_antisymm hrs.2 hrs.1
  have ess1 : ess = 17 / 8 := le_antisymm hss.2 hss.1
  rw [er1, ers1, ess1]
  ring

theorem dependentBox_hull {er es ers ess : ℝ} (h : dependentBox.Encloses er es ers ess) :
    2 * (ers - er * es) + (ess - es ^ 2) ∈ Icc (-1 / 16) 0 := by
  rw [dependentBox_change h]
  obtain ⟨_, hs, _, _⟩ := h
  have h1 := hs.1
  have h2 := hs.2
  dsimp only [dependentBox] at h1 h2
  constructor <;> nlinarith

theorem interval_evaluation_is_not_hull :
    ¬ ∃ er es ers ess : ℝ, dependentBox.Encloses er es ers ess ∧
      2 * (ers - er * es) + (ess - es ^ 2) = dependentBox.lower := by
  rintro ⟨er, es, ers, ess, h, he⟩
  have := (dependentBox_hull h).1
  rw [he, dependentBox_interval.1] at this
  norm_num at this

theorem dependentBox_verdicts :
    dependentBox.decision (1 / 8) = .unresolved ∧ verdict (-1 / 16) 0 (1 / 8) = .accept := by
  have hne : ¬ (dependentBox.rHi < dependentBox.rLo ∨ dependentBox.sHi < dependentBox.sLo ∨
      dependentBox.rsHi < dependentBox.rsLo ∨ dependentBox.ssHi < dependentBox.ssLo ∨
      dependentBox.omittedUpper < dependentBox.omittedLower ∨ dependentBox.PinnedEmpty) := by
    norm_num [dependentBox, MomentBox.PinnedEmpty, MomentBox.omittedLower,
      MomentBox.omittedUpper, squareLower, squareUpper, max_def, min_def]
  have hnz : ¬ dependentBox.omittedUpper = 0 := by
    norm_num [dependentBox, MomentBox.omittedUpper, squareLower, min_def]
  unfold MomentBox.decision
  rw [if_neg hne, if_neg hnz, dependentBox_interval.1, dependentBox_interval.2]
  refine ⟨verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩,
    verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  · rintro ⟨h, _⟩; norm_num at h
  · rintro (h | h) <;> norm_num at h

/-- The hull's lower end is attained by a genuine two-atom source. -/
theorem dependentBox_lower_attained :
    dependentBox.Encloses (U2.mean ![7 / 12, 17 / 12]) (U2.mean ![-1 / 2, -2])
      (U2.mean fun i => ![7 / 12, 17 / 12] i * ![-1 / 2, -2] i)
      (U2.mean fun i => ![-1 / 2, -2] i ^ 2) ∧
    U2.change ![7 / 12, 17 / 12] ![-1 / 2, -2] = -1 / 16 := by
  simp only [MomentBox.Encloses, dependentBox, Weights.change, Weights.cov, U2_mean,
    Matrix.cons_val, mem_Icc]
  norm_num

theorem lower_end_cauchy_schwarz_cut_is_unsound :
    ¬ ∀ r s : Fin 2 → ℝ, 1 / 4 ≤ U2.cov r r → U2.cov r r ≤ 1 → 1 / 4 ≤ U2.cov s s →
      U2.cov s s ≤ 1 → U2.cov r s ^ 2 ≤ 1 / 4 * (1 / 4) := by
  intro h
  obtain ⟨hm, ht, _⟩ := scaled_moments 1
  have := h unitRetained _ (by rw [unitRetained_energy]; norm_num) unitRetained_energy.le
    (by rw [ht]; norm_num) (by rw [ht]; norm_num)
  rw [hm] at this
  norm_num at this

theorem lower_end_cut_accepts_violating_source :
    verdict (2 * (-1 / 4) + 1 / 4) (2 * (1 / 4) + 1) 2 = .accept ∧
      2 < U2.change unitRetained (fun i => 1 * unitRetained i) := by
  rw [(scaled_moments 1).2.2]
  exact ⟨verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
    by norm_num⟩

/-! ### S7 and H16: independent bounding is not the joint bound -/

theorem independent_bounds_unresolved :
    verdict (2 * (-1 / 2) + 0) (2 * 0 + 1 / 4) (3 / 4) = .unresolved ∧
      verdict (max (2 * (-1 / 2) + 0) (-1)) (2 * 0 + 1 / 4) (3 / 4) = .unresolved := by
  rw [max_eq_left (by norm_num)]
  have h : verdict (2 * (-1 / 2) + 0) (2 * 0 + 1 / 4) (3 / 4) = .unresolved := by
    refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨h, _⟩; norm_num at h
    · rintro (h | h) <;> norm_num at h
  exact ⟨h, h⟩

theorem joint_bound_accepts : jointVerdict 1 (-1 / 2) 0 0 (1 / 4) (3 / 4) = .accept :=
  jointVerdict_eq_accept (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) (Or.inl le_rfl)
    (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))) (Or.inl (by norm_num))

/-- The joint lower end `-3/4` is attained by `s = -r/2`, inside the box. -/
theorem joint_lower_attained_by_source :
    U2.cov unitRetained (fun i => (-1 / 2) * unitRetained i) ∈ Icc (-1 / 2) 0 ∧
      U2.cov (fun i => (-1 / 2) * unitRetained i) (fun i => (-1 / 2) * unitRetained i) ∈
        Icc 0 (1 / 4) ∧
      U2.change unitRetained (fun i => (-1 / 2) * unitRetained i) = -3 / 4 := by
  obtain ⟨hm, ht, hc⟩ := scaled_moments (-1 / 2)
  rw [hm, ht, hc]
  norm_num

theorem independent_lower_is_not_attained :
    ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ 1 ∧ m ∈ Icc (-1 / 2) 0 ∧ t ∈ Icc 0 (1 / 4) ∧
      2 * m + t = 2 * (-1 / 2) + 0 := by
  rintro ⟨v, t, m, h, hv, hm, ht, he⟩
  have := joint_lower_bound h hv hm.1 ht.1 (by norm_num : (0 : ℝ) < 1) (by norm_num)
  rw [he, max_eq_right (by norm_num)] at this
  norm_num at this

/-! ### H18: four moments with Cauchy-Schwarz do not reproduce a generator class -/

def h18Retained : Fin 4 → ℝ := ![1, 0, -1, 0]

def h18Generator : Fin 4 → ℝ := ![1, 1, -1, -1]

def h18Box : MomentBox := ⟨0, 0, 0, 0, -1 / 2, 0, 0, 1⟩

theorem h18_class (c : ℝ) :
    h18Box.Encloses (Z4.mean h18Retained) (Z4.mean fun i => c * h18Generator i)
        (Z4.mean fun i => h18Retained i * (c * h18Generator i))
        (Z4.mean fun i => (c * h18Generator i) ^ 2) ↔ c ∈ Icc (-1) 0 := by
  simp only [MomentBox.Encloses, h18Box, Z4_mean, h18Retained, h18Generator, Matrix.cons_val,
    mem_Icc]
  constructor
  · rintro ⟨_, _, ⟨h1, h2⟩, _⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by norm_num, by norm_num, ⟨by linarith, by linarith⟩, ⟨by positivity, by nlinarith⟩⟩

theorem h18_class_change (c : ℝ) :
    Z4.change h18Retained (fun i => c * h18Generator i) = c + c ^ 2 := by
  simp only [Weights.change, Weights.cov, Z4_mean, h18Retained, h18Generator, Matrix.cons_val]
  ring

theorem h18_class_accepts {c : ℝ} (hc : c ∈ Icc (-1) 0) :
    |Z4.change h18Retained (fun i => c * h18Generator i)| ≤ 3 / 8 := by
  rw [h18_class_change, abs_le]
  constructor <;> nlinarith [hc.1, hc.2]

/-- `s = -r` matches the four-moment box but lies outside the generator class. -/
theorem h18_excluded_source :
    h18Box.Encloses (Z4.mean h18Retained) (Z4.mean fun i => -h18Retained i)
        (Z4.mean fun i => h18Retained i * -h18Retained i) (Z4.mean fun i => (-h18Retained i) ^ 2) ∧
      Z4.change h18Retained (fun i => -h18Retained i) = -1 / 2 ∧
      ∀ c : ℝ, (fun i => c * h18Generator i) ≠ fun i => -h18Retained i := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [MomentBox.Encloses, h18Box, Z4_mean, h18Retained, Matrix.cons_val, mem_Icc]
    norm_num
  · simp only [Weights.change, Weights.cov, Z4_mean, h18Retained, Matrix.cons_val]
    norm_num
  · intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp only [h18Generator, h18Retained, Matrix.cons_val] at h0 h1
    linarith

theorem moment_witness_is_not_generator_witness :
    ¬ ∀ s : Fin 4 → ℝ,
      h18Box.Encloses (Z4.mean h18Retained) (Z4.mean s) (Z4.mean fun i => h18Retained i * s i)
        (Z4.mean fun i => s i ^ 2) → |Z4.change h18Retained s| ≤ 3 / 8 := by
  intro h
  obtain ⟨hbox, hchange, _⟩ := h18_excluded_source
  have := h _ hbox
  rw [hchange, abs_le] at this
  norm_num at this

/-! ### Arithmetic shortcuts with exact wrong verdicts -/

def dropRetained : Fin 2 → ℝ := ![1, 0]

def dropOmitted : Fin 2 → ℝ := ![0, 1 / 2]

theorem dropped_mean_product :
    U2.change dropRetained dropOmitted = -3 / 16 ∧
      2 * U2.mean (fun i => dropRetained i * dropOmitted i) + U2.cov dropOmitted dropOmitted =
        1 / 16 := by
  simp only [Weights.change, Weights.cov, U2_mean, dropRetained, dropOmitted, Matrix.cons_val]
  norm_num

theorem dropped_mean_product_is_not_change :
    ¬ ∀ r s : Fin 2 → ℝ, U2.change r s = 2 * U2.mean (fun i => r i * s i) + U2.cov s s := by
  intro h
  have := h dropRetained dropOmitted
  rw [dropped_mean_product.1, dropped_mean_product.2] at this
  norm_num at this

theorem dropped_mean_product_verdicts :
    verdict (-3 / 16) (-3 / 16) (1 / 8) = .violation ∧ verdict (1 / 16) (1 / 16) (1 / 8) = .accept :=
  ⟨verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inl (by norm_num)⟩,
    verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩⟩

theorem dropped_mean_square_is_not_change :
    ¬ ∀ r s : Fin 2 → ℝ,
      U2.change r s = 2 * U2.cov r s + U2.mean (fun i => s i ^ 2) := by
  intro h
  have := h (fun _ => 1) (fun _ => 1)
  simp only [Weights.change, Weights.cov, U2_mean] at this
  norm_num at this

/-- `2 m ≤ eps - t_hi` needs `eps - t_hi ≥ 0` before squaring. -/
theorem unsigned_upper_square_is_unsound :
    ¬ ∀ v t m thi eps : ℝ, Admissible v t m → t ≤ thi → 4 * v * thi ≤ (eps - thi) ^ 2 →
      2 * m + t ≤ eps := by
  intro h
  have := h (1 / 4) 4 1 4 1 ⟨by norm_num, by norm_num, by norm_num⟩ le_rfl (by norm_num)
  norm_num at this

/-- The admissible point above is the source `s = 4 r` with `r = (-1/2, 1/2)`. -/
theorem unsigned_upper_square_source :
    U2.cov ![-1 / 2, 1 / 2] ![-1 / 2, 1 / 2] = 1 / 4 ∧ U2.cov ![-1 / 2, 1 / 2] ![-2, 2] = 1 ∧
      U2.cov ![-2, 2] ![-2, 2] = 4 ∧ U2.change ![-1 / 2, 1 / 2] ![-2, 2] = 6 := by
  simp only [Weights.change, Weights.cov, U2_mean, Matrix.cons_val]
  norm_num

/-- `t - eps > 2 √(V t)` needs `t - eps > 0` before squaring. -/
theorem unsigned_lower_square_is_unsound :
    ¬ ∀ v t m eps : ℝ, Admissible v t m → 4 * v * t < (t - eps) ^ 2 → eps < 2 * m + t := by
  intro h
  have := h (1 / 100) (1 / 100) (-1 / 100) 1 ⟨by norm_num, by norm_num, by norm_num⟩
    (by norm_num)
  norm_num at this

/-- Truncating division is not an outward rounding: `-17/256` lies below `tdiv (-17) 16 / 16`. -/
theorem truncation_is_not_floor :
    Int.tdiv (-17) 16 = -1 ∧ Int.fdiv (-17) 16 = -2 ∧
      (-17 / 256 : ℝ) < (Int.tdiv (-17) 16 : ℝ) / 16 ∧ ((Int.fdiv (-17) 16 : ℤ) : ℝ) / 16 ≤ -17 / 256 := by
  have ht : Int.tdiv (-17) 16 = -1 := by decide
  have hf : Int.fdiv (-17) 16 = -2 := by decide
  refine ⟨ht, hf, ?_, ?_⟩
  · rw [ht]; norm_num
  · rw [hf]; norm_num

theorem truncated_box_accepts_violating_source :
    jointVerdict 1 (-1 / 16) (-1 / 16) 0 (1 / 16) (1 / 8) = .accept ∧
      U2.cov unitRetained (fun i => (-17 / 256) * unitRetained i) < -1 / 16 ∧
      U2.change unitRetained (fun i => (-17 / 256) * unitRetained i) < -1 / 8 := by
  obtain ⟨hm, _, hc⟩ := scaled_moments (-17 / 256)
  rw [hm, hc]
  refine ⟨jointVerdict_eq_accept (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (Or.inl (by norm_num)) (Or.inr (by norm_num))
    (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))) (Or.inl (by norm_num)), by norm_num,
    by norm_num⟩

/-- Nearest rounding of `E[s²]` to the grid `1/16` is not an enclosure. -/
theorem nearest_rounding_is_not_enclosure :
    U2.change 0 ![9 / 32, -9 / 32] = 81 / 1024 ∧ round ((81 / 1024 : ℝ) * 16) = 1 ∧
      verdict (81 / 1024) (81 / 1024) (1 / 16) = .violation ∧
      verdict (1 / 16) (1 / 16) (1 / 16) = .accept := by
  refine ⟨?_, ?_, verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩,
    verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩⟩
  · simp only [Weights.change, Weights.cov, U2_mean, Matrix.cons_val, Pi.zero_apply]
    norm_num
  · rw [round_eq, Int.floor_eq_iff]
    norm_num

end
end Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unitRetained_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unitRetained_mean

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unitRetained_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unitRetained_energy

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.scaled_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.scaled_moments

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.sqrt_quarter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.sqrt_quarter

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_retained_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_retained_ball

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.upper_retained_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.upper_retained_ball

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_retained_ball_is_not_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_retained_ball_is_not_upper_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_retained_ball_accepts_violating_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_retained_ball_accepts_violating_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.upper_retained_ball_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.upper_retained_ball_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.ball_without_max_is_not_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.ball_without_max_is_not_lower_bound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.ball_without_max_false_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.ball_without_max_false_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_interval

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.interval_evaluation_is_not_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.interval_evaluation_is_not_hull

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_verdicts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_lower_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dependentBox_lower_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_end_cauchy_schwarz_cut_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_end_cauchy_schwarz_cut_is_unsound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_end_cut_accepts_violating_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.lower_end_cut_accepts_violating_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.independent_bounds_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.independent_bounds_unresolved

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.joint_bound_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.joint_bound_accepts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.joint_lower_attained_by_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.joint_lower_attained_by_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.independent_lower_is_not_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.independent_lower_is_not_attained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_class

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_class_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_class_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_class_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_class_accepts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_excluded_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.h18_excluded_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.moment_witness_is_not_generator_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.moment_witness_is_not_generator_witness

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_product

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_product_is_not_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_product_is_not_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_product_verdicts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_product_verdicts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_square_is_not_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.dropped_mean_square_is_not_change

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unsigned_upper_square_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unsigned_upper_square_is_unsound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unsigned_upper_square_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unsigned_upper_square_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unsigned_lower_square_is_unsound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.unsigned_lower_square_is_unsound

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.truncation_is_not_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.truncation_is_not_floor

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.truncated_box_accepts_violating_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.truncated_box_accepts_violating_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.nearest_rounding_is_not_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceEnclosureRegressions.nearest_rounding_is_not_enclosure
