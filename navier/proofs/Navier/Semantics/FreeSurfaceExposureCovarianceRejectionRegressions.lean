import Navier.Semantics.FreeSurfaceExposureCovarianceBall
import Navier.Semantics.FreeSurfaceExposureCovarianceJointDecision

/-! Inputs with no admissible source, which the guarded decisions reject while the unguarded
compositions (the scalar rule on an interval evaluation, the bare thresholds) decide them. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions

open Set FreeSurfaceExposureCovariance

set_option autoImplicit false

noncomputable section

/-! ### Moment boxes -/

/-- `E r ∈ [-1, 1]`, `E s = 1`, `E[r s] = 0`, `E[s²] = 0`: the omitted interval is `[0, -1]`. -/
def emptyOmittedBox : MomentBox := ⟨-1, 1, 1, 1, 0, 0, 0, 0⟩

theorem emptyOmittedBox_values :
    emptyOmittedBox.omittedLower = 0 ∧ emptyOmittedBox.omittedUpper = -1 ∧
      emptyOmittedBox.lower = -2 ∧ emptyOmittedBox.upper = 1 := by
  norm_num [emptyOmittedBox, MomentBox.omittedLower, MomentBox.omittedUpper, MomentBox.lower,
    MomentBox.upper, MomentBox.crossLower, MomentBox.crossUpper, productLower, productUpper,
    squareLower, squareUpper, max_def, min_def]

theorem empty_omitted_box_is_rejected :
    verdict emptyOmittedBox.lower emptyOmittedBox.upper 2 = .accept ∧
      emptyOmittedBox.decision 2 = .rejected ∧
      ¬ ∃ er es ers ess v : ℝ, emptyOmittedBox.Encloses er es ers ess ∧
        Admissible v (ess - es ^ 2) (ers - er * es) := by
  obtain ⟨h0, h1, h2, h3⟩ := emptyOmittedBox_values
  have hrej : emptyOmittedBox.decision 2 = .rejected := by
    unfold MomentBox.decision
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h0, h1]; norm_num))))))]
  refine ⟨?_, hrej, MomentBox.decision_rejected hrej (by norm_num)⟩
  rw [h2, h3]
  exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- `E r ∈ [1, 0]`: a malformed component. -/
def malformedBox : MomentBox := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

theorem malformed_box_is_rejected :
    verdict malformedBox.lower malformedBox.upper 0 = .accept ∧
      malformedBox.decision 0 = .rejected := by
  have hl : malformedBox.lower = 0 ∧ malformedBox.upper = 0 := by
    norm_num [malformedBox, MomentBox.omittedLower, MomentBox.omittedUpper, MomentBox.lower,
      MomentBox.upper, MomentBox.crossLower, MomentBox.crossUpper, productLower, productUpper,
      squareLower, squareUpper, max_def, min_def]
  refine ⟨?_, ?_⟩
  · rw [hl.1, hl.2]
    exact verdict_accept_iff.mpr ⟨⟨le_rfl, le_rfl⟩, by norm_num, le_rfl⟩
  · unfold MomentBox.decision
    rw [if_pos (Or.inl (by norm_num [malformedBox]))]

/-! ### Zero-variance strata -/

/-- `E r = E s = E[s²] = 0`, `E[r s] = 1`: `t = 0` forces `m = 0`, the box gives `m = 1`. -/
def zeroVarianceBox : MomentBox := ⟨0, 0, 0, 0, 1, 1, 0, 0⟩

theorem zero_variance_box_is_rejected :
    verdict zeroVarianceBox.lower zeroVarianceBox.upper 1 = .violation ∧
      zeroVarianceBox.decision 1 = .rejected ∧
      ¬ ∃ er es ers ess v : ℝ, zeroVarianceBox.Encloses er es ers ess ∧
        Admissible v (ess - es ^ 2) (ers - er * es) := by
  have hl : zeroVarianceBox.lower = 2 ∧ zeroVarianceBox.upper = 2 := by
    norm_num [zeroVarianceBox, MomentBox.omittedLower, MomentBox.omittedUpper, MomentBox.lower,
      MomentBox.upper, MomentBox.crossLower, MomentBox.crossUpper, productLower, productUpper,
      squareLower, squareUpper, max_def, min_def]
  have hp : zeroVarianceBox.PinnedEmpty := by
    norm_num [zeroVarianceBox, MomentBox.PinnedEmpty, MomentBox.pinnedCrossLower,
      MomentBox.pinnedCrossUpper, MomentBox.pinnedMean, MomentBox.omittedUpper, productLower,
      productUpper, squareLower, max_def, min_def]
  have hrej : zeroVarianceBox.decision 1 = .rejected := by
    unfold MomentBox.decision
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))]
  refine ⟨?_, hrej, MomentBox.decision_rejected hrej (by norm_num)⟩
  rw [hl.1, hl.2]
  exact verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩

/-- The neighbour `E[r s] = 0` has the source `r = s = 0` and is decided on `ΔV = 0`. -/
def zeroVarianceNeighbour : MomentBox := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem zero_variance_neighbour_is_decided :
    zeroVarianceNeighbour.decision 1 = .accept ∧ zeroVarianceNeighbour.Encloses 0 0 0 0 ∧
      Admissible 0 (0 - 0 ^ 2) (0 - 0 * 0) := by
  refine ⟨?_, by norm_num [zeroVarianceNeighbour, MomentBox.Encloses],
    ⟨le_rfl, by norm_num, by norm_num⟩⟩
  have hne : ¬ (zeroVarianceNeighbour.rHi < zeroVarianceNeighbour.rLo ∨
      zeroVarianceNeighbour.sHi < zeroVarianceNeighbour.sLo ∨
      zeroVarianceNeighbour.rsHi < zeroVarianceNeighbour.rsLo ∨
      zeroVarianceNeighbour.ssHi < zeroVarianceNeighbour.ssLo ∨
      zeroVarianceNeighbour.omittedUpper < zeroVarianceNeighbour.omittedLower ∨
      zeroVarianceNeighbour.PinnedEmpty) := by
    norm_num [zeroVarianceNeighbour, MomentBox.PinnedEmpty, MomentBox.pinnedCrossLower,
      MomentBox.pinnedCrossUpper, MomentBox.pinnedMean, MomentBox.omittedLower,
      MomentBox.omittedUpper, productLower, productUpper, squareLower, squareUpper, max_def,
      min_def]
  have h0 : zeroVarianceNeighbour.omittedUpper = 0 := by
    norm_num [zeroVarianceNeighbour, MomentBox.omittedUpper, squareLower]
  unfold MomentBox.decision
  rw [if_neg hne, if_pos h0]
  exact verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩

/-- `E r = 1`, `E s ∈ [1, 2]`, `E[r s] = 2`, `E[s²] = 1`: `E s = 1` and `t = 0` are forced, so
`m = 0`, but `E[r s] - E r E s = 1` at the pinned mean. -/
def pinnedMeanBox : MomentBox := ⟨1, 1, 1, 2, 2, 2, 1, 1⟩

theorem pinned_mean_box_is_rejected :
    verdict pinnedMeanBox.lower pinnedMeanBox.upper 2 = .accept ∧
      pinnedMeanBox.decision 2 = .rejected ∧
      ¬ ∃ er es ers ess v : ℝ, pinnedMeanBox.Encloses er es ers ess ∧
        Admissible v (ess - es ^ 2) (ers - er * es) := by
  have hl : pinnedMeanBox.lower = 0 ∧ pinnedMeanBox.upper = 2 := by
    norm_num [pinnedMeanBox, MomentBox.omittedLower, MomentBox.omittedUpper, MomentBox.lower,
      MomentBox.upper, MomentBox.crossLower, MomentBox.crossUpper, productLower, productUpper,
      squareLower, squareUpper, max_def, min_def]
  have hp : pinnedMeanBox.PinnedEmpty := by
    norm_num [pinnedMeanBox, MomentBox.PinnedEmpty, MomentBox.pinnedCrossLower,
      MomentBox.pinnedCrossUpper, MomentBox.pinnedMean, MomentBox.omittedUpper, productLower,
      productUpper, squareLower, max_def, min_def]
  have hrej : pinnedMeanBox.decision 2 = .rejected := by
    unfold MomentBox.decision
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))]
  refine ⟨?_, hrej, MomentBox.decision_rejected hrej (by norm_num)⟩
  rw [hl.1, hl.2]
  exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, le_rfl⟩

/-- The neighbour `E[r s] = 1` has the source `r = s = 1`; the pinned stratum decides `ΔV = 0`
where the interval evaluation `[-2, 0]` is unresolved. -/
def pinnedMeanNeighbour : MomentBox := ⟨1, 1, 1, 2, 1, 1, 1, 1⟩

theorem pinned_mean_neighbour_is_decided :
    pinnedMeanNeighbour.decision 1 = .accept ∧
      verdict pinnedMeanNeighbour.lower pinnedMeanNeighbour.upper 1 = .unresolved ∧
      pinnedMeanNeighbour.Encloses 1 1 1 1 ∧ Admissible 0 (1 - 1 ^ 2) (1 - 1 * 1) := by
  have hl : pinnedMeanNeighbour.lower = -2 ∧ pinnedMeanNeighbour.upper = 0 := by
    norm_num [pinnedMeanNeighbour, MomentBox.omittedLower, MomentBox.omittedUpper,
      MomentBox.lower, MomentBox.upper, MomentBox.crossLower, MomentBox.crossUpper, productLower,
      productUpper, squareLower, squareUpper, max_def, min_def]
  have hne : ¬ (pinnedMeanNeighbour.rHi < pinnedMeanNeighbour.rLo ∨
      pinnedMeanNeighbour.sHi < pinnedMeanNeighbour.sLo ∨
      pinnedMeanNeighbour.rsHi < pinnedMeanNeighbour.rsLo ∨
      pinnedMeanNeighbour.ssHi < pinnedMeanNeighbour.ssLo ∨
      pinnedMeanNeighbour.omittedUpper < pinnedMeanNeighbour.omittedLower ∨
      pinnedMeanNeighbour.PinnedEmpty) := by
    norm_num [pinnedMeanNeighbour, MomentBox.PinnedEmpty, MomentBox.pinnedCrossLower,
      MomentBox.pinnedCrossUpper, MomentBox.pinnedMean, MomentBox.omittedLower,
      MomentBox.omittedUpper, productLower, productUpper, squareLower, squareUpper, max_def,
      min_def]
  have h0 : pinnedMeanNeighbour.omittedUpper = 0 := by
    norm_num [pinnedMeanNeighbour, MomentBox.omittedUpper, squareLower, min_def]
  refine ⟨?_, ?_, by norm_num [pinnedMeanNeighbour, MomentBox.Encloses],
    ⟨le_rfl, by norm_num, by norm_num⟩⟩
  · unfold MomentBox.decision
    rw [if_neg hne, if_pos h0]
    exact verdict_accept_iff.mpr ⟨⟨le_rfl, by norm_num⟩, by norm_num, by norm_num⟩
  · rw [hl.1, hl.2]
    refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨h, _⟩; norm_num at h
    · rintro (h | h) <;> norm_num at h

/-! ### Joint boxes -/

/-- `t ≤ -1`: the thresholds pass, yet every admissible witness has `t ≥ 0`. -/
theorem negative_omitted_box_is_rejected :
    JointLowerAccept 0 0 (-1) 0 ∧ JointUpperAccept 0 0 (-1) 0 ∧
      jointVerdict 0 0 0 (-1) (-1) 0 = .rejected := by
  refine ⟨Or.inr (Or.inl le_rfl), Or.inl (by norm_num), ?_⟩
  unfold jointVerdict
  have he : JointEmpty 0 0 0 (-1) := Or.inl (by norm_num)
  rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr he))))]

/-- `V = 0` forces `m = 0`, but `m ∈ [1, 1]`: the box misses Cauchy-Schwarz. -/
theorem cauchy_schwarz_empty_box_is_rejected :
    JointLowerAccept 0 1 0 3 ∧ JointUpperAccept 0 1 0 3 ∧
      jointVerdict 0 1 1 0 0 3 = .rejected ∧
      ¬ ∃ v t m : ℝ, Admissible v t m ∧ v ≤ 0 ∧ m ∈ Icc 1 1 ∧ t ∈ Icc 0 0 := by
  have hrej : jointVerdict 0 1 1 0 0 3 = .rejected := by
    unfold jointVerdict
    have he : JointEmpty 0 1 1 0 := Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr he))))]
  exact ⟨Or.inl (by norm_num), Or.inl (by norm_num), hrej,
    jointVerdict_rejected hrej (by norm_num) le_rfl le_rfl le_rfl⟩

/-- `V = 0` forces `m = 0`; `JointEmpty` covers it through its Cauchy-Schwarz clause. -/
theorem zero_retained_variance_box_is_rejected :
    JointLowerAccept 0 1 0 3 ∧ JointUpperAccept 0 1 1 3 ∧ jointVerdict 0 1 1 0 1 3 = .rejected ∧
      jointVerdict 0 (-1) 1 0 1 3 = .accept := by
  have he : JointEmpty 0 1 1 1 := Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)
  refine ⟨Or.inl (by norm_num), Or.inl (by norm_num), ?_, ?_⟩
  · unfold jointVerdict
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr he))))]
  · exact jointVerdict_eq_accept (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))

/-- `t_hi = 0` forces `m = 0`; `JointEmpty` covers it through its Cauchy-Schwarz clause. -/
theorem zero_omitted_box_is_rejected :
    JointLowerAccept 1 1 0 3 ∧ JointUpperAccept 1 1 0 3 ∧ jointVerdict 1 1 1 0 0 3 = .rejected ∧
      jointVerdict 1 (-1) 1 0 0 3 = .accept := by
  have he : JointEmpty 1 1 1 0 := Or.inr (Or.inl ⟨by norm_num, by norm_num⟩)
  refine ⟨Or.inl (by norm_num), Or.inl (by norm_num), ?_, ?_⟩
  · unfold jointVerdict
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr he))))]
  · exact jointVerdict_eq_accept (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
      (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))

/-- `thi = 0`: the thresholds leave `jointVerdict` unresolved; the change is `0` and
`jointDecision` accepts at `eps = 0`. -/
theorem joint_decision_exact_on_zero_omitted :
    jointVerdict 1 (-1) 1 0 0 0 = .unresolved ∧ jointDecision 1 (-1) 1 0 0 0 = .accept ∧
      (∀ v t m : ℝ, Admissible v t m → t ≤ 0 → 2 * m + t = 0) ∧ Admissible 1 0 0 := by
  have hv : jointVerdict 1 (-1) 1 0 0 0 = .unresolved := by
    unfold jointVerdict
    rw [if_neg (by unfold JointEmpty; norm_num),
      if_neg (by unfold JointLowerAccept JointUpperAccept; norm_num),
      if_neg (by unfold JointLowViolation JointHighViolation; norm_num)]
  refine ⟨hv, ?_, fun v t m h ht => change_zero_of_omitted_nonpos h ht,
    ⟨by norm_num, le_rfl, by norm_num⟩⟩
  unfold jointDecision
  rw [hv, if_neg (by decide), if_pos rfl]
  exact verdict_accept_iff.mpr ⟨⟨le_rfl, le_rfl⟩, by norm_num, by norm_num⟩

/-- `V = 0`: the change is `t ∈ [2, 3]`, attained at both ends; `jointVerdict` is unresolved at
`eps = 1`, and `jointDecision` reports the violation, which every admissible point confirms. -/
theorem joint_decision_exact_on_zero_retained :
    jointVerdict 0 (-1) 1 2 3 1 = .unresolved ∧ jointDecision 0 (-1) 1 2 3 1 = .violation ∧
      (∀ v t m : ℝ, Admissible v t m → v ≤ 0 → m ∈ Icc (-1) 1 → t ∈ Icc 2 3 → 1 < |2 * m + t|) ∧
      Admissible 0 2 0 ∧ Admissible 0 3 0 := by
  have hv : jointVerdict 0 (-1) 1 2 3 1 = .unresolved := by
    unfold jointVerdict
    rw [if_neg (by unfold JointEmpty; norm_num),
      if_neg (by unfold JointLowerAccept JointUpperAccept; norm_num),
      if_neg (by unfold JointLowViolation JointHighViolation; norm_num)]
  have hd : jointDecision 0 (-1) 1 2 3 1 = .violation := by
    unfold jointDecision
    rw [hv, if_neg (by decide), if_neg (by norm_num), if_pos rfl, max_eq_left (by norm_num)]
    exact verdict_violation_iff.mpr ⟨⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩
  exact ⟨hv, hd, fun v t m h hv hm ht => jointDecision_violation_sound hd h hv hm ht,
    ⟨le_rfl, by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num, by norm_num⟩⟩

/-! ### Balls -/

theorem ball_negative_variance_values : ballLower (-1) 0 = 1 ∧ ballUpper (-1) 0 = 1 := by
  have hs : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero'.mpr (by norm_num)
  simp only [ballLower, ballUpper, hs]
  norm_num

/-- `V < 0`: no source, yet the unguarded rule reports a violation. -/
theorem ball_negative_variance_is_rejected :
    verdict (ballLower (-1) 0) (ballUpper (-1) 0) (1 / 2) = .violation ∧
      ballDecision (-1) 0 (1 / 2) = .rejected := by
  refine ⟨?_, ?_⟩
  · rw [ball_negative_variance_values.1, ball_negative_variance_values.2]
    exact verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩
  · unfold ballDecision
    rw [if_pos (Or.inl (by norm_num))]

/-- `B < 0` is malformed: the unguarded rule reports a violation that the source `s = 0` with
`t = 0 ≤ B²` contradicts. -/
theorem ball_negative_radius_is_rejected :
    verdict (ballLower 0 (-1)) (ballUpper 0 (-1)) (1 / 2) = .violation ∧
      Admissible 0 0 0 ∧ (0 : ℝ) ≤ (-1) ^ 2 ∧ |2 * (0 : ℝ) + 0| ≤ 1 / 2 ∧
      ballDecision 0 (-1) (1 / 2) = .rejected := by
  have hv : ballLower 0 (-1) = 1 ∧ ballUpper 0 (-1) = 1 := by
    simp only [ballLower, ballUpper, Real.sqrt_zero]
    norm_num
  refine ⟨?_, ⟨le_rfl, le_rfl, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  · rw [hv.1, hv.2]
    exact verdict_violation_iff.mpr ⟨⟨le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩
  · unfold ballDecision
    rw [if_pos (Or.inr (by norm_num))]

end
end Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.emptyOmittedBox_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.emptyOmittedBox_values

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.empty_omitted_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.empty_omitted_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.malformed_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.malformed_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_variance_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_variance_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_variance_neighbour_is_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_variance_neighbour_is_decided

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.pinned_mean_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.pinned_mean_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.pinned_mean_neighbour_is_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.pinned_mean_neighbour_is_decided

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.negative_omitted_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.negative_omitted_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.cauchy_schwarz_empty_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.cauchy_schwarz_empty_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_retained_variance_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_retained_variance_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_omitted_box_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.zero_omitted_box_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.joint_decision_exact_on_zero_omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.joint_decision_exact_on_zero_omitted

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.joint_decision_exact_on_zero_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.joint_decision_exact_on_zero_retained

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.ball_negative_variance_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.ball_negative_variance_values

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.ball_negative_variance_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.ball_negative_variance_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.ball_negative_radius_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions.ball_negative_radius_is_rejected
