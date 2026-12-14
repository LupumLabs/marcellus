import Navier.Semantics.FreeSurfaceExposureCovarianceCross
import Navier.Semantics.FreeSurfaceExposureCovarianceWaveRegressions
import Navier.Semantics.FreeSurfaceExposureCovarianceRejectionRegressions
import Navier.Semantics.FreeSurfaceExposureCovarianceRectangleBenchmark
import Navier.Semantics.FreeSurfaceExposureCovarianceRegressions

/-! Exact benchmarks include a sharp endpoint, a split-band example, and the cosine pair
compared in `FreeSurfaceExposureCovarianceCrossWaveRegressions`. The cross-square acceptance
controls include a wave pair that cross evidence cannot separate. -/

namespace Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions

open Set Matrix FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
  FreeSurfaceExposureCovariance FreeSurfaceExposureCovarianceWaveRegressions
  FreeSurfaceExposureCovarianceRejectionRegressions FreeSurfaceExposureCovarianceRectangleBenchmark
  FreeSurfaceExposureCovarianceRegressions
open scoped BigOperators

set_option autoImplicit false

noncomputable section

local notation "π" => Real.pi

/-! ### H26: the cross-square rule, sharp -/

/-- H26: equality `2√P + θ = eps` accepts, and the source `v = 1/4`, `t = 1/2`, `m = 1/4`
attains `eps`. -/
theorem cross_square_equality_accepts :
    crossDecision (1 / 4) (1 / 16) (1 / 2) 1 = .accept ∧ Admissible (1 / 4) (1 / 2) (1 / 4) ∧
      (1 / 4 : ℝ) ^ 2 ≤ 1 / 16 ∧ |2 * (1 / 4 : ℝ) + 1 / 2| = 1 := by
  refine ⟨(crossDecision_accept_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- H26: just above the test a source in the class exceeds `eps`: `P = 9/100`. -/
theorem cross_square_test_is_sharp :
    crossDecision (1 / 4) (9 / 100) (1 / 2) 1 ≠ .accept ∧ Admissible (1 / 4) (1 / 2) (3 / 10) ∧
      (3 / 10 : ℝ) ^ 2 ≤ 9 / 100 ∧ 1 < |2 * (3 / 10 : ℝ) + 1 / 2| := by
  refine ⟨fun h => ?_, ⟨by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have := (crossDecision_accept_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp h
  norm_num at this

/-- H26: `θ > eps` is unresolved, never a violation. -/
theorem cross_square_large_tail_unresolved : crossDecision 1 0 2 1 = .unresolved := by
  rw [crossDecision_eq (by norm_num) le_rfl (by norm_num)]
  have hL : crossSquareLower 1 0 = 0 := by simp [crossSquareLower]
  have hU : crossSquareUpper 0 2 = 2 := by simp [crossSquareUpper]
  rw [hL, hU]
  refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro ⟨-, h⟩
    norm_num at h
  · rintro (h | h) <;> norm_num at h

/-- The words `(V, P, θ) = (1, 0, 2)` fail the test at `eps = 1`, yet the decision proves no
violation: the zero omitted field lies in their class (`v ≤ 1`, `m² ≤ 0`, `t ≤ 2`) with change
`0`. -/
theorem cross_square_failure_is_not_violation :
    crossDecision 1 0 2 1 ≠ .accept ∧ crossDecision 1 0 2 1 ≠ .violation ∧
      (Admissible 1 0 0 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ^ 2 ≤ 0 ∧ (0 : ℝ) ≤ 2 ∧
        |2 * (0 : ℝ) + 0| ≤ 1) := by
  refine ⟨by rw [cross_square_large_tail_unresolved]; decide, crossDecision_ne_violation _ _ _ _,
    ⟨by norm_num, le_rfl, by norm_num⟩, le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- The `μ` branch, `ρ = μ < root`: at `V = θ = root = 1`, `μ = 1/4`, `eps = 3/2` the verdict
accepts at radius `1/4`, while the joint verdict at radius `root = 1` is unresolved, and so is the
same call with `μ` replaced by `1 ≥ root`. Kills the mutation that clamps to `root` alone. -/
theorem cross_joint_mu_branch :
    crossJointVerdict 1 (1 / 4) 1 1 (3 / 2) = .accept ∧
      jointVerdict 1 (-1) 1 0 1 (3 / 2) = .unresolved ∧
      crossJointVerdict 1 1 1 1 (3 / 2) = .unresolved := by
  have hu : jointVerdict 1 (-1) 1 0 1 (3 / 2) = .unresolved := by
    unfold jointVerdict
    rw [if_neg (by unfold JointEmpty; norm_num),
      if_neg (by unfold JointLowerAccept JointUpperAccept; norm_num),
      if_neg (by unfold JointLowViolation JointHighViolation; norm_num)]
  refine ⟨?_, hu, ?_⟩
  · rw [crossJointVerdict_eq ⟨by norm_num, by norm_num⟩, min_eq_left (by norm_num)]
    exact jointVerdict_eq_accept (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (Or.inl (by norm_num))
  · rw [crossJointVerdict_eq ⟨by norm_num, by norm_num⟩, min_self]
    exact hu

/-- The `root` branch, `ρ = root < μ`: at `V = 1`, `θ = 1/16`, `root = 1/4`, `μ = 1`, `eps = 9/16`
the verdict accepts at radius `1/4`, while the joint verdict at radius `μ = 1` is unresolved, and
so is the same call with `root` replaced by `1 ≥ μ`. Kills the mutation that clamps to `μ` alone,
ignoring the Cauchy-Schwarz root. -/
theorem cross_joint_root_branch :
    crossJointVerdict 1 1 (1 / 4) (1 / 16) (9 / 16) = .accept ∧
      jointVerdict 1 (-1) 1 0 (1 / 16) (9 / 16) = .unresolved ∧
      crossJointVerdict 1 1 1 (1 / 16) (9 / 16) = .unresolved := by
  have hu : jointVerdict 1 (-1) 1 0 (1 / 16) (9 / 16) = .unresolved := by
    unfold jointVerdict
    rw [if_neg (by unfold JointEmpty; norm_num),
      if_neg (by unfold JointLowerAccept JointUpperAccept; norm_num),
      if_neg (by unfold JointLowViolation JointHighViolation; norm_num)]
  refine ⟨?_, hu, ?_⟩
  · rw [crossJointVerdict_eq ⟨by norm_num, by norm_num⟩, min_eq_right (by norm_num)]
    exact jointVerdict_eq_accept (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (Or.inl (by norm_num))
  · rw [crossJointVerdict_eq ⟨by norm_num, by norm_num⟩, min_self]
    exact hu

/-- An undersized root word: the old composition, the joint verdict on the box clamped to
`root = 0`, accepts the words of `crossJointVerdict 1 1 0 1 1`, yet `(v, t, m) = (1, 1, 1)` meets
the retained, omitted and cross bounds with change `3`. The checked verdict rejects the root.
Kills the mutation that clamps to an unchecked root. -/
theorem undersized_root_is_rejected :
    jointVerdict 1 (-(min 1 0)) (min 1 0) 0 1 1 = .accept ∧
      (Admissible 1 1 1 ∧ (1 : ℝ) ≤ 1 ∧ |(1 : ℝ)| ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
        1 < |2 * (1 : ℝ) + 1|) ∧
      crossJointVerdict 1 1 0 1 1 = .rejected := by
  refine ⟨?_, ⟨⟨by norm_num, by norm_num, by norm_num⟩, le_rfl, by norm_num, le_rfl, by norm_num⟩,
    ?_⟩
  · rw [show min (1 : ℝ) 0 = 0 by norm_num]
    exact jointVerdict_eq_accept (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))
      (Or.inl (by norm_num))
  · unfold crossJointVerdict
    rw [if_pos (by unfold RootCovers; norm_num)]

/-- The zero-variance shell: with `μ = ν = θ = 0` the old shell-tail interval was `[2, 2]` and the
rule returned a violation at `eps = 1`; the box forces covariance `1` at zero shell variance, which
no source has, and the decision now rejects it with every class of `MomentBox.decision`. Kills
the mutation that skips the pinned guard of `MomentBox.decision`. -/
theorem zero_variance_shell_is_rejected :
    verdict (zeroVarianceBox.lower - 2 * 0 - 2 * 0) (zeroVarianceBox.upper + 2 * 0 + 2 * 0 + 0) 1 =
        .violation ∧
      shellTailDecision zeroVarianceBox 0 0 0 1 = .rejected ∧
      ¬ ∃ v er es ers ess x y τ : ℝ, ShellTailSource zeroVarianceBox 0 0 v er es ers ess x y τ := by
  obtain ⟨hv, hrej, -⟩ := zero_variance_box_is_rejected
  have hd : shellTailDecision zeroVarianceBox 0 0 0 1 = .rejected := by
    unfold shellTailDecision
    rw [if_pos (Or.inl hrej)]
  refine ⟨by simpa using hv, hd, shellTailDecision_rejected hd (by norm_num) le_rfl (by simp)⟩

/-! ### A valid shell with shell-to-tail covariance -/

/-- Exact shell moments of `r = 0`, `s₀ = (1, -1)` on two equally weighted points. -/
def tailBox : MomentBox := ⟨0, 0, 0, 0, 0, 0, 1, 1⟩

def tailRetained : Fin 2 → ℝ := fun _ => 0

def tailField : Fin 2 → ℝ := ![1, -1]

theorem tailBox_values :
    tailBox.omittedUpper = 1 ∧ shellTailLower tailBox 0 1 = -1 ∧
      shellTailUpper tailBox 0 1 1 = 4 := by
  have h0 : tailBox.omittedUpper = 1 := by
    norm_num [tailBox, MomentBox.omittedUpper, squareLower]
  have hl : tailBox.lower = 1 := by
    norm_num [tailBox, MomentBox.lower, MomentBox.crossLower, MomentBox.omittedLower,
      productUpper, squareUpper]
  have hu : tailBox.upper = 1 := by
    norm_num [tailBox, MomentBox.upper, MomentBox.crossUpper, MomentBox.omittedUpper,
      productLower, squareLower]
  refine ⟨h0, ?_, ?_⟩
  · simp only [shellTailLower, shellLower, h0, hl]
    norm_num
  · simp only [shellTailUpper, shellUpper, h0, hu]
    norm_num

theorem tailBox_decision_ne_rejected {eps : ℝ} (he : 0 ≤ eps) :
    tailBox.decision eps ≠ .rejected := by
  have h0 := tailBox_values.1
  have hl : tailBox.lower = 1 := by
    norm_num [tailBox, MomentBox.lower, MomentBox.crossLower, MomentBox.omittedLower,
      productUpper, squareUpper]
  have hu : tailBox.upper = 1 := by
    norm_num [tailBox, MomentBox.upper, MomentBox.crossUpper, MomentBox.omittedUpper,
      productLower, squareLower]
  have hlo : tailBox.omittedLower = 1 := by
    norm_num [tailBox, MomentBox.omittedLower, squareUpper]
  unfold MomentBox.decision
  rw [if_neg (by
    rintro (h | h | h | h | h | ⟨h, -⟩)
    · norm_num [tailBox] at h
    · norm_num [tailBox] at h
    · norm_num [tailBox] at h
    · norm_num [tailBox] at h
    · rw [h0, hlo] at h
      norm_num at h
    · rw [h0] at h
      norm_num at h), if_neg (by rw [h0]; norm_num), hl, hu]
  intro h
  exact absurd (verdict_rejected_iff.mp h) (not_not.mpr ⟨le_rfl, he⟩)

/-- A valid shell with shell-to-tail covariance `1`: the shell `s₀ = (1, -1)` and the tail
`s∞ = (1, -1)` on two equally weighted points with `r = 0` form a `ShellTailSource` for the exact
box, `μ = 0`, `θ = 1`, and the change is `V(s₀ + s∞) = 4`. At `ν = 1` the decision accepts at
`eps = 4` with enclosure `[-1, 4]`, which holds the change at its upper end, and is unresolved at
`eps = 3`; at `ν = 0`, with `ν² < T₀ θ = 1`, it rejects at `eps = 2`, where accepting would be
unsound. Kills the mutations that drop the `2 ν` shell-to-tail term (enclosure `[1, 2]`, which
misses `4` and accepts at `eps = 3`) and that skip the root check (accept at `eps = 2`). -/
theorem shell_tail_cross_is_decided :
    ShellTailSource tailBox 0 1 (U2.cov tailRetained tailRetained) (U2.mean tailRetained)
        (U2.mean tailField) (U2.mean fun i => tailRetained i * tailField i)
        (U2.mean fun i => tailField i ^ 2) (U2.cov tailRetained tailField)
        (U2.cov tailField tailField) (U2.cov tailField tailField) ∧
      U2.cov tailField tailField = 1 ∧
      U2.change tailRetained (fun i => tailField i + tailField i) = 4 ∧
      U2.change tailRetained (fun i => tailField i + tailField i) ∈
        Icc (shellTailLower tailBox 0 1) (shellTailUpper tailBox 0 1 1) ∧
      shellTailDecision tailBox 0 1 1 4 = .accept ∧
      shellTailDecision tailBox 0 1 1 3 = .unresolved ∧
      shellTailDecision tailBox 0 0 1 2 = .rejected := by
  obtain ⟨h0, hL, hU⟩ := tailBox_values
  have hbox : tailBox.Encloses (U2.mean tailRetained) (U2.mean tailField)
      (U2.mean fun i => tailRetained i * tailField i) (U2.mean fun i => tailField i ^ 2) := by
    simp only [MomentBox.Encloses, tailBox, U2_mean, tailRetained, tailField, mem_Icc]
    norm_num
  have hrt : U2.cov tailRetained tailField = 0 := by
    simp only [Weights.cov, U2_mean, tailRetained, tailField]
    norm_num
  have htt : U2.cov tailField tailField = 1 := by
    simp only [Weights.cov, U2_mean, tailField]
    norm_num
  obtain ⟨src, heq⟩ := U2.shellTail_source (w := tailBox) tailRetained tailField tailField
    (μ := 0) (θ := 1) hbox (by rw [hrt, abs_zero]) htt.le
  have hchange : U2.change tailRetained (fun i => tailField i + tailField i) = 4 := by
    simp only [Weights.change, Weights.cov, U2_mean, tailRetained, tailField]
    norm_num
  have hnr : ∀ eps : ℝ, 0 ≤ eps → shellTailDecision tailBox 0 1 1 eps =
      verdict (-1) 4 eps := fun eps he => by
    unfold shellTailDecision
    rw [if_neg (by
      rintro (h | h | h | h | h)
      · exact tailBox_decision_ne_rejected he h
      all_goals rw [h0] at *; norm_num at h), hL, hU]
  refine ⟨src, htt, hchange, by rw [hchange, hL, hU]; norm_num, ?_, ?_, ?_⟩
  · rw [hnr 4 (by norm_num)]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · rw [hnr 3 (by norm_num)]
    refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨-, h⟩
      norm_num at h
    · rintro (h | h) <;> norm_num at h
  · unfold shellTailDecision
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h0]; norm_num)))))]

/-! ### Guards and branches of the shell-tail decision -/

theorem shellTail_eq_of {w : MomentBox} {μ ν θ eps : ℝ} (hd : w.decision eps ≠ .rejected)
    (hμ : 0 ≤ μ) (hθ : 0 ≤ θ) (hν : 0 ≤ ν) (hsq : w.omittedUpper * θ ≤ ν ^ 2) :
    shellTailDecision w μ ν θ eps = verdict (shellTailLower w μ ν) (shellTailUpper w μ ν θ) eps := by
  unfold shellTailDecision
  rw [if_neg (by push Not; exact ⟨hd, hμ, hθ, hν, hsq⟩)]

theorem tailBox_shell (μ ν θ : ℝ) :
    shellTailLower tailBox μ ν = 1 - 2 * μ - 2 * ν ∧
      shellTailUpper tailBox μ ν θ = 1 + 2 * μ + 2 * ν + θ := by
  have h0 := tailBox_values.1
  have hl : tailBox.lower = 1 := by
    norm_num [tailBox, MomentBox.lower, MomentBox.crossLower, MomentBox.omittedLower,
      productUpper, squareUpper]
  have hu : tailBox.upper = 1 := by
    norm_num [tailBox, MomentBox.upper, MomentBox.crossUpper, MomentBox.omittedUpper,
      productLower, squareLower]
  simp only [shellTailLower, shellTailUpper, shellLower, shellUpper, h0, hl, hu, one_ne_zero,
    if_false, and_self]

/-- The valid zero-variance stratum: the pinned neighbour box (source `r = s = 1`) with
`μ = ν = θ = 0` accepts at `eps = 1` on the pinned enclosure `[0, 0]`, while the raw shell interval
`[lower, upper] = [-2, 0]` with the same `μ, ν, θ` is unresolved. Kills the mutation that uses
`lower`/`upper` in place of the pinned `shellLower`/`shellUpper` on the zero-variance stratum. -/
theorem pinned_shell_uses_pinned_enclosure :
    shellTailDecision pinnedMeanNeighbour 0 0 0 1 = .accept ∧
      verdict (pinnedMeanNeighbour.lower - 2 * 0 - 2 * 0)
        (pinnedMeanNeighbour.upper + 2 * 0 + 2 * 0 + 0) 1 = .unresolved := by
  obtain ⟨hd, hraw, -, -⟩ := pinned_mean_neighbour_is_decided
  have h0 : pinnedMeanNeighbour.omittedUpper = 0 := by
    norm_num [pinnedMeanNeighbour, MomentBox.omittedUpper, squareLower, min_def]
  refine ⟨?_, by simpa using hraw⟩
  rw [shellTail_eq_of (by rw [hd]; decide) le_rfl le_rfl le_rfl (by rw [h0]; norm_num)]
  simp only [shellTailLower, shellTailUpper, shellLower, shellUpper, h0, if_true]
  exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- `μ < 0` is rejected: no tail has `|x| ≤ μ`. Without the guard the tail box `μ = -1`, `ν = 1`,
`θ = 1` yields `[1, 2]` and accepts at `eps = 2`. Kills the mutation that drops the `μ < 0`
guard. -/
theorem shell_tail_negative_mu_is_rejected :
    shellTailDecision tailBox (-1) 1 1 2 = .rejected ∧
      verdict (shellTailLower tailBox (-1) 1) (shellTailUpper tailBox (-1) 1 1) 2 = .accept := by
  obtain ⟨hl, hu⟩ := tailBox_shell (-1) 1 1
  refine ⟨?_, ?_⟩
  · unfold shellTailDecision
    rw [if_pos (Or.inr (Or.inl (by norm_num)))]
  · rw [hl, hu]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- `θ < 0` is rejected: no tail has `0 ≤ τ ≤ θ`. With `μ = 0`, `ν = 1`, `θ = -1` the root check
passes (`ν² ≥ T₀ θ`), and without the guard the enclosure `[-1, 2]` accepts at `eps = 2`. Kills
the mutation that drops the `θ < 0` guard. -/
theorem shell_tail_negative_theta_is_rejected :
    shellTailDecision tailBox 0 1 (-1) 2 = .rejected ∧
      tailBox.omittedUpper * (-1) ≤ (1 : ℝ) ^ 2 ∧
      verdict (shellTailLower tailBox 0 1) (shellTailUpper tailBox 0 1 (-1)) 2 = .accept := by
  obtain ⟨hl, hu⟩ := tailBox_shell 0 1 (-1)
  refine ⟨?_, by rw [tailBox_values.1]; norm_num, ?_⟩
  · unfold shellTailDecision
    rw [if_pos (Or.inr (Or.inr (Or.inl (by norm_num))))]
  · rw [hl, hu]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- `ν < 0` is rejected even when `ν² ≥ T₀ θ`: with `μ = 2`, `ν = -1`, `θ = 1` the unguarded
enclosure is `[-1, 4]` and accepts at `eps = 4`, yet a source of the class changes by `8`. Kills
the mutation that drops the `ν < 0` guard. -/
theorem shell_tail_negative_nu_is_rejected :
    shellTailDecision tailBox 2 (-1) 1 4 = .rejected ∧
      tailBox.omittedUpper * 1 ≤ (-1 : ℝ) ^ 2 ∧
      verdict (shellTailLower tailBox 2 (-1)) (shellTailUpper tailBox 2 (-1) 1) 4 = .accept ∧
      ShellTailSource tailBox 2 1 4 0 0 0 1 2 1 1 ∧ shellTailChange 0 0 0 1 2 1 1 = 8 := by
  obtain ⟨hl, hu⟩ := tailBox_shell 2 (-1) 1
  refine ⟨?_, by rw [tailBox_values.1]; norm_num, ?_, ?_, by norm_num [shellTailChange]⟩
  · unfold shellTailDecision
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))]
  · rw [hl, hu]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num [tailBox, MomentBox.Encloses], ⟨by norm_num, by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩

/-- The `2 μ` term is needed: at `μ = ν = θ = 1` the decision's enclosure is `[-3, 6]` and it is
unresolved at `eps = 5`, because a source of the class changes by `6`; without `2 μ` the enclosure
`[-1, 4]` would accept. Kills the mutation that drops the retained-to-tail term. -/
theorem shell_tail_mu_term_is_needed :
    shellTailDecision tailBox 1 1 1 5 = .unresolved ∧
      verdict (shellTailLower tailBox 1 1 + 2 * 1) (shellTailUpper tailBox 1 1 1 - 2 * 1) 5 =
        .accept ∧
      ShellTailSource tailBox 1 1 1 0 0 0 1 1 1 1 ∧ shellTailChange 0 0 0 1 1 1 1 = 6 := by
  obtain ⟨hl, hu⟩ := tailBox_shell 1 1 1
  have hd := tailBox_decision_ne_rejected (eps := 5) (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num [shellTailChange]⟩
  · rw [shellTail_eq_of hd (by norm_num) (by norm_num) (by norm_num)
      (by rw [tailBox_values.1]; norm_num), hl, hu]
    refine verdict_unresolved_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨-, h⟩
      norm_num at h
    · rintro (h | h) <;> norm_num at h
  · rw [hl, hu]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num [tailBox, MomentBox.Encloses], ⟨by norm_num, by norm_num, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩

/-! ### Guards of the cross verdict -/

/-- The `0 ≤ root` part of `RootCovers` is an equivalent mutant: a negative root makes
`ρ = min μ root < 0`, and the joint verdict rejects the reversed box itself. Both forms reject
`root = -1`. -/
theorem negative_root_is_rejected :
    crossJointVerdict 1 1 (-1) 1 1 = .rejected ∧
      jointVerdict 1 (-(min 1 (-1))) (min 1 (-1)) 0 1 1 = .rejected := by
  have hj : jointVerdict 1 (-(min 1 (-1))) (min 1 (-1)) 0 1 1 = .rejected := by
    unfold jointVerdict
    rw [if_pos (Or.inr (Or.inr (Or.inl (by norm_num))))]
  refine ⟨?_, hj⟩
  unfold crossJointVerdict
  rw [if_pos (by unfold RootCovers; norm_num)]

/-- The lower `t` bound is `0`, not `θ`: at `V = θ = root = 1`, `μ = 1/4`, `eps = 1/4` the verdict
is unresolved, while the joint verdict on `t ∈ [θ, θ]` claims a violation, refuted by the zero
omitted field of the class. Kills the mutation that passes `θ` as the lower omitted bound. -/
theorem cross_joint_omitted_floor :
    crossJointVerdict 1 (1 / 4) 1 1 (1 / 4) = .unresolved ∧
      jointVerdict 1 (-(1 / 4)) (1 / 4) 1 1 (1 / 4) = .violation ∧
      (Admissible 0 0 0 ∧ |(0 : ℝ)| ≤ 1 / 4 ∧ |2 * (0 : ℝ) + 0| ≤ 1 / 4) := by
  refine ⟨?_, ?_, ⟨le_rfl, le_rfl, by norm_num⟩, by norm_num, by norm_num⟩
  · rw [crossJointVerdict_eq ⟨by norm_num, by norm_num⟩, min_eq_left (by norm_num)]
    unfold jointVerdict
    rw [if_neg (by unfold JointEmpty; norm_num),
      if_neg (by unfold JointLowerAccept JointUpperAccept; norm_num),
      if_neg (by unfold JointLowViolation JointHighViolation; norm_num)]
  · unfold jointVerdict
    rw [if_neg (by unfold JointEmpty; norm_num),
      if_neg (by unfold JointLowerAccept JointUpperAccept; norm_num),
      if_pos (by unfold JointLowViolation JointHighViolation; norm_num)]

/-! ### H25: the budget-only ball needs `M = 16,003,999` -/

def budgetTheta (M : ℕ) : ℝ := 2 / ((M : ℝ) + 1)

/-- H25: at `v_hi = 2`, `θ = 2/(M+1)`, `eps = 1/1000` the square-root-free ball test holds
exactly from `M = 16,003,999`. -/
theorem budget_ball_test_iff (M : ℕ) :
    (budgetTheta M ≤ 1 / 1000 ∧ 4 * (2 * budgetTheta M) ≤ (1 / 1000 - budgetTheta M) ^ 2) ↔
      16003999 ≤ M := by
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  have ht : budgetTheta M * ((M : ℝ) + 1) = 2 := by
    unfold budgetTheta
    field_simp
  have htpos : 0 < budgetTheta M := by
    unfold budgetTheta
    positivity
  set t := budgetTheta M
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hlt
    push Not at hlt
    have hM : (M : ℝ) + 1 ≤ 16003999 := by exact_mod_cast hlt
    have ht1 : 2 / 16003999 ≤ t := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hsq : (1 / 1000 - t) ^ 2 ≤ (1 / 1000 - 2 / 16003999) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hnum : (1 / 1000 - 2 / 16003999 : ℝ) ^ 2 < 4 * (2 * (2 / 16003999)) := by norm_num
    linarith
  · intro hM
    have hM' : (16004000 : ℝ) ≤ M + 1 := by exact_mod_cast (by omega : 16004000 ≤ M + 1)
    have ht0 : t ≤ 1 / 8002000 := by nlinarith
    have hsq : (1 / 1000 - 1 / 8002000 : ℝ) ^ 2 ≤ (1 / 1000 - t) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hnum : 4 * (2 * (1 / 8002000)) ≤ (1 / 1000 - 1 / 8002000 : ℝ) ^ 2 := by norm_num
    exact ⟨by linarith, by linarith⟩

/-- H25 as the cross instance `P = v_hi θ`. -/
theorem budget_cross_accept_iff (M : ℕ) :
    crossDecision 2 (2 * budgetTheta M) (budgetTheta M) (1 / 1000) = .accept ↔ 16003999 ≤ M := by
  have htpos : 0 < budgetTheta M := by
    unfold budgetTheta
    positivity
  rw [crossDecision_accept_iff (by norm_num) (by positivity) htpos.le (by norm_num)]
  exact budget_ball_test_iff M

/-- H25 for the ball decision itself, `B = √θ`: no acceptance below `16,003,999`, against the
cross route's `7,327` from Theorem 2. -/
theorem budget_ball_accept_iff (M : ℕ) :
    ballDecision 2 (Real.sqrt (budgetTheta M)) (1 / 1000) = .accept ↔ 16003999 ≤ M := by
  have htpos : 0 < budgetTheta M := by
    unfold budgetTheta
    positivity
  rw [ballDecision_accept_iff_cross (by norm_num) (Real.sqrt_nonneg _) (by norm_num),
    Real.sq_sqrt htpos.le]
  exact budget_cross_accept_iff M

/-- H25 at the cross cutoff `M = 7,327`: the same `θ = 2/(M+1)` and unit budgets; the budget-only
ball does not accept, while the rectangle certificate of Theorem 2 at `J = 2,949` makes the cross
decision accept (`h25_rectangle_accepts`, rigorous bounds). -/
theorem budget_ball_misses_cross_cutoff :
    budgetTheta 7327 = h25Ops.theta 1 ∧
      ballDecision 2 (Real.sqrt (budgetTheta 7327)) (1 / 1000) ≠ .accept ∧
      crossDecision 2 (1 * 1 * h25Ops.Q) (h25Ops.theta 1) (1 / 1000) = .accept := by
  refine ⟨?_, ?_, h25_rectangle_accepts⟩
  · rw [h25_theta]
    norm_num [budgetTheta]
  · rw [Ne, budget_ball_accept_iff]
    norm_num

/-! ### Cross evidence cannot separate the half-period pair -/

theorem half_pair_admissible (σ : ℝ) (hσ : σ ^ 2 = 1) :
    Admissible (windowCov halfPeriod (retainedWave (1 / 20)) (retainedWave (1 / 20)))
      (windowCov halfPeriod (omittedWave σ (1 / 20)) (omittedWave σ (1 / 20)))
      (windowCov halfPeriod (retainedWave (1 / 20)) (omittedWave σ (1 / 20))) := by
  obtain ⟨h4, h3⟩ := inv_pi_bounds
  rw [(half_energies σ _).1, (half_energies σ _).2, half_cross, hσ]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hp : 0 < π⁻¹ := by linarith
  have hsq : (π⁻¹) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hp.le h3.le 2
  have hσ' : σ ^ 2 * (π⁻¹) ^ 2 ≤ (1 / 3) ^ 2 := by rw [hσ, one_mul]; exact hsq
  nlinarith

/-- Cross evidence sees only `(v_hi, P, θ)`. Both signs of the half-period pair at `A = 1/20` fit
any words that fit one of them; `s₊` violates at `1/500`, so the cross decision cannot accept,
and it never violates, while the moment kind separates the two (`half_period_verdicts`). -/
theorem cross_cannot_separate_half_pair {V P θ : ℝ}
    (hv : windowCov halfPeriod (retainedWave (1 / 20)) (retainedWave (1 / 20)) ≤ V)
    (hm : windowCov halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)) ^ 2 ≤ P)
    (ht : windowCov halfPeriod (omittedWave 1 (1 / 20)) (omittedWave 1 (1 / 20)) ≤ θ) :
    crossDecision V P θ (1 / 500) ≠ .accept ∧ crossDecision V P θ (1 / 500) ≠ .violation ∧
      windowCov halfPeriod (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20)) ^ 2 ≤ P ∧
      windowCov halfPeriod (omittedWave (-1) (1 / 20)) (omittedWave (-1) (1 / 20)) ≤ θ := by
  have hm' : windowCov halfPeriod (retainedWave (1 / 20)) (omittedWave (-1) (1 / 20)) ^ 2 =
      windowCov halfPeriod (retainedWave (1 / 20)) (omittedWave 1 (1 / 20)) ^ 2 := by
    rw [half_cross, half_cross]
    ring
  have ht' : windowCov halfPeriod (omittedWave (-1) (1 / 20)) (omittedWave (-1) (1 / 20)) =
      windowCov halfPeriod (omittedWave 1 (1 / 20)) (omittedWave 1 (1 / 20)) := by
    rw [(half_energies (-1) _).2, (half_energies 1 _).2]
    ring
  refine ⟨fun h => ?_, crossDecision_ne_violation V P θ _, hm'.le.trans hm, ht'.le.trans ht⟩
  have hacc := crossDecision_accept_sound h (half_pair_admissible 1 (by norm_num)) hv hm ht
  have hvio := violation_sound half_period_verdicts.1 _ ⟨le_rfl, le_rfl⟩
  unfold windowChange at hvio
  linarith

/-! ### Cosine windows and the H24 cosine pair -/

/-- The coefficient budget `H² = |k| c²/2` of the mode `c cos(kX)` or `c sin(kX)`. -/
def modeBudget (c : ℝ) (k : ℤ) : ℝ := |(k : ℝ)| * c ^ 2 / 2

def cosProfile (c : ℝ) (k : ℤ) : ℝ → ℝ := fun u => c * Real.cos ((k : ℝ) * u)

theorem lineMean_cosProfile (c : ℝ) (k : ℤ) (a b : ℝ) :
    lineMean a b (cosProfile c k) = c * cosWindow k a b := by
  simp only [lineMean, cosProfile, cosWindow, intervalIntegral.integral_const_mul]
  ring

theorem lineMean_cosProfile_mul {a b : ℝ} (hab : a < b) (c d : ℝ) (j k : ℤ) :
    lineMean a b (fun u => cosProfile c j u * cosProfile d k u) =
      c * d / 2 * cosWindow (j - k) a b + c * d / 2 * cosWindow (j + k) a b := by
  have h : (fun u => cosProfile c j u * cosProfile d k u) = fun u =>
      0 + c * d / 2 * Real.cos (((j - k : ℤ) : ℝ) * u) +
        c * d / 2 * Real.cos (((j + k : ℤ) : ℝ) * u) := by
    funext u
    have hm : ((j - k : ℤ) : ℝ) * u = (j : ℝ) * u - (k : ℝ) * u := by push_cast; ring
    have hp : ((j + k : ℤ) : ℝ) * u = (j : ℝ) * u + (k : ℝ) * u := by push_cast; ring
    simp only [cosProfile]
    rw [hm, hp, Real.cos_sub, Real.cos_add]
    ring
  rw [h, lineMean_cos_combo hab]
  ring

theorem lineCov_cosProfile {a b : ℝ} (hab : a < b) (c d : ℝ) (j k : ℤ) :
    lineCov a b (cosProfile c j) (cosProfile d k) =
      c * d / 2 * cosWindow (j - k) a b + c * d / 2 * cosWindow (j + k) a b -
        c * d * (cosWindow j a b * cosWindow k a b) := by
  rw [lineCov, lineMean_cosProfile_mul hab, lineMean_cosProfile, lineMean_cosProfile]
  ring

theorem half_cos_nine : cosWindow 9 (-(π / 2)) (π / 2) = (2 / 9) * π⁻¹ := by
  rw [cosWindow_nonzero 9 (by norm_num)]
  have h : ((9 : ℤ) : ℝ) * (π / 2) = π / 2 + ((2 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [mul_neg, h, Real.sin_neg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  field_simp
  ring

/-- The pair `r = c cos 4X`, `s = d cos 5X` on the half period: `m = (10/9) c d π⁻¹`. -/
theorem h24_pair_cross (c d : ℝ) :
    lineCov (-(π / 2)) (π / 2) (cosProfile c 4) (cosProfile d 5) = 10 / 9 * c * d * π⁻¹ := by
  have hab : -(π / 2) < π / 2 := by linarith [Real.pi_pos]
  rw [lineCov_cosProfile hab, show (4 : ℤ) - 5 = -1 by norm_num, show (4 : ℤ) + 5 = 9 by norm_num,
    cosWindow_neg, half_cos_one, half_cos_nine, half_cos_four]
  ring

/-! ### H30: the half-oscillation bound is sharp -/

/-- H30, sharp: `Q = diag(c, 0)` has `0 ≤ xᵀ Q x ≤ c ‖x‖²`; `f = (1, 1) ⟂ g = (1, -1)` and
`⟪f, Q g⟫ = c = (c/2) ‖f‖ ‖g‖`. -/
theorem half_oscillation_sharp (c : ℝ) (hc : 0 ≤ c) :
    (∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ (diagonal ![c, 0] *ᵥ x) ∧
      x ⬝ᵥ (diagonal ![c, 0] *ᵥ x) ≤ c * (x ⬝ᵥ x)) ∧
      ![(1 : ℝ), 1] ⬝ᵥ ![1, -1] = 0 ∧
      ![(1 : ℝ), 1] ⬝ᵥ (diagonal ![c, 0] *ᵥ ![1, -1]) =
        c / 2 * (Real.sqrt (![(1 : ℝ), 1] ⬝ᵥ ![1, 1]) * Real.sqrt (![(1 : ℝ), -1] ⬝ᵥ ![1, -1])) := by
  refine ⟨fun x => ?_, by simp [dotProduct, Fin.sum_univ_two], ?_⟩
  · simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num

end
end Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_equality_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_equality_accepts

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_test_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_test_is_sharp

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_large_tail_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_large_tail_unresolved

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_failure_is_not_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_square_failure_is_not_violation

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_joint_mu_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_joint_mu_branch

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_joint_root_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_joint_root_branch

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.undersized_root_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.undersized_root_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.zero_variance_shell_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.zero_variance_shell_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.tailBox_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.tailBox_values

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.tailBox_decision_ne_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.tailBox_decision_ne_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_cross_is_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_cross_is_decided

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shellTail_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shellTail_eq_of

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.tailBox_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.tailBox_shell

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.pinned_shell_uses_pinned_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.pinned_shell_uses_pinned_enclosure

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_negative_mu_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_negative_mu_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_negative_theta_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_negative_theta_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_negative_nu_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_negative_nu_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_mu_term_is_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.shell_tail_mu_term_is_needed

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.negative_root_is_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.negative_root_is_rejected

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_joint_omitted_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_joint_omitted_floor

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_ball_test_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_ball_test_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_cross_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_cross_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_ball_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_ball_accept_iff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_ball_misses_cross_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.budget_ball_misses_cross_cutoff

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.half_pair_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.half_pair_admissible

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_cannot_separate_half_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.cross_cannot_separate_half_pair

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.lineMean_cosProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.lineMean_cosProfile

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.lineMean_cosProfile_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.lineMean_cosProfile_mul

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.lineCov_cosProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.lineCov_cosProfile

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.half_cos_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.half_cos_nine

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.h24_pair_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.h24_pair_cross

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.half_oscillation_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovarianceCrossRegressions.half_oscillation_sharp
