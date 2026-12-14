import Navier.Semantics.RadauHistoryContraction.ReferenceConsistency
import Navier.Semantics.RadauHistoryContraction.StageComparison

/-! Error envelopes on the actual Taylor-started ratio-two trajectory. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem damped_history_error (A : Port L P) (B : Port R P) (x : L × R) {h M : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (size : ‖x‖ ≤ M) (n : ℕ) :
    let Y := numericalHistory A B h x n
    let Z := sampledHistory A B (reference A B x) h ((n : ℝ) * h)
    (Y.difference Z).weightedNorm ≤ 2150 * M * h ^ 3 * (1 - h / 2) ^ n := by
  refine sampled_trajectory_error A B (reference A B x) h M hh hs
    ((norm_nonneg x).trans size) x (reference_startup_error A B x hh hs size) ?_ n
  intro k
  have ht : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
  simpa only [mul_assoc, neg_mul] using (reference_consistency A B x hh hs ht size).1

theorem damped_stage_errors (A : Port L P) (B : Port R P) (x : L × R) {h M : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (size : ‖x‖ ≤ M) (n : ℕ) :
    let Y := numericalHistory A B h x n
    let ref := reference A B x
    let t := (n : ℝ) * h
    let U := M * (1 - h / 2) ^ n
    (∀ i, ‖coarseWave B.output Y i - B.output (ref (t + coarseNode i * h)).2‖ ≤ 2720 * U * h ^ 3) ∧
    (∀ j, ‖fineWave A.output Y j - A.output (ref (t + fineNode j * h)).1‖ ≤ 2720 * U * h ^ 3) ∧
    (∀ i, ‖A.output (coarseStages A B h Y i) -
      A.output (ref (t + coarseNode i * h)).1‖ ≤ 2200 * U * h ^ 3) ∧
    (∀ j, ‖B.output (fineStages A B h Y j) -
      B.output (ref (t + fineNode j * h)).2‖ ≤ 2200 * U * h ^ 3) := by
  let Y := numericalHistory A B h x n
  let ref := reference A B x
  let t := (n : ℝ) * h
  let Z := sampledHistory A B ref h t
  let U := M * (1 - h / 2) ^ n
  let K := M * Real.exp (-t)
  let D := 2150 * U * h ^ 3
  let κ : ℝ := (512 / 511) * (1 + (5 / 4) * h)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hM : 0 ≤ M := (norm_nonneg x).trans size
  have hq : 0 ≤ 1 - h / 2 := by linarith
  have hU : 0 ≤ U := mul_nonneg hM (pow_nonneg hq _)
  have K_le_U : K ≤ U :=
    mul_le_mul_of_nonneg_left (by simpa only [t, neg_mul] using reference_decay_le hh hs n) hM
  have distance : (Y.difference Z).weightedNorm ≤ D := by
    have hbound := damped_history_error A B x hh hs size n
    change (Y.difference Z).weightedNorm ≤ _ at hbound
    refine hbound.trans_eq ?_
    dsimp only [D, U]
    ring
  obtain ⟨ci, fi⟩ := input_difference A B Y Z distance
  obtain ⟨ci', fi'⟩ := exact_frozen_bounds A B x hh hs ht size
  obtain ⟨co, fo, _⟩ := stages_perturbation A B hh hs Y Z distance
  obtain ⟨_, co', fo', _⟩ := reference_consistency A B x hh hs ht size
  have inputSum : (5 / 4) * D + 28 * K * h ^ 3 ≤ 2720 * U * h ^ 3 := by
    have ordered := mul_le_mul_of_nonneg_right K_le_U (show 0 ≤ h ^ 3 by positivity)
    dsimp only [D]
    nlinarith only [ordered, show 0 ≤ U * h ^ 3 by positivity]
  have outputSum : κ * D + 10 * K * h ^ 3 ≤ 2200 * U * h ^ 3 := by
    have gain : κ * 2150 ≤ 2190 := by dsimp only [κ]; linarith
    have ordered := mul_le_mul_of_nonneg_right K_le_U (show 0 ≤ h ^ 3 by positivity)
    have gained := mul_le_mul_of_nonneg_right gain (show 0 ≤ U * h ^ 3 by positivity)
    dsimp only [D]
    nlinarith only [ordered, gained]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have e₁ := ci i
    have e₂ := ci' i
    have hsum := (add_le_add e₁ e₂).trans inputSum
    refine le_trans ?_ hsum
    simpa only [dist_eq_norm] using
      (dist_triangle (coarseWave B.output Y i) (coarseWave B.output Z i)
        (B.output (ref (t + coarseNode i * h)).2))
  · intro i
    have hsum := (add_le_add (fi i) (fi' i)).trans inputSum
    refine le_trans ?_ hsum
    simpa only [dist_eq_norm] using
      (dist_triangle (fineWave A.output Y i) (fineWave A.output Z i)
        (A.output (ref (t + fineNode i * h)).1))
  · intro i
    change ‖A.output (coarseStages A B h Y i) -
      A.output (ref (t + coarseNode i * h)).1‖ ≤ _
    rw [← map_sub]
    apply (A.output_le _).trans
    have hsum := (add_le_add (co i) (co' i)).trans outputSum
    refine le_trans ?_ hsum
    simpa only [dist_eq_norm] using
      (dist_triangle (coarseStages A B h Y i) (coarseStages A B h Z i)
        (ref (t + coarseNode i * h)).1)
  · intro i
    change ‖B.output (fineStages A B h Y i) -
      B.output (ref (t + fineNode i * h)).2‖ ≤ _
    rw [← map_sub]
    apply (B.output_le _).trans
    have hsum := (add_le_add (fo i) (fo' i)).trans outputSum
    refine le_trans ?_ hsum
    simpa only [dist_eq_norm] using
      (dist_triangle (fineStages A B h Y i) (fineStages A B h Z i)
        (ref (t + fineNode i * h)).2)

/-- Both errors refer to actual accepted states at their original physical times. -/
theorem damped_endpoint_errors (A : Port L P) (B : Port R P) (x : L × R) {h M : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1 / 1024) (size : ‖x‖ ≤ M) (n : ℕ) :
    let Y := numericalHistory A B h x n
    let ref := reference A B x
    let t := (n : ℝ) * h
    ‖Y.state - ref t‖ ≤ 2300 * M * h ^ 3 * Real.exp (-(t / 2)) ∧
    ‖fineStages A B h Y 1 - (ref (t + h / 2)).2‖ ≤
      2300 * M * h ^ 3 * Real.exp (-((t + h / 2) / 2)) := by
  let Y := numericalHistory A B h x n
  let ref := reference A B x
  let t := (n : ℝ) * h
  let Z := sampledHistory A B ref h t
  let U := M * (1 - h / 2) ^ n
  let K := M * Real.exp (-t)
  let D := 2150 * U * h ^ 3
  have hM := (norm_nonneg x).trans size
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hq : 0 ≤ 1 - h / 2 := by linarith
  have hU : 0 ≤ U := mul_nonneg hM (pow_nonneg hq _)
  have decay : (1 - h / 2) ^ n ≤ Real.exp (-(t / 2)) := by
    have exp_eq : -(n : ℝ) * h / 2 = -(t / 2) := by dsimp [t]; ring
    rw [← exp_eq]
    exact geometric_le_exp (hs.trans (by norm_num)) n
  have exact_le : K ≤ U := mul_le_mul_of_nonneg_left (by simpa only [t, neg_mul] using reference_decay_le hh hs n) hM
  have distance : (Y.difference Z).weightedNorm ≤ D := by
    have bound := damped_history_error A B x hh hs size n
    change (Y.difference Z).weightedNorm ≤ _ at bound
    refine bound.trans_eq ?_
    dsimp only [D, U]
    ring
  have macro_bound : ‖Y.state - ref t‖ ≤ D := (Y.difference Z).components_le.1.trans distance
  have idealMid := (reference_consistency A B x hh hs ht size).2.2.2
  have moved := (stages_perturbation A B hh hs Y Z distance).2.2
  have mid : ‖fineStages A B h Y 1 - (ref (t + h / 2)).2‖ ≤ 2151 * U * h ^ 3 := by
    have chained : ‖fineStages A B h Y 1 - (ref (t + h / 2)).2‖ ≤
        ‖fineStages A B h Y 1 - fineStages A B h Z 1‖ +
          ‖fineStages A B h Z 1 - (ref (t + h / 2)).2‖ := by
      simpa only [dist_eq_norm] using
        (dist_triangle (fineStages A B h Y 1) (fineStages A B h Z 1) (ref (t + h / 2)).2)
    apply chained.trans ((add_le_add moved idealMid).trans ?_)
    have cost := (mul_le_mul_of_nonneg_right exact_le (show 0 ≤ 17 * h ^ 4 by positivity))
    have small := mul_le_mul_of_nonneg_right (show 17 * h ≤ 1 by linarith)
      (show 0 ≤ U * h ^ 3 by positivity)
    dsimp only [D]
    nlinarith only [cost, small]
  have shift_exp : Real.exp (-(t / 2)) =
      Real.exp (-((t + h / 2) / 2)) * Real.exp (h / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have exp_small : Real.exp (h / 4) ≤ 101 / 100 := by
    apply (Real.exp_le_two_add_div_two_sub (x := h / 4) (by positivity) (by linarith)).trans
    apply (div_le_iff₀ (by linarith : 0 < 2 - h / 4)).mpr
    linarith
  refine ⟨macro_bound.trans ?_, mid.trans ?_⟩
  · calc
      D = (2150 * M * h ^ 3) * (1 - h / 2) ^ n := by dsimp [D, U]; ring
      _ ≤ (2150 * M * h ^ 3) * Real.exp (-(t / 2)) :=
        mul_le_mul_of_nonneg_left decay (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ M * h ^ 3 * Real.exp (-(t / 2)) by positivity]
  · calc
      2151 * U * h ^ 3 = (2151 * M * h ^ 3) * (1 - h / 2) ^ n := by dsimp [U]; ring
      _ ≤ (2151 * M * h ^ 3) * Real.exp (-(t / 2)) :=
        mul_le_mul_of_nonneg_left decay (by positivity)
      _ = ((2151 * M * h ^ 3) * Real.exp (-((t + h / 2) / 2))) * Real.exp (h / 4) := by
        rw [shift_exp]; ring
      _ ≤ ((2151 * M * h ^ 3) * Real.exp (-((t + h / 2) / 2))) * (101 / 100) :=
        mul_le_mul_of_nonneg_left exp_small (by positivity)
      _ ≤ _ := by nlinarith only
        [show 0 ≤ M * h ^ 3 * Real.exp (-((t + h / 2) / 2)) by positivity]

/-- info: 'Navier.Semantics.RadauHistoryContraction.damped_stage_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms damped_stage_errors

/-- info: 'Navier.Semantics.RadauHistoryContraction.damped_endpoint_errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms damped_endpoint_errors

end

end Navier.Semantics.RadauHistoryContraction
