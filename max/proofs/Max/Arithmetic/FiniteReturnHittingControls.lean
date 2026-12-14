import Max.Arithmetic.FiniteReturnHitting
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Exact hitting and visible-history controls for finite return lumping -/

namespace Max.FiniteReturnHitting.Controls

open Max.FiniteReturnLumping
open scoped BigOperators

private def fastP : Fin 4 → Fin 4 → ℚ :=
  !![7/16, 3/8, 1/16, 1/8;
     3/8, 5/16, 1/8, 3/16;
     1/16, 1/8, 7/16, 3/8;
     1/8, 3/16, 3/8, 5/16]

private def fastBlock : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The symmetric four-state `fast_mixing` fixture with `a = 1/8`. -/
def fastModel : Model (Fin 4) (Fin 2) where
  P := fastP
  pi := fun _ => 1/4
  block := fastBlock
  block_surjective := by
    change ∀ b : Fin 2, ∃ i : Fin 4, fastBlock i = b
    decide
  P_nonneg := by decide +kernel
  P_sum := by decide +kernel
  pi_pos := by decide +kernel
  pi_sum := by decide +kernel
  stationary := by decide +kernel

theorem fast_detailedBalance : fastModel.DetailedBalance := by
  unfold Model.DetailedBalance
  decide +kernel

theorem fast_minorization : ∀ i j, (1/4 : ℚ) * fastModel.pi j ≤ fastModel.P i j := by
  decide +kernel

def fastStart : Fin 4 → ℚ := conditionalStart fastModel 0

theorem fast_start_checked : IsInitialLaw fastStart := conditionalStart_initialLaw fastModel 0

theorem fast_start_marginal : pushforward fastModel.block fastStart = pointStart 0 := by
  funext b
  revert b
  decide +kernel

theorem fast_hitting_receipt :
    signedGapTable fastModel {1} 8 fastStart = .ok (-(21214369 / 4294967296)) := by
  decide +kernel

theorem fast_hitting_gap :
    signedGap fastModel {1} 8 fastStart = -(21214369 / 4294967296) := by
  have h := fast_hitting_receipt
  rw [signedGapTable_eq_signedGap fastModel {1} 8 fastStart fast_start_checked] at h
  exact Except.ok.inj h

theorem fast_hitting_pass :
    |signedGap fastModel {1} 8 fastStart| = 21214369 / 4294967296 ∧
    |signedGap fastModel {1} 8 fastStart| < 1/100 := by
  rw [fast_hitting_gap]
  decide +kernel

theorem fast_point_zero_hitting_fails :
    |signedGap fastModel {1} 8 (pointStart 0)| = 58556497 / 4294967296 ∧
    1/100 < |signedGap fastModel {1} 8 (pointStart 0)| := by
  have h : signedGapTable fastModel {1} 8 (pointStart 0) = .ok (-(58556497 / 4294967296)) :=
    by decide +kernel
  rw [signedGapTable_eq_signedGap fastModel {1} 8 (pointStart 0) (pointStart_initialLaw 0)] at h
  rw [Except.ok.inj h]
  decide +kernel

theorem fast_worst_hitting_gap :
    worstGapTable fastModel {1} 8 = 58556497 / 4294967296 ∧
    1/100 < worstGapTable fastModel {1} 8 := by
  decide +kernel

theorem fast_hitting_conditional_pass_universal_fails :
    |signedGap fastModel {1} 8 fastStart| < 1/100 ∧
      ¬ ∀ μ, IsInitialLaw μ → |signedGap fastModel {1} 8 μ| ≤ 1/100 := by
  refine ⟨fast_hitting_pass.2, ?_⟩
  intro h
  have hbound : worstGap fastModel {1} 8 ≤ 1/100 := (worstGap_isLeast fastModel {1} 8).2 h
  rw [← worstGapTable_eq_worstGap] at hbound
  exact (not_le_of_gt fast_worst_hitting_gap.2) hbound

theorem fast_signed_hitting_at_time_zero : signedGapTable fastModel {1} 0 fastStart = .ok 0 := by
  decide +kernel

theorem fast_worst_hitting_at_time_zero : worstGapTable fastModel {1} 0 = 0 := by
  decide +kernel

theorem fast_rejects_zero_start :
    signedGapTable fastModel {1} 8 (fun _ => 0) = .error .invalidStart ∧
    signedGapTable fastModel {1} 0 (fun _ => 0) = .error .invalidStart := by
  decide +kernel

private def negativeUnitStart : Fin 4 → ℚ := ![-1, 2, 0, 0]

theorem fast_rejects_negative_unit_sum_start :
    negativeUnitStart 0 < 0 ∧ (∑ i, negativeUnitStart i) = 1 ∧
    signedGapTable fastModel {1} 8 negativeUnitStart = .error .invalidStart := by
  decide +kernel

theorem fast_hitting_event_error :
    |historyMass fastModel.P fastStart 8 (fun first word =>
        !(avoids (targetIndicator {1} ∘ fastModel.block) 8 first word)) -
      historyMass fastModel.K (pushforward fastModel.block fastStart) 8 (fun first word =>
        !(avoids (targetIndicator {1}) 8 first word))| = 21214369 / 4294967296 := by
  have h := (signedGapTable_ok_iff_hitting_diff fastModel {1} 8 fastStart _).mp fast_hitting_receipt
  rw [h.2]
  decide +kernel

theorem fast_adjacent_probabilities :
    adjacentMass fastModel.P fastModel.P_sum fastModel.block fastStart 8 = 1427903521 / 4294967296 ∧
    adjacentMass fastModel.K fastModel.K_sum id (pushforward fastModel.block fastStart) 8 =
      20905 / 65536 := by
  decide +kernel

/-- The adjacent-flip witness uses the same start and horizon as the hitting receipt. -/
theorem fast_visible_history_gap :
    historyMass fastModel.P fastStart 8 (fun first word =>
      adjacentFlips 8 false (fastModel.block first) (fastModel.block ∘ word)) -
    historyMass fastModel.K (pushforward fastModel.block fastStart) 8 (fun first word =>
      adjacentFlips 8 false first word) = 57873441 / 4294967296 := by
  have coarse : adjacentMass fastModel.K fastModel.K_sum id (pushforward fastModel.block fastStart) 8 =
      historyMass fastModel.K (pushforward fastModel.block fastStart) 8 (fun first word =>
        adjacentFlips 8 false first word) :=
    adjacentMass_eq_historyMass fastModel.K fastModel.K_sum id (pushforward fastModel.block fastStart) 8
  rw [← adjacentMass_eq_historyMass fastModel.P fastModel.P_sum fastModel.block,
    ← coarse, fast_adjacent_probabilities.1, fast_adjacent_probabilities.2]
  decide +kernel

theorem fast_visible_history_gap_exceeds_tolerance :
    (1 / 100 : ℚ) < 57873441 / 4294967296 := by decide +kernel

private def tinyP : Fin 5 → Fin 5 → ℚ :=
  !![1, 0, 0, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 1, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 0, 0, 1]

private def tinyBlock : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]

private def tinyModel : Model (Fin 5) (Fin 3) where
  P := tinyP
  pi := ![3221225469/8589934592, 3/8589934592, 3221225469/8589934592, 3/8589934592, 1/4]
  block := tinyBlock
  block_surjective := by
    change ∀ b : Fin 3, ∃ i : Fin 5, tinyBlock i = b
    decide
  P_nonneg := by decide +kernel
  P_sum := by decide +kernel
  pi_pos := by decide +kernel
  pi_sum := by decide +kernel
  stationary := by decide +kernel

theorem tiny_exact_support : tinyModel.K 0 1 = 1 / 1073741824 ∧ tinyModel.K 0 2 = 0 := by
  decide +kernel

theorem tiny_time_zero_in_target :
    historyMass tinyModel.P (conditionalStart tinyModel 0) 0 (fun first word =>
      !(avoids (targetIndicator {0} ∘ tinyModel.block) 0 first word)) = 1 := by
  rw [historyMass_hit tinyModel.P tinyModel.P_sum]
  decide +kernel

theorem tiny_two_step_hitting_gap :
    signedGap tinyModel {1} 2 (conditionalStart tinyModel 0) =
      -(1073741823 / 1152921504606846976) := by
  have h : signedGapTable tinyModel {1} 2 (conditionalStart tinyModel 0) =
      .ok (-(1073741823 / 1152921504606846976)) := by decide +kernel
  rw [signedGapTable_eq_signedGap tinyModel {1} 2 (conditionalStart tinyModel 0)
    (conditionalStart_initialLaw tinyModel 0)] at h
  exact Except.ok.inj h

private def absorbingModel : Model (Fin 1) (Fin 1) where
  P := fun _ _ => 1
  pi := fun _ => 1
  block := id
  block_surjective := fun i => ⟨i, rfl⟩
  P_nonneg := by decide +kernel
  P_sum := by decide +kernel
  pi_pos := by decide +kernel
  pi_sum := by decide +kernel
  stationary := by decide +kernel

/-- Compiled regression for the hitting and adjacent-flip loops on an absorbing chain. -/
def absorbingHorizonResults (n : ℕ) : Except HittingReceiptError ℚ × ℚ × ℚ :=
  let μ := absorbingModel.pi
  (signedGapTable absorbingModel ∅ n μ, worstGapTable absorbingModel ∅ n,
    adjacentMass absorbingModel.P absorbingModel.P_sum absorbingModel.block μ n)

#guard decide (absorbingHorizonResults 20000 = (.ok 0, 0, 0))

private def unnormalizedAlternating (i j : Fin 2) : ℚ := if i = j then 0 else 2

theorem unnormalized_alternating_rows_refused :
    (¬ (∀ i, ∑ j, unnormalizedAlternating i j = 1)) ∧
    historyMass unnormalizedAlternating (pointStart 0) 3
      (fun first word => adjacentFlips 3 false first word) = 8 := by
  decide +kernel

end Max.FiniteReturnHitting.Controls
