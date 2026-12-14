import Navier.Semantics.ExposureRankCalibration
import Navier.Semantics.FreeSurfaceExposureCovariance

/-! The naive rank and the strict event undercover; equal field mean and covariance do not
fix interval coverage of the window energy (S13). -/

namespace Navier.Semantics.ExposureRankCalibrationRegressions

open Set ExposureRankCalibration FreeSurfaceExposureCovariance
open scoped BigOperators

set_option autoImplicit false

noncomputable section

/-! ### S14: the naive rank `⌈n (1 - α)⌉` at `n = 1` -/

def twoScores : Fin 2 → ℝ := ![0, 1]

theorem twoScores_count (r : ℕ) :
    coveredCount twoScores r = (if 0 < r then 1 else 0) + (if 1 < r then 1 else 0) := by
  classical
  have h0 : strictlyBelow twoScores 0 = 0 := by
    rw [strictlyBelow, Finset.card_filter, Fin.sum_univ_two]
    norm_num [twoScores]
  have h1 : strictlyBelow twoScores 1 = 1 := by
    rw [strictlyBelow, Finset.card_filter, Fin.sum_univ_two]
    norm_num [twoScores]
  rw [coveredCount, Finset.card_filter, Fin.sum_univ_two]
  simp only [Covered, h0, h1]

theorem naive_rank_undercovers :
    ⌈(1 : ℝ) * (1 - 1 / 10)⌉ = 1 ∧ coveredCount twoScores 1 = 1 ∧
      ((coveredCount twoScores 1 : ℝ) / 2 < 1 - 1 / 10) := by
  have hc : coveredCount twoScores 1 = 1 := by rw [twoScores_count]; norm_num
  refine ⟨?_, hc, ?_⟩
  · rw [Int.ceil_eq_iff]
    norm_num
  · rw [hc]
    norm_num

theorem conformal_rank_covers :
    ⌈((1 : ℝ) + 1) * (1 - 1 / 10)⌉ = 2 ∧ coveredCount twoScores 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [Int.ceil_eq_iff]
    norm_num
  · rw [twoScores_count]
    norm_num

theorem naive_rank_is_not_calibrated :
    ¬ ∀ (n : ℕ) (S : Fin (n + 1) → ℝ),
      (1 - 1 / 10 : ℝ) ≤ (coveredCount S ⌈(n : ℝ) * (1 - 1 / 10)⌉.toNat : ℝ) / (n + 1) := by
  intro h
  have := h 1 twoScores
  have hceil : ⌈((1 : ℕ) : ℝ) * (1 - 1 / 10)⌉.toNat = 1 := by
    rw [Nat.cast_one, naive_rank_undercovers.1]
    rfl
  rw [hceil, naive_rank_undercovers.2.1] at this
  norm_num at this

/-! ### The strict event fails on ties -/

open Classical in
/-- `S j` strictly below the `r`-th smallest of the other scores. -/
def strictCount {n : ℕ} (S : Fin (n + 1) → ℝ) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (Finset.univ.filter fun i => i ≠ j ∧ S i ≤ S j).card < r).card

theorem strict_event_with_ties : strictCount (fun _ : Fin 10 => (0 : ℝ)) 9 = 0 := by
  classical
  rw [strictCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have hinner : (Finset.univ.filter fun i : Fin 10 => i ≠ j ∧ (0 : ℝ) ≤ 0) = Finset.univ.erase j := by
    ext i
    simp
  rw [hinner, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  norm_num

theorem strict_event_is_not_calibrated :
    ¬ ∀ (n : ℕ) (S : Fin (n + 1) → ℝ) (r : ℕ), r ≤ n + 1 → r ≤ strictCount S r := by
  intro h
  have := h 9 (fun _ => 0) 9 (by norm_num)
  rw [strict_event_with_ties] at this
  norm_num at this

/-! ### S13: equal spectrum and mean, opposite coverage -/

/-- The `Z4` field `X cos(π k / 2) + Y sin(π k / 2)`. -/
def field (x y : ℝ) : Fin 4 → ℝ := ![x, y, -x, -y]

/-- Window energy over one full period of `Z4`. -/
def energy (x y : ℝ) : ℝ := (∑ k, field x y k ^ 2) / 4

theorem energy_eq (x y : ℝ) : energy x y = (x ^ 2 + y ^ 2) / 2 := by
  simp only [energy, field, Fin.sum_univ_four, Matrix.cons_val]
  ring

/-- Constant amplitude: four atoms of radius `1/5`. -/
def lawSteady : Weights (Fin 5) where
  p := ![0, 1 / 4, 1 / 4, 1 / 4, 1 / 4]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    simp only [Fin.sum_univ_five, Matrix.cons_val]
    norm_num

/-- Intermittent: zero with mass `3/4`, four atoms of radius `2/5`. -/
def lawBurst : Weights (Fin 5) where
  p := ![3 / 4, 1 / 16, 1 / 16, 1 / 16, 1 / 16]
  nonneg i := by fin_cases i <;> norm_num
  total := by
    simp only [Fin.sum_univ_five, Matrix.cons_val]
    norm_num

def steadyX : Fin 5 → ℝ := ![0, 1 / 5, -1 / 5, 0, 0]
def steadyY : Fin 5 → ℝ := ![0, 0, 0, 1 / 5, -1 / 5]
def burstX : Fin 5 → ℝ := ![0, 2 / 5, -2 / 5, 0, 0]
def burstY : Fin 5 → ℝ := ![0, 0, 0, 2 / 5, -2 / 5]

theorem mean_five (w : Weights (Fin 5)) (f : Fin 5 → ℝ) :
    w.mean f = w.p 0 * f 0 + w.p 1 * f 1 + w.p 2 * f 2 + w.p 3 * f 3 + w.p 4 * f 4 := by
  simp only [Weights.mean, Fin.sum_univ_five]

/-- Both laws: zero amplitude means and second moments `E X² = E Y² = 1/50`, `E XY = 0`,
hence the same field mean, stationary covariance row `(1/50, 0, -1/50, 0)`, and `E V`. -/
theorem same_spectrum :
    lawSteady.mean steadyX = 0 ∧ lawSteady.mean steadyY = 0 ∧
      lawBurst.mean burstX = 0 ∧ lawBurst.mean burstY = 0 ∧
      lawSteady.mean (fun i => steadyX i ^ 2) = 1 / 50 ∧
      lawSteady.mean (fun i => steadyY i ^ 2) = 1 / 50 ∧
      lawSteady.mean (fun i => steadyX i * steadyY i) = 0 ∧
      lawBurst.mean (fun i => burstX i ^ 2) = 1 / 50 ∧
      lawBurst.mean (fun i => burstY i ^ 2) = 1 / 50 ∧
      lawBurst.mean (fun i => burstX i * burstY i) = 0 ∧
      lawSteady.mean (fun i => energy (steadyX i) (steadyY i)) = 1 / 50 ∧
      lawBurst.mean (fun i => energy (burstX i) (burstY i)) = 1 / 50 := by
  simp only [mean_five, energy_eq, lawSteady, lawBurst, steadyX, steadyY, burstX, burstY,
    Matrix.cons_val]
  norm_num

open Classical in
def coverage (w : Weights (Fin 5)) (x y : Fin 5 → ℝ) (L U : ℝ) : ℝ :=
  w.mean fun i => if energy (x i) (y i) ∈ Icc L U then 1 else 0

theorem coverage_split {L U : ℝ} (hL : 0 < L) (hL' : L ≤ 1 / 50) (hU : 1 / 50 ≤ U)
    (hU' : U < 2 / 25) :
    coverage lawSteady steadyX steadyY L U = 1 ∧ coverage lawBurst burstX burstY L U = 0 := by
  have e0 : energy 0 0 = 0 := by rw [energy_eq]; norm_num
  have e1 : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 / 25 → energy x y = 1 / 50 := by
    intro x y h; rw [energy_eq, h]; norm_num
  have e2 : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 4 / 25 → energy x y = 2 / 25 := by
    intro x y h; rw [energy_eq, h]; norm_num
  have in1 : (1 / 50 : ℝ) ∈ Icc L U := ⟨hL', hU⟩
  have out0 : (0 : ℝ) ∉ Icc L U := fun h => by linarith [h.1]
  have out2 : (2 / 25 : ℝ) ∉ Icc L U := fun h => by linarith [h.2]
  simp only [coverage, mean_five, lawSteady, lawBurst, steadyX, steadyY, burstX, burstY,
    Matrix.cons_val]
  simp only [e0, e1 (1 / 5) 0 (by norm_num), e1 (-1 / 5) 0 (by norm_num),
    e1 0 (1 / 5) (by norm_num), e1 0 (-1 / 5) (by norm_num), e2 (2 / 5) 0 (by norm_num),
    e2 (-2 / 5) 0 (by norm_num), e2 0 (2 / 5) (by norm_num), e2 0 (-2 / 5) (by norm_num),
    if_pos in1, if_neg out0, if_neg out2]
  norm_num

theorem spectrum_and_mean_do_not_fix_coverage :
    ¬ ∀ (w₁ w₂ : Weights (Fin 5)) (x₁ y₁ x₂ y₂ : Fin 5 → ℝ),
      w₁.mean x₁ = w₂.mean x₂ → w₁.mean y₁ = w₂.mean y₂ →
      w₁.mean (fun i => x₁ i ^ 2) = w₂.mean (fun i => x₂ i ^ 2) →
      w₁.mean (fun i => y₁ i ^ 2) = w₂.mean (fun i => y₂ i ^ 2) →
      w₁.mean (fun i => x₁ i * y₁ i) = w₂.mean (fun i => x₂ i * y₂ i) →
      coverage w₁ x₁ y₁ (1 / 100) (1 / 25) = coverage w₂ x₂ y₂ (1 / 100) (1 / 25) := by
  intro h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, _⟩ := same_spectrum
  have := h lawSteady lawBurst steadyX steadyY burstX burstY (a1.trans a3.symm)
    (a2.trans a4.symm) (a5.trans a8.symm) (a6.trans a9.symm) (a7.trans a10.symm)
  obtain ⟨c1, c2⟩ := coverage_split (L := 1 / 100) (U := 1 / 25) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [c1, c2] at this
  norm_num at this

end
end Navier.Semantics.ExposureRankCalibrationRegressions

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.twoScores_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.twoScores_count

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.naive_rank_undercovers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.naive_rank_undercovers

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.conformal_rank_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.conformal_rank_covers

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.naive_rank_is_not_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.naive_rank_is_not_calibrated

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.strict_event_with_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.strict_event_with_ties

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.strict_event_is_not_calibrated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.strict_event_is_not_calibrated

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.energy_eq

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.mean_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.mean_five

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.same_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.same_spectrum

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.coverage_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.coverage_split

/-- info: 'Navier.Semantics.ExposureRankCalibrationRegressions.spectrum_and_mean_do_not_fix_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.ExposureRankCalibrationRegressions.spectrum_and_mean_do_not_fix_coverage
