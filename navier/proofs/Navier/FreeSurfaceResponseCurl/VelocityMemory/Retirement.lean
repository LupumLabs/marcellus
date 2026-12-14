import Navier.FreeSurfaceResponseCurl.VelocityMemory.Omission
import Navier.FreeSurfaceResponseCurl.ReciprocalGraph.Interval

/-! B4 pressure correction from a stored retained-stage candidate. -/

namespace Navier.FreeSurfaceResponseCurl.VelocityMemory

open ReciprocalGraph
open NavierReciprocalGraphDecisionSource (weight_words)
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

variable {U A H : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Z₀" => EnergyState U H
local notation "Z" => EnergyState (Velocity U A) H

variable (b : Blocks U A H)

private theorem stage_height_bound (D : ℝ) (duration : 0 ≤ D) (old : Z₀) (wind : Fin 2 → U)
    (stored exactStage : Fin 2 → Z₀) (passive : ∀ v, 0 ≤ inner ℝ v (b.oldV v))
    (exactRows : ∀ j, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind exactStage j = 0) :
    (3 / 4 : ℝ) * ‖b.oldMetric.height (stored 0 - exactStage 0).snd‖ ^ 2 +
      (1 / 4 : ℝ) * ‖b.oldMetric.height (stored 1 - exactStage 1).snd‖ ^ 2 ≤
        b.oldMetric.budget b.oldV b.oldTrace D old wind stored := by
  let rhs := b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stored
  let error := fun j => stored j - exactStage j
  have rows (j : Fin 2) : b.oldMetric.rawResidual b.oldV b.oldTrace D 0 (fun _ => 0) error j = rhs j := by
    simpa only [sub_self, exactRows j, sub_zero, error, rhs] using
      raw_sub b.oldMetric b.oldV b.oldTrace D old old wind wind stored exactStage j
  have energy := weak_primal_bound b.oldMetric b.oldV b.oldTrace D error rhs duration passive rows
  have component (j : Fin 2) : ‖b.oldMetric.height (error j).snd‖ ^ 2 ≤ ‖b.oldMetric.state (error j)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (add_le_add (mul_le_mul_of_nonneg_left (component 0) (by norm_num))
    (mul_le_mul_of_nonneg_left (component 1) (by norm_num))).trans
      (by simpa only [Metric.budget, weakSourceSquare, weight_words.1, weight_words.2, rhs] using energy)

/-- The finite upper bound on the added pressure map transports the
old primal residual into a squared uncertainty on the two B4 source rows. -/
theorem omitted_source_error (D : ℝ) (duration : 0 ≤ D) (old : Z₀) (wind : Fin 2 → U)
    (stored exactStage : Fin 2 → Z₀) (passive : ∀ v, 0 ≤ inner ℝ v (b.oldV v))
    (exactRows : ∀ j, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind exactStage j = 0)
    (gain : ℝ) (gainNonneg : 0 ≤ gain)
    (gainBound : ∀ h, ‖b.fullMetric.dual (added (b.omittedPressure h))‖ ^ 2 ≤
      gain * ‖b.oldMetric.height h‖ ^ 2) :
    weakSourceSquare b.fullMetric (fun j => b.correctionRows D exactStage j - b.correctionRows D stored j) ≤
      D ^ 2 * gain * b.oldMetric.budget b.oldV b.oldTrace D old wind stored := by
  let s := b.fullMetric
  have row (j : Fin 2) :
      b.correctionRows D exactStage j - b.correctionRows D stored j =
        addedRow (D • b.omittedPressure (stored j - exactStage j).snd) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp [Blocks.correctionRows, addedRow, added]
      · simp [Blocks.correctionRows, addedRow, added, Blocks.omittedPressure, map_sub]
        module
    · simp [Blocks.correctionRows, addedRow, added]
  have bound (j : Fin 2) : s.normSquare (b.correctionRows D exactStage j - b.correctionRows D stored j) ≤
      (D ^ 2 * gain) * ‖b.oldMetric.height (stored j - exactStage j).snd‖ ^ 2 := by
    rw [row, ← s.riesz_norm_square, WithLp.prod_norm_sq_eq_of_L2]
    have scale : (added (D • b.omittedPressure (stored j - exactStage j).snd) : Velocity U A) =
        D • added (b.omittedPressure (stored j - exactStage j).snd) := by
      apply WithLp.ofLp_injective 2
      apply Prod.ext <;> simp [added]
    change ‖s.dual (added (D • b.omittedPressure (stored j - exactStage j).snd))‖ ^ 2 + ‖s.height 0‖ ^ 2 ≤ _
    rw [scale, map_smul, map_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gainBound _) (sq_nonneg _)
  unfold weakSourceSquare
  have total := add_le_add (mul_le_mul_of_nonneg_left (bound 0) (by norm_num : (0 : ℝ) ≤ 3 / 4))
    (mul_le_mul_of_nonneg_left (bound 1) (by norm_num : (0 : ℝ) ≤ 1 / 4))
  refine total.trans ?_
  calc
    _ = D ^ 2 * gain * ((3 / 4 : ℝ) * ‖b.oldMetric.height (stored 0 - exactStage 0).snd‖ ^ 2 +
        (1 / 4 : ℝ) * ‖b.oldMetric.height (stored 1 - exactStage 1).snd‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (stage_height_bound b D duration old wind stored exactStage passive exactRows)
      (mul_nonneg (sq_nonneg _) gainNonneg)

private theorem correction_center_bound (D : ℝ) (stage stored : Fin 2 → Z₀) (dual : Fin 2 → Z) :
    (weakPair dual (b.correctionRows D stage) - weakPair dual (b.correctionRows D stored)) ^ 2 ≤
      weakSourceSquare b.fullMetric (fun j => b.correctionRows D stage j - b.correctionRows D stored j) *
        ((4 / 3 : ℝ) * ‖b.fullMetric.velocity (added (dual 0).fst.snd)‖ ^ 2 +
          4 * ‖b.fullMetric.velocity (added (dual 1).fst.snd)‖ ^ 2) := by
  let s := b.fullMetric
  let a := fun j => s.state (addedRow (dual j).fst.snd)
  let r := fun j => b.correctionRows D stage j - b.correctionRows D stored j
  have work (j : Fin 2) : inner ℝ (a j) (s.riesz (r j)) = inner ℝ (dual j) (r j) := by
    have mass_pair (u v : Velocity U A) : inner ℝ (s.velocity u) (s.dual v) = inner ℝ u v := by
      simp [Metric.dual, ContinuousLinearMap.adjoint_inner_right]
    simp only [a, Metric.state, Metric.riesz, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      addedRow, WithLp.toLp_fst, map_zero, inner_zero_left, add_zero, mass_pair, r, Blocks.correctionRows,
      inner_sub_right, inner_neg_right, added, WithLp.toLp_snd, inner_zero_right, zero_add,
      WithLp.sub_fst, WithLp.sub_snd, WithLp.neg_fst, WithLp.neg_snd]
  have test (j : Fin 2) : ‖a j‖ ^ 2 = ‖s.velocity (added (dual j).fst.snd)‖ ^ 2 := by
    simp [a, Metric.state, addedRow, WithLp.prod_norm_sq_eq_of_L2]
  have center : weakPair dual (b.correctionRows D stage) - weakPair dual (b.correctionRows D stored) =
      weakPair dual r := by
    simp only [weakPair, r, inner_sub_right]
    ring
  rw [center]
  change _ ≤ weakSourceSquare s r * _
  simpa only [weakPair, work, test, Metric.riesz_norm_square, weakSourceSquare] using
    weighted_pair_square a (fun j => s.riesz (r j))

private def weightedRows (s : Metric (Velocity U A) H) (rhs : Fin 2 → Z) : WithLp 2 (Z × Z) :=
  WithLp.toLp 2 (Real.sqrt (3 / 4 : ℝ) • s.riesz (rhs 0), (1 / 2 : ℝ) • s.riesz (rhs 1))

private theorem weighted_rows_square (s : Metric (Velocity U A) H) (rhs : Fin 2 → Z) :
    ‖weightedRows s rhs‖ ^ 2 = weakSourceSquare s rhs := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [weightedRows, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Metric.riesz_norm_square, weakSourceSquare, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  ring

private theorem stored_source_budget (s : Metric (Velocity U A) H) (rhs stored : Fin 2 → Z)
    (storedUpper errorUpper crossUpper : ℝ)
    (source : weakSourceSquare s stored ≤ storedUpper)
    (error : weakSourceSquare s (fun j => rhs j - stored j) ≤ errorUpper)
    (cross : Real.sqrt (storedUpper * errorUpper) ≤ crossUpper) :
    weakSourceSquare s rhs ≤ storedUpper + errorUpper + 2 * crossUpper := by
  have sourceNonneg := (weak_source_nonneg s stored).trans source
  have errorNonneg := (weak_source_nonneg s _).trans error
  let difference := fun j => rhs j - stored j
  have rows : weightedRows s rhs = weightedRows s stored + weightedRows s difference := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> apply WithLp.ofLp_injective 2 <;> apply Prod.ext <;>
      simp [weightedRows, Metric.riesz, difference, map_sub, smul_sub]
  have storedNorm : ‖weightedRows s stored‖ ≤ Real.sqrt storedUpper :=
    (Real.le_sqrt (norm_nonneg _) sourceNonneg).2 ((weighted_rows_square s stored).trans_le source)
  have errorNorm : ‖weightedRows s difference‖ ≤ Real.sqrt errorUpper :=
    (Real.le_sqrt (norm_nonneg _) errorNonneg).2 ((weighted_rows_square s _).trans_le error)
  have bound : ‖weightedRows s rhs‖ ≤ Real.sqrt storedUpper + Real.sqrt errorUpper := by
    rw [rows]
    exact (norm_add_le _ _).trans (add_le_add storedNorm errorNorm)
  rw [← weighted_rows_square]
  calc
    ‖weightedRows s rhs‖ ^ 2 ≤ (Real.sqrt storedUpper + Real.sqrt errorUpper) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) bound 2
    _ = storedUpper + errorUpper + 2 * Real.sqrt (storedUpper * errorUpper) := by
      rw [add_sq, Real.sq_sqrt sourceNonneg, Real.sq_sqrt errorNonneg, Real.sqrt_mul sourceNonneg]
      ring
    _ ≤ storedUpper + errorUpper + 2 * crossUpper := by linarith only [cross]

/-- Enclose the exact enriched-minus-retained B4 endpoint around the signed
center computed on the stored retained path. The two radii charge the weak
transpose defect and the retained-path source uncertainty separately. -/
theorem b4_retirement_interval (D : ℝ) (duration : 0 ≤ D) (old : Z₀) (wind : Fin 2 → U)
    (stage stored : Fin 2 → Z₀) (full : Fin 2 → Z) (obs : Z) (dual : Fin 2 → Z)
    (passiveOld : ∀ v, 0 ≤ inner ℝ v (b.oldV v)) (passiveFull : ∀ v, 0 ≤ inner ℝ v (b.fullV v))
    (exactOld : ∀ j, b.oldMetric.rawResidual b.oldV b.oldTrace D old wind stage j = 0)
    (exactFull : Stages (b.fullMetric.viscous b.fullV) (b.fullMetric.flux b.fullTrace) D
      (b.fullMetric.state (embed old)) (fun i => WithLp.toLp 2 (b.fullMetric.dual (retained (wind i)), 0))
      (fun i => b.fullMetric.state (full i)))
    (center : Bounds) (gain storedUpper errorUpper crossUpper dualUpper multiplierUpper oldRadius dualRadius : ℝ) :
    let s := b.fullMetric
    let storedRows := b.correctionRows D stored
    let sourceUpper := storedUpper + errorUpper + 2 * crossUpper
    let multiplierSquare := (4 / 3 : ℝ) * ‖s.velocity (added (dual 0).fst.snd)‖ ^ 2 +
      4 * ‖s.velocity (added (dual 1).fst.snd)‖ ^ 2
    0 ≤ gain →
    (∀ h, ‖s.dual (added (b.omittedPressure h))‖ ^ 2 ≤ gain * ‖b.oldMetric.height h‖ ^ 2) →
    D ^ 2 * gain * b.oldMetric.budget b.oldV b.oldTrace D old wind stored ≤ errorUpper →
    center.Contains (weakPair dual storedRows) → weakSourceSquare s storedRows ≤ storedUpper →
    Real.sqrt (storedUpper * errorUpper) ≤ crossUpper →
    weakDualSquare s (weakDualResidual s b.fullV b.fullTrace D obs dual) ≤ dualUpper →
    multiplierSquare ≤ multiplierUpper →
    0 ≤ dualRadius → sourceUpper * dualUpper ≤ dualRadius ^ 2 →
    0 ≤ oldRadius → errorUpper * multiplierUpper ≤ oldRadius ^ 2 →
    (center.inflate (dualRadius + oldRadius)).Contains (inner ℝ obs (full 1 - embed (stage 1))) := by
  intro s storedRows sourceUpper multiplierSquare gainNonneg gainBound errorBudget centerBound storedBound
    crossBound dualBound multiplierBound dualNonneg dualChecked oldNonneg oldChecked
  let rhs := b.correctionRows D stage
  let delta := fun j => rhs j - storedRows j
  have transport : weakSourceSquare s delta ≤ errorUpper :=
    (omitted_source_error b D duration old wind stored stage passiveOld exactOld gain gainNonneg gainBound).trans errorBudget
  have sourceBudget := stored_source_budget s rhs storedRows _ _ _ storedBound transport crossBound
  have signed := b.signed_omission_remainder D duration old wind stage full obs dual passiveFull exactOld exactFull
  have nonnegDual : 0 ≤ weakDualSquare s (weakDualResidual s b.fullV b.fullTrace D obs dual) := by
    unfold weakDualSquare
    positivity
  have obsBound := signed.trans ((mul_le_mul sourceBudget dualBound nonnegDual
    ((weak_source_nonneg s rhs).trans sourceBudget)).trans dualChecked)
  have centerError := correction_center_bound b D stage stored dual
  have nonnegMul : 0 ≤ multiplierSquare := by unfold multiplierSquare; positivity
  have drift := centerError.trans ((mul_le_mul transport multiplierBound nonnegMul
    ((weak_source_nonneg s delta).trans transport)).trans oldChecked)
  have trueCenter : (center.inflate oldRadius).Contains (weakPair dual rhs) := by
    apply Bounds.inflate_contains centerBound _ oldNonneg
    rw [show (weakPair dual storedRows - weakPair dual rhs) ^ 2 =
      (weakPair dual rhs - weakPair dual storedRows) ^ 2 by ring]
    exact drift
  let value := inner ℝ obs (full 1 - embed (stage 1))
  have trueValue : ((center.inflate oldRadius).inflate dualRadius).Contains value := by
    apply Bounds.inflate_contains trueCenter _ dualNonneg
    rw [show (weakPair dual rhs - value) ^ 2 = (value - weakPair dual rhs) ^ 2 by ring]
    exact obsBound
  unfold Bounds.Contains Bounds.inflate at trueValue ⊢
  exact ⟨by linarith only [trueValue.1], by linarith only [trueValue.2]⟩

end
end Navier.FreeSurfaceResponseCurl.VelocityMemory
