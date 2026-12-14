import Max.Contact.SupportedBandTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact obstructions to inferring a supported band bound from pointwise evidence. -/

namespace Max.SupportedBandTargetCounterexamples

set_option autoImplicit false

open BandResidualTarget SupportedBandTarget Matrix Polynomial
open scoped BigOperators Matrix

noncomputable section

private abbrev State := Fin 2 → ℝ

private def model : Model (Fin 2) (Fin 2) (Fin 1) where
  lower := 0
  upper := 1
  residual := diagonal ![1, X ^ 2]
  target := fun _ => ![1, X]
  residualMetric := 1
  targetMetric := 1

private theorem mem_band {t : ℝ} : t ∈ model.band ℝ ↔ 0 ≤ t ∧ t ≤ 1 := by
  simp [model, Model.band, Set.mem_Icc]

private theorem residual_apply (t : ℝ) (x : State) :
    model.residualAt t x = ![x 0, t ^ 2 * x 1] := by
  ext i
  change (((diagonal ![1, X ^ 2]).map (evalAt t)) *ᵥ x) i = _
  rw [diagonal_map (map_zero _), mulVec_diagonal]
  fin_cases i <;> simp

private theorem target_apply (t : ℝ) (x : State) (i : Fin 1) :
    model.targetAt t x i = x 0 + t * x 1 := by
  simp [model, Model.targetAt, mulVec, dotProduct, Fin.sum_univ_two]

private theorem identity_metric_apply {i : Type*} [Fintype i] [DecidableEq i] (x y : i → ℝ) :
    metricForm ℝ (1 : Matrix i i ℚ) x y = ∑ j, x j * y j := by
  simp [dotProduct]

private theorem identity_metric {i : Type*} [Fintype i] [DecidableEq i] :
    PassiveFeedback.IsMetric (metricForm ℝ (1 : Matrix i i ℚ)) := by
  refine ⟨⟨fun x y => by simp only [identity_metric_apply, mul_comm]⟩, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  rw [identity_metric_apply]
  exact Finset.sum_pos' (fun k _ => mul_self_nonneg (x k))
    ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

private theorem residual_energy (t : ℝ) (x : State) :
    metricForm ℝ model.residualMetric (model.residualAt t x) (model.residualAt t x) =
      x 0 ^ 2 + (t ^ 2 * x 1) ^ 2 := by
  rw [residual_apply]
  change metricForm ℝ (1 : Matrix (Fin 2) (Fin 2) ℚ) _ _ = _
  rw [identity_metric_apply, Fin.sum_univ_two]
  simp [pow_two]

private theorem target_energy (t : ℝ) (x : State) :
    metricForm ℝ model.targetMetric (model.targetAt t x) (model.targetAt t x) =
      (x 0 + t * x 1) ^ 2 := by
  change metricForm ℝ (1 : Matrix (Fin 1) (Fin 1) ℚ) _ _ = _
  rw [identity_metric_apply, Fin.sum_univ_one, target_apply, pow_two]

private def firstFactor : Factor (Fin 2) (Fin 1) where
  retained := {0}
  entries := fun _ _ => 1

private theorem factor_apply (t : ℝ) (r : State) (i : Fin 1) : firstFactor.factorAt t r i = r 0 := by
  simp [Factor.factorAt, Factor.matrix, firstFactor, mulVec, dotProduct, Fin.sum_univ_two]

private theorem retain_apply (r : State) : firstFactor.retainAt ℝ r = ![r 0, 0] := by
  ext i
  fin_cases i <;> simp [firstFactor]

private theorem remainder_energy (t : ℝ) (x : State) :
    let e := LocalResidualTarget.remainder (model.residualAt t) (model.targetAt t) (firstFactor.factorAt t) x
    metricForm ℝ model.targetMetric e e = (t * x 1) ^ 2 := by
  dsimp only
  change metricForm ℝ (1 : Matrix (Fin 1) (Fin 1) ℚ) _ _ = _
  rw [identity_metric_apply, Fin.sum_univ_one]
  simp [LocalResidualTarget.remainder_apply, factor_apply, target_apply, residual_apply, pow_two]

/-- The same physical mask and factor give a finite tail at each individual frequency. -/
theorem pointwise_supported (t : ℝ) :
    ∃ g : ℝ, LocalResidualTarget.HasTail (metricForm ℝ model.residualMetric)
      (metricForm ℝ model.targetMetric) (model.residualAt t) (model.targetAt t)
      (firstFactor.retainAt ℝ) (firstFactor.factorAt t) g := by
  by_cases ht : t = 0
  · refine ⟨0, identity_metric, identity_metric, firstFactor.support t, le_rfl, fun x => ?_⟩
    rw [remainder_energy, ht]
    simp
  · refine ⟨(t ^ 2)⁻¹, identity_metric, identity_metric, firstFactor.support t,
      inv_nonneg.mpr (sq_nonneg _), fun x => ?_⟩
    rw [remainder_energy, residual_energy]
    calc
      (t * x 1) ^ 2 = (t ^ 2)⁻¹ * (t ^ 2 * x 1) ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (inv_nonneg.mpr (sq_nonneg _))

theorem zero_load_compatible : model.Compatible ℝ 0 := by
  intro t _
  refine ⟨0, ?_⟩
  funext i
  simp

private def hidden : State := ![0, 1]

private theorem hidden_invisible (t : ℝ) : firstFactor.retainAt ℝ (model.residualAt t hidden) = 0 := by
  rw [retain_apply, residual_apply]
  ext i
  fin_cases i <;> simp [hidden]

/-- The omitted direction requires squared gain at least `1/t²` at a positive frequency. -/
theorem pointwise_gain_lower {t g : ℝ} (positive : 0 < t) {W : State →ₗ[ℝ] Fin 1 → ℝ}
    (tail : LocalResidualTarget.HasTail (metricForm ℝ model.residualMetric)
      (metricForm ℝ model.targetMetric) (model.residualAt t) (model.targetAt t)
      (firstFactor.retainAt ℝ) W g) : 1 / t ^ 2 ≤ g := by
  have bound := tail.invisible_bound (hidden_invisible t)
  rw [residual_energy, target_energy] at bound
  have h : t ^ 2 ≤ g * t ^ 4 := by simpa [hidden, ← pow_mul] using bound
  apply (div_le_iff₀ (sq_pos_of_pos positive)).2
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos positive)).mp
  calc
    t ^ 2 * 1 = t ^ 2 := mul_one _
    _ ≤ g * t ^ 4 := h
    _ = t ^ 2 * (g * t ^ 2) := by ring

private theorem small_positive (g : ℝ) :
    ∃ t ∈ model.band ℝ, 0 < t ∧ g * t ^ 2 < 1 := by
  have positive : 0 < |g| + 1 := by positivity
  let t := 1 / (|g| + 1)
  have ht₀ : 0 < t := one_div_pos.mpr positive
  have ht₁ : t ≤ 1 := (div_le_iff₀ positive).mpr (by linarith [abs_nonneg g])
  have ht : |g| * t < 1 := by
    change |g| * (1 / (|g| + 1)) < 1
    rw [mul_one_div, div_lt_iff₀ positive]
    linarith
  refine ⟨t, mem_band.mpr ⟨ht₀.le, ht₁⟩, ht₀, ?_⟩
  calc
    _ ≤ |g| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    _ ≤ |g| * t := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ht₀.le (sub_nonneg.mpr ht₁)])
      (abs_nonneg _)
    _ < 1 := ht

/-- A discarded weak direction defeats every supported factor at the claimed gain. -/
theorem no_uniform_pointwise_bound (g : ℝ) :
    ∃ t ∈ model.band ℝ, ¬ ∃ W, LocalResidualTarget.HasTail (metricForm ℝ model.residualMetric)
      (metricForm ℝ model.targetMetric) (model.residualAt t) (model.targetAt t)
      (firstFactor.retainAt ℝ) W g := by
  obtain ⟨t, ht, positive, violation⟩ := small_positive g
  refine ⟨t, ht, ?_⟩
  rintro ⟨_, tail⟩
  exact (not_le_of_gt violation) ((div_le_iff₀ (sq_pos_of_pos positive)).mp (pointwise_gain_lower positive tail))

/-- A compatible load and pointwise tails still permit a band-wide support obstruction. -/
theorem no_uniform_band_tail :
    ¬ ∃ f : Factor (Fin 2) (Fin 1), f.retained = {0} ∧ ∃ g, HasTail model f ℝ g := by
  rintro ⟨f, retained, g, tail⟩
  obtain ⟨t, ht, excluded⟩ := no_uniform_pointwise_bound (g : ℝ)
  have mask : f.retainAt ℝ = firstFactor.retainAt ℝ := by
    ext r i
    simp [retained, firstFactor]
  exact excluded ⟨f.factorAt t, by simpa only [mask] using HasTail.at tail ht⟩

private def endpointOnlyAt (t : ℝ) : State →ₗ[ℝ] Fin 1 → ℝ :=
  let entries : Matrix (Fin 1) (Fin 2) ℚ[X] := fun _ => ![1, X * (1 - X)]
  (entries.map (evalAt t)).mulVecLin

private theorem endpoint_only_apply (t : ℝ) (x : State) (i : Fin 1) :
    endpointOnlyAt t x i = x 0 + t * (1 - t) * x 1 := by
  simp [endpointOnlyAt, mulVec, dotProduct, Fin.sum_univ_two]

/-- An omitted column vanishes at both endpoints and leaks at the exact midpoint. -/
theorem endpoint_support_does_not_cover_band :
    (∀ t : ℝ, t = 0 ∨ t = 1 → (endpointOnlyAt t).comp (firstFactor.retainAt ℝ) = endpointOnlyAt t) ∧
      ¬ ∀ t ∈ model.band ℝ, (endpointOnlyAt t).comp (firstFactor.retainAt ℝ) = endpointOnlyAt t := by
  constructor
  · intro t edge
    apply LinearMap.ext
    intro x
    funext i
    rcases edge with rfl | rfl <;> simp [endpoint_only_apply, retain_apply]
  · intro support
    have middle := support (1 / 2) (mem_band.mpr (by norm_num))
    have value := congrFun (LinearMap.congr_fun middle hidden) 0
    norm_num [endpoint_only_apply, retain_apply, hidden] at value

private def windowed : Model (Fin 2) (Fin 2) (Fin 1) :=
  { model with residual := 1, target := fun _ => ![1, 2 * X - 1] }

private def windowCertificate : TailCertificate windowed firstFactor 1 where
  plainCount := 1
  intervalCount := 1
  plainWeights := fun _ => 1
  intervalWeights := fun _ => 4
  plainRows := fun _ => ![1, 0]
  intervalRows := fun _ => ![0, 1]
  gainNonneg := by norm_num
  plainNonneg _ := by norm_num
  intervalNonneg _ := by norm_num
  identity := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [windowed, model, firstFactor, Factor.tailModel, Factor.matrix, Model.slack, intervalWeight,
        weightedSquares, Matrix.mul_apply, C_ofNat]
    ring

/-- The nonzero interval square certifies unit gain on `[0, 1]`. At `2` the
same original mask omits a unit residual direction with target amplitude three. -/
theorem interval_gain_cannot_extend :
    HasTail windowed firstFactor ℝ 1 ∧ (2 : ℝ) ∉ windowed.band ℝ ∧
      ¬ ∃ W, LocalResidualTarget.HasTail (metricForm ℝ windowed.residualMetric)
        (metricForm ℝ windowed.targetMetric) (windowed.residualAt (2 : ℝ)) (windowed.targetAt (2 : ℝ))
        (firstFactor.retainAt ℝ) W 1 := by
  refine ⟨TailCertificate.sound windowCertificate ⟨identity_metric, identity_metric⟩, ?_, ?_⟩
  · change (2 : ℝ) ∉ model.band ℝ
    norm_num [mem_band]
  · have unit : windowed.residualAt (2 : ℝ) hidden = hidden := by simp [windowed, Model.residualAt]
    have invisible : firstFactor.retainAt ℝ (windowed.residualAt (2 : ℝ) hidden) = 0 := by
      rw [unit, retain_apply]
      ext i
      fin_cases i <;> simp [hidden]
    apply LocalResidualTarget.obstructed_by_invisible invisible
    have three : windowed.targetAt (2 : ℝ) hidden 0 = 3 := by
      norm_num [windowed, Model.targetAt, mulVec, dotProduct, Fin.sum_univ_two, hidden]
    rw [unit]
    change (1 : ℝ) * metricForm ℝ (1 : Matrix (Fin 2) (Fin 2) ℚ) hidden hidden <
      metricForm ℝ (1 : Matrix (Fin 1) (Fin 1) ℚ) _ _
    rw [identity_metric_apply, identity_metric_apply, Fin.sum_univ_two, Fin.sum_univ_one, three]
    norm_num [hidden]

end

end Max.SupportedBandTargetCounterexamples

/-- info: 'Max.SupportedBandTargetCounterexamples.pointwise_supported' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTargetCounterexamples.pointwise_supported

/-- info: 'Max.SupportedBandTargetCounterexamples.no_uniform_band_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTargetCounterexamples.no_uniform_band_tail

/-- info: 'Max.SupportedBandTargetCounterexamples.endpoint_support_does_not_cover_band' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTargetCounterexamples.endpoint_support_does_not_cover_band

/-- info: 'Max.SupportedBandTargetCounterexamples.interval_gain_cannot_extend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SupportedBandTargetCounterexamples.interval_gain_cannot_extend
