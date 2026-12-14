import Max.Contact.BandResidualTarget
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact controls for gain, denominator events, and singular field lifts. -/

namespace Max.BandResidualTarget.Regressions

set_option autoImplicit false

open Matrix Polynomial
open scoped Matrix

noncomputable section

private def scalar (l u : ℚ) (D T : ℚ[X]) (weight : ℚ := 1) : Model (Fin 1) (Fin 1) (Fin 1) where
  lower := l
  upper := u
  residual := fun _ _ => D
  target := fun _ _ => T
  residualMetric := fun _ _ => weight
  targetMetric := fun _ _ => weight

@[simp] private theorem scalar_residual (l u : ℚ) (D T : ℚ[X]) (t : ℝ)
    (x : Fin 1 → ℝ) (i : Fin 1) : (scalar l u D T).residualAt t x i = evalAt t D * x 0 := by
  simp [Model.residualAt, scalar, Matrix.mulVec, dotProduct]

@[simp] private theorem scalar_target (l u : ℚ) (D T : ℚ[X]) (t : ℝ)
    (x : Fin 1 → ℝ) (i : Fin 1) : (scalar l u D T).targetAt t x i = evalAt t T * x 0 := by
  simp [Model.targetAt, scalar, Matrix.mulVec, dotProduct]

@[simp] private theorem unit_metric (x y : Fin 1 → ℝ) :
    metricForm ℝ (fun _ _ => 1) x y = x 0 * y 0 := by
  simp [Matrix.mulVec, dotProduct]

private theorem unit_positive (v : Fin 1 → ℝ) (nz : v ≠ 0) :
    0 < metricForm ℝ (fun _ _ => 1) v v := by
  rw [unit_metric]
  apply mul_self_pos.mpr
  intro zero
  apply nz
  funext i
  simpa only [Fin.eq_zero i, Pi.zero_apply] using zero

private theorem scalar_metrics {l u : ℚ} {D T : ℚ[X]} : (scalar l u D T).HasMetrics ℝ := by
  have unit : PassiveFeedback.IsMetric (metricForm ℝ (fun _ _ : Fin 1 => 1)) :=
    { symm := ⟨fun x y => by rw [unit_metric, unit_metric, mul_comm]⟩
      pos := unit_positive }
  exact ⟨unit, unit⟩

private theorem scalar_gain_at {l u g : ℚ} {D T : ℚ[X]} {t : ℝ}
    (gain : (scalar l u D T).HasGain ℝ g) (ht : t ∈ (scalar l u D T).band ℝ) :
    evalAt t T ^ 2 ≤ (g : ℝ) * evalAt t D ^ 2 := by
  let m := scalar l u D T
  let x : Fin 1 → ℝ := fun _ => 1
  have bound := gain.quadraticBound.bound t ht x
  change metricForm ℝ (fun _ _ => 1) (m.targetAt t x) (m.targetAt t x) ≤
    (g : ℝ) * metricForm ℝ (fun _ _ => 1) (m.residualAt t x) (m.residualAt t x) at bound
  simpa only [unit_metric, m, scalar_target, scalar_residual, x, mul_one, pow_two] using bound

private def equalGain (l u : ℚ) (D : ℚ[X]) (weight : ℚ := 1) :
    GainCertificate (scalar l u D D weight) 1 where
  plainCount := 0
  intervalCount := 0
  plainWeights := 0
  intervalWeights := 0
  plainRows := 0
  intervalRows := 0
  gainNonneg := by norm_num
  plainNonneg := by intro i; exact Fin.elim0 i
  intervalNonneg := by intro i; exact Fin.elim0 i
  identity := by simp [Model.slack, scalar, weightedSquares]

private def negativeForms := scalar (-1) 1 1 1 (-1)

/-- The identity maps with negative forms have zero slack and fail metric validation. -/
theorem zero_slack_negative_forms :
    negativeForms.slack 1 = 0 ∧ negativeForms.HasQuadraticBound ℝ 1 ∧
      ¬ ∃ g, negativeForms.HasGain ℝ g := by
  have cert : GainCertificate negativeForms 1 := equalGain (-1) 1 1 (-1)
  refine ⟨by simp [negativeForms, scalar, Model.slack], cert.quadratic_bound, ?_⟩
  rintro ⟨_, gain⟩
  let x : Fin 1 → ℝ := fun _ => 1
  have positive := gain.metrics.residual.pos x (by
    intro zero
    have eq := congrFun zero 0
    norm_num [x] at eq)
  norm_num [negativeForms, scalar, x, Matrix.mulVec, dotProduct] at positive

private theorem small_positive (a : ℝ) (nonnegative : 0 ≤ a) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < t ∧ a * t < 1 := by
  have denom : 0 < a + 1 := by linarith
  refine ⟨1 / (a + 1), ⟨(one_div_pos.mpr denom).le, ?_⟩, one_div_pos.mpr denom, ?_⟩
  · exact (div_le_iff₀ denom).mpr (by linarith)
  · rw [mul_one_div, div_lt_iff₀ denom]
    linarith

private def descent := scalar (-1) 1 (X ^ 2) X

/-- Every point has kernel descent although there is no finite gain on the band. -/
theorem pointwise_descent_without_uniform_gain :
    (∀ t ∈ descent.band ℝ, ∀ x, descent.residualAt t x = 0 → descent.targetAt t x = 0) ∧
      ¬ ∃ g, descent.HasGain ℝ g := by
  constructor
  · intro t _ x hidden
    have zero : t ^ 2 * x 0 = 0 := by simpa [descent] using congrFun hidden 0
    have targetZero : t * x 0 = 0 := by
      rcases mul_eq_zero.mp zero with ht | hx
      · rw [sq_eq_zero_iff.mp ht, zero_mul]
      · rw [hx, mul_zero]
    funext i
    simpa [descent] using targetZero
  · rintro ⟨g, gain⟩
    have hg : 0 ≤ (g : ℝ) := Rat.cast_nonneg.mpr gain.quadraticBound.gainNonneg
    obtain ⟨t, ht, positive, small⟩ := small_positive (g : ℝ) hg
    have inBand : t ∈ descent.band ℝ := by
      change ((-1 : ℚ) : ℝ) ≤ t ∧ t ≤ ((1 : ℚ) : ℝ)
      norm_num
      exact ⟨by linarith [ht.1], ht.2⟩
    have large : 1 ≤ (g : ℝ) * (t * t) :=
      le_of_mul_le_mul_right (by simpa [pow_two, mul_assoc] using scalar_gain_at gain inBand)
        (mul_pos positive positive)
    have le : (g : ℝ) * (t * t) ≤ (g : ℝ) * t := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hg positive.le) ht.2
    exact (not_le_of_gt small) (large.trans le)

private def pole := scalar 0 1 (X ^ 2) (X ^ 2)

private def poleLift : GenericLift pole (fun _ => X) where
  denominator := X ^ 2
  numerator := fun _ => X
  nonzero := pow_ne_zero _ X_ne_zero
  identity := by
    ext i
    simp [pole, scalar, Matrix.mulVec, dotProduct, smul_eq_mul]

private theorem pole_compatible : pole.Compatible ℝ (fun _ => X) :=
  poleLift.compatible_of_compressed_events (h := X) (cofactor := 1) (k := 2) (by decide)
    (by simp [poleLift]) (e := 0) (H := fun _ => -1) (by ext i; simp [smul_eq_mul])

/-- The explicit event list covers the denominator zero at the left endpoint. -/
theorem endpoint_event_covered : pole.Compatible ℝ (fun _ => X) := by
  refine poleLift.compatible_of_events (fun _ : Fin 1 => 0) (fun t _ root => ?_) (fun i => ?_)
  · exact ⟨0, (show t = 0 by simpa [poleLift] using root).symm⟩
  · refine ⟨0, ?_⟩
    funext j
    simp [pole]

/-- Unit gain and compatibility can hold even when every field lift is unbounded. -/
theorem compatible_without_bounded_field :
    pole.HasGain ℝ 1 ∧
      (∀ t ∈ pole.band ℝ, ∃! value, ∃ y,
        pole.residualAt t y = evalAt t ∘ (fun _ => X) ∧ pole.targetAt t y = value) ∧
      ¬ ∃ a : ℝ, ∀ t ∈ pole.band ℝ, ∃ y, (∀ i, pole.residualAt t y i = t) ∧ |y 0| ≤ a := by
  have cert : GainCertificate pole 1 := equalGain 0 1 (X ^ 2)
  obtain ⟨gain, unique⟩ := gain_and_unique_target cert pole_compatible scalar_metrics
  refine ⟨gain, unique, ?_⟩
  rintro ⟨a, lifts⟩
  obtain ⟨t, ht, positive, small⟩ := small_positive |a| (abs_nonneg a)
  obtain ⟨y, solves, bounded⟩ := lifts t (by simpa [pole, scalar, Model.band] using ht)
  have fieldEquation : t ^ 2 * y 0 = t := by simpa [pole] using solves 0
  have cancel : t * y 0 = 1 := mul_left_cancel₀ positive.ne' (by
    simpa only [pow_two, mul_assoc, mul_one] using fieldEquation)
  have cap : y 0 ≤ |a| := (le_abs_self _).trans (bounded.trans (le_abs_self _))
  have cut := mul_le_mul_of_nonneg_left cap positive.le
  rw [cancel, mul_comm] at cut
  exact (not_le_of_gt small) cut

private def irrationalEvent := scalar 1 2 (X ^ 2 - C 2) (X ^ 2 - C 2)

/-- An irrational in-band parameter has an incompatible unit load despite the unit gain. -/
theorem irrational_incompatible_at_unit_gain :
    irrationalEvent.HasGain ℝ 1 ∧ ∃ t ∈ irrationalEvent.band ℝ, Irrational t ∧
      (fun _ => 1) ∉ LinearMap.range (irrationalEvent.residualAt t) := by
  have cert : GainCertificate irrationalEvent 1 := equalGain 1 2 (X ^ 2 - C 2)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nonneg := Real.sqrt_nonneg (2 : ℝ)
  refine ⟨cert.sound scalar_metrics, Real.sqrt 2, ?_, irrational_sqrt_two, ?_⟩
  · change (Real.sqrt 2 : ℝ) ∈ Set.Icc ((1 : ℚ) : ℝ) ((2 : ℚ) : ℝ)
    norm_num
    nlinarith
  · rintro ⟨y, solves⟩
    have atEvent : (Real.sqrt 2 ^ 2 - 2) * y 0 = 1 := by
      simpa [irrationalEvent] using congrFun solves 0
    norm_num [sq] at atEvent

/-- The reversed divisibility assertion can miss the irrational denominator zero. -/
theorem reversed_power_identity_misses_event :
    let q : ℚ[X] := X ^ 2 - C 2
    (∃ z : ℚ[X], q ^ 2 = 1 * z) ∧
      evalAt (Real.sqrt 2) q = 0 ∧ evalAt (Real.sqrt 2) 1 ≠ 0 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨⟨_, (one_mul _).symm⟩, by simp [sq], by simp⟩

private def intervalModel := scalar (-1) 1 1 (X ^ 2)

private def intervalGain : GainCertificate intervalModel 1 where
  plainCount := 1
  intervalCount := 1
  plainWeights := fun _ => 1
  intervalWeights := fun _ => 2
  plainRows := fun _ _ => 1 - X ^ 2
  intervalRows := fun _ _ => X
  gainNonneg := by norm_num
  plainNonneg := by intro i; norm_num
  intervalNonneg := by intro i; norm_num
  identity := by
    apply Matrix.ext
    intro i j
    simp [intervalModel, scalar, Model.slack, weightedSquares, intervalWeight,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.eq_zero, C_ofNat]
    ring

/-- A nonzero interval-square term certifies the sharp bound, attained at the endpoint. -/
theorem interval_gain_at_sharp_equality :
    intervalModel.HasGain ℝ 1 ∧ ∀ g, intervalModel.HasGain ℝ g → 1 ≤ g := by
  refine ⟨intervalGain.sound scalar_metrics, fun g gain => ?_⟩
  have atEndpoint : (1 : ℝ) ∈ intervalModel.band ℝ := by
    norm_num [intervalModel, scalar, Model.band]
  have inequality := scalar_gain_at gain atEndpoint
  apply (Rat.cast_le (K := ℝ)).mp
  simpa using inequality

end

end Max.BandResidualTarget.Regressions

/-- info: 'Max.BandResidualTarget.Regressions.zero_slack_negative_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.Regressions.zero_slack_negative_forms

/-- info: 'Max.BandResidualTarget.Regressions.pointwise_descent_without_uniform_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.Regressions.pointwise_descent_without_uniform_gain

/-- info: 'Max.BandResidualTarget.Regressions.compatible_without_bounded_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.Regressions.compatible_without_bounded_field

/-- info: 'Max.BandResidualTarget.Regressions.irrational_incompatible_at_unit_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BandResidualTarget.Regressions.irrational_incompatible_at_unit_gain
