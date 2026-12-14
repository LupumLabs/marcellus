import Max.Contact.LocalResidualTarget
import Max.BackwardEuler.PassiveFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact rational controls for supported residual tails. -/

namespace Max.LocalResidualTarget.Regressions

set_option autoImplicit false

open LinearMap (BilinForm)
open PassiveFeedback (IsMetric)

private abbrev Plane := ℚ × ℚ

private def first : Plane →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
private def second : Plane →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ
private def embedFirst : ℚ →ₗ[ℚ] Plane := LinearMap.inl ℚ ℚ ℚ
private def retainFirst : Plane →ₗ[ℚ] Plane := embedFirst.comp first
private def diagonal : ℚ →ₗ[ℚ] Plane := LinearMap.id.prod LinearMap.id

private def unit : BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
private def standard : BilinForm ℚ Plane := PassiveFeedback.productForm unit unit

@[simp] private theorem unit_apply (x y : ℚ) : unit x y = x * y := rfl
@[simp] private theorem standard_apply (x y : Plane) : standard x y = x.1 * y.1 + x.2 * y.2 := rfl

private theorem unit_metric : IsMetric unit := ⟨⟨mul_comm⟩, fun _ nonzero => mul_self_pos.mpr nonzero⟩

private theorem standard_metric : IsMetric standard where
  symm := ⟨fun x y => by simp only [standard_apply, mul_comm]⟩
  pos := by
    intro x nonzero
    rw [standard_apply]
    by_cases firstZero : x.1 = 0
    · have secondNonzero : x.2 ≠ 0 := fun secondZero => nonzero (Prod.ext firstZero secondZero)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr secondNonzero)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr firstZero) (mul_self_nonneg _)

/-- With `D x = (x, 0)` the witness `V z = (z, z)` proves squared gain two. -/
theorem accepts_non_range_witness :
    diagonal 1 ∉ LinearMap.range embedFirst ∧
      HasTail standard unit embedFirst LinearMap.id retainFirst 0 2 := by
  refine ⟨?_, HasTail.of_dual standard_metric unit_metric (by simp) (by norm_num) diagonal ?_ ?_⟩
  · rintro ⟨x, eq⟩
    have secondEq := congrArg Prod.snd eq
    change (0 : ℚ) = 1 at secondEq
    norm_num at secondEq
  · intro z x
    change z * x + z * 0 = z * (x - 0)
    simp
  · intro z
    change z * z + z * z ≤ 2 * (z * z)
    rw [two_mul]

private def metricCoordinates : Plane →ₗ[ℚ] Plane :=
  ((4 / 5 : ℚ) • first).prod ((3 / 5 : ℚ) • first + second)

/-- The metric with unit diagonal and off-diagonal entries `3/5`. -/
private def coupled : BilinForm ℚ Plane := standard.compl₁₂ metricCoordinates metricCoordinates

private theorem coupled_metric : IsMetric coupled where
  symm := ⟨fun x y => standard_metric.symm.eq (metricCoordinates x) (metricCoordinates y)⟩
  pos := by
    intro x nonzero
    apply standard_metric.pos
    intro zero
    have fstZero : (4 / 5 : ℚ) * x.1 = 0 := congrArg Prod.fst zero
    have sndZero : (3 / 5 : ℚ) * x.1 + x.2 = 0 := congrArg Prod.snd zero
    have firstZero := (mul_eq_zero.mp fstZero).resolve_left (by norm_num)
    have secondZero : x.2 = 0 := by simpa [firstZero] using sndZero
    exact nonzero (Prod.ext firstZero secondZero)

private theorem coupled_apply (x y : Plane) : coupled x y =
    ((4 / 5 : ℚ) * x.1) * ((4 / 5 : ℚ) * y.1) +
      ((3 / 5 : ℚ) * x.1 + x.2) * ((3 / 5 : ℚ) * y.1 + y.2) := by
  simp [coupled, metricCoordinates, first, second, smul_eq_mul]

private theorem coupled_nonneg (x : Plane) : 0 ≤ coupled x x := by
  rw [coupled_apply]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private def sumTarget : Plane →ₗ[ℚ] ℚ := first + second
private def adjusted : Plane →ₗ[ℚ] ℚ := (2 / 5 : ℚ) • first

private theorem adjusted_remainder (x : Plane) :
    remainder LinearMap.id sumTarget adjusted x = (3 / 5 : ℚ) * x.1 + x.2 := by
  simp [sumTarget, adjusted, first, second, smul_eq_mul]
  ring

private theorem adjusted_slack (x y : Plane) :
    slack coupled unit LinearMap.id sumTarget adjusted 1 x y =
      ((4 / 5 : ℚ) * x.1) * ((4 / 5 : ℚ) * y.1) := by
  simp only [slack_apply, LinearMap.id_apply, coupled_apply, unit_apply, one_mul,
    adjusted_remainder, add_sub_cancel_right]

private theorem adjusted_gain : HasTail coupled unit LinearMap.id sumTarget retainFirst adjusted 1 := by
  refine HasTail.of_direct coupled_metric unit_metric rfl zero_le_one ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
  · simp only [adjusted_slack, mul_comm]
  · rw [adjusted_slack]
    exact mul_self_nonneg _

/-- In the coupled metric, the second axis proves that the adjusted factor is optimal. -/
theorem coupled_metric_optimal_support :
    HasTail coupled unit LinearMap.id sumTarget retainFirst adjusted 1 ∧
      ∀ g : ℚ, g < 1 → ¬ ∃ W, HasTail coupled unit LinearMap.id sumTarget retainFirst W g := by
  refine ⟨adjusted_gain, fun g below => obstructed_by_invisible (x := (0, 1)) rfl ?_⟩
  simpa [coupled_apply, sumTarget, first, second] using below

private theorem truncated_remainder (x : Plane) :
    remainder LinearMap.id sumTarget first x = x.2 := by
  simp [sumTarget, first, second]

/-- Truncating the full exact row retains its first coefficient and needs squared gain `25/16`. -/
theorem coupled_metric_truncation_gain_iff (g : ℚ) :
    HasTail coupled unit LinearMap.id sumTarget retainFirst first g ↔ (25 / 16 : ℚ) ≤ g := by
  constructor
  · intro tail
    have bound := tail.bound ((-(3 / 5), 1) : Plane)
    simp only [truncated_remainder, unit_apply, LinearMap.id_apply, coupled_apply] at bound
    norm_num at bound
    linarith only [bound]
  · intro gain
    have nonnegative : 0 ≤ g := by linarith only [gain]
    refine ⟨coupled_metric, unit_metric, rfl, nonnegative, fun x => ?_⟩
    simp only [truncated_remainder, unit_apply, LinearMap.id_apply]
    have slackEq : (25 / 16 : ℚ) * coupled x x - x.2 * x.2 =
        (25 / 16 : ℚ) * (x.1 + (3 / 5 : ℚ) * x.2) ^ 2 := by
      rw [coupled_apply]
      ring
    have sharp : x.2 * x.2 ≤ (25 / 16 : ℚ) * coupled x x := sub_nonneg.mp (by
      rw [slackEq]
      exact mul_nonneg (by norm_num) (sq_nonneg _))
    exact sharp.trans (mul_le_mul_of_nonneg_right gain (coupled_nonneg x))

/-- The correction subtracts a nonzero supported residual from a prediction with a direct term. -/
theorem coupled_metric_corrected_prediction :
    corrected LinearMap.id sumTarget adjusted (2, 3) (3, 4) 7 = (68 / 5 : ℚ) := by
  norm_num [corrected, sumTarget, adjusted, first, second, smul_eq_mul]

/-- The submitted value needs the reporting allowance in addition to a radius of `9/5`. -/
theorem coupled_metric_reported_bound :
    let error := 14 - (7 + sumTarget (2, 3))
    (9 / 5 : ℚ) ^ 2 < unit error error ∧ unit error error ≤ ((2 / 5 : ℚ) + 9 / 5) ^ 2 := by
  dsimp only
  constructor
  · norm_num [sumTarget, first, second]
  · refine adjusted_gain.reported_error_le (b := (2, 3)) (y := (2, 3)) rfl (3, 4) 7 14
      (by norm_num) (by norm_num) ?_ ?_
    · norm_num [coupled_metric_corrected_prediction]
    · norm_num [coupled_apply, Prod.fst_sub, Prod.snd_sub]

/-- Equal negative forms can yield zero state slack and fail metric admission. -/
theorem negative_forms_zero_slack_refused :
    (slack (-unit) (-unit) LinearMap.id LinearMap.id 0 1).IsPosSemidef ∧
      ¬ ∃ W, HasTail (-unit) (-unit) LinearMap.id LinearMap.id LinearMap.id W 1 := by
  refine ⟨?_, ?_⟩
  · have zero : slack (-unit) (-unit) LinearMap.id LinearMap.id 0 1 = 0 := by
      apply BilinForm.ext
      intro x y
      simp
    rw [zero]
    exact BilinForm.isPosSemidef_zero
  · rintro ⟨_, tail⟩
    have positive := tail.residualMetric.pos 1 one_ne_zero
    norm_num at positive

end Max.LocalResidualTarget.Regressions

/-- info: 'Max.LocalResidualTarget.Regressions.accepts_non_range_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.Regressions.accepts_non_range_witness

/-- info: 'Max.LocalResidualTarget.Regressions.coupled_metric_optimal_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.Regressions.coupled_metric_optimal_support

/-- info: 'Max.LocalResidualTarget.Regressions.coupled_metric_truncation_gain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.Regressions.coupled_metric_truncation_gain_iff

/-- info: 'Max.LocalResidualTarget.Regressions.coupled_metric_reported_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.Regressions.coupled_metric_reported_bound

/-- info: 'Max.LocalResidualTarget.Regressions.negative_forms_zero_slack_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LocalResidualTarget.Regressions.negative_forms_zero_slack_refused
