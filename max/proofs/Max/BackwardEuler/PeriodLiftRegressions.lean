import Max.BackwardEuler.PeriodLiftCertificate
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact small systems that distinguish feasibility, boundedness and work. -/

namespace Max.PeriodLift

open Matrix

set_option autoImplicit false

private def duplicatedPeriod : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]
private def incompatibleDefect : Matrix (Fin 2) (Fin 1) ℚ := !![1; 0]
private def periodAverage : Matrix (Fin 1) (Fin 2) ℚ := !![1 / 2, 1 / 2]

/-- The least-squares inverse gives zero back-projected residual for this
incompatible pair of requested periods. Neither its lift nor any other
lift realizes the incompatible defect. -/
theorem least_squares_cannot_repair_unattainable_defect :
    periodAverage * duplicatedPeriod = 1 ∧
    (duplicatedPeriod * periodAverage)ᵀ = duplicatedPeriod * periodAverage ∧
    periodAverage * (incompatibleDefect -
      duplicatedPeriod * (periodAverage * incompatibleDefect)) = 0 ∧
    duplicatedPeriod * (periodAverage * incompatibleDefect) ≠ incompatibleDefect ∧
    ¬ ∃ lift : Matrix (Fin 1) (Fin 1) ℚ, duplicatedPeriod * lift = incompatibleDefect := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨lift, realizes⟩
  have first := congrFun (congrFun realizes (0 : Fin 2)) (0 : Fin 1)
  have second := congrFun (congrFun realizes (1 : Fin 2)) (0 : Fin 1)
  norm_num [duplicatedPeriod, incompatibleDefect, Matrix.mul_apply, Fin.sum_univ_one] at first second
  linarith

private def weakPeriod (ε : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![1, ε]
private def weakBaseline : Matrix (Fin 2) (Fin 1) ℚ := !![0; 1]
private def canceledObservation (ε : ℚ) : Matrix (Fin 2) (Fin 1) ℚ := !![1; ε]
private def excitedObservation (ε : ℚ) : Matrix (Fin 2) (Fin 1) ℚ := !![1; ε + 1]

private theorem canceled_defect (ε : ℚ) :
    canceledObservation ε - weakPeriod ε * weakBaseline = !![1; 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [canceledObservation, weakPeriod, weakBaseline, Matrix.mul_apply, Fin.sum_univ_two]

private theorem excited_defect (ε : ℚ) :
    excitedObservation ε - weakPeriod ε * weakBaseline = !![1; 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [excitedObservation, weakPeriod, weakBaseline, Matrix.mul_apply, Fin.sum_univ_two]

private theorem weak_coefficients {ε a b : ℚ} (nonzero : ε ≠ 0)
    {lift : Matrix (Fin 2) (Fin 1) ℚ} (realizes : weakPeriod ε * lift = !![a; b]) :
    lift = !![a; b / ε] := by
  have first := congrFun (congrFun realizes (0 : Fin 2)) (0 : Fin 1)
  have second := congrFun (congrFun realizes (1 : Fin 2)) (0 : Fin 1)
  norm_num [weakPeriod, Matrix.mul_apply, Fin.sum_univ_two] at first second
  have weak : lift 1 0 = b / ε := (eq_div_iff_mul_eq nonzero).2 (by simpa [mul_comm] using second)
  ext i j
  fin_cases i <;> fin_cases j
  · exact first
  · exact weak

/-- The period matrix and baseline are identical. Cancellation of the
baseline's weak-direction period keeps cost exactly one. Exciting that
direction costs an additional inverse square. -/
theorem identical_period_map_different_defects {ε : ℚ} (nonzero : ε ≠ 0)
    {quiet active : Matrix (Fin 2) (Fin 1) ℚ}
    (canceled : weakPeriod ε * quiet = canceledObservation ε - weakPeriod ε * weakBaseline)
    (excited : weakPeriod ε * active = excitedObservation ε - weakPeriod ε * weakBaseline) :
    energy (1 : Matrix (Fin 2) (Fin 2) ℚ) (quiet *ᵥ ![1]) = 1 ∧
    energy (1 : Matrix (Fin 2) (Fin 2) ℚ) (active *ᵥ ![1]) = 1 + ε⁻¹ ^ 2 := by
  rw [canceled_defect] at canceled
  rw [excited_defect] at excited
  rw [weak_coefficients nonzero canceled, weak_coefficients nonzero excited]
  constructor <;> norm_num [energy, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, pow_two]

/-- Both defects are attainable for every positive weak scale. -/
theorem identical_period_map_feasible {ε : ℚ} (positive : 0 < ε) :
    weakPeriod ε * (!![1; 0] : Matrix (Fin 2) (Fin 1) ℚ) =
      canceledObservation ε - weakPeriod ε * weakBaseline ∧
    weakPeriod ε * !![1; ε⁻¹] = excitedObservation ε - weakPeriod ε * weakBaseline := by
  rw [canceled_defect, excited_defect]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [weakPeriod, Matrix.mul_apply, Fin.sum_univ_two, positive.ne']

/-- A bounded observer and constant rank do not bound an excited weak
direction. The lower bound applies to every feasible lift at that scale. -/
theorem excited_defect_unbounded (proposedBound : ℚ) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧
      ∀ lift : Matrix (Fin 2) (Fin 1) ℚ,
        weakPeriod ε * lift = excitedObservation ε - weakPeriod ε * weakBaseline →
        proposedBound < energy (1 : Matrix (Fin 2) (Fin 2) ℚ) (lift *ᵥ ![1]) := by
  let scale := max 1 (proposedBound + 1)
  have one : 1 ≤ scale := le_max_left _ _
  have positive : 0 < scale := lt_of_lt_of_le zero_lt_one one
  refine ⟨scale⁻¹, inv_pos.mpr positive, inv_le_one_of_one_le₀ one, ?_⟩
  intro lift realizes
  have quiet := (identical_period_map_feasible (inv_pos.mpr positive)).1
  rw [(identical_period_map_different_defects (inv_pos.mpr positive).ne' quiet realizes).2, inv_inv]
  have below : proposedBound + 1 ≤ scale := le_max_right _ _
  nlinarith only [below, mul_nonneg (sub_nonneg.mpr one) positive.le]

private def onePeriod : Matrix (Fin 1) (Fin 2) ℚ := !![1, 0]
private def kernelLift (t : ℚ) : Matrix (Fin 2) (Fin 1) ℚ := !![1; t]

/-- Adding a kernel voltage changes the load on the second current probe
and can grow the volume norm without affecting either the enforced period
or the exact work equality. -/
theorem kernel_addition_keeps_work (t : ℚ) :
    onePeriod * kernelLift t = 1 ∧
    (∀ (i : Fin 2 → ℚ) (e : Fin 1 → ℚ),
      i ⬝ᵥ (kernelLift t *ᵥ e) = ((kernelLift t)ᵀ *ᵥ i) ⬝ᵥ e) ∧
    ((kernelLift t)ᵀ *ᵥ ![0, 1]) 0 = t ∧
    energy (1 : Matrix (Fin 2) (Fin 2) ℚ) (kernelLift t *ᵥ ![1]) = 1 + t ^ 2 := by
  refine ⟨?_, transpose_work (kernelLift t), ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [onePeriod, kernelLift, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [kernelLift, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [kernelLift, energy, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, pow_two]

private def registeredPair : Problem 1 3 2 2 1 where
  inputMetric := 1
  voltageMetric := 1
  baseline := !![2; 0; 4]
  observation := !![3; 6]
  linkPeriods := !![1, 0, 0; 2, 0, 0]
  allowedEmbedding := !![1, 0; 0, 1; 0, 0]
  preserve := !![0, 0, 1]

private def registeredCertificate : Certificate 1 2 2 where
  lift := !![1; 0]
  multipliers := !![1; 0]
  boundSq := 1
  factorRows := 0
  factor := 0
  weights := 0

/-- The checker computes the nonzero defect from its baseline and accepts
the exact lift for two dependent periods and a protected voltage. -/
theorem redundant_period_certificate :
    registeredPair.check registeredCertificate = true ∧
    registeredPair.corrected registeredCertificate = !![3; 0; 4] :=
  ⟨by decide +kernel, by decide +kernel⟩

private def positiveSlackCertificate : Certificate 1 2 2 :=
  { registeredCertificate with boundSq := 2, factorRows := 1, factor := 1, weights := ![1] }

/-- A unit Gram margin is certified by a single row with unit factor and weight. -/
theorem positive_gram_slack_accepted :
    registeredPair.gramMargin positiveSlackCertificate = 1 ∧
    registeredPair.check positiveSlackCertificate = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Doubling the factor changes the Gram product while keeping the weight positive. -/
theorem incorrect_gram_factor_refused :
    registeredPair.check { positiveSlackCertificate with factor := !![2] } = false :=
  by decide +kernel

private def coupledMetricPair : Problem 1 3 2 2 1 :=
  { registeredPair with voltageMetric := !![2, 1, 0; 1, 1, 0; 0, 0, 1] }

private theorem coupled_lift_metric_positive : coupledMetricPair.liftMetric.PosDef := by
  have metric : coupledMetricPair.liftMetric = !![2, 1; 1, 1] := by decide +kernel
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr ?_) fun x nonzero => ?_
  · rw [metric]
    decide +kernel
  · have squares : energy coupledMetricPair.liftMetric x = x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
      rw [metric]
      norm_num [energy, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [star_trivial, ← energy, squares]
    by_cases first : x 0 = 0
    · have second : x 1 ≠ 0 := by
        intro zero
        apply nonzero
        funext i
        fin_cases i
        · exact first
        · exact zero
      simpa [first] using sq_pos_of_ne_zero second
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero first) (sq_nonneg _)

private def physicalMinimumCertificate : Certificate 1 2 2 :=
  { registeredCertificate with lift := !![1; -1] }

/-- The coupled metric puts the minimum along a lift with nonzero kernel coordinate. -/
theorem coupled_metric_minimum_accepted :
    coupledMetricPair.liftMetric.PosDef ∧
    coupledMetricPair.check physicalMinimumCertificate = true :=
  ⟨coupled_lift_metric_positive, by decide +kernel⟩

private def euclideanLiftCertificate : Certificate 1 2 2 :=
  { registeredCertificate with boundSq := 2, multipliers := !![2; 0] }

/-- The Euclidean lift realizes the same defect with the claimed Gram margin,
but misses the coupled metric's stationarity equation. -/
theorem coupled_metric_euclidean_lift_refused :
    coupledMetricPair.periodMap * euclideanLiftCertificate.lift = coupledMetricPair.defect ∧
    coupledMetricPair.gramMargin euclideanLiftCertificate = 0 ∧
    coupledMetricPair.check euclideanLiftCertificate = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

private def negativeWeightCertificate : Certificate 1 2 2 :=
  { registeredCertificate with boundSq := 0, factorRows := 1, factor := 1, weights := ![-1] }

/-- The proposed Gram factor equals the margin. Its negative weight causes
the check to refuse the smaller threshold. -/
theorem negative_gram_weight_refused :
    registeredPair.gramMargin negativeWeightCertificate =
      negativeWeightCertificate.factorᵀ * diagonal negativeWeightCertificate.weights *
        negativeWeightCertificate.factor ∧
    registeredPair.check negativeWeightCertificate = false :=
  ⟨by decide +kernel, by decide +kernel⟩

private def indefinitePair : Problem 1 3 2 2 1 :=
  { registeredPair with voltageMetric := diagonal ![1, -1, 1] }

/-- The algebraic check proves stationarity. With an indefinite voltage form
a feasible kernel perturbation can have a smaller quadratic cost. -/
theorem indefinite_metric_requires_positive_qualification :
    indefinitePair.check registeredCertificate = true ∧
    indefinitePair.periodMap *ᵥ ![1, 1] = indefinitePair.defect *ᵥ ![1] ∧
    energy indefinitePair.voltageMetric (indefinitePair.allowedEmbedding *ᵥ ![1, 1]) <
      energy indefinitePair.voltageMetric
        ((indefinitePair.corrected registeredCertificate - indefinitePair.baseline) *ᵥ ![1]) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Max.PeriodLift

/--
info: 'Max.PeriodLift.least_squares_cannot_repair_unattainable_defect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.PeriodLift.least_squares_cannot_repair_unattainable_defect

/-- info: 'Max.PeriodLift.excited_defect_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.excited_defect_unbounded

/-- info: 'Max.PeriodLift.kernel_addition_keeps_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.kernel_addition_keeps_work

/-- info: 'Max.PeriodLift.redundant_period_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.redundant_period_certificate

/-- info: 'Max.PeriodLift.positive_gram_slack_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.positive_gram_slack_accepted

/-- info: 'Max.PeriodLift.incorrect_gram_factor_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.incorrect_gram_factor_refused

/-- info: 'Max.PeriodLift.coupled_metric_minimum_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodLift.coupled_metric_minimum_accepted

/-- info: 'Max.PeriodLift.coupled_metric_euclidean_lift_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PeriodLift.coupled_metric_euclidean_lift_refused

/-- info: 'Max.PeriodLift.negative_gram_weight_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.PeriodLift.negative_gram_weight_refused

/--
info: 'Max.PeriodLift.indefinite_metric_requires_positive_qualification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.PeriodLift.indefinite_metric_requires_positive_qualification
