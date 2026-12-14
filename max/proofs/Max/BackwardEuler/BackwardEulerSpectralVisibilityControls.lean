import Max.BackwardEuler.BackwardEulerSpectralVisibility
import Max.BackwardEuler.BackwardEulerSpectralVisibilityFixtures
import Max.BackwardEuler.BackwardEulerMissingPureMoments

/-! # Sharp unit-step deadlines for two single omissions

Both ordered pairs have rates zero, one and two on each side. Omitting the
rate-two mixed entry preserves the product rule's deadline. Omitting the
first pure entry changes the sharp joint cutoff.
-/

namespace Max.BackwardEulerCoupled.SpectralVisibility

open scoped InnerProductSpace NNReal

set_option autoImplicit false
noncomputable section

private def unitRates (i : Fin 3) : ℝ≥0 := i.val

private def weight : Fin 3 → ℝ := ![1, -1, 0]

private def minorant : Fin 3 → ℝ := ![Real.log 3 + 1, -(Real.log 3 + 4), 3]

private theorem laplace_eq_pow (t : ℝ≥0) (i : Fin 3) :
    laplaceValue (unitRates i) t = decay t ^ i.val := by
  rw [laplaceValue, decay, ← Real.exp_nat_mul]
  simp only [unitRates, NNReal.coe_natCast]
  congr 1
  ring

private theorem weight_eval (t : ℝ≥0) : spectralSum unitRates weight t = 1 - decay t := by
  norm_num [spectralSum, laplace_eq_pow, weight, Fin.sum_univ_three, Matrix.cons_val_two]
  ring

private theorem minorant_eval (t : ℝ≥0) :
    spectralSum unitRates minorant t = (Real.log 3 + 1 - 3 * decay t) * (1 - decay t) := by
  norm_num [spectralSum, laplace_eq_pow, minorant, Fin.sum_univ_three, Matrix.cons_val_two]
  ring

/-- The tangent of `-log x` at the smaller base supplies a minorant with
zero weight at rate two. -/
private def unitQuadraticCertificate : TimeMinorant unitRates 1 (Real.log 3) where
  weight := weight
  minorant := minorant
  weight_nonneg t := by rw [weight_eval]; exact sub_nonneg.mpr (decay_le_one t)
  le_time_weight t := by
    rw [minorant_eval, weight_eval]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (decay_le_one t))
    have positive : 0 < decay t := Real.exp_pos _
    have tangent := Real.log_le_sub_one_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) positive)
    rw [Real.log_mul (by norm_num) positive.ne', decay, Real.log_exp] at tangent
    unfold decay
    linarith only [tangent]
  target_pos := by
    norm_num [eulerFunctional, resolventValue, unitRates, weight, Fin.sum_univ_three, Matrix.cons_val_two]
  target_eq := by
    norm_num [eulerFunctional, resolventValue, unitRates, weight, minorant, Fin.sum_univ_three,
      Matrix.cons_val_two]
    ring

private theorem log_nine_eq : Real.log 9 = Real.log 3 + Real.log 3 := by
  rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

/-- The rate-two mixed omission retains the sharp chronological deadline `log 9`. -/
theorem missingHighHigh_sharp_total_time (H : ℝ) :
    unitEulerPair firstGenerator (conjugateGenerator missingHighHigh) ∈
      totalTimeHull firstGenerator (conjugateGenerator missingHighHigh) H ↔ Real.log 9 ≤ H := by
  constructor
  · intro feasible
    let U := EuclideanSpace.basisFun (Fin 3) ℝ
    let V := basisOfColumns missingHighHigh missingHighHigh_orthogonal
    rw [log_nine_eq]
    apply add_le_of_mem_totalTimeHull_of_visible_minorants
      firstGenerator_psd (conjugateGenerator_psd missingHighHigh) U V unitRates unitRates
      (fun i => by simpa only [U, unitRates, NNReal.coe_natCast] using firstGenerator_eigen i)
      (fun j => by simpa only [V, unitRates, NNReal.coe_natCast] using
        conjugateGenerator_eigen missingHighHigh missingHighHigh_orthogonal j)
      unitQuadraticCertificate unitQuadraticCertificate _ feasible
    intro i j used
    right
    refine ⟨i, j, rfl, rfl, ?_⟩
    simp only [V, U, basisOfColumns_overlap]
    intro hidden
    have both := (missingHighHigh_eq_zero_iff i j).mp hidden
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
    exact used (by simp [tensorCoeff, unitQuadraticCertificate, weight, Matrix.cons_val_two])
  · intro deadline
    obtain ⟨w, t, hw, mass, ht, full⟩ := unitQuadratic_product_rule
    refine mem_totalTimeHull_iff.mpr ⟨Fin 2 × Fin 2, inferInstance, w, t, hw, mass, ?_, ?_⟩
    · intro k
      have bound := add_le_add (ht k).1 (ht k).2
      rw [← log_nine_eq] at bound
      exact bound.trans deadline
    · exact (conjugate_mixture_iff_mixed_moments missingHighHigh missingHighHigh_orthogonal w t).mpr
        (fun i j _ => full i j)

/-- The first pure omission attains the exact improved chronological deadline. -/
theorem missingFirstPure_sharp_total_time (H : ℝ) :
    unitEulerPair firstGenerator (conjugateGenerator missingFirstPure) ∈
      totalTimeHull firstGenerator (conjugateGenerator missingFirstPure) H ↔
    -Real.log missingPureCutoff ≤ H := by
  have cutoff_pos : 0 < missingPureCutoff :=
    (by norm_num : (0 : ℝ) < 1 / 9).trans one_ninth_lt_missingPureCutoff
  constructor
  · intro feasible
    obtain ⟨K, inst, w, t, hw, mass, ht, eq⟩ := mem_totalTimeHull_iff.mp feasible
    have visible := (conjugate_mixture_iff_mixed_moments missingFirstPure
      missingFirstPure_orthogonal w t).mp eq
    have law : MissingPureLaw (Real.exp (-H)) w (fun k => decay (t k).1) (fun k => decay (t k).2) :=
      ⟨hw, mass, (fun k => ⟨⟨Real.exp_pos _, decay_le_one (t k).1⟩,
        ⟨Real.exp_pos _, decay_le_one (t k).2⟩, total_time_le_iff.mp (ht k)⟩),
        fun i j hij => visible i j ((missingFirstPure_eq_zero_iff i j).not.mpr hij)⟩
    have hlog := (Real.le_log_iff_exp_le cutoff_pos).mpr law.cutoff_le
    linarith only [hlog]
  · intro deadline
    obtain ⟨w, x, y, _positive, law⟩ := missingPure_cutoff_attained
    let t (k : Fin 4) : ℝ≥0 × ℝ≥0 :=
      (nodeTime (β := 1) zero_lt_one (x k) (law.support k).1,
        nodeTime (β := 1) zero_lt_one (y k) (law.support k).2.1)
    have left (k : Fin 4) : decay (t k).1 = x k := by
      simpa only [t, decay, scaledDecay, mul_one] using
        scaledDecay_nodeTime (β := 1) zero_lt_one (x k) (law.support k).1
    have right (k : Fin 4) : decay (t k).2 = y k := by
      simpa only [t, decay, scaledDecay, mul_one] using
        scaledDecay_nodeTime (β := 1) zero_lt_one (y k) (law.support k).2.1
    refine mem_totalTimeHull_iff.mpr ⟨Fin 4, inferInstance, w, t, law.nonneg, law.mass, ?_, ?_⟩
    · intro k
      have within := (nodeTime_add_le_iff (β := 1) zero_lt_one cutoff_pos (law.support k).1
        (law.support k).2.1).mpr (law.support k).2.2
      calc
        _ ≤ -Real.log missingPureCutoff := by simpa only [t, NNReal.coe_one, div_one] using within
        _ ≤ H := deadline
    · apply (conjugate_mixture_iff_mixed_moments missingFirstPure missingFirstPure_orthogonal w t).mpr
      intro i j hij
      simpa only [left, right] using law.observed i j ((missingFirstPure_eq_zero_iff i j).not.mp hij)

theorem missingFirstPure_deadline_lt_log_nine : -Real.log missingPureCutoff < Real.log 9 := by
  have hlog := (Real.log_lt_log_iff (by norm_num : (0 : ℝ) < 1 / 9)
    ((by norm_num : (0 : ℝ) < 1 / 9).trans one_ninth_lt_missingPureCutoff)).mpr
      one_ninth_lt_missingPureCutoff
  rw [one_div, Real.log_inv] at hlog
  linarith only [hlog]

/-- info: 'Max.BackwardEulerCoupled.SpectralVisibility.missingHighHigh_sharp_total_time'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missingHighHigh_sharp_total_time

/-- info: 'Max.BackwardEulerCoupled.SpectralVisibility.missingFirstPure_sharp_total_time'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missingFirstPure_sharp_total_time

end

end Max.BackwardEulerCoupled.SpectralVisibility
