import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Max.Frontiers.ComplementSixthMoment
import Max.Whitney.ProjectedResidual

/-! Finite weighted reconstruction controls for complementary mask concentration.
The graph metric uses a supplied normalized curl evaluation row. -/

namespace Max.ComplementSixthMomentRegressions

open MeasureTheory Matrix Max.ComplementSixthMoment Max.MixedPairing
open scoped NNReal

set_option autoImplicit false

private abbrev Coefficients := Fin 2 → ℝ
private abbrev Square := Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def weights (t : ℝ) : Coefficients := ![1, t ^ 6]

private noncomputable def evaluation (t : ℝ) : Square := !![1, 0; 0, (t ^ 3)⁻¹]

private def curlRow : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

private def gradient : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private def projector : Square := !![1, 0; 0, 0]

private def unitMode : Coefficients := ![0, 1]

private noncomputable def selectedMode : Coefficients := (1 - projector) *ᵥ unitMode

private noncomputable def volumeGram (t : ℝ) : Square :=
  (evaluation t)ᵀ * diagonal (weights t) * evaluation t

private noncomputable def graphGram (t : ℝ) : Square := volumeGram t + curlRowᵀ * curlRow

private noncomputable def field (t : ℝ) : Coefficients := evaluation t *ᵥ selectedMode

private def mask : Finset (Fin 2) := {1}

private noncomputable def atomMoment (mass : Coefficients) (atoms : Finset (Fin 2))
    (power : ℕ) (values : Coefficients) : ℝ := ∑ x ∈ atoms, mass x * |values x| ^ power

private theorem volume_gram {t : ℝ} (positive : 0 < t) : volumeGram t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [volumeGram, evaluation, weights, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Fin.sum_univ_two]
  field_simp [positive.ne']

private theorem graph_gram {t : ℝ} (positive : 0 < t) : graphGram t = !![1, 0; 0, 2] := by
  rw [graphGram, volume_gram positive]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [curlRow, Matrix.mul_apply, Matrix.one_apply]

private theorem gradient_range (e : Coefficients) :
    (∃ s : Fin 1 → ℝ, gradient *ᵥ s = e) ↔ e 1 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    norm_num [gradient, Matrix.mulVec, dotProduct]
  · intro second
    refine ⟨![e 0], ?_⟩
    funext i
    fin_cases i <;> norm_num [gradient, Matrix.mulVec, dotProduct, second]

/-- All positive scales give the same exact volume and graph Grams. The
gradient spans the first coordinate axis and its volume-orthogonal projector
is `diag(1, 0)`. The normalized curl row vanishes on the projected gradient. -/
theorem concentrated_complement_exact_grams {t : ℝ} (positive : 0 < t) :
    (∀ x, 0 < weights t x) ∧ volumeGram t = 1 ∧ graphGram t = !![1, 0; 0, 2] ∧
      (∀ e, (∃ s : Fin 1 → ℝ, gradient *ᵥ s = e) ↔ e 1 = 0) ∧
      projector = gradient * gradientᵀ ∧ projector * gradient = gradient ∧
      projector * projector = projector ∧
      projectorᵀ * volumeGram t = volumeGram t * projector ∧ curlRow * projector = 0 := by
  have factors : projector = gradient * gradientᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [projector, gradient, Matrix.mul_apply]
  have reproduces : projector * gradient = gradient := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [projector, gradient, Matrix.mul_apply, Fin.sum_univ_two]
  have idempotent :=
    (Max.ProjectedResidual.gradient_range_checks.{0, 0, 0, 0} projector gradient gradientᵀ
      factors reproduces).1
  refine ⟨?_, volume_gram positive, graph_gram positive, gradient_range, factors, reproduces,
    idempotent, ?_, ?_⟩
  · intro x
    fin_cases x
    · norm_num [weights]
    · exact pow_pos positive 6
  · rw [volume_gram positive, Matrix.mul_one, Matrix.one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i
    fin_cases j <;> norm_num [curlRow, projector, Matrix.mul_apply, Fin.sum_univ_two]

private theorem selected_mode : selectedMode = unitMode := by
  funext i
  fin_cases i <;> norm_num [selectedMode, unitMode, projector, sub_mulVec, Matrix.mulVec,
    dotProduct, Matrix.one_apply, Fin.sum_univ_two]

private theorem field_evaluation (t : ℝ) : field t = ![0, (t ^ 3)⁻¹] := by
  rw [field, selected_mode]
  funext i
  fin_cases i <;> norm_num [evaluation, unitMode, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem identity_energy (e : Coefficients) : energy (1 : Square) e = (e 0) ^ 2 + (e 1) ^ 2 := by
  simp [mixed, dotProduct, Fin.sum_univ_two, pow_two]

private theorem selected_mode_energies {t : ℝ} (positive : 0 < t) :
    energy (volumeGram t) selectedMode = 1 ∧ energy (graphGram t) selectedMode = 2 := by
  rw [volume_gram positive, graph_gram positive, selected_mode, identity_energy]
  norm_num [unitMode, mixed, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The complementary unit mode places all of its volume energy on the second
atom of mass `t^6`. Its graph energy is two and its full sixth moment is `t⁻¹²`. -/
theorem small_mask_keeps_complement_energy {t : ℝ} (positive : 0 < t) :
    selectedMode = unitMode ∧ weights t 1 = t ^ 6 ∧
      energy (volumeGram t) selectedMode = 1 ∧ energy (graphGram t) selectedMode = 2 ∧
      atomMoment (weights t) Finset.univ 2 (field t) = 1 ∧
      atomMoment (weights t) mask 2 (field t) = 1 ∧
      atomMoment (weights t) Finset.univ 6 (field t) = (t ^ 12)⁻¹ := by
  have second_nonnegative : 0 ≤ (t ^ 3)⁻¹ := by positivity
  have second_energy : t ^ 6 * ((t ^ 3) ^ 2)⁻¹ = 1 := by
    field_simp [positive.ne']
  have second_moment : t ^ 6 * ((t ^ 3) ^ 6)⁻¹ = (t ^ 12)⁻¹ := by
    field_simp [positive.ne']
  obtain ⟨volume, graph⟩ := selected_mode_energies positive
  refine ⟨selected_mode, rfl, volume, graph, ?_⟩
  rw [field_evaluation]
  norm_num [atomMoment, weights, mask, Fin.sum_univ_two, abs_of_nonneg second_nonnegative,
    second_energy, second_moment]

private theorem small_scale_large_inverse (bound limit : ℝ) (limit_positive : 0 < limit) :
    ∃ t, 0 < t ∧ t ^ 6 < limit ∧ bound < (t ^ 12)⁻¹ := by
  let c : ℝ := |bound| + 1
  let t : ℝ := min (min 1 limit) c⁻¹ / 2
  have c_positive : 0 < c := by dsimp [c]; positivity
  have min_positive : 0 < min (min 1 limit) c⁻¹ :=
    lt_min (lt_min zero_lt_one limit_positive) (inv_pos.mpr c_positive)
  have positive : 0 < t := div_pos min_positive (by norm_num)
  have shrink : t < min (min 1 limit) c⁻¹ := by dsimp [t]; linarith
  have below_min := shrink.trans_le (min_le_left _ _)
  have below_one : t ≤ 1 := below_min.le.trans (min_le_left _ _)
  have powered_le (n : ℕ) (nonzero : 1 ≤ n) : t ^ n ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one positive.le below_one nonzero
  refine ⟨t, positive, (powered_le 6 (by decide)).trans_lt
    (below_min.trans_le (min_le_right _ _)), ?_⟩
  have inv_bound : t ^ 12 < c⁻¹ :=
    (powered_le 12 (by decide)).trans_lt (shrink.trans_le (min_le_right _ _))
  have bound_lt_c : bound < c := by dsimp [c]; linarith only [le_abs_self bound]
  exact bound_lt_c.trans ((lt_inv_comm₀ c_positive (pow_pos positive 12)).mpr inv_bound)

/-- Across the family of evaluation spaces, any uniform sixth-moment constant
fails at arbitrarily small positive mask volumes with either energy denominator. -/
theorem sixth_moment_unbounded_with_fixed_grams (bound limit : ℝ) (limit_positive : 0 < limit) :
    ∃ t, 0 < t ∧ 0 < weights t 1 ∧ weights t 1 < limit ∧
      atomMoment (weights t) mask 2 (field t) = 1 ∧
      bound * (energy (volumeGram t) selectedMode) ^ 3 < atomMoment (weights t) Finset.univ 6 (field t) ∧
      bound * (energy (graphGram t) selectedMode) ^ 3 < atomMoment (weights t) Finset.univ 6 (field t) := by
  let larger := max bound (bound * 2 ^ 3)
  obtain ⟨t, positive, small, large⟩ := small_scale_large_inverse larger limit limit_positive
  obtain ⟨_, _, volume, graph, _, restricted, moment⟩ := small_mask_keeps_complement_energy positive
  refine ⟨t, positive, pow_pos positive 6, small, restricted, ?_⟩
  rw [volume, graph, moment, one_pow, mul_one]
  exact ⟨(le_max_left _ _).trans_lt large, (le_max_right _ _).trans_lt large⟩

private def atomBasis (j x : Fin 2) : ℝ := (1 : Square) x j

private theorem identity_leverage (x : Fin 2) : leverage atomBasis x = 1 := by
  fin_cases x <;>
    norm_num [leverage, atomBasis, Matrix.one_apply, Real.norm_eq_abs, Fin.sum_univ_two]

private theorem abs_sixth (x : ℝ) : |x| ^ 6 = (x ^ 2) ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, sq_abs]

private theorem disjoint_support_sixth (e : Coefficients) :
    (∫ x, ‖e x‖ ^ 6 ∂Measure.count) ≤ (energy (1 : Square) e) ^ 3 := by
  simp only [integral_count, Fin.sum_univ_two, Real.norm_eq_abs, abs_sixth, identity_energy]
  have positive_cross : 0 ≤ 3 * (e 0) ^ 2 * (e 1) ^ 2 * ((e 0) ^ 2 + (e 1) ^ 2) := by positivity
  nlinarith only [positive_cross]

/-- Two orthonormal modes on disjoint atoms have a sharp pointwise evaluation
factor one on each atom. Integrating the cube of that factor gives two, even
though the optimal sixth-moment constant for a shared input vector is one. -/
theorem disjoint_support_leverage_overestimates :
    (∀ e, Max.MaskedPairing.volumeEnergy Measure.count e = energy (1 : Square) e) ∧
      (∀ x, leverage atomBasis x = 1) ∧
      (∀ e x, ‖e x‖ ^ 2 ≤ leverage atomBasis x * energy (1 : Square) e) ∧
      (∀ x, ∃ e, energy (1 : Square) e = 1 ∧ ‖e x‖ ^ 2 = leverage atomBasis x) ∧
      (∫ x, leverage atomBasis x ^ 3 ∂Measure.count) = 2 ∧
      (∀ e : Coefficients, Integrable (fun x => ‖e x‖ ^ 6) Measure.count ∧
        (∫ x, ‖e x‖ ^ 6 ∂Measure.count) ≤ 2 * (energy (1 : Square) e) ^ 3) ∧
      ∀ bound : ℝ,
        (∀ e, (∫ x, ‖e x‖ ^ 6 ∂Measure.count) ≤ bound * (energy (1 : Square) e) ^ 3) ↔
          1 ≤ bound := by
  have envelope : (∫ x, leverage atomBasis x ^ 3 ∂Measure.count) = 2 := by
    rw [integral_count, Fin.sum_univ_two]
    norm_num [identity_leverage]
  have energyNonneg (e : Coefficients) : 0 ≤ energy (1 : Square) e := by
    rw [identity_energy]
    positivity
  have pointwise (e : Coefficients) :
      ∀ᵐ x ∂Measure.count, ‖e x‖ ^ 2 ≤ leverage atomBasis x * energy (1 : Square) e := by
    apply evaluation_le_leverage_of_pullback (1 : Square) e
    · rw [Matrix.transpose_one, Matrix.one_mul]
      exact fun _ => le_rfl
    · apply Filter.Eventually.of_forall
      intro x
      fin_cases x <;> norm_num [atomBasis, Matrix.one_apply, Fin.sum_univ_two]
  refine ⟨?_, identity_leverage, fun e => Measure.ae_count_iff.mp (pointwise e), ?_, envelope, ?_, ?_⟩
  · intro e
    simp only [Max.MaskedPairing.volumeEnergy, integral_count, Fin.sum_univ_two, Real.norm_eq_abs,
      sq_abs, identity_energy]
  · intro x
    rw [identity_leverage]
    fin_cases x
    · exact ⟨![1, 0], by norm_num [identity_energy, Real.norm_eq_abs]⟩
    · exact ⟨unitMode, by norm_num [identity_energy, Real.norm_eq_abs, unitMode]⟩
  · intro e
    exact sixthMoment_le_of_leverage AEStronglyMeasurable.of_discrete Integrable.of_finite
      (pointwise e) (energyNonneg e) envelope.le
  · intro bound
    constructor
    · intro bounded
      simpa [unitMode, identity_energy, Fin.sum_univ_two, Real.norm_eq_abs] using bounded unitMode
    · intro enough e
      exact (disjoint_support_sixth e).trans
        (le_mul_of_one_le_left (pow_nonneg (energyNonneg e) 3) enough)

/-- The active atom attains the cube check at fraction one. The other singleton
has zero restricted volume with the same full measure and sixth moment. -/
theorem single_atom_cube_threshold (mass : ℝ≥0) (positive : 0 < mass) (value : ℝ) :
    let μ : Measure (Fin 2) := mass • Measure.dirac 1
    let values : Coefficients := ![0, value]
    let fullEnergy := (mass : ℝ) * value ^ 2
    let moment := ∫ x, ‖values x‖ ^ 6 ∂μ
    let restrictedEnergy := fun a : Fin 2 => Max.MaskedPairing.volumeEnergy (μ.restrict {a}) values
    μ.real {1} = (mass : ℝ) ∧ μ.real {0} = 0 ∧
      Max.MaskedPairing.volumeEnergy μ values = fullEnergy ∧
      (mass : ℝ) ^ 2 * moment = fullEnergy ^ 3 ∧
      restrictedEnergy 1 = fullEnergy ∧ restrictedEnergy 0 = 0 := by
  intro μ values fullEnergy moment restrictedEnergy
  letI : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have massNonzero : (mass : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have activeVolume : μ.real {1} = (mass : ℝ) := by
    simp only [μ, measureReal_nnreal_smul_apply]
    norm_num [measureReal_def, Set.indicator]
  have zeroVolume : μ.real {0} = 0 := by
    simp only [μ, measureReal_nnreal_smul_apply]
    norm_num [measureReal_def, Set.indicator]
  have physicalEnergy : Max.MaskedPairing.volumeEnergy μ values = fullEnergy := by
    simp [Max.MaskedPairing.volumeEnergy, μ, values, fullEnergy, NNReal.smul_def, Real.norm_eq_abs]
  have momentExact : moment = (mass : ℝ) * (value ^ 2) ^ 3 := by
    simp [moment, μ, values, NNReal.smul_def, Real.norm_eq_abs, abs_sixth]
  have tight : (mass : ℝ) ^ 2 * moment = fullEnergy ^ 3 := by
    simp only [momentExact, fullEnergy]
    ring
  have unitCube : ((mass : ℝ) ^ 2)⁻¹ * (mass : ℝ) ^ 2 = 1 :=
    inv_mul_cancel₀ (pow_ne_zero _ massNonzero)
  have momentBound : moment ≤ ((mass : ℝ) ^ 2)⁻¹ * fullEnergy ^ 3 := by
    rw [← tight, ← mul_assoc, unitCube, one_mul]
  have energyAt (a : Fin 2) : restrictedEnergy a = μ.real {a} * (values a) ^ 2 := by
    simp only [restrictedEnergy, Max.MaskedPairing.volumeEnergy, integral_singleton, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
  have certify (a : Fin 2) (alpha : ℝ) (nonnegative : 0 ≤ alpha)
      (cubeBudget : ((mass : ℝ) ^ 2)⁻¹ * (μ.real {a}) ^ 2 ≤ alpha ^ 3) :
      restrictedEnergy a ≤ alpha * fullEnergy :=
    restrictedVolumeEnergy_le_of_sixthMoment (measure_lt_top _ _) le_rfl MemLp.of_discrete
      Integrable.of_finite momentBound (by positivity) (by dsimp [fullEnergy]; positivity)
      nonnegative cubeBudget
  refine ⟨activeVolume, zeroVolume, physicalEnergy, tight, ?_, ?_⟩
  · have bound := certify 1 1 zero_le_one (by rw [activeVolume, unitCube, one_pow])
    rw [one_mul] at bound
    exact le_antisymm bound (by simp [energyAt, activeVolume, values, fullEnergy])
  · have bound := certify 0 0 le_rfl (by rw [zeroVolume]; simp)
    rw [zero_mul] at bound
    exact le_antisymm bound (by simp [energyAt, zeroVolume])

end Max.ComplementSixthMomentRegressions

/-- info: 'Max.ComplementSixthMomentRegressions.concentrated_complement_exact_grams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMomentRegressions.concentrated_complement_exact_grams

/-- info: 'Max.ComplementSixthMomentRegressions.small_mask_keeps_complement_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMomentRegressions.small_mask_keeps_complement_energy

/-- info: 'Max.ComplementSixthMomentRegressions.sixth_moment_unbounded_with_fixed_grams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMomentRegressions.sixth_moment_unbounded_with_fixed_grams

/-- info: 'Max.ComplementSixthMomentRegressions.disjoint_support_leverage_overestimates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMomentRegressions.disjoint_support_leverage_overestimates

/-- info: 'Max.ComplementSixthMomentRegressions.single_atom_cube_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMomentRegressions.single_atom_cube_threshold
