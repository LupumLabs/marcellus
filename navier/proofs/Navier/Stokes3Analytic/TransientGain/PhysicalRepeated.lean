import Navier.Stokes3Analytic.TransientGain.PhysicalOnset
import Navier.Stokes3Analytic.Energy

/-! Orthogonal synthesis on the actual repeated-cell Fourier indices. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open Set

noncomputable section

/-- The `64 × 1 × 1` repetition of the reference torus. -/
def repeatedEquilibriumLengths : Lengths := ⟨![128, 3, 5], by intro j; fin_cases j <;> norm_num⟩

/-- The full Fourier index of `exp(i b ⋅ x)` times primitive row `l`. -/
def repeatedPlusMode : Mode ↪ Mode where
  toFun l := ![64 * l 0 + 1, l 1, l 2]
  inj' := by
    intro l m h
    funext j
    have hj := congrFun h j
    fin_cases j <;> simp at hj ⊢ <;> omega

/-- Index of the conjugate wave, with labels inherited from the positive fibre. -/
def repeatedMinusMode : Mode ↪ Mode where
  toFun l := -repeatedPlusMode l
  inj' := fun _ _ h => repeatedPlusMode.injective (neg_injective h)

theorem repeatedPlus_frequency (l : Mode) (j : Fin 3) :
    kappa repeatedEquilibriumLengths (repeatedPlusMode l) j = shiftedFrequency l j := by
  fin_cases j <;>
    simp [repeatedPlusMode, kappa_apply, repeatedEquilibriumLengths, shiftedFrequency, shiftedNormal] <;> ring

theorem repeatedMinus_frequency (l : Mode) (j : Fin 3) :
    kappa repeatedEquilibriumLengths (repeatedMinusMode l) j = -shiftedFrequency l j := by
  change kappa repeatedEquilibriumLengths (-repeatedPlusMode l) j = _
  rw [kappa_neg, PiLp.neg_apply, repeatedPlus_frequency]

theorem repeated_modes_disjoint (l m : Mode) : repeatedPlusMode l ≠ repeatedMinusMode m := by
  intro h
  have h₀ : 64 * l 0 + 1 = -(64 * m 0 + 1) := congrFun h 0
  omega

private theorem fourier_norm_sq (p : FourierL2) : ‖p‖ ^ 2 = ∑' l, ‖p l‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) p

private def extendCoefficients (e : Mode ↪ Mode) (p : FourierL2) : Coeff :=
  Function.extend e p 0

private theorem extendCoefficients_apply (e : Mode ↪ Mode) (p : FourierL2) (l : Mode) :
    extendCoefficients e p (e l) = p l := e.injective.extend_apply _ _ _

private theorem extendCoefficients_off (e : Mode ↪ Mode) (p : FourierL2) {l : Mode}
    (hl : l ∉ Set.range e) : extendCoefficients e p l = 0 :=
  Function.extend_apply' _ _ _ hl

private theorem extendCoefficients_sum (e : Mode ↪ Mode) (p : FourierL2) :
    HasSum (fun l => ‖extendCoefficients e p l‖ ^ 2) (‖p‖ ^ 2) := by
  refine (e.injective.hasSum_iff (fun l hl => by simp [extendCoefficients_off e p hl])).mp ?_
  change HasSum (fun l => ‖extendCoefficients e p (e l)‖ ^ 2) (‖p‖ ^ 2)
  simpa only [extendCoefficients_apply, fourier_norm_sq] using
    (summable_sq_of_memℓp_two p.property).hasSum

/-- Extension by zero from a reciprocal set into the repeated-domain Fourier space. -/
private def extendFourier (e : Mode ↪ Mode) : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toFun p := ⟨extendCoefficients e p, memℓp_two_of_summable_sq (extendCoefficients_sum e p).summable⟩
  map_add' p q := lp.ext (funext fun l => by
    change extendCoefficients e (p + q) l = extendCoefficients e p l + extendCoefficients e q l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      simp only [extendCoefficients_apply, lp.coeFn_add, Pi.add_apply]
    · simp [extendCoefficients_off _ _ hl])
  map_smul' c p := lp.ext (funext fun l => by
    change extendCoefficients e (c • p) l = c • extendCoefficients e p l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      simp only [extendCoefficients_apply, lp.coeFn_smul, Pi.smul_apply]
    · simp [extendCoefficients_off _ _ hl])
  norm_map' p := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp ?_
    rw [fourier_norm_sq]
    exact (extendCoefficients_sum e p).tsum_eq

/-- Isometric inclusion of the positive sector in the normalized repeated-cell space. -/
def repeatedPlus : PositiveFibre →ₗᵢ[ℂ] FourierL2 := (extendFourier repeatedPlusMode).comp positiveFourier

/-- Negative-sector inclusion with reflected labels. -/
def repeatedMinus : PositiveFibre →ₗᵢ[ℂ] FourierL2 := (extendFourier repeatedMinusMode).comp positiveFourier

theorem repeatedPlus_apply (w : PositiveFibre) (l : Mode) : repeatedPlus w (repeatedPlusMode l) = w.val l :=
  extendCoefficients_apply _ _ _

theorem repeatedMinus_apply (w : PositiveFibre) (l : Mode) : repeatedMinus w (repeatedMinusMode l) = w.val l :=
  extendCoefficients_apply _ _ _

theorem repeatedPlus_off (w : PositiveFibre) {l : Mode} (hl : l ∉ Set.range repeatedPlusMode) :
    repeatedPlus w l = 0 := extendCoefficients_off _ _ hl

theorem repeatedMinus_off (w : PositiveFibre) {l : Mode} (hl : l ∉ Set.range repeatedMinusMode) :
    repeatedMinus w l = 0 := extendCoefficients_off _ _ hl

theorem repeated_orthogonal (w v : PositiveFibre) : inner ℂ (repeatedPlus w) (repeatedMinus v) = 0 := by
  rw [lp.inner_eq_tsum]
  have hz (l : Mode) : inner ℂ (repeatedPlus w l) (repeatedMinus v l) = 0 := by
    by_cases hl : l ∈ Set.range repeatedPlusMode
    · obtain ⟨k, rfl⟩ := hl
      rw [repeatedMinus_off v (fun ⟨j, hj⟩ => repeated_modes_disjoint k j hj.symm), inner_zero_right]
    · rw [repeatedPlus_off w hl, inner_zero_left]
  simp only [hz, tsum_zero]

private def fourierConjAt (e : Mode ≃ Mode) (p : FourierL2) : FourierL2 :=
  ⟨fun l => Energy.conjVec (p (e l)), memℓp_two_of_summable_sq <| by
    simp only [Energy.norm_conjVec]
    exact e.summable_iff.mpr (summable_sq_of_memℓp_two p.property)⟩

private theorem fourierConjAt_apply (e : Mode ≃ Mode) (p : FourierL2) (l : Mode) (j : Fin 3) :
    fourierConjAt e p l j = starRingEnd ℂ (p (e l) j) := rfl

private theorem fourierConjAt_norm (e : Mode ≃ Mode) (p : FourierL2) : ‖fourierConjAt e p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp ?_
  rw [fourier_norm_sq, fourier_norm_sq]
  change (∑' l, ‖Energy.conjVec (p (e l))‖ ^ 2) = _
  simpa only [Energy.norm_conjVec] using e.tsum_eq (fun l => ‖p l‖ ^ 2)

private theorem fourierConjAt_inv (e : Mode ≃ Mode) (p : FourierL2) :
    fourierConjAt e.symm (fourierConjAt e p) = p := by
  refine lp.ext (funext fun l => ?_)
  ext j
  simp [fourierConjAt_apply]

/-- Componentwise conjugation with any equivalence of reciprocal labels. -/
private def fourierConjEquiv (e : Mode ≃ Mode) : FourierL2 ≃ₛₗᵢ[starRingEnd ℂ] FourierL2 where
  toFun := fourierConjAt e
  invFun := fourierConjAt e.symm
  left_inv := fourierConjAt_inv e
  right_inv p := fourierConjAt_inv e.symm p
  map_add' p q := by
    refine lp.ext (funext fun l => ?_)
    ext j
    simp only [fourierConjAt_apply, lp.coeFn_add, Pi.add_apply, PiLp.add_apply, map_add]
  map_smul' c p := by
    refine lp.ext (funext fun l => ?_)
    ext j
    simp only [fourierConjAt_apply, lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, map_mul]
  norm_map' := fourierConjAt_norm e

/-- Physical conjugation is coefficient conjugation combined with index reflection. -/
def repeatedConjugation : FourierL2 ≃ₛₗᵢ[starRingEnd ℂ] FourierL2 := fourierConjEquiv (Equiv.neg Mode)

theorem repeatedConjugation_involutive : Function.Involutive repeatedConjugation :=
  fourierConjAt_inv (Equiv.neg Mode)

theorem repeatedConjugation_apply (p : FourierL2) (l : Mode) (j : Fin 3) :
    repeatedConjugation p l j = starRingEnd ℂ (p (-l) j) := rfl

private def relabelledConjugation : FourierL2 ≃ₛₗᵢ[starRingEnd ℂ] FourierL2 := fourierConjEquiv (.refl Mode)

private theorem relabelledConjugation_mem (w : PositiveFibre) : InPositiveFibre (relabelledConjugation w.val) := by
  constructor
  · intro l hl
    ext j
    change starRingEnd ℂ (w.val l j) = 0
    simp [w.property.1 l hl]
  · intro l
    have h := congrArg (starRingEnd ℂ) (w.property.2 l)
    change (∑ j, (shiftedFrequency l j : ℂ) * starRingEnd ℂ (w.val l j)) = 0
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using h

/-- Conjugacy from the positive sector to the negative sector with reflected labels. -/
def sectorConjugation : PositiveFibre ≃ₛₗᵢ[starRingEnd ℂ] PositiveFibre where
  toFun w := ⟨relabelledConjugation w.val, relabelledConjugation_mem w⟩
  invFun w := ⟨relabelledConjugation w.val, relabelledConjugation_mem w⟩
  left_inv w := Subtype.ext (fourierConjAt_inv (.refl Mode) w.val)
  right_inv w := Subtype.ext (fourierConjAt_inv (.refl Mode) w.val)
  map_add' p q := Subtype.ext (relabelledConjugation.map_add p.val q.val)
  map_smul' c p := Subtype.ext (relabelledConjugation.map_smulₛₗ c p.val)
  norm_map' p := relabelledConjugation.norm_map p.val

theorem repeatedConjugation_exchange (w : PositiveFibre) :
    repeatedConjugation (repeatedPlus w) = repeatedMinus (sectorConjugation w) := by
  refine lp.ext (funext fun l => ?_)
  by_cases hl : l ∈ Set.range repeatedMinusMode
  · obtain ⟨m, rfl⟩ := hl
    ext j
    rw [repeatedConjugation_apply, repeatedMinus_apply]
    change starRingEnd ℂ (repeatedPlus w (- -repeatedPlusMode m) j) = starRingEnd ℂ (w.val m j)
    rw [neg_neg, repeatedPlus_apply]
  · have hn : -l ∉ Set.range repeatedPlusMode := by
      rintro ⟨m, hm⟩
      exact hl ⟨m, by change -repeatedPlusMode m = l; rw [hm, neg_neg]⟩
    rw [repeatedMinus_off _ hl]
    ext j
    simp [repeatedConjugation_apply, repeatedPlus_off _ hn]

/-- Volume-scaled Fourier coefficients of the real conjugate pair on the `(128,3,5)` torus. -/
def realRepeatedPerturbation (w : PositiveFibre) : FourierL2 :=
  physicalPair repeatedPlus repeatedMinus sectorConjugation w

theorem realRepeatedPerturbation_isReal (w : PositiveFibre) :
    IsReal (realRepeatedPerturbation w) := by
  have h := physicalPair_conj_fixed repeatedPlus repeatedMinus sectorConjugation
    repeatedConjugation repeatedConjugation_involutive repeatedConjugation_exchange w
  intro l j
  have hj := congrArg (fun p : FourierL2 => p (-l) j) h
  simpa only [repeatedConjugation_apply, neg_neg, realRepeatedPerturbation] using hj.symm

theorem realRepeatedPerturbation_norm_sq (w : PositiveFibre) :
    ‖realRepeatedPerturbation w‖ ^ 2 = 960 * ‖w‖ ^ 2 :=
  physicalPair_norm_sq repeatedPlus repeatedMinus sectorConjugation repeated_orthogonal w

theorem realRepeatedPerturbation_energyRatio (v w : PositiveFibre) :
    energyRatio (realRepeatedPerturbation v) (realRepeatedPerturbation w) = energyRatio v w :=
  physicalPair_energyRatio repeatedPlus repeatedMinus sectorConjugation repeated_orthogonal v w

/-- The actual real repeated-cell perturbation has its gain at the same time as the positive sector. -/
theorem physicalPairedOnset_of_form {z : SelectedEquilibrium} (flow : PositiveLinearizedSemigroup z)
    (hform : 0 < sparseForm z.amplitudes) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T,
      1 < energyRatio (flow.evolve t physicalWitness) physicalWitness ∧
      1 < energyRatio (realRepeatedPerturbation (flow.evolve t physicalWitness))
        (realRepeatedPerturbation physicalWitness) := by
  obtain ⟨t, ht, hg⟩ := physicalOnset_of_form flow hform hT
  exact ⟨t, ht, hg, (realRepeatedPerturbation_energyRatio _ _).symm ▸ hg⟩

end

end Navier.Stokes3Analytic.TransientGain
