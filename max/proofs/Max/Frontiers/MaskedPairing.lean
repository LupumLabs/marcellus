import Max.Frontiers.MixedPairing
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Bounds for signed physical multiplicity defects on a certified outer set. -/

namespace Max.MaskedPairing

open MeasureTheory
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]

/-- The squared physical volume norm, or the restricted energy when the measure is restricted. -/
noncomputable def volumeEnergy (μ : Measure Ω) (v : Ω → V) : ℝ :=
  ∫ x, ‖v x‖ ^ 2 ∂μ

/-- Graph energy for square-integrable physical values and curls, with the curl weighted by a fixed length. -/
noncomputable def graphEnergy (μ : Measure Ω) (ℓ : ℝ) (v curl : Ω → V) : ℝ :=
  volumeEnergy μ v + ℓ ^ 2 * volumeEnergy μ curl

theorem volumeEnergy_nonnegative (μ : Measure Ω) (v : Ω → V) : 0 ≤ volumeEnergy μ v :=
  integral_nonneg fun x => sq_nonneg ‖v x‖

theorem volumeEnergy_mono_measure {μ ν : Measure Ω} {v : Ω → V}
    (hν : ν ≤ μ) (hv : MemLp v 2 μ) : volumeEnergy ν v ≤ volumeEnergy μ v :=
  integral_mono_measure hν (Filter.Eventually.of_forall fun x => sq_nonneg ‖v x‖)
    ((memLp_two_iff_integrable_sq_norm hv.1).mp hv)

theorem volumeEnergy_le_graphEnergy (μ : Measure Ω) (ℓ : ℝ) (v curl : Ω → V) :
    volumeEnergy μ v ≤ graphEnergy μ ℓ v curl :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg ℓ) (volumeEnergy_nonnegative μ curl))

/-- A bounded squared physical evaluation gives a concentration bound with the actual mask volume. -/
theorem restrictedEnergy_le_measure_mul {μ : Measure Ω} {mask : Set Ω} {v : Ω → V} {density : ℝ}
    (finite : μ mask < ∞) (hv : MemLp v 2 μ)
    (bounded : ∀ᵐ x ∂μ.restrict mask, ‖v x‖ ^ 2 ≤ density) :
    volumeEnergy (μ.restrict mask) v ≤ μ.real mask * density := by
  haveI : IsFiniteMeasure (μ.restrict mask) := ⟨by simpa only [Measure.restrict_apply_univ] using finite⟩
  have integrable := (memLp_two_iff_integrable_sq_norm hv.1).mp hv
  calc
    _ ≤ ∫ _ in mask, density ∂μ :=
      integral_mono_ae (integrable.mono_measure Measure.restrict_le_self) (integrable_const _) bounded
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

private theorem restricted_le_capped {μ : Measure Ω} {mask : Set Ω} {v : Ω → V} {a full : ℝ}
    (hv : MemLp v 2 μ) (physical : volumeEnergy μ v ≤ full)
    (restricted : volumeEnergy (μ.restrict mask) v ≤ a * full) :
    volumeEnergy (μ.restrict mask) v ≤ min 1 a * full := by
  by_cases h : a ≤ 1
  · simpa only [min_eq_right h] using restricted
  · simp only [min_eq_left (le_of_not_ge h), one_mul]
    exact (volumeEnergy_mono_measure Measure.restrict_le_self hv).trans physical

variable [InnerProductSpace ℝ V]

/-- The signed defect action integrated on the certified outer mask. -/
noncomputable def masked (μ : Measure Ω) (mask : Set Ω) (m : Ω → ℝ) (j E : Ω → V) : ℝ :=
  ∫ x in mask, m x * ⟪j x, E x⟫_ℝ ∂μ

theorem masked_eq_integral {μ : Measure Ω} {mask : Set Ω} {m : Ω → ℝ} (j E : Ω → V)
    (supported : ∀ᵐ x ∂μ, x ∉ mask → m x = 0) :
    masked μ mask m j E = ∫ x, m x * ⟪j x, E x⟫_ℝ ∂μ := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [supported] with x hx outside
  rw [hx outside, zero_mul]

/-- The absolute defect is controlled by the two restricted volume norms and the
pointwise magnitude of the signed multiplicity. -/
theorem abs_masked_le {μ : Measure Ω} {mask : Set Ω} {m : Ω → ℝ} {j E : Ω → V} {m₀ : ℝ}
    (hj : MemLp j 2 (μ.restrict mask)) (hE : MemLp E 2 (μ.restrict mask))
    (hm : AEStronglyMeasurable m (μ.restrict mask)) (hm₀ : 0 ≤ m₀)
    (magnitude : ∀ᵐ x ∂μ.restrict mask, |m x| ≤ m₀) :
    |masked μ mask m j E| ≤
      m₀ * (Real.sqrt (volumeEnergy (μ.restrict mask) j) *
        Real.sqrt (volumeEnergy (μ.restrict mask) E)) := by
  have product : Integrable (fun x => ‖j x‖ * ‖E x‖) (μ.restrict mask) :=
    memLp_one_iff_integrable.mp (hE.norm.mul hj.norm)
  have envelope := product.const_mul m₀
  have pointwise : ∀ᵐ x ∂μ.restrict mask,
      |m x * ⟪j x, E x⟫_ℝ| ≤ m₀ * (‖j x‖ * ‖E x‖) := by
    filter_upwards [magnitude] with x hx
    rw [abs_mul]
    exact mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hm₀
  have weighted : Integrable (fun x => m x * ⟪j x, E x⟫_ℝ) (μ.restrict mask) :=
    envelope.mono' (hm.mul (hj.1.inner hE.1)) (by simpa only [Real.norm_eq_abs] using pointwise)
  have holder := integral_mul_norm_le_Lp_mul_Lq (f := j) (g := E) (μ := μ.restrict mask)
    Real.HolderConjugate.two_two
    (by simpa using hj) (by simpa using hE)
  calc
    |masked μ mask m j E| ≤ ∫ x in mask, |m x * ⟪j x, E x⟫_ℝ| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in mask, m₀ * (‖j x‖ * ‖E x‖) ∂μ := by
      apply integral_mono_ae _ envelope pointwise
      simpa only [Real.norm_eq_abs] using weighted.norm
    _ = m₀ * (∫ x in mask, ‖j x‖ * ‖E x‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hm₀
      simpa only [volumeEnergy, Real.sqrt_eq_rpow, Real.rpow_two] using holder

/-- Restriction caps each certified energy fraction at one. Either denominator can
dominate the volume energy, including the physical graph energy. -/
theorem masked_squared_le {μ : Measure Ω} {mask : Set Ω} {m : Ω → ℝ} {j E : Ω → V}
    {m₀ a b fullCurrent fullField : ℝ} (hj : MemLp j 2 μ) (hE : MemLp E 2 μ)
    (hm : AEStronglyMeasurable m (μ.restrict mask)) (hm₀ : 0 ≤ m₀)
    (magnitude : ∀ᵐ x ∂μ.restrict mask, |m x| ≤ m₀)
    (currentPhysical : volumeEnergy μ j ≤ fullCurrent)
    (fieldPhysical : volumeEnergy μ E ≤ fullField)
    (currentRestricted : volumeEnergy (μ.restrict mask) j ≤ a * fullCurrent)
    (fieldRestricted : volumeEnergy (μ.restrict mask) E ≤ b * fullField) :
    (masked μ mask m j E) ^ 2 ≤ m₀ ^ 2 * min 1 a * min 1 b * fullCurrent * fullField := by
  have currentNonneg := volumeEnergy_nonnegative (μ.restrict mask) j
  have fieldNonneg := volumeEnergy_nonnegative (μ.restrict mask) E
  have currentBound := restricted_le_capped hj currentPhysical currentRestricted
  have fieldBound := restricted_le_capped hE fieldPhysical fieldRestricted
  have maskedBound := abs_masked_le (hj.mono_measure Measure.restrict_le_self)
    (hE.mono_measure Measure.restrict_le_self) hm hm₀ magnitude
  have squared := pow_le_pow_left₀ (abs_nonneg _) maskedBound 2
  simp only [sq_abs, mul_pow, Real.sq_sqrt currentNonneg, Real.sq_sqrt fieldNonneg] at squared
  calc
    _ ≤ m₀ ^ 2 * (volumeEnergy (μ.restrict mask) j * volumeEnergy (μ.restrict mask) E) := squared
    _ ≤ m₀ ^ 2 * ((min 1 a * fullCurrent) * (min 1 b * fullField)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul currentBound fieldBound fieldNonneg (currentNonneg.trans currentBound))
        (sq_nonneg _)
    _ = _ := by ring

/-- A fixed current evaluation bound gives a square-root volume rate against every
field volume or graph test. `K` bounds the evaluation relative to the full current norm. -/
theorem masked_squared_le_bounded_current {μ : Measure Ω} {mask : Set Ω} {m : Ω → ℝ}
    {j E : Ω → V} {m₀ K fullCurrent fullField : ℝ}
    (hj : MemLp j 2 μ) (hE : MemLp E 2 μ) (finite : μ mask < ∞)
    (hm : AEStronglyMeasurable m (μ.restrict mask)) (hm₀ : 0 ≤ m₀)
    (magnitude : ∀ᵐ x ∂μ.restrict mask, |m x| ≤ m₀)
    (currentPhysical : volumeEnergy μ j ≤ fullCurrent)
    (fieldPhysical : volumeEnergy μ E ≤ fullField)
    (bounded : ∀ᵐ x ∂μ.restrict mask, ‖j x‖ ^ 2 ≤ K ^ 2 * fullCurrent) :
    (masked μ mask m j E) ^ 2 ≤
      m₀ ^ 2 * min 1 (K ^ 2 * μ.real mask) * fullCurrent * fullField := by
  have currentRestricted : volumeEnergy (μ.restrict mask) j ≤ (K ^ 2 * μ.real mask) * fullCurrent := by
    simpa only [mul_comm (K ^ 2) (μ.real mask), mul_assoc] using
      restrictedEnergy_le_measure_mul finite hj bounded
  have fieldRestricted : volumeEnergy (μ.restrict mask) E ≤ fullField :=
    (volumeEnergy_mono_measure Measure.restrict_le_self hE).trans fieldPhysical
  simpa only [min_self, mul_one] using
    masked_squared_le hj hE hm hm₀ magnitude currentPhysical fieldPhysical currentRestricted
      (show volumeEnergy (μ.restrict mask) E ≤ 1 * fullField by simpa using fieldRestricted)

open Matrix Max.MixedPairing

omit [InnerProductSpace ℝ V] in
/-- Bound the actual restricted energy above by an upper form, and compare it
with a scaled lower form for the full metric on the same coordinates. -/
theorem restrictedEnergy_le_of_gram {N : Type*} [Fintype N]
    {μ : Measure Ω} {mask : Set Ω} {a : ℝ} (reconstruct : (N → ℝ) → Ω → V)
    (upper lower full : Matrix N N ℝ) (nonnegative : 0 ≤ a)
    (physicalUpper : ∀ v, volumeEnergy (μ.restrict mask) (reconstruct v) ≤ energy upper v)
    (concentration : EnergyLe upper (a • lower)) (physicalLower : EnergyLe lower full) :
    ∀ v, volumeEnergy (μ.restrict mask) (reconstruct v) ≤ a * energy full v := by
  intro v
  calc
    _ ≤ energy upper v := physicalUpper v
    _ ≤ energy (a • lower) v := concentration v
    _ = a * energy lower v := by simp only [mixed, smul_mulVec, dotProduct_smul, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (physicalLower v) nonnegative

/-- Relate a restricted-energy certificate to the actual mixed matrix on the
admitted coordinates. The action identity binds the matrix to the physical integral. -/
theorem uniform_squared {I X : Type*} [Fintype I] [Fintype X]
    {μ : Measure Ω} {mask : Set Ω} {m : Ω → ℝ} {m₀ a b : ℝ}
    (current : (I → ℝ) → Ω → V) (field : (X → ℝ) → Ω → V)
    (matrix : Matrix I X ℝ) (currentGram : Matrix I I ℝ) (fieldGram : Matrix X X ℝ)
    (currentLp : ∀ i, MemLp (current i) 2 μ) (fieldLp : ∀ e, MemLp (field e) 2 μ)
    (hm : AEStronglyMeasurable m (μ.restrict mask)) (hm₀ : 0 ≤ m₀)
    (magnitude : ∀ᵐ x ∂μ.restrict mask, |m x| ≤ m₀)
    (action : ∀ i e, mixed matrix i e = masked μ mask m (current i) (field e))
    (currentPhysical : ∀ i, volumeEnergy μ (current i) ≤ energy currentGram i)
    (fieldPhysical : ∀ e, volumeEnergy μ (field e) ≤ energy fieldGram e)
    (currentRestricted : ∀ i, volumeEnergy (μ.restrict mask) (current i) ≤ a * energy currentGram i)
    (fieldRestricted : ∀ e, volumeEnergy (μ.restrict mask) (field e) ≤ b * energy fieldGram e) :
    UniformBound matrix currentGram fieldGram (m₀ ^ 2 * min 1 a * min 1 b) := by
  intro i e
  rw [action]
  exact masked_squared_le (currentLp i) (fieldLp e) hm hm₀ magnitude (currentPhysical i)
    (fieldPhysical e) (currentRestricted i) (fieldRestricted e)

end Max.MaskedPairing

/-- info: 'Max.MaskedPairing.masked_squared_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MaskedPairing.masked_squared_le

/-- info: 'Max.MaskedPairing.uniform_squared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.MaskedPairing.uniform_squared
