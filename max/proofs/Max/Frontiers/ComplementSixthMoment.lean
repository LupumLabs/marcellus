import Max.Frontiers.MaskedPairing

/-! A finite sixth-moment certificate for concentration in physical volume.
The comparison only needs integer powers of the volume and energy bounds. -/

namespace Max.ComplementSixthMoment

open MeasureTheory Matrix Max.MaskedPairing Max.MixedPairing
open scoped BigOperators ENNReal

set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The cubed integral of a nonnegative field is bounded by its third moment
times the square of any upper bound on the finite total measure. -/
theorem integral_cube_le_of_volume {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Ω → ℝ} {volumeUpper : ℝ} (nonnegative : ∀ᵐ p ∂μ, 0 ≤ x p)
    (integrable : Integrable x μ) (cubeIntegrable : Integrable (fun p => x p ^ 3) μ)
    (volumeBound : μ.real Set.univ ≤ volumeUpper) :
    (∫ p, x p ∂μ) ^ 3 ≤ volumeUpper ^ 2 * (∫ p, x p ^ 3 ∂μ) := by
  by_cases zeroVolume : volumeUpper = 0
  · have realZero : μ.real Set.univ = 0 :=
      le_antisymm (zeroVolume ▸ volumeBound) measureReal_nonneg
    have measureZero : μ = 0 :=
      Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp realZero)
    simp [measureZero]
  have positiveVolume : 0 < volumeUpper :=
    lt_of_le_of_ne (measureReal_nonneg.trans volumeBound) (Ne.symm zeroVolume)
  let total := ∫ p, x p ∂μ
  let t := total / volumeUpper
  have tNonnegative : 0 ≤ t := div_nonneg (integral_nonneg_of_ae nonnegative) positiveVolume.le
  have young : ∀ᵐ p ∂μ, 3 * t ^ 2 * x p ≤ x p ^ 3 + 2 * t ^ 3 := by
    filter_upwards [nonnegative] with p hp
    have factored := mul_nonneg (sq_nonneg (x p - t)) (by positivity : 0 ≤ x p + 2 * t)
    nlinarith only [factored]
  have integrated := integral_mono_ae (integrable.const_mul (3 * t ^ 2))
    (cubeIntegrable.add (integrable_const (2 * t ^ 3))) young
  simp only [Pi.add_apply] at integrated
  rw [integral_const_mul, integral_add cubeIntegrable (integrable_const (2 * t ^ 3)),
    integral_const, smul_eq_mul] at integrated
  have volumeScaled := integrated.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right volumeBound (by positivity : 0 ≤ 2 * t ^ 3)))
  have total_eq : total = volumeUpper * t := by
    dsimp only [t]
    rw [mul_comm, div_mul_cancel₀ _ positiveVolume.ne']
  change 3 * t ^ 2 * total ≤ _ at volumeScaled
  rw [total_eq] at volumeScaled
  have meanBound : volumeUpper * t ^ 3 ≤ ∫ p, x p ^ 3 ∂μ := by
    nlinarith only [volumeScaled]
  calc
    total ^ 3 = volumeUpper ^ 2 * (volumeUpper * t ^ 3) := by rw [total_eq]; ring
    _ ≤ volumeUpper ^ 2 * (∫ p, x p ^ 3 ∂μ) :=
      mul_le_mul_of_nonneg_left meanBound (sq_nonneg _)

/-- The cubic certificate compares an integral to a nonnegative target using
only a finite measure upper bound and a third-moment integral. -/
theorem integral_le_of_cube_check {μ : Measure Ω} [IsFiniteMeasure μ]
    {x : Ω → ℝ} {volumeUpper target : ℝ} (nonnegative : ∀ᵐ p ∂μ, 0 ≤ x p)
    (integrable : Integrable x μ) (cubeIntegrable : Integrable (fun p => x p ^ 3) μ)
    (volumeBound : μ.real Set.univ ≤ volumeUpper) (targetNonneg : 0 ≤ target)
    (cubeCheck : volumeUpper ^ 2 * (∫ p, x p ^ 3 ∂μ) ≤ target ^ 3) :
    (∫ p, x p ∂μ) ≤ target :=
  (pow_le_pow_iff_left₀ (integral_nonneg_of_ae nonnegative) targetNonneg
    (by decide : (3 : ℕ) ≠ 0)).mp
    ((integral_cube_le_of_volume nonnegative integrable cubeIntegrable volumeBound).trans cubeCheck)

variable {V : Type*} [NormedAddCommGroup V]

/-- A bound on the full physical sixth moment certifies the field energy
inside a cover with a verified finite measure upper bound. -/
theorem restrictedVolumeEnergy_le_of_sixthMoment {μ : Measure Ω} {cover : Set Ω}
    {w : Ω → V} {volumeUpper momentUpper energyUpper alpha : ℝ}
    (coverFinite : μ cover < ∞) (coverBound : μ.real cover ≤ volumeUpper)
    (wL2 : MemLp w 2 μ) (wL6 : Integrable (fun p => ‖w p‖ ^ 6) μ)
    (momentBound : (∫ p, ‖w p‖ ^ 6 ∂μ) ≤ momentUpper * energyUpper ^ 3)
    (momentNonneg : 0 ≤ momentUpper) (energyNonneg : 0 ≤ energyUpper)
    (alphaNonneg : 0 ≤ alpha) (cubeCheck : momentUpper * volumeUpper ^ 2 ≤ alpha ^ 3) :
    volumeEnergy (μ.restrict cover) w ≤ alpha * energyUpper := by
  haveI : IsFiniteMeasure (μ.restrict cover) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using coverFinite⟩
  have restrictedL2 := wL2.mono_measure (Measure.restrict_le_self (s := cover))
  have squareIntegrable := (memLp_two_iff_integrable_sq_norm restrictedL2.1).mp restrictedL2
  have cubeNorm (p : Ω) : (‖w p‖ ^ 2) ^ 3 = ‖w p‖ ^ 6 := by
    simp only [← pow_mul, Nat.reduceMul]
  have restrictedMoment : (∫ p, ‖w p‖ ^ 6 ∂(μ.restrict cover)) ≤
      momentUpper * energyUpper ^ 3 :=
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => by positivity) wL6).trans momentBound
  have cubicBudget : volumeUpper ^ 2 * (∫ p, ‖w p‖ ^ 6 ∂(μ.restrict cover)) ≤
      (alpha * energyUpper) ^ 3 := calc
    _ ≤ volumeUpper ^ 2 * (momentUpper * energyUpper ^ 3) :=
      mul_le_mul_of_nonneg_left restrictedMoment (sq_nonneg _)
    _ = (momentUpper * volumeUpper ^ 2) * energyUpper ^ 3 := by ring
    _ ≤ alpha ^ 3 * energyUpper ^ 3 :=
      mul_le_mul cubeCheck le_rfl (pow_nonneg energyNonneg _)
        ((mul_nonneg momentNonneg (sq_nonneg _)).trans cubeCheck)
    _ = _ := by rw [mul_pow]
  exact integral_le_of_cube_check
    (Filter.Eventually.of_forall fun p => sq_nonneg ‖w p‖) squareIntegrable
    (by simpa only [cubeNorm] using wL6.mono_measure Measure.restrict_le_self)
    (by simpa only [measureReal_restrict_apply_univ] using coverBound)
    (mul_nonneg alphaNonneg energyNonneg) (by simpa only [cubeNorm] using cubicBudget)

variable {J : Type*} [Fintype J]

/-- The sum of squared physical evaluations of the supplied modes. -/
noncomputable def leverage (basis : J → Ω → V) (p : Ω) : ℝ :=
  ∑ j, ‖basis j p‖ ^ 2

omit [MeasurableSpace Ω] in
theorem leverage_nonnegative (basis : J → Ω → V) (p : Ω) : 0 ≤ leverage basis p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace Ω] in
/-- The coefficient energy times the leverage bounds the squared physical
evaluation of one combination of the supplied modes. -/
theorem norm_sum_smul_sq_le_leverage [NormedSpace ℝ V]
    (basis : J → Ω → V) (coefficients : J → ℝ) (p : Ω) :
    ‖∑ j, coefficients j • basis j p‖ ^ 2 ≤
      leverage basis p * ∑ j, coefficients j ^ 2 := by
  have triangle : ‖∑ j, coefficients j • basis j p‖ ≤ ∑ j, |coefficients j| * ‖basis j p‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun j => coefficients j • basis j p)
  refine (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans ?_
  rw [mul_comm]
  simpa only [sq_abs, leverage] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |coefficients j|) (fun j => ‖basis j p‖)

/-- A reconstruction identity and a coefficient Gram comparison bind the
evaluation bound to the energy of the given physical coordinates. -/
theorem evaluation_le_leverage_of_pullback [NormedSpace ℝ V] {X : Type*} [Fintype X]
    {μ : Measure Ω} {basis : J → Ω → V} {w : Ω → V} {gram : Matrix X X ℝ}
    (decode : Matrix J X ℝ) (e : X → ℝ)
    (energyBound : EnergyLe (decodeᵀ * decode) gram)
    (reconstruction : ∀ᵐ p ∂μ, w p = ∑ j, (decode *ᵥ e) j • basis j p) :
    ∀ᵐ p ∂μ, ‖w p‖ ^ 2 ≤ leverage basis p * energy gram e := by
  have coefficientEnergy : energy (decodeᵀ * decode) e = ∑ j, (decode *ᵥ e) j ^ 2 := by
    simp only [energy, mixed]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, pow_two]
  have coefficientBound := energyBound e
  rw [coefficientEnergy] at coefficientBound
  filter_upwards [reconstruction] with p hp
  rw [hp]
  exact (norm_sum_smul_sq_le_leverage basis (decode *ᵥ e) p).trans
    (mul_le_mul_of_nonneg_left coefficientBound (leverage_nonnegative basis p))

/-- An integrated cube of the leverage certifies the full sixth moment.
Integrability of the actual moment follows from the same envelope. -/
theorem sixthMoment_le_of_leverage {μ : Measure Ω} {basis : J → Ω → V} {w : Ω → V}
    {energyUpper momentUpper : ℝ} (wMeas : AEStronglyMeasurable w μ)
    (leverageIntegrable : Integrable (fun p => leverage basis p ^ 3) μ)
    (evaluation : ∀ᵐ p ∂μ, ‖w p‖ ^ 2 ≤ leverage basis p * energyUpper)
    (energyNonneg : 0 ≤ energyUpper) (bound : (∫ p, leverage basis p ^ 3 ∂μ) ≤ momentUpper) :
    Integrable (fun p => ‖w p‖ ^ 6) μ ∧
      (∫ p, ‖w p‖ ^ 6 ∂μ) ≤ momentUpper * energyUpper ^ 3 := by
  have dominated : ∀ᵐ p ∂μ, ‖w p‖ ^ 6 ≤ leverage basis p ^ 3 * energyUpper ^ 3 := by
    filter_upwards [evaluation] with p hp
    simpa only [mul_pow, ← pow_mul, Nat.reduceMul] using
      pow_le_pow_left₀ (sq_nonneg ‖w p‖) hp 3
  have envelope := leverageIntegrable.mul_const (energyUpper ^ 3)
  have wIntegrable : Integrable (fun p => ‖w p‖ ^ 6) μ := by
    have wPowMeas : AEStronglyMeasurable (fun p => ‖w p‖ ^ 6) μ := wMeas.norm.pow 6
    apply envelope.mono' wPowMeas
    filter_upwards [dominated] with p hp
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine ⟨wIntegrable, ?_⟩
  calc
    _ ≤ ∫ p, leverage basis p ^ 3 * energyUpper ^ 3 ∂μ :=
      integral_mono_ae wIntegrable envelope dominated
    _ = (∫ p, leverage basis p ^ 3 ∂μ) * energyUpper ^ 3 := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (pow_nonneg energyNonneg _)

end Max.ComplementSixthMoment

/-- info: 'Max.ComplementSixthMoment.restrictedVolumeEnergy_le_of_sixthMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMoment.restrictedVolumeEnergy_le_of_sixthMoment

/-- info: 'Max.ComplementSixthMoment.evaluation_le_leverage_of_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMoment.evaluation_le_leverage_of_pullback

/-- info: 'Max.ComplementSixthMoment.sixthMoment_le_of_leverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMoment.sixthMoment_le_of_leverage
