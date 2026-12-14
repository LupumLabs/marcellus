import Navier.Semantics.FreeSurfaceRiesz
import Mathlib.Algebra.QuadraticDiscriminant

/-! Physical point parameters and all-test vertical form estimates.

The point box is an independent numerical premise. Source decoding, horizontal
Fourier normalization and the rounded cell evolution are separate bridges.
-/

namespace Navier.Semantics.FreeSurfacePhysical

open MeasureTheory Set FreeSurfaceVertical

noncomputable section

structure Parameters where
  depth : ℝ
  density : ℝ
  viscosity : ℝ
  gravity : ℝ
  surfaceTension : ℝ

/-- Analytic carriers require positivity, independently of a native admission profile. -/
structure Positive (p : Parameters) : Prop where
  depth : 0 < p.depth
  density : 0 < p.density
  viscosity : 0 < p.viscosity
  gravity : 0 < p.gravity
  surfaceTension : 0 < p.surfaceTension

abbrev PositivePoint := {p : Parameters // Positive p}

def lower : ℝ := 199 / 200
def upper : ℝ := 201 / 200
def valueConstant : ℝ := 177 / 500

structure InBox (p : Parameters) : Prop where
  depth : p.depth ∈ Icc lower upper
  density : p.density ∈ Icc lower upper
  viscosity : p.viscosity ∈ Icc lower upper
  gravity : p.gravity ∈ Icc lower upper
  surfaceTension : p.surfaceTension ∈ Icc lower upper

/-- Field order is depth, density, viscosity, gravity, surface tension. -/
def parametersOfRatios (numerator denominator : Fin 5 → ℕ) : Parameters where
  depth := (numerator 0 : ℝ) / denominator 0
  density := (numerator 1 : ℝ) / denominator 1
  viscosity := (numerator 2 : ℝ) / denominator 2
  gravity := (numerator 3 : ℝ) / denominator 3
  surfaceTension := (numerator 4 : ℝ) / denominator 4

/-- Independent arithmetic premises for point-parameter denotation. -/
structure RatioBox (numerator denominator : Fin 5 → ℕ) : Prop where
  denominator_pos : ∀ i, 0 < denominator i
  lower : ∀ i, 199 * denominator i ≤ 200 * numerator i
  upper : ∀ i, 200 * numerator i ≤ 201 * denominator i

theorem parametersOfRatios_inBox {numerator denominator : Fin 5 → ℕ}
    (box : RatioBox numerator denominator) : InBox (parametersOfRatios numerator denominator) := by
  have ratio : ∀ i, (numerator i : ℝ) / denominator i ∈ Icc lower upper := by
    intro i
    have positive : (0 : ℝ) < denominator i := by exact_mod_cast box.denominator_pos i
    have lo : (199 : ℝ) * denominator i ≤ 200 * numerator i := by exact_mod_cast box.lower i
    have hi : (200 : ℝ) * numerator i ≤ 201 * denominator i := by exact_mod_cast box.upper i
    constructor
    · apply (le_div_iff₀ positive).2
      dsimp [lower]
      linarith
    · apply (div_le_iff₀ positive).2
      dsimp [upper]
      linarith
  exact ⟨ratio 0, ratio 1, ratio 2, ratio 3, ratio 4⟩

def kappa (p : Parameters) : ℝ := p.density * p.gravity + p.surfaceTension

def mass (p : Parameters) (w phi : Profile) : ℝ :=
  p.density * (p.depth * inner ℝ w.valueL2 phi.valueL2 +
    p.depth⁻¹ * inner ℝ w.slopeL2 phi.slopeL2)

def depthCurvature (h : ℝ) (phi : Profile) : L2 :=
  phi.secondL2 + h ^ 2 • phi.valueL2

def form (p : Parameters) (w phi : Profile) : ℝ :=
  (p.viscosity / p.depth) * inner ℝ ((2 : ℝ) • w.slopeL2) ((2 : ℝ) • phi.slopeL2) +
    (p.viscosity / p.depth ^ 3) * inner ℝ (depthCurvature p.depth w) (depthCurvature p.depth phi)

def energyNorm (p : Parameters) (phi : Profile) : ℝ := Real.sqrt (form p phi phi)

theorem depth_pos {p : Parameters} (box : InBox p) : 0 < p.depth := by
  have := box.depth.1
  norm_num [lower] at this ⊢
  linarith

theorem density_pos {p : Parameters} (box : InBox p) : 0 < p.density := by
  have := box.density.1
  norm_num [lower] at this ⊢
  linarith

theorem viscosity_pos {p : Parameters} (box : InBox p) : 0 < p.viscosity := by
  have := box.viscosity.1
  norm_num [lower] at this ⊢
  linarith

/-- The fixed native box is one admitted instance of the positive analytic model. -/
theorem InBox.positive {p : Parameters} (box : InBox p) : Positive p := by
  refine ⟨depth_pos box, density_pos box, viscosity_pos box, ?_, ?_⟩
  · have h := box.gravity.1
    norm_num [lower] at h
    linarith
  · have h := box.surfaceTension.1
    norm_num [lower] at h
    linarith

theorem kappa_bounds {p : Parameters} (box : InBox p) :
    lower ^ 2 + lower ≤ kappa p ∧ kappa p ≤ upper ^ 2 + upper := by
  have lo : lower * lower ≤ p.density * p.gravity :=
    mul_le_mul box.density.1 box.gravity.1 (by norm_num [lower]) (density_pos box).le
  have hi : p.density * p.gravity ≤ upper * upper :=
    mul_le_mul box.density.2 box.gravity.2 (le_trans (by norm_num [lower]) box.gravity.1)
      (by norm_num [upper])
  dsimp [kappa]
  constructor <;> nlinarith [box.surfaceTension.1, box.surfaceTension.2]

theorem valueL2_sq (phi : Profile) :
    ‖phi.valueL2‖ ^ 2 = ∫ y in (0 : ℝ)..1, phi.value y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (phi.value_memLp.toLp phi.value) (phi.value_memLp.toLp phi.value) = _
  rw [inner_toLp, unitIntegral_eq_interval]
  simp only [pow_two]

theorem slopeL2_sq (phi : Profile) :
    ‖phi.slopeL2‖ ^ 2 = ∫ y in (0 : ℝ)..1, phi.slope y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change inner ℝ (phi.slope_memLp.toLp phi.slope) (phi.slope_memLp.toLp phi.slope) = _
  rw [inner_toLp, unitIntegral_eq_interval]
  simp only [pow_two]

theorem nominal_energy_sq (phi : Profile) :
    phi.energyNorm ^ 2 = 4 * ‖phi.slopeL2‖ ^ 2 + ‖phi.secondL2 + phi.valueL2‖ ^ 2 := by
  change ‖phi.strain‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Profile.strain, Fin.sum_univ_two, norm_smul]
  ring

theorem slope_bound (phi : Profile) : ‖phi.slopeL2‖ ≤ phi.energyNorm / 2 := by
  have := nominal_energy_sq phi
  have positive : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
  nlinarith [norm_nonneg phi.slopeL2, sq_nonneg ‖phi.secondL2 + phi.valueL2‖]

theorem value_eq_integral (phi : Profile) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    phi.value y = ∫ x in (0 : ℝ)..y, phi.slope x := by
  have ac := phi.value_ac.mono (by
    rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hy.2)
  have balance := ac.integral_deriv_eq_sub
  rw [phi.bottom_value, sub_zero] at balance
  rw [← balance]
  apply intervalIntegral.integral_congr_ae_restrict
  have subset : uIoc (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le hy.1]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hy.2)
  have derivative : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) y),
      HasDerivAt phi.value (phi.slope x) x :=
    ae_mono (Measure.restrict_mono subset le_rfl) phi.value_derivative
  filter_upwards [derivative] with x hx
  exact hx.deriv

private theorem interval_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.mono (Icc_subset_Icc ha hb)

private theorem prefix_integral_sq (phi : Profile) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..y, phi.slope x) ^ 2 ≤
      y * (∫ x in (0 : ℝ)..y, phi.slope x ^ 2) := by
  have continuous : ContinuousOn phi.slope (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using phi.slope_ac.continuousOn
  have integrable : IntervalIntegrable phi.slope volume 0 y :=
    interval_integrable continuous le_rfl hy.1 hy.2
  have square_integrable : IntervalIntegrable (fun x => phi.slope x ^ 2) volume 0 y :=
    interval_integrable (continuous.pow 2) le_rfl hy.1 hy.2
  have polynomial : ∀ c : ℝ, 0 ≤
      y * (c * c) + (-2 * (∫ x in (0 : ℝ)..y, phi.slope x)) * c +
        (∫ x in (0 : ℝ)..y, phi.slope x ^ 2) := by
    intro c
    have nonnegative := intervalIntegral.integral_nonneg (μ := volume) hy.1
      (fun x _ => sq_nonneg (phi.slope x - c))
    have expand : (fun x => (phi.slope x - c) ^ 2) =
        fun x => phi.slope x ^ 2 - (2 * c) * phi.slope x + c ^ 2 := by funext x; ring
    rw [expand, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at nonnegative
    · simp only [sub_zero, smul_eq_mul] at nonnegative
      nlinarith
    · exact square_integrable
    · exact integrable.const_mul _
    · exact square_integrable.sub (integrable.const_mul _)
    · exact intervalIntegrable_const
  have discriminant := discrim_le_zero polynomial
  dsimp [discrim] at discriminant
  nlinarith

theorem value_pointwise_sq (phi : Profile) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    phi.value y ^ 2 ≤ y * ‖phi.slopeL2‖ ^ 2 := by
  rw [value_eq_integral phi hy, slopeL2_sq]
  have continuous : ContinuousOn (fun x => phi.slope x ^ 2) (Icc 0 1) := by
    have h : ContinuousOn phi.slope (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using phi.slope_ac.continuousOn
    exact h.pow 2
  have split := intervalIntegral.integral_add_adjacent_intervals
    (interval_integrable continuous le_rfl hy.1 hy.2)
    (interval_integrable continuous hy.1 hy.2 le_rfl)
  have tail := intervalIntegral.integral_nonneg (μ := volume) hy.2 (fun x _ => sq_nonneg (phi.slope x))
  have compare : (∫ x in (0 : ℝ)..y, phi.slope x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, phi.slope x ^ 2 := by linarith
  exact (prefix_integral_sq phi hy).trans (mul_le_mul_of_nonneg_left compare hy.1)

theorem value_poincare_sq (phi : Profile) : ‖phi.valueL2‖ ^ 2 ≤ ‖phi.slopeL2‖ ^ 2 / 2 := by
  rw [valueL2_sq]
  have integral_bound : (∫ y in (0 : ℝ)..1, phi.value y ^ 2) ≤
      ∫ y in (0 : ℝ)..1, y * ‖phi.slopeL2‖ ^ 2 := intervalIntegral.integral_mono_on zero_le_one
    (phi.value_ac.continuousOn.pow 2).intervalIntegrable
    ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    (fun y hy => value_pointwise_sq phi hy)
  rw [intervalIntegral.integral_mul_const, integral_id] at integral_bound
  norm_num at integral_bound
  linarith

theorem value_bound (phi : Profile) : ‖phi.valueL2‖ ≤ valueConstant * phi.energyNorm := by
  have first := value_poincare_sq phi
  have second := slope_bound phi
  have energy_positive : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
  have squared := nominal_energy_sq phi
  norm_num [valueConstant] at *
  nlinarith [norm_nonneg phi.valueL2, norm_nonneg phi.slopeL2,
    sq_nonneg ‖phi.secondL2 + phi.valueL2‖]

def depthError : ℝ := upper ^ 2 - 1
def weightFloor : ℝ := lower / upper ^ 3
def weightCeiling : ℝ := upper / lower ^ 3
def cMinus : ℝ := weightFloor * (1 - valueConstant * depthError) ^ 2
def dA : ℝ := (weightCeiling - 1) +
  weightCeiling * (2 * valueConstant * depthError + valueConstant ^ 2 * depthError ^ 2)

theorem cMinus_pos : 0 < cMinus := by
  norm_num [cMinus, weightFloor, lower, upper, valueConstant, depthError]

private theorem ratio_bounds {a b : ℝ} (ha : a ∈ Icc lower upper)
    (hb : b ∈ Icc (lower ^ 3) (upper ^ 3)) :
    weightFloor ≤ a / b ∧ a / b ≤ weightCeiling := by
  have bpos : 0 < b := lt_of_lt_of_le (by norm_num [lower]) hb.1
  constructor
  · apply (div_le_div_iff₀ (by norm_num [upper]) bpos).2
    exact (mul_le_mul_of_nonneg_left hb.2 (by norm_num [lower])).trans
      (mul_le_mul_of_nonneg_right ha.1 (by norm_num [upper]))
  · apply (div_le_div_iff₀ bpos (by norm_num [lower])).2
    exact (mul_le_mul_of_nonneg_right ha.2 (by norm_num [lower])).trans
      (mul_le_mul_of_nonneg_left hb.1 (by norm_num [upper]))

theorem weights_bounds {p : Parameters} (box : InBox p) :
    weightFloor ≤ p.viscosity / p.depth ∧ p.viscosity / p.depth ≤ weightCeiling ∧
      weightFloor ≤ p.viscosity / p.depth ^ 3 ∧
        p.viscosity / p.depth ^ 3 ≤ weightCeiling := by
  have depthWide : p.depth ∈ Icc (lower ^ 3) (upper ^ 3) := by
    have lo := box.depth.1
    have hi := box.depth.2
    norm_num [lower, upper] at *
    constructor <;> linarith
  have cube : p.depth ^ 3 ∈ Icc (lower ^ 3) (upper ^ 3) := by
    constructor
    · gcongr
      · norm_num [lower]
      · exact box.depth.1
    · gcongr
      · exact (depth_pos box).le
      · exact box.depth.2
  exact ⟨(ratio_bounds box.viscosity depthWide).1,
    (ratio_bounds box.viscosity depthWide).2, ratio_bounds box.viscosity cube⟩

theorem depth_error_bound {p : Parameters} (box : InBox p) :
    |p.depth ^ 2 - 1| ≤ depthError := by
  have lo : lower ^ 2 ≤ p.depth ^ 2 := by
    gcongr
    · norm_num [lower]
    · exact box.depth.1
  have hi : p.depth ^ 2 ≤ upper ^ 2 := by
    gcongr
    · exact (depth_pos box).le
    · exact box.depth.2
  rw [abs_le]
  dsimp [depthError]
  constructor
  · norm_num [lower, upper] at *
    linarith
  · linarith

def correction (h : ℝ) (phi : Profile) : L2 := (h ^ 2 - 1) • phi.valueL2

theorem depthCurvature_eq (h : ℝ) (phi : Profile) :
    depthCurvature h phi = phi.secondL2 + phi.valueL2 + correction h phi := by
  unfold depthCurvature correction
  module

theorem correction_bound {p : Parameters} (box : InBox p) (phi : Profile) :
    ‖correction p.depth phi‖ ≤ (valueConstant * depthError) * phi.energyNorm := by
  rw [correction, norm_smul, Real.norm_eq_abs]
  calc
    |p.depth ^ 2 - 1| * ‖phi.valueL2‖ ≤ depthError * (valueConstant * phi.energyNorm) :=
      mul_le_mul (depth_error_bound box) (value_bound phi) (norm_nonneg _)
        (by norm_num [depthError, upper])
    _ = _ := by ring

def depthStrain (h : ℝ) (phi : Profile) : PiLp 2 (fun _ : Fin 2 => L2) :=
  WithLp.toLp 2 ![(2 : ℝ) • phi.slopeL2, depthCurvature h phi]

private def strainCorrection (h : ℝ) (phi : Profile) : PiLp 2 (fun _ : Fin 2 => L2) :=
  WithLp.toLp 2 ![0, correction h phi]

private theorem depthStrain_eq (h : ℝ) (phi : Profile) :
    depthStrain h phi = phi.strain + strainCorrection h phi := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [depthStrain, Profile.strain, strainCorrection]
  · simpa [depthStrain, Profile.strain, strainCorrection, PiLp.add_apply]
      using depthCurvature_eq h phi

private theorem strainCorrection_norm (h : ℝ) (phi : Profile) :
    ‖strainCorrection h phi‖ = ‖correction h phi‖ := by
  have square : ‖strainCorrection h phi‖ ^ 2 = ‖correction h phi‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [strainCorrection, Fin.sum_univ_two]
  nlinarith [norm_nonneg (strainCorrection h phi), norm_nonneg (correction h phi)]

theorem depthStrain_lower {p : Parameters} (box : InBox p) (phi : Profile) :
    (1 - valueConstant * depthError) * phi.energyNorm ≤ ‖depthStrain p.depth phi‖ := by
  have triangle : phi.energyNorm ≤ ‖depthStrain p.depth phi‖ + ‖strainCorrection p.depth phi‖ := by
    calc
      phi.energyNorm = ‖depthStrain p.depth phi - strainCorrection p.depth phi‖ := by
        rw [depthStrain_eq, add_sub_cancel_right]
        rfl
      _ ≤ _ := norm_sub_le _ _
  rw [strainCorrection_norm] at triangle
  linarith [correction_bound box phi]

theorem physical_form_self (p : Parameters) (phi : Profile) :
    form p phi phi = (p.viscosity / p.depth) * ‖(2 : ℝ) • phi.slopeL2‖ ^ 2 +
      (p.viscosity / p.depth ^ 3) * ‖depthCurvature p.depth phi‖ ^ 2 := by
  unfold form
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem form_nonneg {p : Parameters} (box : InBox p) (phi : Profile) : 0 ≤ form p phi phi := by
  rw [physical_form_self]
  have h := depth_pos box
  have m := viscosity_pos box
  positivity

theorem form_coercive {p : Parameters} (box : InBox p) (phi : Profile) :
    cMinus * phi.energyNorm ^ 2 ≤ form p phi phi := by
  have w := weights_bounds box
  have floor_pos : 0 ≤ weightFloor := by norm_num [weightFloor, lower, upper]
  have factor_pos : 0 ≤ 1 - valueConstant * depthError := by
    norm_num [valueConstant, depthError, upper]
  have nominal_pos : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
  have lower := depthStrain_lower box phi
  have lowerSq : ((1 - valueConstant * depthError) * phi.energyNorm) ^ 2 ≤
      ‖depthStrain p.depth phi‖ ^ 2 := by
    nlinarith [norm_nonneg (depthStrain p.depth phi), mul_nonneg factor_pos nominal_pos]
  have strainSq : ‖depthStrain p.depth phi‖ ^ 2 =
      ‖(2 : ℝ) • phi.slopeL2‖ ^ 2 + ‖depthCurvature p.depth phi‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [depthStrain, Fin.sum_univ_two]
  have first := mul_le_mul_of_nonneg_right w.1 (sq_nonneg ‖(2 : ℝ) • phi.slopeL2‖)
  have second := mul_le_mul_of_nonneg_right w.2.2.1 (sq_nonneg ‖depthCurvature p.depth phi‖)
  have scaled := mul_le_mul_of_nonneg_left lowerSq floor_pos
  rw [strainSq] at scaled
  rw [physical_form_self]
  dsimp [cMinus]
  nlinarith

theorem physical_energy_sq {p : Parameters} (box : InBox p) (phi : Profile) :
    energyNorm p phi ^ 2 = form p phi phi := Real.sq_sqrt (form_nonneg box phi)

theorem nominal_transport {p : Parameters} (box : InBox p) (phi : Profile) :
    phi.energyNorm ≤ energyNorm p phi / Real.sqrt cMinus := by
  have sqrt_pos : 0 < Real.sqrt cMinus := Real.sqrt_pos.2 cMinus_pos
  apply (le_div_iff₀ sqrt_pos).2
  have comparison := Real.sqrt_le_sqrt (form_coercive box phi)
  rw [Real.sqrt_mul cMinus_pos.le, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (show 0 ≤ phi.energyNorm from norm_nonneg phi.strain)] at comparison
  simpa only [energyNorm, mul_comm] using comparison

/-- All-test nominal bounds transfer to the actual physical form norm. -/
theorem transport_functional {p : Parameters} (box : InBox p)
    (functional : Profile → ℝ) {C : ℝ} (nonnegative : 0 ≤ C)
    (bound : ∀ phi, |functional phi| ≤ C * phi.energyNorm) :
    ∀ phi, |functional phi| ≤ (C / Real.sqrt cMinus) * energyNorm p phi := by
  intro phi
  calc
    |functional phi| ≤ C * phi.energyNorm := bound phi
    _ ≤ C * (energyNorm p phi / Real.sqrt cMinus) :=
      mul_le_mul_of_nonneg_left (nominal_transport box phi) nonnegative
    _ = _ := by ring

theorem mass_integral (p : Parameters) (w phi : Profile) :
    mass p w phi = p.density *
      (p.depth * (∫ y in (0 : ℝ)..1, w.value y * phi.value y) +
        p.depth⁻¹ * (∫ y in (0 : ℝ)..1, w.slope y * phi.slope y)) := by
  unfold mass Profile.valueL2 Profile.slopeL2
  rw [inner_toLp, inner_toLp, unitIntegral_eq_interval, unitIntegral_eq_interval]

private theorem depthCurvature_toLp (h : ℝ) (phi : Profile) :
    depthCurvature h phi =
      (phi.second_memLp.add (phi.value_memLp.const_smul (h ^ 2))).toLp
        (phi.second + h ^ 2 • phi.value) := rfl

theorem form_integral (p : Parameters) (w phi : Profile) :
    form p w phi = p.viscosity *
      (4 * p.depth⁻¹ * (∫ y in (0 : ℝ)..1, w.slope y * phi.slope y) +
        (p.depth ^ 3)⁻¹ * (∫ y in (0 : ℝ)..1,
          (w.second y + p.depth ^ 2 * w.value y) *
            (phi.second y + p.depth ^ 2 * phi.value y))) := by
  unfold form
  rw [real_inner_smul_left, real_inner_smul_right]
  unfold Profile.slopeL2
  rw [inner_toLp, unitIntegral_eq_interval,
    depthCurvature_toLp, depthCurvature_toLp, inner_toLp, unitIntegral_eq_interval]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem nominal_form (w phi : Profile) :
    w.form phi = inner ℝ ((2 : ℝ) • w.slopeL2) ((2 : ℝ) • phi.slopeL2) +
      inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2) := by
  simp [Profile.form, Profile.strain, PiLp.inner_apply, Fin.sum_univ_two]

theorem secondStrain_bound (phi : Profile) :
    ‖phi.secondL2 + phi.valueL2‖ ≤ phi.energyNorm := by
  have := nominal_energy_sq phi
  have positive : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
  nlinarith [sq_nonneg ‖phi.slopeL2‖, norm_nonneg (phi.secondL2 + phi.valueL2),
    positive]

private theorem strain_products (w phi : Profile) :
    ‖(2 : ℝ) • w.slopeL2‖ * ‖(2 : ℝ) • phi.slopeL2‖ +
      ‖w.secondL2 + w.valueL2‖ * ‖phi.secondL2 + phi.valueL2‖ ≤
        w.energyNorm * phi.energyNorm := by
  let nw : PiLp 2 (fun _ : Fin 2 => ℝ) :=
    WithLp.toLp 2 ![‖(2 : ℝ) • w.slopeL2‖, ‖w.secondL2 + w.valueL2‖]
  let nf : PiLp 2 (fun _ : Fin 2 => ℝ) :=
    WithLp.toLp 2 ![‖(2 : ℝ) • phi.slopeL2‖, ‖phi.secondL2 + phi.valueL2‖]
  have nw_sq : ‖nw‖ ^ 2 = w.energyNorm ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change _ = ‖w.strain‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    simp [nw, Profile.strain, Fin.sum_univ_two, Real.norm_eq_abs]
  have nf_sq : ‖nf‖ ^ 2 = phi.energyNorm ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change _ = ‖phi.strain‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]
    simp [nf, Profile.strain, Fin.sum_univ_two, Real.norm_eq_abs]
  have nw_eq : ‖nw‖ = w.energyNorm := by
    have positive : 0 ≤ w.energyNorm := norm_nonneg w.strain
    nlinarith [norm_nonneg nw]
  have nf_eq : ‖nf‖ = phi.energyNorm := by
    have positive : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
    nlinarith [norm_nonneg nf]
  have bound := real_inner_le_norm nw nf
  rw [nw_eq, nf_eq] at bound
  simpa [nw, nf, PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using bound

private theorem abs_inner (w phi : L2) : |inner ℝ w phi| ≤ ‖w‖ * ‖phi‖ := by
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) w phi

private theorem weight_error {a : ℝ}
    (ha : weightFloor ≤ a ∧ a ≤ weightCeiling) :
    |a - 1| ≤ weightCeiling - 1 := by
  have balance : 1 - weightFloor ≤ weightCeiling - 1 := by
    norm_num [weightFloor, weightCeiling, lower, upper]
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2]

private theorem diagonal_perturbation {p : Parameters} (box : InBox p) (w phi : Profile) :
    |(p.viscosity / p.depth - 1) *
          inner ℝ ((2 : ℝ) • w.slopeL2) ((2 : ℝ) • phi.slopeL2) +
        (p.viscosity / p.depth ^ 3 - 1) *
          inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2)| ≤
      (weightCeiling - 1) * w.energyNorm * phi.energyNorm := by
  have weights := weights_bounds box
  have first := weight_error ⟨weights.1, weights.2.1⟩
  have second := weight_error ⟨weights.2.2.1, weights.2.2.2⟩
  have positive : 0 ≤ weightCeiling - 1 := by norm_num [weightCeiling, lower, upper]
  calc
    _ ≤ |p.viscosity / p.depth - 1| *
          |inner ℝ ((2 : ℝ) • w.slopeL2) ((2 : ℝ) • phi.slopeL2)| +
        |p.viscosity / p.depth ^ 3 - 1| *
          |inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2)| := by
      have bound := abs_add_le
        ((p.viscosity / p.depth - 1) *
          inner ℝ ((2 : ℝ) • w.slopeL2) ((2 : ℝ) • phi.slopeL2))
        ((p.viscosity / p.depth ^ 3 - 1) *
          inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2))
      rw [abs_mul, abs_mul] at bound
      exact bound
    _ ≤ (weightCeiling - 1) *
          (‖(2 : ℝ) • w.slopeL2‖ * ‖(2 : ℝ) • phi.slopeL2‖) +
        (weightCeiling - 1) *
          (‖w.secondL2 + w.valueL2‖ * ‖phi.secondL2 + phi.valueL2‖) := by
      exact add_le_add
        (mul_le_mul first (abs_inner _ _) (abs_nonneg _) positive)
        (mul_le_mul second (abs_inner _ _) (abs_nonneg _) positive)
    _ = (weightCeiling - 1) *
        (‖(2 : ℝ) • w.slopeL2‖ * ‖(2 : ℝ) • phi.slopeL2‖ +
          ‖w.secondL2 + w.valueL2‖ * ‖phi.secondL2 + phi.valueL2‖) := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (strain_products w phi) positive]

private theorem curvature_perturbation {p : Parameters} (box : InBox p) (w phi : Profile) :
    |inner ℝ (depthCurvature p.depth w) (depthCurvature p.depth phi) -
      inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2)| ≤
        (2 * valueConstant * depthError + valueConstant ^ 2 * depthError ^ 2) *
          w.energyNorm * phi.energyNorm := by
  have expansion : inner ℝ (depthCurvature p.depth w) (depthCurvature p.depth phi) -
      inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2) =
      inner ℝ (correction p.depth w) (phi.secondL2 + phi.valueL2) +
        inner ℝ (w.secondL2 + w.valueL2) (correction p.depth phi) +
          inner ℝ (correction p.depth w) (correction p.depth phi) := by
    simp only [depthCurvature_eq, inner_add_left, inner_add_right]
    ring
  have cpos : 0 ≤ valueConstant * depthError := by
    norm_num [valueConstant, depthError, upper]
  have wpos : 0 ≤ w.energyNorm := norm_nonneg w.strain
  have fpos : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
  rw [expansion]
  calc
    _ ≤ |inner ℝ (correction p.depth w) (phi.secondL2 + phi.valueL2)| +
        |inner ℝ (w.secondL2 + w.valueL2) (correction p.depth phi)| +
          |inner ℝ (correction p.depth w) (correction p.depth phi)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ‖correction p.depth w‖ * ‖phi.secondL2 + phi.valueL2‖ +
        ‖w.secondL2 + w.valueL2‖ * ‖correction p.depth phi‖ +
          ‖correction p.depth w‖ * ‖correction p.depth phi‖ := by
      exact add_le_add (add_le_add (abs_inner _ _) (abs_inner _ _)) (abs_inner _ _)
    _ ≤ ((valueConstant * depthError) * w.energyNorm) * phi.energyNorm +
        w.energyNorm * ((valueConstant * depthError) * phi.energyNorm) +
          ((valueConstant * depthError) * w.energyNorm) *
            ((valueConstant * depthError) * phi.energyNorm) := by
      exact add_le_add
        (add_le_add
          (mul_le_mul (correction_bound box w) (secondStrain_bound phi)
            (norm_nonneg _) (mul_nonneg cpos wpos))
          (mul_le_mul (secondStrain_bound w) (correction_bound box phi)
            (norm_nonneg _) wpos))
        (mul_le_mul (correction_bound box w) (correction_bound box phi)
          (norm_nonneg _) (mul_nonneg cpos wpos))
    _ = _ := by ring

theorem form_perturbation {p : Parameters} (box : InBox p) (w phi : Profile) :
    |form p w phi - w.form phi| ≤ dA * w.energyNorm * phi.energyNorm := by
  have weights := weights_bounds box
  have weight_positive : 0 ≤ p.viscosity / p.depth ^ 3 := by
    have := depth_pos box
    have := viscosity_pos box
    positivity
  have expansion : form p w phi - w.form phi =
      ((p.viscosity / p.depth - 1) *
          inner ℝ ((2 : ℝ) • w.slopeL2) ((2 : ℝ) • phi.slopeL2) +
        (p.viscosity / p.depth ^ 3 - 1) *
          inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2)) +
      (p.viscosity / p.depth ^ 3) *
        (inner ℝ (depthCurvature p.depth w) (depthCurvature p.depth phi) -
          inner ℝ (w.secondL2 + w.valueL2) (phi.secondL2 + phi.valueL2)) := by
    rw [nominal_form]
    unfold form
    ring
  rw [expansion]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (weightCeiling - 1) * w.energyNorm * phi.energyNorm +
        weightCeiling *
          ((2 * valueConstant * depthError + valueConstant ^ 2 * depthError ^ 2) *
            w.energyNorm * phi.energyNorm) := by
      apply add_le_add (diagonal_perturbation box w phi)
      rw [abs_mul, abs_of_nonneg weight_positive]
      exact mul_le_mul weights.2.2.2 (curvature_perturbation box w phi) (abs_nonneg _)
        (by norm_num [weightCeiling, lower, upper])
    _ = _ := by unfold dA; ring

def inertiaNominalCap (w : Profile) : ℝ :=
  upper * (upper * valueConstant * ‖w.valueL2‖ + (1 / (2 * lower)) * ‖w.slopeL2‖)

theorem inertiaNominalCap_nonneg (w : Profile) : 0 ≤ inertiaNominalCap w := by
  unfold inertiaNominalCap
  have : 0 ≤ upper := by norm_num [upper]
  have : 0 ≤ lower := by norm_num [lower]
  have : 0 ≤ valueConstant := by norm_num [valueConstant]
  positivity

theorem mass_bound_nominal {p : Parameters} (box : InBox p) (w phi : Profile) :
    |mass p w phi| ≤ inertiaNominalCap w * phi.energyNorm := by
  have hpos := depth_pos box
  have rpos := density_pos box
  have lpos : 0 < lower := by norm_num [lower]
  have upos : 0 ≤ upper := by norm_num [upper]
  have cpos : 0 ≤ valueConstant := by norm_num [valueConstant]
  have fpos : 0 ≤ phi.energyNorm := norm_nonneg phi.strain
  have inverse : p.depth⁻¹ ≤ lower⁻¹ := inv_le_inv₀ hpos lpos |>.2 box.depth.1
  unfold mass
  rw [abs_mul, abs_of_pos rpos]
  calc
    _ ≤ p.density * (p.depth * |inner ℝ w.valueL2 phi.valueL2| +
        p.depth⁻¹ * |inner ℝ w.slopeL2 phi.slopeL2|) := by
      apply mul_le_mul_of_nonneg_left _ rpos.le
      have bound := abs_add_le
        (p.depth * inner ℝ w.valueL2 phi.valueL2)
        (p.depth⁻¹ * inner ℝ w.slopeL2 phi.slopeL2)
      rwa [abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (inv_pos.2 hpos)] at bound
    _ ≤ upper * (upper * (‖w.valueL2‖ * (valueConstant * phi.energyNorm)) +
        lower⁻¹ * (‖w.slopeL2‖ * (phi.energyNorm / 2))) := by
      apply mul_le_mul box.density.2 _ (by positivity) upos
      apply add_le_add
      · apply mul_le_mul box.depth.2 _ (abs_nonneg _) upos
        exact (abs_inner _ _).trans
          (mul_le_mul_of_nonneg_left (value_bound phi) (norm_nonneg _))
      · apply mul_le_mul inverse _ (abs_nonneg _) (inv_nonneg.2 lpos.le)
        exact (abs_inner _ _).trans
          (mul_le_mul_of_nonneg_left (slope_bound phi) (norm_nonneg _))
    _ = _ := by unfold inertiaNominalCap; ring

theorem mass_bound {p : Parameters} (box : InBox p) (w : Profile) :
    ∀ phi, |mass p w phi| ≤
      (inertiaNominalCap w / Real.sqrt cMinus) * energyNorm p phi :=
  transport_functional box (mass p w) (inertiaNominalCap_nonneg w) (mass_bound_nominal box w)

open FreeSurfacePolynomial

def valueSquare (words : Words) : ℚ := moment (storedPolynomial words ^ 2)
def slopeSquare (words : Words) : ℚ := moment ((storedPolynomial words).derivative ^ 2)

theorem profile_valueSquare (words : Words) :
    ‖(profile words).valueL2‖ ^ 2 = (valueSquare words : ℝ) := by
  rw [valueL2_sq]
  change (∫ y in (0 : ℝ)..1, value words y ^ 2) = _
  convert integral_eval (storedPolynomial words ^ 2) using 1 <;>
    simp [value, realPolynomial, valueSquare]

theorem profile_slopeSquare (words : Words) :
    ‖(profile words).slopeL2‖ ^ 2 = (slopeSquare words : ℝ) := by
  rw [slopeL2_sq]
  change (∫ y in (0 : ℝ)..1, slope words y ^ 2) = _
  convert integral_eval ((storedPolynomial words).derivative ^ 2) using 1 <;>
    simp [FreeSurfacePolynomial.slope, realPolynomial, slopeSquare, Polynomial.derivative_map]

theorem profile_energySquare (words : Words) :
    (profile words).energyNorm ^ 2 = (formSquare words : ℝ) := by
  rw [← Profile.form_self, profile_formSquare]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cubic_moments :
    valueSquare cubicWords = 30899858037045757901166334649 / 8318957063997755447322114785280 ∧
    slopeSquare cubicWords = 19837808634947856713189928917 / 1188422437713965063903159255040 ∧
    formSquare cubicWords = 333291251643835110277773693039 / 2772985687999251815774038261760 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [valueSquare, slopeSquare, formSquare, storedPolynomial, cubicWords, Fin.sum_univ_succ]
  all_goals rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  all_goals norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem quintic_moments :
    valueSquare quinticWords = 1028257125219490031533055062457 / 274525583111925929761629787914240 ∧
    slopeSquare quinticWords = 25911676537787491002197878859 / 1559804449499579146372896522240 ∧
    formSquare quinticWords = 33022911835502584691695165501117 / 274525583111925929761629787914240 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [valueSquare, slopeSquare, formSquare, storedPolynomial, quinticWords, Fin.sum_univ_succ]
  all_goals rw [moment, Polynomial.sum_over_range' _ (by simp) 11 (by compute_degree!)]
  all_goals norm_num [Finset.sum_range_succ, pow_two, mul_add, add_mul,
    Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial]

theorem dA_nonneg : 0 ≤ dA := by
  norm_num [dA, weightCeiling, depthError, valueConstant, lower, upper]

theorem static_bound {p : Parameters} (box : InBox p) (w : Profile)
    {C : ℝ} (nonnegative : 0 ≤ C)
    (nominal : ∀ phi, |phi.top - w.form phi| ≤ C * phi.energyNorm) :
    ∀ phi, |phi.top - form p w phi| ≤
      ((C + dA * w.energyNorm) / Real.sqrt cMinus) * energyNorm p phi := by
  apply transport_functional box (fun phi => phi.top - form p w phi)
    (add_nonneg nonnegative (mul_nonneg dA_nonneg (norm_nonneg w.strain)))
  intro phi
  calc
    |phi.top - form p w phi| =
        |(phi.top - w.form phi) - (form p w phi - w.form phi)| := by congr 1; ring
    _ ≤ |phi.top - w.form phi| + |form p w phi - w.form phi| := abs_sub _ _
    _ ≤ C * phi.energyNorm + dA * w.energyNorm * phi.energyNorm :=
      add_le_add (nominal phi) (form_perturbation box w phi)
    _ = _ := by simp only [Profile.energyNorm]; ring

def sqrtCoercivityFloor : ℝ := 277688728761011 / 2 ^ 48
def cubicValueCap : ℝ := 17154718367190 / 2 ^ 48
def cubicSlopeCap : ℝ := 36366475986315 / 2 ^ 48
def cubicEnergyCap : ℝ := 97583846971842 / 2 ^ 48
def quinticValueCap : ℝ := 17226587099413 / 2 ^ 48
def quinticSlopeCap : ℝ := 36278763065166 / 2 ^ 48
def quinticEnergyCap : ℝ := 97623879692153 / 2 ^ 48

def cubicPhysicalStaticCap : ℝ := 5551942109336 / 2 ^ 48
def quinticPhysicalStaticCap : ℝ := 2739184879237 / 2 ^ 48
def cubicPhysicalInertiaCap : ℝ := 24833683095620 / 2 ^ 48
def quinticPhysicalInertiaCap : ℝ := 24814828831877 / 2 ^ 48

theorem sqrtCoercivityFloor_pos : 0 < sqrtCoercivityFloor := by
  norm_num [sqrtCoercivityFloor]

theorem sqrtCoercivityFloor_le : sqrtCoercivityFloor ≤ Real.sqrt cMinus := by
  apply (Real.le_sqrt (by norm_num [sqrtCoercivityFloor]) cMinus_pos.le).2
  norm_num [sqrtCoercivityFloor, cMinus, weightFloor, depthError, valueConstant, lower, upper]

theorem cubic_norm_caps :
    ‖(profile cubicWords).valueL2‖ ≤ cubicValueCap ∧
    ‖(profile cubicWords).slopeL2‖ ≤ cubicSlopeCap ∧
    (profile cubicWords).energyNorm ≤ cubicEnergyCap := by
  have value_sq := profile_valueSquare cubicWords
  have slope_sq := profile_slopeSquare cubicWords
  have energy_sq := profile_energySquare cubicWords
  rw [cubic_moments.1] at value_sq
  rw [cubic_moments.2.1] at slope_sq
  rw [cubic_moments.2.2] at energy_sq
  refine ⟨?_, ?_, ?_⟩
  · have bound : (30899858037045757901166334649 / 8318957063997755447322114785280 : ℝ) ≤
        cubicValueCap ^ 2 := by norm_num [cubicValueCap]
    have positive : 0 ≤ cubicValueCap := by norm_num [cubicValueCap]
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at value_sq
    nlinarith [norm_nonneg (profile cubicWords).valueL2]
  · have bound : (19837808634947856713189928917 / 1188422437713965063903159255040 : ℝ) ≤
        cubicSlopeCap ^ 2 := by norm_num [cubicSlopeCap]
    have positive : 0 ≤ cubicSlopeCap := by norm_num [cubicSlopeCap]
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at slope_sq
    nlinarith [norm_nonneg (profile cubicWords).slopeL2]
  · have bound : (333291251643835110277773693039 / 2772985687999251815774038261760 : ℝ) ≤
        cubicEnergyCap ^ 2 := by norm_num [cubicEnergyCap]
    have positive : 0 ≤ cubicEnergyCap := by norm_num [cubicEnergyCap]
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at energy_sq
    have profile_positive : 0 ≤ (profile cubicWords).energyNorm := norm_nonneg _
    nlinarith

theorem quintic_norm_caps :
    ‖(profile quinticWords).valueL2‖ ≤ quinticValueCap ∧
    ‖(profile quinticWords).slopeL2‖ ≤ quinticSlopeCap ∧
    (profile quinticWords).energyNorm ≤ quinticEnergyCap := by
  have value_sq := profile_valueSquare quinticWords
  have slope_sq := profile_slopeSquare quinticWords
  have energy_sq := profile_energySquare quinticWords
  rw [quintic_moments.1] at value_sq
  rw [quintic_moments.2.1] at slope_sq
  rw [quintic_moments.2.2] at energy_sq
  refine ⟨?_, ?_, ?_⟩
  · have bound : (1028257125219490031533055062457 / 274525583111925929761629787914240 : ℝ) ≤
        quinticValueCap ^ 2 := by norm_num [quinticValueCap]
    have positive : 0 ≤ quinticValueCap := by norm_num [quinticValueCap]
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at value_sq
    nlinarith [norm_nonneg (profile quinticWords).valueL2]
  · have bound : (25911676537787491002197878859 / 1559804449499579146372896522240 : ℝ) ≤
        quinticSlopeCap ^ 2 := by norm_num [quinticSlopeCap]
    have positive : 0 ≤ quinticSlopeCap := by norm_num [quinticSlopeCap]
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at slope_sq
    nlinarith [norm_nonneg (profile quinticWords).slopeL2]
  · have bound : (33022911835502584691695165501117 / 274525583111925929761629787914240 : ℝ) ≤
        quinticEnergyCap ^ 2 := by norm_num [quinticEnergyCap]
    have positive : 0 ≤ quinticEnergyCap := by norm_num [quinticEnergyCap]
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at energy_sq
    have profile_positive : 0 ≤ (profile quinticWords).energyNorm := norm_nonneg _
    nlinarith

private theorem quotient_le_cap {N L C : ℝ} (bound : N ≤ C * L)
    (positive : 0 ≤ C) (floor : L ≤ Real.sqrt cMinus) :
    N / Real.sqrt cMinus ≤ C := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 cMinus_pos)).2
  exact bound.trans (mul_le_mul_of_nonneg_left floor positive)

theorem cubic_physical_static {p : Parameters} (box : InBox p) :
    ∀ phi, |phi.top - form p (profile cubicWords) phi| ≤
      cubicPhysicalStaticCap * energyNorm p phi := by
  have bound := static_bound box (profile cubicWords)
    (show (0 : ℝ) ≤ (cubicStaticCap : ℝ) by norm_num [cubicStaticCap])
    FreeSurfaceRiesz.cubic_q48_continuum_residual
  have scalar : ((cubicStaticCap : ℝ) + dA * (profile cubicWords).energyNorm) /
      Real.sqrt cMinus ≤ cubicPhysicalStaticCap := by
    apply quotient_le_cap _ (by norm_num [cubicPhysicalStaticCap]) sqrtCoercivityFloor_le
    have norms := mul_le_mul_of_nonneg_left cubic_norm_caps.2.2 dA_nonneg
    have arithmetic : (cubicStaticCap : ℝ) + dA * cubicEnergyCap ≤
        cubicPhysicalStaticCap * sqrtCoercivityFloor := by
      norm_num [cubicStaticCap, cubicEnergyCap, cubicPhysicalStaticCap, sqrtCoercivityFloor,
        dA, weightCeiling, depthError, valueConstant, lower, upper]
    linarith
  intro phi
  exact (bound phi).trans (mul_le_mul_of_nonneg_right scalar (Real.sqrt_nonneg _))

theorem quintic_physical_static {p : Parameters} (box : InBox p) :
    ∀ phi, |phi.top - form p (profile quinticWords) phi| ≤
      quinticPhysicalStaticCap * energyNorm p phi := by
  have bound := static_bound box (profile quinticWords)
    (show (0 : ℝ) ≤ (quinticStaticCap : ℝ) by norm_num [quinticStaticCap])
    FreeSurfaceRiesz.quintic_q48_continuum_residual
  have scalar : ((quinticStaticCap : ℝ) + dA * (profile quinticWords).energyNorm) /
      Real.sqrt cMinus ≤ quinticPhysicalStaticCap := by
    apply quotient_le_cap _ (by norm_num [quinticPhysicalStaticCap]) sqrtCoercivityFloor_le
    have norms := mul_le_mul_of_nonneg_left quintic_norm_caps.2.2 dA_nonneg
    have arithmetic : (quinticStaticCap : ℝ) + dA * quinticEnergyCap ≤
        quinticPhysicalStaticCap * sqrtCoercivityFloor := by
      norm_num [quinticStaticCap, quinticEnergyCap, quinticPhysicalStaticCap, sqrtCoercivityFloor,
        dA, weightCeiling, depthError, valueConstant, lower, upper]
    linarith
  intro phi
  exact (bound phi).trans (mul_le_mul_of_nonneg_right scalar (Real.sqrt_nonneg _))

theorem cubic_physical_inertia {p : Parameters} (box : InBox p) :
    ∀ phi, |mass p (profile cubicWords) phi| ≤
      cubicPhysicalInertiaCap * energyNorm p phi := by
  have scalar : inertiaNominalCap (profile cubicWords) / Real.sqrt cMinus ≤
      cubicPhysicalInertiaCap := by
    apply quotient_le_cap _ (by norm_num [cubicPhysicalInertiaCap]) sqrtCoercivityFloor_le
    have cap : inertiaNominalCap (profile cubicWords) ≤
        upper * (upper * valueConstant * cubicValueCap + (1 / (2 * lower)) * cubicSlopeCap) := by
      unfold inertiaNominalCap
      apply mul_le_mul_of_nonneg_left _ (by norm_num [upper])
      exact add_le_add
        (mul_le_mul_of_nonneg_left cubic_norm_caps.1 (by norm_num [upper, valueConstant]))
        (mul_le_mul_of_nonneg_left cubic_norm_caps.2.1 (by norm_num [lower]))
    have arithmetic : upper *
        (upper * valueConstant * cubicValueCap + (1 / (2 * lower)) * cubicSlopeCap) ≤
        cubicPhysicalInertiaCap * sqrtCoercivityFloor := by
      norm_num [upper, lower, valueConstant, cubicValueCap, cubicSlopeCap,
        cubicPhysicalInertiaCap, sqrtCoercivityFloor]
    exact cap.trans arithmetic
  intro phi
  exact (mass_bound box (profile cubicWords) phi).trans
    (mul_le_mul_of_nonneg_right scalar (Real.sqrt_nonneg _))

theorem quintic_physical_inertia {p : Parameters} (box : InBox p) :
    ∀ phi, |mass p (profile quinticWords) phi| ≤
      quinticPhysicalInertiaCap * energyNorm p phi := by
  have scalar : inertiaNominalCap (profile quinticWords) / Real.sqrt cMinus ≤
      quinticPhysicalInertiaCap := by
    apply quotient_le_cap _ (by norm_num [quinticPhysicalInertiaCap]) sqrtCoercivityFloor_le
    have cap : inertiaNominalCap (profile quinticWords) ≤
        upper * (upper * valueConstant * quinticValueCap + (1 / (2 * lower)) * quinticSlopeCap) := by
      unfold inertiaNominalCap
      apply mul_le_mul_of_nonneg_left _ (by norm_num [upper])
      exact add_le_add
        (mul_le_mul_of_nonneg_left quintic_norm_caps.1 (by norm_num [upper, valueConstant]))
        (mul_le_mul_of_nonneg_left quintic_norm_caps.2.1 (by norm_num [lower]))
    have arithmetic : upper *
        (upper * valueConstant * quinticValueCap + (1 / (2 * lower)) * quinticSlopeCap) ≤
        quinticPhysicalInertiaCap * sqrtCoercivityFloor := by
      norm_num [upper, lower, valueConstant, quinticValueCap, quinticSlopeCap,
        quinticPhysicalInertiaCap, sqrtCoercivityFloor]
    exact cap.trans arithmetic
  intro phi
  exact (mass_bound box (profile quinticWords) phi).trans
    (mul_le_mul_of_nonneg_right scalar (Real.sqrt_nonneg _))

end
end Navier.Semantics.FreeSurfacePhysical
