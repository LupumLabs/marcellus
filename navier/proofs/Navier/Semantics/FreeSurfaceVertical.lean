import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-! Clamped vertical H² representatives and their actual continuum form.

The carrier includes every absolutely continuous value and slope with the
stated almost-everywhere derivatives in L². It is not a polynomial test span.
No quotient, Hilbert completeness or physical Fourier lift is asserted here.
-/

namespace Navier.Semantics.FreeSurfaceVertical

open MeasureTheory Set

noncomputable section

def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

abbrev L2 := MeasureTheory.Lp ℝ 2 unitMeasure

instance : IsFiniteMeasure unitMeasure := by
  unfold unitMeasure
  infer_instance

theorem continuous_memLp {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 unitMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  refine (memLp_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact hC y hy

theorem unitIntegral_eq_interval (f : ℝ → ℝ) :
    (∫ y, f y ∂unitMeasure) = ∫ y in (0 : ℝ)..1, f y := by
  rw [unitMeasure, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem inner_toLp {f g : ℝ → ℝ} (hf : MemLp f 2 unitMeasure)
    (hg : MemLp g 2 unitMeasure) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ y, f y * g y ∂unitMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hy hz
  rw [hy, hz]
  change g y * f y = f y * g y
  ring

theorem integrable_product {f g : ℝ → ℝ} (hf : MemLp f 2 unitMeasure)
    (hg : MemLp g 2 unitMeasure) : Integrable (fun y => f y * g y) unitMeasure := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hy hz
  rw [hy, hz]
  change g y * f y = f y * g y
  ring

theorem integrate_by_parts {f f' g g' : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : AbsolutelyContinuousOnInterval g 0 1)
    (df : ∀ᵐ y ∂unitMeasure, HasDerivAt f (f' y) y)
    (dg : ∀ᵐ y ∂unitMeasure, HasDerivAt g (g' y) y) :
    (∫ y, f y * g' y ∂unitMeasure) = f 1 * g 1 - f 0 * g 0 -
      ∫ y, f' y * g y ∂unitMeasure := by
  have h := hf.integral_mul_deriv_eq_deriv_mul hg
  rw [← unitIntegral_eq_interval, ← unitIntegral_eq_interval] at h
  calc
    (∫ y, f y * g' y ∂unitMeasure) = ∫ y, f y * deriv g y ∂unitMeasure := by
      apply integral_congr_ae
      filter_upwards [dg] with y hy
      rw [hy.deriv]
    _ = f 1 * g 1 - f 0 * g 0 - ∫ y, deriv f y * g y ∂unitMeasure := h
    _ = f 1 * g 1 - f 0 * g 0 - ∫ y, f' y * g y ∂unitMeasure := by
      congr 1
      apply integral_congr_ae
      filter_upwards [df] with y hy
      rw [hy.deriv]

/-- Concrete representatives of the clamped real vertical H² test space. -/
structure Profile where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  second : ℝ → ℝ
  value_ac : AbsolutelyContinuousOnInterval value 0 1
  slope_ac : AbsolutelyContinuousOnInterval slope 0 1
  value_derivative : ∀ᵐ y ∂unitMeasure, HasDerivAt value (slope y) y
  slope_derivative : ∀ᵐ y ∂unitMeasure, HasDerivAt slope (second y) y
  value_memLp : MemLp value 2 unitMeasure
  slope_memLp : MemLp slope 2 unitMeasure
  second_memLp : MemLp second 2 unitMeasure
  bottom_value : value 0 = 0
  bottom_slope : slope 0 = 0

namespace Profile

def top (p : Profile) : ℝ := p.value 1

def valueL2 (p : Profile) : L2 := p.value_memLp.toLp p.value

def slopeL2 (p : Profile) : L2 := p.slope_memLp.toLp p.slope

def secondL2 (p : Profile) : L2 := p.second_memLp.toLp p.second

/-- The two continuum strain components, with the exact nominal weights. -/
def strain (p : Profile) : PiLp 2 (fun _ : Fin 2 => L2) :=
  WithLp.toLp 2 ![(2 : ℝ) • p.slopeL2, p.secondL2 + p.valueL2]

def form (p q : Profile) : ℝ := inner ℝ p.strain q.strain

def energyNorm (p : Profile) : ℝ := ‖p.strain‖

def sub (p q : Profile) : Profile where
  value := p.value - q.value
  slope := p.slope - q.slope
  second := p.second - q.second
  value_ac := p.value_ac.sub q.value_ac
  slope_ac := p.slope_ac.sub q.slope_ac
  value_derivative := by
    filter_upwards [p.value_derivative, q.value_derivative] with y hp hq
    exact hp.sub hq
  slope_derivative := by
    filter_upwards [p.slope_derivative, q.slope_derivative] with y hp hq
    exact hp.sub hq
  value_memLp := p.value_memLp.sub q.value_memLp
  slope_memLp := p.slope_memLp.sub q.slope_memLp
  second_memLp := p.second_memLp.sub q.second_memLp
  bottom_value := by simp [p.bottom_value, q.bottom_value]
  bottom_slope := by simp [p.bottom_slope, q.bottom_slope]

theorem strain_sub (p q : Profile) : (p.sub q).strain = p.strain - q.strain := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (2 : ℝ) • (p.slope_memLp.sub q.slope_memLp).toLp (p.slope - q.slope) = _
    rw [MemLp.toLp_sub, smul_sub]
    rfl
  · change (p.second_memLp.sub q.second_memLp).toLp (p.second - q.second) +
      (p.value_memLp.sub q.value_memLp).toLp (p.value - q.value) = _
    rw [MemLp.toLp_sub, MemLp.toLp_sub]
    change (p.secondL2 - q.secondL2) + (p.valueL2 - q.valueL2) =
      (p.secondL2 + p.valueL2) - (q.secondL2 + q.valueL2)
    abel

theorem form_sub_left (p q r : Profile) : (p.sub q).form r = p.form r - q.form r := by
  exact congrArg (fun x => inner ℝ x r.strain) (strain_sub p q) |>.trans
    (inner_sub_left _ _ _)

theorem form_sub_right (p q r : Profile) : p.form (q.sub r) = p.form q - p.form r := by
  exact congrArg (fun x => inner ℝ p.strain x) (strain_sub q r) |>.trans
    (inner_sub_right _ _ _)

theorem top_sub (p q : Profile) : (p.sub q).top = p.top - q.top := rfl

theorem form_integral (p q : Profile) :
    p.form q = 4 * (∫ y in (0 : ℝ)..1, p.slope y * q.slope y) +
      ∫ y in (0 : ℝ)..1, (p.second y + p.value y) * (q.second y + q.value y) := by
  simp only [form, strain, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right]
  change 2 * (2 * inner ℝ p.slopeL2 q.slopeL2) +
    inner ℝ (p.secondL2 + p.valueL2) (q.secondL2 + q.valueL2) = _
  rw [show p.secondL2 + p.valueL2 =
    (p.second_memLp.add p.value_memLp).toLp (p.second + p.value) from rfl]
  rw [show q.secondL2 + q.valueL2 =
    (q.second_memLp.add q.value_memLp).toLp (q.second + q.value) from rfl]
  rw [inner_toLp]
  change 2 * (2 * inner ℝ (p.slope_memLp.toLp p.slope) (q.slope_memLp.toLp q.slope)) +
    (∫ y, (p.second + p.value) y * (q.second + q.value) y ∂unitMeasure) = _
  rw [inner_toLp, unitIntegral_eq_interval, unitIntegral_eq_interval]
  simp only [Pi.add_apply]
  ring

theorem form_self (p : Profile) : p.form p = p.energyNorm ^ 2 :=
  real_inner_self_eq_norm_sq _

theorem form_self_nonneg (p : Profile) : 0 ≤ p.form p := by
  rw [form_self]
  positivity

theorem form_comm (p q : Profile) : p.form q = q.form p := real_inner_comm _ _

theorem form_cauchy (p q : Profile) : |p.form q| ≤ p.energyNorm * q.energyNorm := by
  simpa only [form, energyNorm, Real.norm_eq_abs] using
    (norm_inner_le_norm (𝕜 := ℝ) p.strain q.strain)

theorem difference_energy_sq (representer psi : Profile)
    (represented : ∀ phi, representer.form phi = phi.top) :
    (representer.sub psi).energyNorm ^ 2 =
      representer.top - 2 * psi.top + psi.form psi := by
  rw [← form_self, form_sub_left, form_sub_right, form_sub_right,
    form_comm psi representer, represented, represented]
  ring

theorem residual_bound (representer psi : Profile)
    (represented : ∀ phi, representer.form phi = phi.top)
    {bound : ℝ} (nonnegative : 0 ≤ bound)
    (scalar_bound : representer.top - 2 * psi.top + psi.form psi ≤ bound ^ 2) :
    ∀ phi, |phi.top - psi.form phi| ≤ bound * phi.energyNorm := by
  have square := difference_energy_sq representer psi represented
  have small : (representer.sub psi).energyNorm ≤ bound := by
    have positive : 0 ≤ (representer.sub psi).energyNorm := norm_nonneg _
    nlinarith
  intro phi
  calc
    |phi.top - psi.form phi| = |(representer.sub psi).form phi| := by
      rw [form_sub_left, represented]
    _ ≤ (representer.sub psi).energyNorm * phi.energyNorm := form_cauchy _ _
    _ ≤ bound * phi.energyNorm := mul_le_mul_of_nonneg_right small (norm_nonneg _)

/-- Twice-integrated form identity on every clamped H² representative. -/
theorem represents_top_of_flux (s : Profile) (flux fluxDerivative traction : ℝ → ℝ)
    (flux_eq : ∀ y, flux y = s.second y + s.value y)
    (strain_split : ∀ y, 4 * s.slope y = fluxDerivative y + traction y)
    (flux_ac : AbsolutelyContinuousOnInterval flux 0 1)
    (traction_ac : AbsolutelyContinuousOnInterval traction 0 1)
    (flux_derivative : ∀ᵐ y ∂unitMeasure, HasDerivAt flux (fluxDerivative y) y)
    (traction_derivative : ∀ᵐ y ∂unitMeasure, HasDerivAt traction (flux y) y)
    (fluxDerivative_memLp : MemLp fluxDerivative 2 unitMeasure)
    (traction_memLp : MemLp traction 2 unitMeasure)
    (top_flux : flux 1 = 0) (top_traction : traction 1 = 1) :
    ∀ phi : Profile, s.form phi = phi.top := by
  intro phi
  have flux_memLp : MemLp flux 2 unitMeasure := by
    rw [show flux = s.second + s.value from funext flux_eq]
    exact s.second_memLp.add s.value_memLp
  have first := integrate_by_parts flux_ac phi.slope_ac flux_derivative phi.slope_derivative
  have second := integrate_by_parts traction_ac phi.value_ac traction_derivative phi.value_derivative
  simp only [top_flux, top_traction, phi.bottom_slope, phi.bottom_value,
    mul_zero, zero_mul, one_mul, sub_zero, zero_sub] at first second
  have split : 4 * (∫ y, s.slope y * phi.slope y ∂unitMeasure) =
      (∫ y, fluxDerivative y * phi.slope y ∂unitMeasure) +
        ∫ y, traction y * phi.slope y ∂unitMeasure := by
    rw [← integral_add (integrable_product fluxDerivative_memLp phi.slope_memLp)
      (integrable_product traction_memLp phi.slope_memLp), ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      calc
        4 * (s.slope y * phi.slope y) = (4 * s.slope y) * phi.slope y := by ring
        _ = (fluxDerivative y + traction y) * phi.slope y := by rw [strain_split]
        _ = _ := by ring
  have combine : (∫ y, flux y * (phi.second y + phi.value y) ∂unitMeasure) =
      (∫ y, flux y * phi.second y ∂unitMeasure) +
        ∫ y, flux y * phi.value y ∂unitMeasure := by
    rw [← integral_add (integrable_product flux_memLp phi.second_memLp)
      (integrable_product flux_memLp phi.value_memLp)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring
  rw [form_integral, ← unitIntegral_eq_interval, ← unitIntegral_eq_interval]
  simp_rw [← flux_eq]
  rw [split, combine]
  change _ = phi.value 1
  linarith

/-- A certificate quantifies over every compatible continuum vertical test. -/
def BoundsFunctional (functional : Profile → ℝ) (bound : ℝ) : Prop :=
  0 ≤ bound ∧ ∀ phi, |functional phi| ≤ bound * phi.energyNorm

end Profile
end
end Navier.Semantics.FreeSurfaceVertical
