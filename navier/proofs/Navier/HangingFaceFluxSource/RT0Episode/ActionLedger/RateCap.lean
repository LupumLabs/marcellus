import Navier.HangingFaceFluxSource.RT0Episode.FiniteAction

/-! A saturated face cap fixes the time profile on the requested window. For the
reached drain it recovers the held current and its infinite action. -/

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger

open MeasureTheory Set Filter FiniteAction

noncomputable section

/-- The prescribed integral saturates the constant cap on the unit slab. -/
theorem rate_ae_eq_of_saturated_cap {rate : ℝ → ℝ} {cap : ℝ}
    (integrable : Integrable rate slabTime) (bounded : rate ≤ᵐ[slabTime] fun _ => cap)
    (total : ∫ t, rate t ∂slabTime = cap) : rate =ᵐ[slabTime] fun _ => cap := by
  have volume_one : slabTime univ = 1 := by
    norm_num [slabTime, Measure.restrict_apply_univ, Real.volume_Ioo]
  letI : IsFiniteMeasure slabTime := ⟨by rw [volume_one]; exact ENNReal.one_lt_top⟩
  apply (integral_eq_iff_of_ae_le integrable (integrable_const cap) bounded).mp
  simp only [total, integral_const, measureReal_def, volume_one, ENNReal.toReal_one, one_smul]

/-- The common east trace of the unit west cell integrates to this amount. -/
def westNormalCap : ℝ := 1 / 32768

/-- With the other three sides disabled, the east trace is the entire outflow. -/
def westAmountFromOutflow (rate : ℝ → ℝ) (t : ℝ) : ℝ :=
  westMass 0 - ∫ s in Ioo 0 t, rate s

/-- The rectangular RT₀ field on the unit west cell with just its east side active. -/
def westFieldFromOutflow (rate : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ⟨rate t * z.re, 0⟩

private theorem westAmountFromOutflow_eq {rate : ℝ → ℝ}
    (constant : rate =ᵐ[slabTime] fun _ => westNormalCap) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    westAmountFromOutflow rate t = westMass t := by
  have measure_le : volume.restrict (Ioo 0 t) ≤ slabTime :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl
  have localRate := constant.filter_mono (ae_mono measure_le)
  rw [westAmountFromOutflow, integral_congr_ae localRate, setIntegral_const, Real.volume_real_Ioo,
    westMass_eq, westMass_eq]
  simp only [sub_zero, max_eq_left ht.1.le, smul_eq_mul, westNormalCap]
  ring

/-- No physical west-cell realization of the same ledger satisfies a finite action
budget under the saturated normal-density cap. -/
theorem drain_at_average_cap {rate : ℝ → ℝ} {density : ℝ → ℂ → ℝ}
    {velocity : ℝ → ℂ → ℂ} (integrable : Integrable rate slabTime)
    (bounded : rate ≤ᵐ[slabTime] fun _ => westNormalCap)
    (total : ∫ t, rate t ∂slabTime = westNormalCap)
    (rep : Represents (westAmountFromOutflow rate) (westFieldFromOutflow rate) density velocity)
    (meas : AEStronglyMeasurable (actionDensity density velocity) (slabTime.prod westArea)) :
    (∫⁻ tz, ENNReal.ofReal (actionDensity density velocity tz) ∂slabTime.prod westArea) = ⊤ := by
  have constant := rate_ae_eq_of_saturated_cap integrable bounded total
  apply held_action_infinite _ meas
  refine ⟨rep.nonneg, rep.mass_integrable, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo, rep.total]
      with t ht mass
    exact mass.trans (westAmountFromOutflow_eq constant ht)
  · filter_upwards [constant, rep.momentum] with t ht momentum
    filter_upwards [momentum] with z hz
    rw [hz, westFieldFromOutflow, westCurrent_eq, show rate t = westNormalCap from ht]
    apply Complex.ext <;> simp [westNormalCap, div_eq_mul_inv, mul_comm]

/-- The preserved-ledger cubic reaches its peak east normal at the midpoint. -/
theorem retimed_west_normal_peak (t : ℝ) :
    speed t * westNormalCap ≤ (3 / 2) * westNormalCap := by
  have hs : speed t ≤ 3 / 2 := by
    unfold speed
    nlinarith only [sq_nonneg (t - 1 / 2)]
  exact mul_le_mul_of_nonneg_right hs (by norm_num [westNormalCap])

theorem retimed_west_normal_at_half : speed (1 / 2) * westNormalCap = 3 / 65536 := by
  norm_num [speed, westNormalCap]

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger
