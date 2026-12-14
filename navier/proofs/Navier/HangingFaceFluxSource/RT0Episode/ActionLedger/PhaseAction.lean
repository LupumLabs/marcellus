import Navier.HangingFaceFluxSource.RT0Episode.FiniteAction

/-! # Action of a cubic mass phase

The squared speed is divided by the interpolated cell mass. Either endpoint may
be dry. A polynomial majorant gives a rational integral bound for that case. -/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger

open FiniteAction

noncomputable section

/-- Mass along a cubic phase with endpoint amounts `a` and `b`. -/
def phaseMass (a b s : ℝ) : ℝ := (1 - clock s) * a + clock s * b

/-- Time factor in the action of one cell on the unit slab. -/
def phaseActionDensity (a b s : ℝ) : ℝ := speed s ^ 2 / phaseMass a b s

private theorem clock_weights_pos {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 < clock s ∧ 0 < 1 - clock s := by
  have hs₀ := hs.1
  have hs₁ := sub_pos.mpr hs.2
  have factor : clock s = s ^ 2 * (3 - 2 * s) := by unfold clock; ring
  have remaining : 1 - clock s = (1 - s) ^ 2 * (1 + 2 * s) := by unfold clock; ring
  constructor
  · rw [factor]
    exact mul_pos (sq_pos_of_pos hs₀) (by linarith only [hs₁])
  · rw [remaining]
    positivity

/-- A cell with a positive sum of endpoint amounts is wet throughout the open phase. -/
theorem phaseMass_pos {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hs : s ∈ Ioo 0 1) : 0 < phaseMass a b s := by
  obtain ⟨hp, hq⟩ := clock_weights_pos hs
  unfold phaseMass
  rcases ha.lt_or_eq with hp' | heq
  · exact add_pos_of_pos_of_nonneg (mul_pos hq hp') (mul_nonneg hp.le hb)
  · subst a
    simpa only [mul_zero, zero_add] using mul_pos hp (show 0 < b by simpa using hab)

/-- A cubic majorant of the normalized drain factor. Its area on the unit interval is five. -/
private def drainMajorant (s : ℝ) : ℝ := 3 * s + 15 * s ^ 2 - 6 * s ^ 3

private theorem drain_le_majorant {s : ℝ} (hs : s ∈ Ioo 0 1) :
    speed s ^ 2 / (1 - clock s) ≤ drainMajorant s := by
  have hs₀ := hs.1
  have hs₁ := sub_pos.mpr hs.2
  have hp : 0 < 1 + 2 * s := by linarith only [hs₀]
  have remaining : 1 - clock s = (1 - s) ^ 2 * (1 + 2 * s) := by unfold clock; ring
  calc
    speed s ^ 2 / (1 - clock s) = 36 * s ^ 2 / (1 + 2 * s) := by
      rw [remaining, speed]
      field_simp [hs₁.ne', hp.ne']
      ring
    _ ≤ drainMajorant s := by
      apply (div_le_iff₀ hp).2
      have gap : drainMajorant s * (1 + 2 * s) - 36 * s ^ 2 =
          12 * s * (1 - s) * (s - 1 / 2) ^ 2 := by unfold drainMajorant; ring
      have nonneg : 0 ≤ 12 * s * (1 - s) * (s - 1 / 2) ^ 2 := by positivity
      linarith only [gap, nonneg]

private theorem fill_le_majorant {s : ℝ} (hs : s ∈ Ioo 0 1) :
    speed s ^ 2 / clock s ≤ drainMajorant (1 - s) := by
  have hs' : 1 - s ∈ Ioo 0 1 := ⟨sub_pos.mpr hs.2, by linarith only [hs.1]⟩
  have mirrorSpeed : speed (1 - s) = speed s := by unfold speed; ring
  have mirrorClock : 1 - clock (1 - s) = clock s := by unfold clock; ring
  simpa only [mirrorSpeed, mirrorClock] using drain_le_majorant hs'

private theorem reciprocal_mix {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 2 ≤ (a / x + b / y) * (x * a + y * b) := by
  have gap : (a / x + b / y) * (x * a + y * b) - (a + b) ^ 2 =
      a * b * (x - y) ^ 2 / (x * y) := by
    field_simp
    ring
  have nonneg : 0 ≤ a * b * (x - y) ^ 2 / (x * y) := by positivity
  linarith only [gap, nonneg]

private def phaseMajorant (a b s : ℝ) : ℝ :=
  (a * drainMajorant s + b * drainMajorant (1 - s)) / (a + b) ^ 2

private theorem phaseAction_le_majorant {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hs : s ∈ Ioo 0 1) : phaseActionDensity a b s ≤ phaseMajorant a b s := by
  obtain ⟨hp, hq⟩ := clock_weights_pos hs
  have hm := phaseMass_pos ha hb hab hs
  have weighted := reciprocal_mix hq hp ha hb
  calc
    phaseActionDensity a b s ≤
        (a * (speed s ^ 2 / (1 - clock s)) + b * (speed s ^ 2 / clock s)) / (a + b) ^ 2 := by
      apply (div_le_div_iff₀ hm (sq_pos_of_pos hab)).2
      calc
        speed s ^ 2 * (a + b) ^ 2 ≤
            speed s ^ 2 * ((a / (1 - clock s) + b / clock s) * phaseMass a b s) :=
          mul_le_mul_of_nonneg_left weighted (sq_nonneg _)
        _ = _ := by ring
    _ ≤ phaseMajorant a b s := div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left (drain_le_majorant hs) ha)
        (mul_le_mul_of_nonneg_left (fill_le_majorant hs) hb)) (sq_nonneg _)

private theorem majorant_continuous (a b : ℝ) : Continuous (phaseMajorant a b) := by
  unfold phaseMajorant drainMajorant
  fun_prop

private theorem density_intervalIntegrable_iff (a b : ℝ) :
    IntervalIntegrable (phaseActionDensity a b) volume 0 1 ↔
      Integrable (phaseActionDensity a b) slabTime :=
  intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one

/-- Integrability includes a possibly dry endpoint. The mass is positive inside
the slab, where the polynomial majorant dominates the measurable action density. -/
theorem phaseAction_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    Integrable (phaseActionDensity a b) slabTime := by
  have hmaj : Integrable (phaseMajorant a b) slabTime :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      ((majorant_continuous a b).intervalIntegrable ..)
  apply hmaj.mono'
  · apply Measurable.aestronglyMeasurable
    unfold phaseActionDensity phaseMass speed clock
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have hnonneg : 0 ≤ phaseActionDensity a b s :=
      div_nonneg (sq_nonneg _) (phaseMass_pos ha hb hab hs).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact phaseAction_le_majorant ha hb hab hs

private theorem integral_on_slab (f : ℝ → ℝ) :
    (∫ s, f s ∂slabTime) = ∫ s in (0 : ℝ)..1, f s :=
  ((intervalIntegral.integral_of_le zero_le_one).trans integral_Ioc_eq_integral_Ioo).symm

private theorem drainMajorant_integral : (∫ s in (0 : ℝ)..1, drainMajorant s) = 5 := by
  let primitive (s : ℝ) := 3 / 2 * s ^ 2 + 5 * s ^ 3 - 3 / 2 * s ^ 4
  have derivative (s : ℝ) : HasDerivAt primitive (drainMajorant s) s := by
    apply ((((hasDerivAt_pow 2 s).const_mul (3 / 2)).add
      ((hasDerivAt_pow 3 s).const_mul 5)).sub ((hasDerivAt_pow 4 s).const_mul (3 / 2))).congr_deriv
    unfold drainMajorant
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
    ((by unfold drainMajorant; fun_prop : Continuous drainMajorant).intervalIntegrable ..)]
  norm_num [primitive]

private theorem phaseMajorant_integral {a b : ℝ} (hab : 0 < a + b) :
    (∫ s in (0 : ℝ)..1, phaseMajorant a b s) = 5 / (a + b) := by
  have hleft : Continuous (fun s => a * drainMajorant s) := by unfold drainMajorant; fun_prop
  have hright : Continuous (fun s => b * drainMajorant (1 - s)) := by unfold drainMajorant; fun_prop
  unfold phaseMajorant
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hleft.intervalIntegrable ..) (hright.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero, drainMajorant_integral]
  field_simp [hab.ne']

/-- A rational action budget for any two nonnegative endpoint amounts with positive sum. -/
theorem phaseAction_le_five {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    (∫ s, phaseActionDensity a b s ∂slabTime) ≤ 5 / (a + b) := by
  rw [integral_on_slab, ← phaseMajorant_integral hab]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((density_intervalIntegrable_iff a b).2 (phaseAction_integrable ha hb hab))
    ((majorant_continuous a b).intervalIntegrable ..) (fun _ hs => phaseAction_le_majorant ha hb hab hs)

/-- The exact integral of the squared cubic speed. -/
theorem speed_sq_integral : (∫ s in (0 : ℝ)..1, speed s ^ 2) = 6 / 5 := by
  let primitive (s : ℝ) := 12 * s ^ 3 - 18 * s ^ 4 + 36 / 5 * s ^ 5
  have derivative (s : ℝ) : HasDerivAt primitive (speed s ^ 2) s := by
    apply ((((hasDerivAt_pow 3 s).const_mul 12).sub
      ((hasDerivAt_pow 4 s).const_mul 18)).add ((hasDerivAt_pow 5 s).const_mul (36 / 5))).congr_deriv
    unfold speed
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => derivative s)
    ((by unfold speed; fun_prop : Continuous (fun s => speed s ^ 2)).intervalIntegrable ..)]
  norm_num [primitive]

/-- Two wet endpoints also give the minimum-mass budget. -/
theorem phaseAction_le_both_wet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s, phaseActionDensity a b s ∂slabTime) ≤ 6 / (5 * min a b) := by
  have hmin := lt_min ha hb
  rw [integral_on_slab]
  calc
    _ ≤ ∫ s in (0 : ℝ)..1, speed s ^ 2 / min a b := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        ((density_intervalIntegrable_iff a b).2 (phaseAction_integrable ha.le hb.le (add_pos ha hb)))
        ((by unfold speed; fun_prop : Continuous (fun s => speed s ^ 2 / min a b)).intervalIntegrable ..)
      intro s hs
      obtain ⟨hp, hq⟩ := clock_weights_pos hs
      have bound : min a b ≤ phaseMass a b s := by
        calc
          min a b = (1 - clock s) * min a b + clock s * min a b := by ring
          _ ≤ phaseMass a b s := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) hq.le)
            (mul_le_mul_of_nonneg_left (min_le_right a b) hp.le)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hmin bound
    _ = _ := by rw [intervalIntegral.integral_div, speed_sq_integral]; ring

/-- The physical speed on a phase of duration `duration` is `speed (t / duration) / duration`. -/
def timedPhaseActionDensity (a b duration t : ℝ) : ℝ :=
  (speed (t / duration) / duration) ^ 2 / phaseMass a b (t / duration)

private theorem timedPhaseActionDensity_eq (a b duration : ℝ) :
    timedPhaseActionDensity a b duration =
      fun t => phaseActionDensity a b (t / duration) / duration ^ 2 := by
  funext t
  unfold timedPhaseActionDensity phaseActionDensity
  rw [div_pow]
  ring

/-- Rescaling a fixed transfer to positive duration preserves integrability and
divides its unit-slab action by the duration. -/
theorem phaseAction_duration {a b duration : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hd : 0 < duration) :
    IntervalIntegrable (timedPhaseActionDensity a b duration) volume 0 duration ∧
      (∫ t in (0 : ℝ)..duration, timedPhaseActionDensity a b duration t) =
        (∫ s, phaseActionDensity a b s ∂slabTime) / duration := by
  rw [timedPhaseActionDensity_eq]
  have hi := (density_intervalIntegrable_iff a b).2 (phaseAction_integrable ha hb hab)
  constructor
  · have scaled : IntervalIntegrable (fun t => phaseActionDensity a b (t / duration))
        volume 0 duration := by
      simpa only [div_eq_mul_inv, inv_inv, zero_mul, one_mul] using hi.comp_mul_right (c := duration⁻¹)
    exact scaled.div_const _
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ hd.ne', zero_div,
      div_self hd.ne', smul_eq_mul, integral_on_slab]
    field_simp

end

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger
