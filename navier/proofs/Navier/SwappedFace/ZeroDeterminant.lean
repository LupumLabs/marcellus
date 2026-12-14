import Navier.SwappedFace.Jets

/-! At the zero determinant, one ordinary switch can hit the exact endpoint. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Navier.SwappedFace

open Navier.FirstGateTransferSource (AffineFlow)
open Navier.ZeroNormalFace (Trace mix)

noncomputable section

def proportionalJets : Jets := ⟨⟨2, 2⟩, ⟨1, 1⟩⟩

theorem proportional_ordered : proportionalJets.Ordered := by
  constructor <;> norm_num [proportionalJets]

theorem proportional_determinant : proportionalJets.determinant = 0 := by
  norm_num [Jets.determinant, proportionalJets]

private def duration : ℝ := affineClock proportionalJets.mean (1 / 8)

private def switch : ℝ := duration / 2

private theorem duration_pos : 0 < duration :=
  affineClock_pos (Jets.mean_intercept_pos proportional_ordered)
    (Jets.mean_slope_pos proportional_ordered) (by norm_num)

private def exponential (slope offset t : ℝ) : ℝ := Real.exp (slope * t + offset) - 1

private theorem exponential_derivative (slope offset t : ℝ) :
    HasDerivAt (exponential slope offset) (Real.exp (slope * t + offset) * slope) t := by
  change HasDerivAt (fun s : ℝ ↦ Real.exp (slope * s + offset) - 1)
    (Real.exp (slope * t + offset) * slope) t
  simpa only [mul_one, id_eq] using
    (((hasDerivAt_id t).const_mul slope).add_const offset).exp.sub_const (1 : ℝ)

private theorem exponential_monotone {slope : ℝ} (nonneg : 0 ≤ slope) (offset : ℝ) :
    Monotone (exponential slope offset) := by
  intro s t le
  exact sub_le_sub_right (Real.exp_le_exp.mpr
    (add_le_add (mul_le_mul_of_nonneg_left le nonneg) le_rfl)) 1

private def switchingX (t : ℝ) : ℝ := min (exponential 2 0 t) (exponential 1 switch t)

private def switchingY (t : ℝ) : ℝ := max (exponential 1 0 t) (exponential 2 (-switch) t)

private theorem values_before {t : ℝ} (before : t ≤ switch) :
    switchingX t = exponential 2 0 t ∧ switchingY t = exponential 1 0 t := by
  have xLe : exponential 2 0 t ≤ exponential 1 switch t := sub_le_sub_right
    (Real.exp_le_exp.mpr (by linarith)) 1
  have yLe : exponential 2 (-switch) t ≤ exponential 1 0 t := sub_le_sub_right
    (Real.exp_le_exp.mpr (by linarith)) 1
  exact ⟨min_eq_left xLe, max_eq_left yLe⟩

private theorem values_after {t : ℝ} (after : switch ≤ t) :
    switchingX t = exponential 1 switch t ∧ switchingY t = exponential 2 (-switch) t := by
  have xLe : exponential 1 switch t ≤ exponential 2 0 t := sub_le_sub_right
    (Real.exp_le_exp.mpr (by linarith)) 1
  have yLe : exponential 1 0 t ≤ exponential 2 (-switch) t := sub_le_sub_right
    (Real.exp_le_exp.mpr (by linarith)) 1
  exact ⟨min_eq_right xLe, max_eq_right yLe⟩

private theorem exponential_lipschitz (slope offset : ℝ) :
    ∃ constant, LipschitzOnWith constant (exponential slope offset) (uIcc 0 duration) := by
  have smooth : ContDiff ℝ 1 (exponential slope offset) := by unfold exponential; fun_prop
  exact smooth.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc

private def switchingTrace : Trace proportionalJets.field where
  stop := duration
  x := switchingX
  y := switchingY
  z := fun _ ↦ 0
  weight := fun t ↦ if t < switch then 1 else 0
  stop_nonneg := duration_pos.le
  acX := by
    obtain ⟨_, first⟩ := exponential_lipschitz 2 0
    obtain ⟨_, second⟩ := exponential_lipschitz 1 switch
    exact (lipschitzWith_min.comp_lipschitzOnWith (first.prodMk second)).absolutelyContinuousOnInterval
  acY := by
    obtain ⟨_, first⟩ := exponential_lipschitz 1 0
    obtain ⟨_, second⟩ := exponential_lipschitz 2 (-switch)
    exact (lipschitzWith_max.comp_lipschitzOnWith (first.prodMk second)).absolutelyContinuousOnInterval
  acZ := (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  measurableWeight := Measurable.ite measurableSet_Iio measurable_const measurable_const
  dynamics := by
    filter_upwards [(volume.restrict (Ioo 0 duration)).ae_ne switch] with t away
    have hz := hasDerivAt_const t (0 : ℝ)
    rcases lt_or_gt_of_ne away with before | after
    · have dx := (exponential_derivative 2 0 t).congr_of_eventuallyEq
        ((eventually_lt_nhds before).mono fun _ h ↦ (values_before h.le).1)
      have dy := (exponential_derivative 1 0 t).congr_of_eventuallyEq
        ((eventually_lt_nhds before).mono fun _ h ↦ (values_before h.le).2)
      rw [if_pos before]
      refine ⟨by norm_num, dx.congr_deriv ?_, dy.congr_deriv ?_, by simpa using hz⟩
      · simp only [Jets.field, proportionalJets, mix, AffineFlow.rate, (values_before before.le).1,
          exponential]
        ring
      · simp only [Jets.field, proportionalJets, mix, AffineFlow.rate, (values_before before.le).2,
          exponential]
        ring
    · have dx := (exponential_derivative 1 switch t).congr_of_eventuallyEq
        ((eventually_gt_nhds after).mono fun _ h ↦ (values_after h.le).1)
      have dy := (exponential_derivative 2 (-switch) t).congr_of_eventuallyEq
        ((eventually_gt_nhds after).mono fun _ h ↦ (values_after h.le).2)
      rw [if_neg after.not_gt]
      refine ⟨by norm_num, dx.congr_deriv ?_, dy.congr_deriv ?_, by simpa using hz⟩
      · simp only [Jets.field, proportionalJets, mix, AffineFlow.rate, (values_after after.le).1,
          exponential]
        ring
      · simp only [Jets.field, proportionalJets, mix, AffineFlow.rate, (values_after after.le).2,
          exponential]
        ring

private theorem switching_start : switchingX 0 = 0 ∧ switchingY 0 = 0 := by
  have atStart : 0 ≤ switch := (div_pos duration_pos (by norm_num)).le
  simpa [exponential] using values_before atStart

private theorem switching_finish : switchingX duration = 1 / 8 ∧ switchingY duration = 1 / 8 := by
  have atEnd : switch ≤ duration := by dsimp only [switch]; linarith [duration_pos]
  have finishPos : (0 : ℝ) < 1 / 8 := by norm_num
  have inverse := evolve_affineClock (Jets.mean_intercept_pos proportional_ordered)
    (Jets.mean_slope_pos proportional_ordered) finishPos
  have clockValue : Real.exp ((3 / 2) * duration) - 1 = 1 / 8 := by
    have formula : proportionalJets.mean.evolve 0 duration = Real.exp ((3 / 2) * duration) - 1 := by
      norm_num [Jets.mean, proportionalJets, AffineFlow.evolve, AffineFlow.rate]; ring
    rw [← formula]
    exact inverse
  obtain ⟨x, y⟩ := values_after atEnd
  have argX : 1 * duration + switch = (3 / 2) * duration := by unfold switch; ring
  have argY : 2 * duration + -switch = (3 / 2) * duration := by unfold switch; ring
  exact ⟨by simpa only [x, exponential, argX] using clockValue,
    by simpa only [y, exponential, argY] using clockValue⟩

/-- Both modes have strictly ordered positive coefficients. Nevertheless a genuine
two-piece named trace hits the closed endpoint at the deadline and is off the
diagonal before the switch. -/
theorem named_hit_at_zero_determinant :
    ∃ path : Trace proportionalJets.field, path.Named ∧
      path.Hits (proportionalJets.problem (1 / 8)) ∧
      path.stop = (proportionalJets.problem (1 / 8)).deadline ∧
      path.y path.stop = (proportionalJets.problem (1 / 8)).gateLo ∧
      ∃ t ∈ Ioo 0 path.stop, path.x t ≠ path.y t := by
  let problem := proportionalJets.problem (1 / 8)
  have monoX : Monotone switchingX := (exponential_monotone (by norm_num) 0).min
    (exponential_monotone (by norm_num) switch)
  have monoY : Monotone switchingY := (exponential_monotone (by norm_num) 0).max
    (exponential_monotone (by norm_num) (-switch))
  have slab : ∀ t ∈ Icc 0 switchingTrace.stop, switchingTrace.x t ∈ Icc problem.x0 problem.xf := by
    intro t ht
    change switchingX t ∈ Icc (0 : ℝ) (1 / 8)
    exact ⟨switching_start.1 ▸ monoX ht.1, switching_finish.1 ▸ monoX ht.2⟩
  have clear : ∀ t ∈ Icc 0 switchingTrace.stop,
      switchingTrace.y t ∈ Ioo problem.sideLo problem.sideHi := by
    intro t ht
    have low : 0 ≤ switchingY t := switching_start.2 ▸ monoY ht.1
    have high : switchingY t ≤ 1 / 8 := switching_finish.2 ▸ monoY ht.2
    change switchingY t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    exact ⟨by linarith, by linarith⟩
  have named : switchingTrace.Named := Filter.Eventually.of_forall fun t ↦ by
    by_cases h : t < switch <;> simp [switchingTrace, h]
  have first := switchingTrace.firstFinish_of_axial_rates_pos problem switching_start.1
    switching_start.2 rfl switching_finish.1 slab
    (fun mode _ hx ↦ Jets.axialRates_pos proportional_ordered mode hx.1) clear le_rfl
  have gate : switchingTrace.y switchingTrace.stop ∈ Icc problem.gateLo problem.gateHi := by
    change switchingY duration ∈ Icc (1 / 8 : ℝ) (2 * (1 / 8))
    rw [switching_finish.2]
    norm_num
  refine ⟨switchingTrace, named, ⟨first, le_rfl, gate⟩, rfl, switching_finish.2,
    (duration / 4), ⟨by linarith [duration_pos], by change duration / 4 < duration; linarith [duration_pos]⟩,
    ?_⟩
  have before : duration / 4 ≤ switch := by unfold switch; linarith [duration_pos]
  change switchingX (duration / 4) ≠ switchingY (duration / 4)
  rw [(values_before before).1, (values_before before).2]
  exact (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith [duration_pos])) 1).ne'

end
end Navier.SwappedFace
