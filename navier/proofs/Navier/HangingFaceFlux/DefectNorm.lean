import Mathlib.Analysis.Real.Pi.Bounds
import Navier.HangingFaceFlux.Volume

/-! An explicit weight bound at the half-width disk radius. -/

namespace Navier.HangingFaceFlux

open Filter InnerProductSpace MeasureTheory Real

noncomputable section

private theorem upperDiskWeight_nonneg {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (z : ℂ) :
    0 ≤ upperDiskWeight h r z := by
  unfold upperDiskWeight collarDiskKernel
  exact div_nonneg (intervalIntegral.integral_nonneg hh.le fun _ _ => by positivity) hh.le

private theorem upperDiskWeight_le {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (z : ℂ) :
    upperDiskWeight h r z ≤ 3 / (π * r ^ 2) := by
  have center : Continuous (fun y : ℝ => (⟨0, y⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have continuousKernel : Continuous (fun y : ℝ => collarDiskKernel r (z - ⟨0, y⟩)) :=
    (continuous_collarDiskKernel r).comp (continuous_const.sub center)
  unfold upperDiskWeight
  apply (div_le_iff₀ hh).2
  calc
    (∫ y in 0..h, collarDiskKernel r (z - ⟨0, y⟩)) ≤
        ∫ _ in 0..h, 3 / (π * r ^ 2) := by
      apply intervalIntegral.integral_mono_on hh.le
        (continuousKernel.intervalIntegrable 0 h) intervalIntegrable_const
      intro y _
      unfold collarDiskKernel
      have base : max 0 (1 - ‖z - ⟨0, y⟩‖ ^ 2 / r ^ 2) ≤ 1 :=
        max_le zero_le_one (sub_le_self _ (by positivity))
      apply mul_le_of_le_one_right (by positivity)
      simpa only [one_pow] using pow_le_pow_left₀ (le_max_left 0 _) base 2
    _ = 3 / (π * r ^ 2) * h := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private theorem integral_upperDiskWeight {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    (∫ z, upperDiskWeight h r z) = 1 := by
  have pair := integral_upperDiskWeight_mul_eq_upperRadialMean hh hr
    (fluxX := fun _ => 1) continuousOn_const
  simpa [upperRadialMean, circleAverage_const, collarRadialDensity_normalized hr, smul_eq_mul,
    hh.ne'] using pair

private theorem integral_upperDiskWeight_half_sq_le {h : ℝ} (hh : 0 < h) :
    (∫ z, upperDiskWeight h (h / 2) z ^ 2) ≤ (2 / h) ^ 2 := by
  have hr : 0 < h / 2 := by positivity
  have upper (z : ℂ) : upperDiskWeight h (h / 2) z ≤ 4 / h ^ 2 := by
    refine (upperDiskWeight_le hh hr z).trans ?_
    calc
      3 / (π * (h / 2) ^ 2) ≤ 3 / (3 * (h / 2) ^ 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right pi_gt_three.le (by positivity))
      _ = 4 / h ^ 2 := by field_simp; norm_num
  have mem := memLp_upperDiskWeight hh.le hr
  calc
    (∫ z, upperDiskWeight h (h / 2) z ^ 2) ≤
        ∫ z, (4 / h ^ 2) * upperDiskWeight h (h / 2) z := by
      apply integral_mono (mem 2).integrable_sq
        ((memLp_one_iff_integrable.mp (mem 1)).const_mul _)
      intro z
      dsimp only
      rw [pow_two (upperDiskWeight h (h / 2) z)]
      exact mul_le_mul_of_nonneg_right (upper z) (upperDiskWeight_nonneg hh hr z)
    _ = (2 / h) ^ 2 := by
      rw [integral_const_mul, integral_upperDiskWeight hh hr, mul_one, div_pow]
      norm_num

private def realWeightLp (Ω : Set ℂ) {f : ℂ → ℝ} (mem : MemLp f 2 volume) :
    Lp ℂ 2 (volume.restrict Ω) :=
  (Complex.ofRealCLM.comp_memLp' (mem.restrict Ω)).toLp _

private theorem coe_realWeightLp (Ω : Set ℂ) {f : ℂ → ℝ} (mem : MemLp f 2 volume) :
    realWeightLp Ω mem =ᵐ[volume.restrict Ω] fun z => (f z : ℂ) :=
  (Complex.ofRealCLM.comp_memLp' (mem.restrict Ω)).coeFn_toLp

private theorem norm_realWeightLp_le (Ω : Set ℂ) {f : ℂ → ℝ} (mem : MemLp f 2 volume)
    {bound : ℝ} (bound_nonneg : 0 ≤ bound) (sq_bound : (∫ z, f z ^ 2) ≤ bound ^ 2) :
    ‖realWeightLp Ω mem‖ ≤ bound := by
  apply (sq_le_sq₀ (norm_nonneg _) bound_nonneg).1
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  calc
    (∫ z in Ω, ⟪realWeightLp Ω mem z, realWeightLp Ω mem z⟫_ℝ) =
        ∫ z in Ω, f z ^ 2 := by
      apply integral_congr_ae ((coe_realWeightLp Ω mem).mono ?_)
      intro z hz
      rw [hz, real_inner_self_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ ∫ z, f z ^ 2 :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _)
        mem.integrable_sq
    _ ≤ bound ^ 2 := sq_bound

/-- At radius `h / 2`, the normalized disk weight and the row primitive give
a uniform outward bound with no numerical quadrature. -/
theorem norm_upperDefectWeightLp_half_le (Ω : Set ℂ) {h : ℝ} (hh : 0 < h) :
    ‖upperDefectWeightLp Ω hh (by positivity : 0 < h / 2)‖ ≤ 3 / h := by
  have hr : 0 < h / 2 := by positivity
  let diskMem := memLp_upperDiskWeight hh.le hr 2
  let rowMem := memLp_upperRowPrimitive_div h
  let disk := realWeightLp Ω diskMem
  let row := realWeightLp Ω rowMem
  have split : upperDefectWeightLp Ω hh hr = disk - row := by
    apply Lp.ext
    filter_upwards [(memLp_upperDefectWeight Ω hh hr).coeFn_toLp, Lp.coeFn_sub disk row,
      coe_realWeightLp Ω diskMem, coe_realWeightLp Ω rowMem] with z hw hs hd ht
    change (memLp_upperDefectWeight Ω hh hr).toLp _ z = (disk - row) z
    rw [hs, hw]
    change _ = realWeightLp Ω diskMem z - realWeightLp Ω rowMem z
    rw [hd, ht]
    simp [upperDefectWeight]
  have disk_bound : ‖disk‖ ≤ 2 / h :=
    norm_realWeightLp_le Ω diskMem (by positivity) (integral_upperDiskWeight_half_sq_le hh)
  have row_bound : ‖row‖ ≤ 1 / h := by
    apply norm_realWeightLp_le Ω rowMem (by positivity)
    simp only [div_pow, integral_div, integral_upperRowPrimitive_sq hh, one_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg h)
  calc
    ‖upperDefectWeightLp Ω hh hr‖ = ‖disk - row‖ := by rw [split]
    _ ≤ ‖disk‖ + ‖row‖ := norm_sub_le _ _
    _ ≤ 2 / h + 1 / h := add_le_add disk_bound row_bound
    _ = 3 / h := by ring

end

end Navier.HangingFaceFlux
