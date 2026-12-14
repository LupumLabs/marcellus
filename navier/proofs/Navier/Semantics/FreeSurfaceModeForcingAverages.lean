import Navier.Semantics.FreeSurfaceModeEvolutionHistory
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual uniform-cell Bochner averages on every physical nonzero mode.
The admitted load class is temporal L2 in the genuine velocity form dual. -/

namespace Navier.Semantics.FreeSurfaceModeForcingAverages

open Set Filter MeasureTheory FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceHilbertTimeReconstruction
open FreeSurfaceModeEvolutionHistory
open scoped BigOperators Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def width (a b : ℝ) (n : ℕ) : ℝ := (b - a) / ((n : ℝ) + 1)

theorem width_pos {a b : ℝ} (ordered : a < b) (n : ℕ) : 0 < width a b n := by
  unfold width
  positivity

def schedule (a b : ℝ) (ordered : a < b) (n : ℕ) : Fin (n + 1) → {r : ℝ // 0 < r} :=
  fun _ => ⟨width a b n, width_pos ordered n⟩

theorem uniform_grid (a b : ℝ) (ordered : a < b) (n k : ℕ) (bound : k ≤ n + 1) :
    grid (schedule a b ordered n) a k bound = a + (k : ℝ) * width a b n := by
  change a + (∑ _ : Fin k, width a b n) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem uniform_finish (a b : ℝ) (ordered : a < b) (n : ℕ) :
    finish (schedule a b ordered n) a = b := by
  rw [finish, uniform_grid]
  dsimp only [width]
  push_cast
  field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]
  ring

theorem uniform_mesh (a b : ℝ) (ordered : a < b) (n : ℕ) :
    mesh (schedule a b ordered n) = width a b n := by
  unfold mesh
  rw [dif_pos ⟨0, Finset.mem_univ _⟩]
  exact Finset.sup'_const _ _

theorem width_tendsto (a b : ℝ) : Tendsto (width a b) atTop (𝓝 0) := by
  have limit := (tendsto_const_nhds (x := b - a)).mul
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  convert limit using 1
  · funext n
    simp only [width, div_eq_mul_inv, one_mul]
  · simp only [mul_zero]

theorem uniform_cell_bounds (a b : ℝ) (ordered : a < b) (n : ℕ) (i : Fin (n + 1)) :
    a ≤ cellStart (schedule a b ordered n) a i ∧
      cellEnd (schedule a b ordered n) a i ≤ b := by
  have left := grid_mono (schedule a b ordered n) a 0 i (Nat.zero_le _) i.isLt.le (Nat.zero_le _)
  have right := grid_mono (schedule a b ordered n) a (i + 1) (n + 1)
    (Nat.succ_le_of_lt i.isLt) le_rfl (Nat.succ_le_of_lt i.isLt)
  rw [grid_zero] at left
  change cellEnd (schedule a b ordered n) a i ≤ finish (schedule a b ordered n) a at right
  rw [uniform_finish] at right
  exact ⟨left, right⟩

def cellAverage (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) (i : Fin (n + 1)) : StrongDual ℝ (V p k) :=
  (width a b n)⁻¹ • ∫ t, f t ∂timeMeasure
    (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i)

def averagedLoad (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) (t : ℝ) : StrongDual ℝ (V p k) :=
  stepLoad p k (schedule a b ordered n) (cellAverage p k a b ordered f n) a t

theorem cell_mass (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) (i : Fin (n + 1)) :
    width a b n • cellAverage p k a b ordered f n i =
      ∫ t in cell (schedule a b ordered n) a i, f t := by
  rw [cellAverage, smul_smul, mul_inv_cancel₀ (width_pos ordered n).ne', one_smul]
  exact integral_Icc_eq_integral_Ioc

theorem cellAverage_congr_ae (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} (same : f =ᵐ[timeMeasure a b] g)
    (n : ℕ) (i : Fin (n + 1)) : cellAverage p k a b ordered f n i = cellAverage p k a b ordered g n i := by
  apply congrArg ((width a b n)⁻¹ • ·)
  apply integral_congr_ae
  obtain ⟨left, right⟩ := uniform_cell_bounds a b ordered n i
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc left right) same

theorem averagedLoad_congr_ae (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p k)} (same : f =ᵐ[timeMeasure a b] g) (n : ℕ) :
    averagedLoad p k a b ordered f n = averagedLoad p k a b ordered g n := by
  have equal : cellAverage p k a b ordered f n = cellAverage p k a b ordered g n :=
    funext (cellAverage_congr_ae p k a b ordered same n)
  unfold averagedLoad
  rw [equal]

private theorem cell_memL2 {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (ordered : a < b)
    {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ) (i : Fin (n + 1)) :
    MemLp f 2 (timeMeasure (cellStart (schedule a b ordered n) a i)
      (cellEnd (schedule a b ordered n) a i)) := by
  obtain ⟨left, right⟩ := uniform_cell_bounds a b ordered n i
  exact hf.mono_measure (Measure.restrict_mono (Icc_subset_Icc left right) le_rfl)

private theorem integral_norm_le_sqrt {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (ordered : a ≤ b) :
    (∫ t, ‖f t‖ ∂timeMeasure a b) ≤ Real.sqrt (b - a) *
      Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ : ℝ => zero_le_one))
    (Eventually.of_forall (fun t => norm_nonneg (f t)))
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) : MemLp _ 2 (timeMeasure a b)))
    (by simpa only [ENNReal.ofReal_ofNat] using hf.norm)
  simpa only [one_mul, Real.rpow_two, one_pow, integral_const, timeMeasure,
    measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_nonneg.mpr ordered,
    max_eq_left, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] using holder

private theorem cell_average_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {f : ℝ → E} (ordered : a < b) (hf : MemLp f 2 (timeMeasure a b)) :
    (b - a) * ‖(b - a)⁻¹ • ∫ t, f t ∂timeMeasure a b‖ ^ 2 ≤
      ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b := by
  have holder := (norm_integral_le_integral_norm f).trans (integral_norm_le_sqrt hf ordered.le)
  have square := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr holder
  rw [mul_pow, Real.sq_sqrt (sub_pos.mpr ordered).le,
    Real.sq_sqrt (integral_nonneg (fun t => sq_nonneg ‖f t‖))] at square
  calc
    _ = (b - a)⁻¹ * ‖∫ t, f t ∂timeMeasure a b‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr ordered))]
      field_simp [(sub_pos.mpr ordered).ne']
    _ ≤ (b - a)⁻¹ * ((b - a) * ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) :=
      mul_le_mul_of_nonneg_left square (inv_nonneg.mpr (sub_pos.mpr ordered).le)
    _ = _ := by field_simp [(sub_pos.mpr ordered).ne']

private theorem integral_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (F : ℝ → E)
    (integrable : ∀ i, IntervalIntegrable F volume (cellStart h a i) (cellEnd h a i)) :
    (∑ i, ∫ t in cellStart h a i..cellEnd h a i, F t) = ∫ t in a..finish h a, F t := by
  have prefixes : ∀ k (bound : k ≤ n), IntervalIntegrable F volume a (grid h a k bound) ∧
      (∑ i : Fin k, ∫ t in cellStart h a (i.castLE bound)..cellEnd h a (i.castLE bound), F t) =
        ∫ t in a..grid h a k bound, F t := by
    intro k
    induction k with
    | zero =>
      intro bound
      simp only [grid_zero, Finset.univ_eq_empty, Finset.sum_empty, intervalIntegral.integral_same]
      exact ⟨IntervalIntegrable.refl, trivial⟩
    | succ k ih =>
      intro bound
      obtain ⟨previous, identity⟩ := ih (Nat.le_of_succ_le bound)
      let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
      have next := integrable i
      refine ⟨previous.trans next, ?_⟩
      rw [Fin.sum_univ_castSucc]
      change (∑ j : Fin k, ∫ t in cellStart h a (j.castLE (Nat.le_of_succ_le bound))..
        cellEnd h a (j.castLE (Nat.le_of_succ_le bound)), F t) +
        (∫ t in cellStart h a i..cellEnd h a i, F t) = _
      rw [identity]
      exact intervalIntegral.integral_add_adjacent_intervals previous next
  simpa only [finish, Fin.castLE_refl] using (prefixes n le_rfl).2

private theorem uniform_integral_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ordered : a < b) {f : ℝ → E}
    (hf : Integrable f (timeMeasure a b)) (n : ℕ) :
    (∑ i : Fin (n + 1), ∫ t, f t ∂timeMeasure (cellStart (schedule a b ordered n) a i)
      (cellEnd (schedule a b ordered n) a i)) = ∫ t, f t ∂timeMeasure a b := by
  have localIntegral (i : Fin (n + 1)) : IntervalIntegrable f volume
      (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i) := by
    obtain ⟨left, right⟩ := uniform_cell_bounds a b ordered n i
    have global : IntegrableOn f (Icc a b) := hf
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (cell_positive _ _ i).le).mpr
      (global.mono_set (Icc_subset_Icc left right))
  simp_rw [timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (cell_positive (schedule a b ordered n) a _).le]
  rw [integral_cells _ _ _ localIntegral, uniform_finish,
    intervalIntegral.integral_of_le ordered.le, ← integral_Icc_eq_integral_Ioc]

theorem loadEnergy_le (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ) :
    loadEnergy p k (schedule a b ordered n) (cellAverage p k a b ordered f n) (n + 1) le_rfl ≤
      ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b := by
  have localBound (i : Fin (n + 1)) := cell_average_energy
    (cell_positive (schedule a b ordered n) a i) (cell_memL2 ordered hf n i)
  change (∑ i, width a b n * ‖cellAverage p k a b ordered f n i‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ i : Fin (n + 1), ∫ t, ‖f t‖ ^ 2 ∂timeMeasure
        (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i) :=
      Finset.sum_le_sum fun i _ => by
        convert! localBound i using 1
        simp only [cellAverage, cellEnd_eq, add_sub_cancel_left, schedule]
    _ = _ := uniform_integral_cells ordered (hf.integrable_norm_pow (by norm_num)) n

theorem averagedLoad_memL2 (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) : MemLp (averagedLoad p k a b ordered f n) 2 (timeMeasure a b) := by
  have member := FreeSurfaceHilbertTimeReconstruction.stepLoad_memL2 (schedule a b ordered n) (cellAverage p k a b ordered f n) a
  rwa [uniform_finish] at member

theorem averagedLoad_energy (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) :
    (∫ t, ‖averagedLoad p k a b ordered f n t‖ ^ 2 ∂timeMeasure a b) =
      loadEnergy p k (schedule a b ordered n) (cellAverage p k a b ordered f n) (n + 1) le_rfl := by
  have identity := FreeSurfaceHilbertTimeReconstruction.stepLoad_quadrature (schedule a b ordered n) (cellAverage p k a b ordered f n) a
  rwa [uniform_finish] at identity

theorem averagedLoad_energy_le (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ) :
    (∫ t, ‖averagedLoad p k a b ordered f n t‖ ^ 2 ∂timeMeasure a b) ≤
      ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b := by
  rw [averagedLoad_energy]
  exact loadEnergy_le p k a b ordered f hf n

theorem averagedLoad_on_cell (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) (i : Fin (n + 1)) {t : ℝ}
    (member : t ∈ cell (schedule a b ordered n) a i) :
    averagedLoad p k a b ordered f n t = cellAverage p k a b ordered f n i :=
  FreeSurfaceHilbertTimeReconstruction.stepLoad_on_cell (schedule a b ordered n)
    (cellAverage p k a b ordered f n) a i member

private theorem averagedLoad_cell_ae (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (n : ℕ) (i : Fin (n + 1)) :
    averagedLoad p k a b ordered f n =ᵐ[timeMeasure (cellStart (schedule a b ordered n) a i)
      (cellEnd (schedule a b ordered n) a i)] fun _ => cellAverage p k a b ordered f n i := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne (cellStart (schedule a b ordered n) a i))] with t member different
  exact averagedLoad_on_cell p k a b ordered f n i ⟨lt_of_le_of_ne member.1 different.symm, member.2⟩

private theorem continuousOn_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (continuous : ContinuousOn f (Icc a b)) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t member
  exact bound t member

private theorem test_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b))
    {θ : ℝ → ℝ} (continuous : ContinuousOn θ (Icc a b)) :
    Integrable (fun t => θ t • f t) (timeMeasure a b) :=
  memLp_one_iff_integrable.mp
    (show MemLp (fun t => θ t • f t) 1 (timeMeasure a b) from hf.smul (continuousOn_memL2 continuous))

private theorem time_mass {a b : ℝ} (ordered : a ≤ b) : (timeMeasure a b).real univ = b - a := by
  rw [timeMeasure, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le ordered]

theorem cellAverage_const (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : StrongDual ℝ (V p k)) (n : ℕ) (i : Fin (n + 1)) :
    cellAverage p k a b ordered (fun _ => f) n i = f := by
  rw [cellAverage, integral_const, time_mass (cell_positive (schedule a b ordered n) a i).le,
    cellEnd_eq, add_sub_cancel_left]
  change (width a b n)⁻¹ • (width a b n • f) = f
  rw [smul_smul, inv_mul_cancel₀ (width_pos ordered n).ne', one_smul]

private theorem cell_test_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (ordered : a < b) {f : ℝ → E} (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (C : ℝ) (nonnegative : 0 ≤ C)
    (bound : ∀ t ∈ Icc a b, ‖deriv θ t‖ ≤ C) :
    ‖(∫ t, θ t • ((b - a)⁻¹ • ∫ s, f s ∂timeMeasure a b) ∂timeMeasure a b) -
      (∫ t, θ t • f t ∂timeMeasure a b)‖ ≤
      (b - a) * C * ∫ t, ‖f t‖ ∂timeMeasure a b := by
  let μ := timeMeasure a b
  let meanθ : ℝ := (b - a)⁻¹ * ∫ t, θ t ∂μ
  have scalarIntegrable : Integrable θ μ := smooth.continuous.integrableOn_Icc
  have forcingIntegrable : Integrable f μ := hf.integrable (by norm_num)
  have productIntegrable : Integrable (fun t => θ t • f t) μ :=
    test_integrable hf smooth.continuous.continuousOn
  have oscillation {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      ‖θ s - θ t‖ ≤ C * (b - a) := by
    have lipschitz := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x (_ : x ∈ Icc a b) => (smooth.differentiable (by norm_num)).differentiableAt)
      bound (convex_Icc a b) ht hs
    refine lipschitz.trans (mul_le_mul_of_nonneg_left ?_ nonnegative)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have meanBound {t : ℝ} (member : t ∈ Icc a b) : ‖meanθ - θ t‖ ≤ C * (b - a) := by
    have centered : meanθ - θ t = (b - a)⁻¹ * ∫ s, (θ s - θ t) ∂μ := by
      rw [integral_sub scalarIntegrable (integrable_const _), integral_const, time_mass ordered.le]
      dsimp only [meanθ]
      simp only [smul_eq_mul]
      field_simp [(sub_pos.mpr ordered).ne']
    rw [centered, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sub_pos.mpr ordered))]
    have integralBound : ‖∫ s, (θ s - θ t) ∂μ‖ ≤ (C * (b - a)) * (b - a) := by
      have result := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s : ℝ => θ s - θ t)
        (C := C * (b - a)) ?_
      · simpa only [μ, time_mass ordered.le] using result
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact oscillation hs member
    calc
      _ ≤ (b - a)⁻¹ * ((C * (b - a)) * (b - a)) :=
        mul_le_mul_of_nonneg_left integralBound (inv_nonneg.mpr (sub_pos.mpr ordered).le)
      _ = _ := by field_simp [(sub_pos.mpr ordered).ne']
  have centeredIdentity :
      (∫ t, θ t • ((b - a)⁻¹ • ∫ s, f s ∂μ) ∂μ) - (∫ t, θ t • f t ∂μ) =
        ∫ t, (meanθ - θ t) • f t ∂μ := by
    simp_rw [sub_smul]
    have meanIntegrable : Integrable (fun t => meanθ • f t) μ := forcingIntegrable.smul meanθ
    rw [integral_sub meanIntegrable productIntegrable,
      integral_smul, integral_smul_const, smul_smul]
    dsimp only [meanθ]
    rw [mul_comm (∫ t, θ t ∂μ) (b - a)⁻¹]
  rw [centeredIdentity]
  calc
    _ ≤ ∫ t, (C * (b - a)) * ‖f t‖ ∂μ := by
      apply norm_integral_le_of_norm_le (forcingIntegrable.norm.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t member
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (meanBound member) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

theorem test_error_L1 (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (C : ℝ) (nonnegative : 0 ≤ C)
    (bound : ∀ t ∈ Icc a b, ‖deriv θ t‖ ≤ C) (n : ℕ) :
    ‖(∫ t, θ t • averagedLoad p k a b ordered f n t ∂timeMeasure a b) -
      (∫ t, θ t • f t ∂timeMeasure a b)‖ ≤
      width a b n * C * ∫ t, ‖f t‖ ∂timeMeasure a b := by
  have left := uniform_integral_cells ordered
    (test_integrable (averagedLoad_memL2 p k a b ordered f n) smooth.continuous.continuousOn) n
  have right := uniform_integral_cells ordered (test_integrable hf smooth.continuous.continuousOn) n
  rw [← left, ← right, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin (n + 1), ‖(∫ t, θ t • averagedLoad p k a b ordered f n t ∂timeMeasure
          (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i)) -
        (∫ t, θ t • f t ∂timeMeasure (cellStart (schedule a b ordered n) a i)
          (cellEnd (schedule a b ordered n) a i))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (n + 1), (width a b n * C) * ∫ t, ‖f t‖ ∂timeMeasure
        (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i) := by
      apply Finset.sum_le_sum
      intro i _
      have same : (∫ t, θ t • averagedLoad p k a b ordered f n t ∂timeMeasure
          (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i)) =
          ∫ t, θ t • cellAverage p k a b ordered f n i ∂timeMeasure
          (cellStart (schedule a b ordered n) a i) (cellEnd (schedule a b ordered n) a i) :=
        integral_congr_ae ((averagedLoad_cell_ae p k a b ordered f n i).mono fun t h => congrArg (θ t • ·) h)
      rw [same]
      obtain ⟨lo, hi⟩ := uniform_cell_bounds a b ordered n i
      have localBound := cell_test_error (cell_positive (schedule a b ordered n) a i)
        (cell_memL2 ordered hf n i) θ smooth C nonnegative
        (fun t member => bound t ⟨lo.trans member.1, member.2.trans hi⟩)
      convert! localBound using 1 <;> simp only [cellAverage, cellEnd_eq, add_sub_cancel_left, schedule]
    _ = _ := by
      rw [← Finset.mul_sum, uniform_integral_cells ordered (hf.integrable (by norm_num)).norm n]

theorem test_error_L2 (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (C : ℝ) (nonnegative : 0 ≤ C)
    (bound : ∀ t ∈ Icc a b, ‖deriv θ t‖ ≤ C) (n : ℕ) :
    ‖(∫ t, θ t • averagedLoad p k a b ordered f n t ∂timeMeasure a b) -
      (∫ t, θ t • f t ∂timeMeasure a b)‖ ≤
      width a b n * C * Real.sqrt (b - a) * Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) := by
  refine (test_error_L1 p k a b ordered f hf θ smooth C nonnegative bound n).trans ?_
  have result := mul_le_mul_of_nonneg_left (integral_norm_le_sqrt hf ordered.le)
    (mul_nonneg (width_pos ordered n).le nonnegative)
  simpa only [mul_assoc] using result

theorem test_consistency (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    Tendsto (fun n => ∫ t, θ t • averagedLoad p k a b ordered f n t ∂timeMeasure a b) atTop
      (𝓝 (∫ t, θ t • f t ∂timeMeasure a b)) := by
  obtain ⟨C, derivativeBound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smooth.continuous_deriv (by norm_num)).continuousOn
  have bound := test_error_L1 p k a b ordered f hf θ smooth (max 0 C) (le_max_left _ _)
    (fun t member => (derivativeBound t member).trans (le_max_right _ _))
  have limit : Tendsto (fun n => width a b n * max 0 C * ∫ t, ‖f t‖ ∂timeMeasure a b) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((width_tendsto a b).mul_const (max 0 C)).mul_const
      (∫ t, ‖f t‖ ∂timeMeasure a b)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) bound limit)

theorem reconstruction_mismatch_bound (p : Point) (k : Frequency) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p k)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p k) (n : ℕ) :
    (∫ t, ‖affineState p k (schedule a b ordered n) (cellAverage p k a b ordered f n) initial a t -
      stateInclusion p k (rightForm p k (schedule a b ordered n) (cellAverage p k a b ordered f n) initial a t)‖ ^ 2
      ∂timeMeasure a b) ≤
      width a b n / 3 * (‖initial‖ ^ 2 + (∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) / 2) := by
  have estimate := mismatch_bound p k (schedule a b ordered n) (cellAverage p k a b ordered f n) initial a
  rw [uniform_finish, uniform_mesh] at estimate
  refine estimate.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (width_pos ordered n).le (by norm_num)))
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (loadEnergy_le p k a b ordered f hf n)
    (by norm_num : (0 : ℝ) ≤ 2))

end
end Navier.Semantics.FreeSurfaceModeForcingAverages
