import Navier.Semantics.FreeSurfaceEvolutionForcingAverages
import Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions

/-! Exact averages of signed, rough and null-edited physical momentum loads. -/

namespace Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceTimeRegularization FreeSurfaceSourceReconstruction FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceEvolutionDiscreteHistory FreeSurfaceEvolutionTimeReconstruction FreeSurfaceEvolutionForcingAverages
open scoped BigOperators Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

private theorem continuous_memL2 {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (continuous : Continuous f) : MemLp f 2 (timeMeasure a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t member
  exact bound t member

private theorem zero_coefficients (p : Point) (a b : ℝ) (ordered : a < b)
    {f : ℝ → StrongDual ℝ (V p)} (n : ℕ) (zero : ∀ i, cellAverage p a b ordered f n i = 0) :
    ∀ t, averagedLoad p a b ordered f n t = 0 := by
  intro t
  change (∑ i : Fin (n + 1), (cell (schedule a b ordered n) a i).indicator
    (fun _ => cellAverage p a b ordered f n i) t) = 0
  simp only [zero, Set.indicator_zero, Finset.sum_const_zero]

theorem zero_load_is_zero_on_every_grid (p : Point) (a b : ℝ) (ordered : a < b) (n : ℕ) :
    (∀ i, cellAverage p a b ordered (fun _ => 0) n i = 0) ∧
      (∀ t, averagedLoad p a b ordered (fun _ => 0) n t = 0) := by
  have coefficients := cellAverage_const p a b ordered 0 n
  exact ⟨coefficients, zero_coefficients p a b ordered n coefficients⟩

theorem constant_load_has_exact_input_energy (p : Point) (a b : ℝ) (ordered : a < b)
    (load : StrongDual ℝ (V p)) (n : ℕ) :
    (∀ i, cellAverage p a b ordered (fun _ => load) n i = load) ∧
      (∫ t, ‖averagedLoad p a b ordered (fun _ => load) n t‖ ^ 2 ∂timeMeasure a b) =
        (b - a) * ‖load‖ ^ 2 := by
  refine ⟨cellAverage_const p a b ordered load n, ?_⟩
  rw [averagedLoad_energy]
  change (∑ i : Fin (n + 1), width a b n * ‖cellAverage p a b ordered (fun _ => load) n i‖ ^ 2) = _
  simp only [cellAverage_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold width
  push_cast
  field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]

theorem zero_index_means_one_positive_cell (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) :
    width a b 0 = b - a ∧ cellStart (schedule a b ordered 0) a 0 = a ∧
      cellEnd (schedule a b ordered 0) a 0 = b ∧
      cellAverage p a b ordered f 0 0 = (b - a)⁻¹ • ∫ t, f t ∂timeMeasure a b := by
  have start : cellStart (schedule a b ordered 0) a 0 = a := grid_zero _ _
  have stop : cellEnd (schedule a b ordered 0) a 0 = b := uniform_finish a b ordered 0
  refine ⟨by norm_num [width], start, stop, ?_⟩
  rw [cellAverage, start, stop]
  norm_num [width]

theorem signed_affine_load_has_nonzero_negative_test_discrepancy (p : Point) :
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let f : ℝ → StrongDual ℝ (V p) := fun t => t • load
    load ≠ 0 ∧ MemLp f 2 (timeMeasure (-1) 1) ∧
      (∀ t, averagedLoad p (-1) 1 (by norm_num) f 0 t = 0) ∧
      ((∫ t, t • averagedLoad p (-1) 1 (by norm_num) f 0 t ∂timeMeasure (-1) 1) -
        (∫ t, t • f t ∂timeMeasure (-1) 1)) = (-2 / 3 : ℝ) • load ∧
      (-2 / 3 : ℝ) • load ≠ 0 := by
  intro load f
  have nonzero : load ≠ 0 := (signed_joint_physical_load_is_nonzero p).1
  have firstMoment : (∫ t : ℝ, t ∂timeMeasure (-1) 1) = 0 := by
    rw [timeMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
    norm_num
  have secondMoment : (∫ t : ℝ, t ^ 2 ∂timeMeasure (-1) 1) = 2 / 3 := by
    rw [timeMeasure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
    norm_num
  have averagesZero : ∀ i, cellAverage p (-1) 1 (by norm_num) f 0 i = 0 := by
    intro i
    have uniqueIndex : i = 0 := Fin.eq_zero i
    subst i
    rw [(zero_index_means_one_positive_cell p (-1) 1 (by norm_num) f).2.2.2]
    dsimp only [f]
    rw [integral_smul_const, firstMoment, zero_smul, smul_zero]
  have stepsZero := zero_coefficients p (-1) 1 (by norm_num) 0 averagesZero
  refine ⟨nonzero, continuous_memL2 (continuous_id.smul continuous_const), stepsZero, ?_, ?_⟩
  · simp_rw [stepsZero, smul_zero, integral_zero, zero_sub]
    dsimp only [f]
    simp_rw [smul_smul, ← pow_two]
    rw [integral_smul_const, secondMoment]
    simpa only [neg_div] using (neg_smul (2 / 3 : ℝ) load).symm
  · exact smul_ne_zero (by norm_num) nonzero

theorem discontinuous_indicator_load_is_admitted_to_averaging (p : Point) (load : StrongDual ℝ (V p)) :
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator (fun _ => load)
    MemLp f 2 (timeMeasure 0 2) ∧
      cellAverage p 0 2 (by norm_num) f 0 0 = (1 / 2 : ℝ) • load ∧ f 1 = load ∧ f (3 / 2) = 0 := by
  intro f
  have localIntegral : (∫ t, f t ∂timeMeasure 0 2) = load := by
    rw [timeMeasure, setIntegral_indicator measurableSet_Ioc]
    have intersection : Icc (0 : ℝ) 2 ∩ Ioc 0 1 = Ioc 0 1 := by
      apply inter_eq_right.mpr
      intro t member
      exact ⟨member.1.le, member.2.trans (by norm_num)⟩
    rw [intersection, setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, one_smul]
  refine ⟨MemLp.indicator measurableSet_Ioc (memLp_const load), ?_, ?_, ?_⟩
  · rw [(zero_index_means_one_positive_cell p 0 2 (by norm_num) f).2.2.2, localIntegral]
    norm_num
  · exact Set.indicator_of_mem (by norm_num) _
  · exact Set.indicator_of_notMem (by norm_num) _

theorem rough_load_linear_test_converges (p : Point) (load : StrongDual ℝ (V p)) :
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator (fun _ => load)
    Tendsto (fun n => ∫ t, t • averagedLoad p 0 2 (by norm_num) f n t ∂timeMeasure 0 2) atTop
      (𝓝 ((1 / 2 : ℝ) • load)) := by
  intro f
  have membership : MemLp f 2 (timeMeasure 0 2) :=
    (discontinuous_indicator_load_is_admitted_to_averaging p load).1
  have target : (∫ t, t • f t ∂timeMeasure 0 2) = (1 / 2 : ℝ) • load := by
    have pointwise : (fun t : ℝ => t • f t) = (Ioc (0 : ℝ) 1).indicator (fun t => t • load) := by
      funext t
      by_cases member : t ∈ Ioc (0 : ℝ) 1
      · simp only [f, Set.indicator_of_mem member]
      · simp only [f, Set.indicator_of_notMem member, smul_zero]
    rw [pointwise, timeMeasure, setIntegral_indicator measurableSet_Ioc]
    have intersection : Icc (0 : ℝ) 2 ∩ Ioc 0 1 = Ioc 0 1 := by
      apply inter_eq_right.mpr
      intro t member
      exact ⟨member.1.le, member.2.trans (by norm_num)⟩
    rw [intersection, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_smul_const, integral_id]
    norm_num
  have convergence := test_consistency p 0 2 (by norm_num) f membership id contDiff_id
  simpa only [id_eq, target] using convergence

theorem null_endpoint_edit_changes_no_average_or_step (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (edited : StrongDual ℝ (V p)) :
    MemLp (Function.update f a edited) 2 (timeMeasure a b) ∧
      (∀ n i, cellAverage p a b ordered (Function.update f a edited) n i = cellAverage p a b ordered f n i) ∧
      (∀ n, averagedLoad p a b ordered (Function.update f a edited) n = averagedLoad p a b ordered f n) := by
  classical
  have same : Function.update f a edited =ᵐ[timeMeasure a b] f := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with t different
    rw [Function.update_of_ne different]
  exact ⟨hf.ae_eq same.symm, cellAverage_congr_ae p a b ordered same, averagedLoad_congr_ae p a b ordered same⟩

theorem actual_averaged_reconstruction_keeps_arbitrary_X_initial (p : Point)
    (a b : ℝ) (ordered : a < b) (load : StrongDual ℝ (V p)) (initial : X p) (n : ℕ) :
    (∫ t, ‖affineState p (schedule a b ordered n) (cellAverage p a b ordered (fun _ => load) n) initial a t -
      stateInclusion p (rightForm p (schedule a b ordered n)
        (cellAverage p a b ordered (fun _ => load) n) initial a t)‖ ^ 2 ∂timeMeasure a b) ≤
      width a b n / 3 * (‖initial‖ ^ 2 + (b - a) * ‖load‖ ^ 2 / 2) := by
  have bound := reconstruction_mismatch_bound p a b ordered (fun _ => load) (memLp_const load) initial n
  simpa only [integral_const, timeMeasure, measureReal_restrict_apply_univ,
    Real.volume_real_Icc_of_le ordered.le, smul_eq_mul] using bound

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (a b : ℝ) (n : ℕ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width

example : ∀ {a b : ℝ} (ordered : a < b) (n : ℕ),
    0 < width a b n :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width_pos

example : ∀ (a b : ℝ) (ordered : a < b) (n : ℕ),
    Fin (n + 1) → {r : ℝ // 0 < r} :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.schedule

example : ∀ (a b : ℝ) (ordered : a < b) (n k : ℕ) (bound : k ≤ n + 1),
    grid (schedule a b ordered n) a k bound = a + (k : ℝ) * width a b n :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_grid

example : ∀ (a b : ℝ) (ordered : a < b) (n : ℕ),
    finish (schedule a b ordered n) a = b :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_finish

example : ∀ (a b : ℝ) (ordered : a < b) (n : ℕ),
    mesh (schedule a b ordered n) = width a b n :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_mesh

example : ∀ (a b : ℝ),
    Tendsto (width a b) atTop (𝓝 0) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width_tendsto

example : ∀ (a b : ℝ) (ordered : a < b) (n : ℕ) (i : Fin (n + 1)),
    a ≤ cellStart (schedule a b ordered n) a i ∧
      cellEnd (schedule a b ordered n) a i ≤ b :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_cell_bounds

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (n : ℕ) (i : Fin (n + 1)),
    StrongDual ℝ (V p) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (n : ℕ) (t : ℝ),
    StrongDual ℝ (V p) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (n : ℕ) (i : Fin (n + 1)),
    width a b n • cellAverage p a b ordered f n i =
      ∫ t in cell (schedule a b ordered n) a i, f t :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cell_mass

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p)} (same : f =ᵐ[timeMeasure a b] g)
    (n : ℕ) (i : Fin (n + 1)),
    cellAverage p a b ordered f n i = cellAverage p a b ordered g n i :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage_congr_ae

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    {f g : ℝ → StrongDual ℝ (V p)} (same : f =ᵐ[timeMeasure a b] g) (n : ℕ),
    averagedLoad p a b ordered f n = averagedLoad p a b ordered g n :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_congr_ae

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ),
    loadEnergy p (schedule a b ordered n) (cellAverage p a b ordered f n) (n + 1) le_rfl ≤
      ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.loadEnergy_le

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (n : ℕ),
    MemLp (averagedLoad p a b ordered f n) 2 (timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_memL2

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (n : ℕ),
    (∫ t, ‖averagedLoad p a b ordered f n t‖ ^ 2 ∂timeMeasure a b) =
      loadEnergy p (schedule a b ordered n) (cellAverage p a b ordered f n) (n + 1) le_rfl :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_energy

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (n : ℕ),
    (∫ t, ‖averagedLoad p a b ordered f n t‖ ^ 2 ∂timeMeasure a b) ≤
      ∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_energy_le

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (n : ℕ) (i : Fin (n + 1)) {t : ℝ}
    (member : t ∈ cell (schedule a b ordered n) a i),
    averagedLoad p a b ordered f n t = cellAverage p a b ordered f n i :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_on_cell

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : StrongDual ℝ (V p)) (n : ℕ) (i : Fin (n + 1)),
    cellAverage p a b ordered (fun _ => f) n i = f :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage_const

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (C : ℝ) (nonnegative : 0 ≤ C)
    (bound : ∀ t ∈ Icc a b, ‖deriv θ t‖ ≤ C) (n : ℕ),
    ‖(∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) -
      (∫ t, θ t • f t ∂timeMeasure a b)‖ ≤
      width a b n * C * ∫ t, ‖f t‖ ∂timeMeasure a b :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_error_L1

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (C : ℝ) (nonnegative : 0 ≤ C)
    (bound : ∀ t ∈ Icc a b, ‖deriv θ t‖ ≤ C) (n : ℕ),
    ‖(∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) -
      (∫ t, θ t • f t ∂timeMeasure a b)‖ ≤
      width a b n * C * Real.sqrt (b - a) * Real.sqrt (∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_error_L2

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ),
    Tendsto (fun n => ∫ t, θ t • averagedLoad p a b ordered f n t ∂timeMeasure a b) atTop
      (𝓝 (∫ t, θ t • f t ∂timeMeasure a b)) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_consistency

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b)) (initial : X p) (n : ℕ),
    (∫ t, ‖affineState p (schedule a b ordered n) (cellAverage p a b ordered f n) initial a t -
      stateInclusion p (rightForm p (schedule a b ordered n) (cellAverage p a b ordered f n) initial a t)‖ ^ 2
      ∂timeMeasure a b) ≤
      width a b n / 3 * (‖initial‖ ^ 2 + (∫ t, ‖f t‖ ^ 2 ∂timeMeasure a b) / 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAverages.reconstruction_mismatch_bound

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b) (n : ℕ),
    (∀ i, cellAverage p a b ordered (fun _ => 0) n i = 0) ∧
      (∀ t, averagedLoad p a b ordered (fun _ => 0) n t = 0) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.zero_load_is_zero_on_every_grid

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (load : StrongDual ℝ (V p)) (n : ℕ),
    (∀ i, cellAverage p a b ordered (fun _ => load) n i = load) ∧
      (∫ t, ‖averagedLoad p a b ordered (fun _ => load) n t‖ ^ 2 ∂timeMeasure a b) =
        (b - a) * ‖load‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.constant_load_has_exact_input_energy

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)),
    width a b 0 = b - a ∧ cellStart (schedule a b ordered 0) a 0 = a ∧
      cellEnd (schedule a b ordered 0) a 0 = b ∧
      cellAverage p a b ordered f 0 0 = (b - a)⁻¹ • ∫ t, f t ∂timeMeasure a b :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.zero_index_means_one_positive_cell

example : ∀ (p : Point),
    let load := normalForceDual p (kappa p.1 • signedHeight)
    let f : ℝ → StrongDual ℝ (V p) := fun t => t • load
    load ≠ 0 ∧ MemLp f 2 (timeMeasure (-1) 1) ∧
      (∀ t, averagedLoad p (-1) 1 (by norm_num) f 0 t = 0) ∧
      ((∫ t, t • averagedLoad p (-1) 1 (by norm_num) f 0 t ∂timeMeasure (-1) 1) -
        (∫ t, t • f t ∂timeMeasure (-1) 1)) = (-2 / 3 : ℝ) • load ∧
      (-2 / 3 : ℝ) • load ≠ 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.signed_affine_load_has_nonzero_negative_test_discrepancy

example : ∀ (p : Point) (load : StrongDual ℝ (V p)),
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator (fun _ => load)
    MemLp f 2 (timeMeasure 0 2) ∧
      cellAverage p 0 2 (by norm_num) f 0 0 = (1 / 2 : ℝ) • load ∧ f 1 = load ∧ f (3 / 2) = 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.discontinuous_indicator_load_is_admitted_to_averaging

example : ∀ (p : Point) (load : StrongDual ℝ (V p)),
    let f : ℝ → StrongDual ℝ (V p) := (Ioc (0 : ℝ) 1).indicator (fun _ => load)
    Tendsto (fun n => ∫ t, t • averagedLoad p 0 2 (by norm_num) f n t ∂timeMeasure 0 2) atTop
      (𝓝 ((1 / 2 : ℝ) • load)) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.rough_load_linear_test_converges

example : ∀ (p : Point) (a b : ℝ) (ordered : a < b)
    (f : ℝ → StrongDual ℝ (V p)) (hf : MemLp f 2 (timeMeasure a b))
    (edited : StrongDual ℝ (V p)),
    MemLp (Function.update f a edited) 2 (timeMeasure a b) ∧
      (∀ n i, cellAverage p a b ordered (Function.update f a edited) n i = cellAverage p a b ordered f n i) ∧
      (∀ n, averagedLoad p a b ordered (Function.update f a edited) n = averagedLoad p a b ordered f n) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.null_endpoint_edit_changes_no_average_or_step

example : ∀ (p : Point)
    (a b : ℝ) (ordered : a < b) (load : StrongDual ℝ (V p)) (initial : X p) (n : ℕ),
    (∫ t, ‖affineState p (schedule a b ordered n) (cellAverage p a b ordered (fun _ => load) n) initial a t -
      stateInclusion p (rightForm p (schedule a b ordered n)
        (cellAverage p a b ordered (fun _ => load) n) initial a t)‖ ^ 2 ∂timeMeasure a b) ≤
      width a b n / 3 * (‖initial‖ ^ 2 + (b - a) * ‖load‖ ^ 2 / 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.actual_averaged_reconstruction_keeps_arbitrary_X_initial

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width_pos

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.schedule

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_grid

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_finish

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_mesh

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.width_tendsto

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_cell_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.uniform_cell_bounds

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cell_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cell_mass

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage_congr_ae

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_congr_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_congr_ae

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.loadEnergy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.loadEnergy_le

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_energy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_energy_le

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.averagedLoad_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.cellAverage_const

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_error_L1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_error_L1

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_error_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_error_L2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.test_consistency

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAverages.reconstruction_mismatch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAverages.reconstruction_mismatch_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.zero_load_is_zero_on_every_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.zero_load_is_zero_on_every_grid

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.constant_load_has_exact_input_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.constant_load_has_exact_input_energy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.zero_index_means_one_positive_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.zero_index_means_one_positive_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.signed_affine_load_has_nonzero_negative_test_discrepancy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.signed_affine_load_has_nonzero_negative_test_discrepancy

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.discontinuous_indicator_load_is_admitted_to_averaging' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.discontinuous_indicator_load_is_admitted_to_averaging

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.rough_load_linear_test_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.rough_load_linear_test_converges

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.null_endpoint_edit_changes_no_average_or_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.null_endpoint_edit_changes_no_average_or_step

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.actual_averaged_reconstruction_keeps_arbitrary_X_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionForcingAveragesRegressions.actual_averaged_reconstruction_keeps_arbitrary_X_initial
