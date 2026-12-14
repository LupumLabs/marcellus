import Navier.Semantics.DriftNearUniformImplicitHistory

/-! The variable-coefficient implicit history tested against physical-time functions. -/

namespace Navier.Semantics.DriftNearUniformImplicitTests

open Set Filter MeasureTheory
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformImplicitStep (fluxMap fluxMap_coe)
open DriftNearUniformSlab (SlabL2 inclusion traceAt)
open DriftNearUniformWeakEnergy (weakRhs)
open DriftNearUniformImplicitHistory
open FreeSurfaceHilbertTimeRegularization (timeMeasure pivot pivot_norm_le)
open FreeSurfaceHilbertTimeReconstruction
  (grid finish cellStart cellEnd cell grid_zero cell_positive cellEnd_eq cell_subset cells_disjoint
    start_le_finish integral_cells mesh step_le_mesh)
open scoped ENNReal Topology BigOperators

set_option autoImplicit false

noncomputable section

variable {h κ B : ℝ} (data : Data h κ B)
variable {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})

private theorem sampled_action_onCell (i : Fin n) {t : ℝ} (member : t ∈ cell steps 0 i) :
    weakRhs h (stepSource data steps) (stepFlux data steps) t =
      weakRhs h (fun _ => nodeSource data steps i) (fun _ => flux data steps i) 0 := by
  simp only [weakRhs, stepSource_onCell data steps i member, stepFlux_onCell data steps i member,
    nodeSource]

private theorem sampled_action_integrableOnCell (θ : ℝ → ℝ) (continuous : Continuous θ)
    (i : Fin n) :
    IntervalIntegrable (fun t => θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t)
      volume (cellStart steps 0 i) (cellEnd steps 0 i) := by
  let Q := fun t => θ t •
    weakRhs h (fun _ => nodeSource data steps i) (fun _ => flux data steps i) 0
  apply (intervalIntegrable_congr_uIoo (g := Q) ?_).mpr
    ((continuous.smul continuous_const).intervalIntegrable _ _)
  rw [uIoo_of_le (cell_positive steps 0 i).le]
  intro t member
  dsimp only [Q]
  rw [sampled_action_onCell data steps i ⟨member.1, member.2.le⟩]

/-- Product integration on the actual closed cell. The weak action uses
the source and slope from that cell's implicit solve. -/
theorem cell_test_identity (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) (i : Fin n) :
    (∫ t in cellStart steps 0 i..cellEnd steps 0 i,
      deriv θ t • pivot (inclusion h data.depth) (affine data steps t)) +
    (∫ t in cellStart steps 0 i..cellEnd steps 0 i,
      θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t) =
    θ (cellEnd steps 0 i) • pivot (inclusion h data.depth) (affine data steps (cellEnd steps 0 i)) -
      θ (cellStart steps 0 i) • pivot (inclusion h data.depth) (affine data steps (cellStart steps 0 i)) := by
  let I := inclusion h data.depth
  have velocity : Continuous (fun t => pivot I (affine data steps t)) :=
    (pivot I).continuous.comp (affine_continuous data steps)
  have left := ((smooth.continuous_deriv (by norm_num)).smul velocity).intervalIntegrable (μ := volume)
    (cellStart steps 0 i) (cellEnd steps 0 i)
  have right := sampled_action_integrableOnCell data steps θ smooth.continuous i
  rw [← intervalIntegral.integral_add left right]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (cell_positive steps 0 i).le
    (smooth.continuous.smul velocity).continuousOn _ (left.add right)
  intro t member
  have derivative := ((smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)).smul
    (affine_dual_deriv_onCell data steps i member)
  rw [add_comm] at derivative
  simpa only [I, Pi.smul_def'] using derivative

private theorem sum_cell_boundaries {E : Type*} [AddCommGroup E] (F : ℝ → E) :
    (∑ i, (F (cellEnd steps 0 i) - F (cellStart steps 0 i))) =
      F (finish steps 0) - F 0 := by
  let values (k : ℕ) := F (grid steps 0 (min k n) (min_le_right k n))
  calc
    _ = ∑ i : Fin n, (values (i + 1) - values i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [values, cellStart, cellEnd,
        min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt)]
    _ = ∑ k ∈ Finset.range n, (values (k + 1) - values k) :=
      Fin.sum_univ_eq_sum_range (fun k => values (k + 1) - values k) n
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp only [values, min_self, Nat.zero_min, grid_zero, finish]

/-- Continuous affine node values cancel at all internal cell boundaries.
The displayed initial term is the actual from-rest state. -/
theorem boundary_formula (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ) :
    (∫ t, deriv θ t • pivot (inclusion h data.depth) (affine data steps t)
        ∂timeMeasure 0 (finish steps 0)) +
    (∫ t, θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t
        ∂timeMeasure 0 (finish steps 0)) =
    θ (finish steps 0) • pivot (inclusion h data.depth) (state data steps n le_rfl) -
      θ 0 • pivot (inclusion h data.depth) (state data steps 0 (Nat.zero_le n)) := by
  let I := inclusion h data.depth
  let F := fun t => deriv θ t • pivot I (affine data steps t)
  let G := fun t => θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t
  have continuousF : Continuous F :=
    (smooth.continuous_deriv (by norm_num)).smul ((pivot I).continuous.comp (affine_continuous data steps))
  have left := integral_cells steps 0 F fun i => continuousF.intervalIntegrable _ _
  have right := integral_cells steps 0 G (sampled_action_integrableOnCell data steps θ smooth.continuous)
  change (∫ t, F t ∂timeMeasure 0 (finish steps 0)) +
    (∫ t, G t ∂timeMeasure 0 (finish steps 0)) = _
  simp only [timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (start_le_finish steps 0)]
  rw [← left.2, ← right.2, ← Finset.sum_add_distrib]
  change (∑ i, ((∫ t in cellStart steps 0 i..cellEnd steps 0 i, F t) +
    (∫ t in cellStart steps 0 i..cellEnd steps 0 i, G t))) = _
  calc
    _ = ∑ i, (θ (cellEnd steps 0 i) • pivot I (affine data steps (cellEnd steps 0 i)) -
        θ (cellStart steps 0 i) • pivot I (affine data steps (cellStart steps 0 i))) :=
      Finset.sum_congr rfl fun i _ => cell_test_identity data steps θ smooth i
    _ = θ (finish steps 0) • pivot I (affine data steps (finish steps 0)) -
        θ 0 • pivot I (affine data steps 0) :=
      sum_cell_boundaries steps (fun t => θ t • pivot I (affine data steps t))
    _ = _ := by
      rw [affine_zero, state_zero, show affine data steps (finish steps 0) =
        state data steps n le_rfl from affine_grid data steps n le_rfl]

theorem from_rest_test_identity (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ)
    (terminal : θ (finish steps 0) = 0) :
    (∫ t, deriv θ t • pivot (inclusion h data.depth) (affine data steps t)
        ∂timeMeasure 0 (finish steps 0)) +
    (∫ t, θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t
        ∂timeMeasure 0 (finish steps 0)) = 0 := by
  rw [boundary_formula data steps θ smooth, terminal, state_zero, map_zero, zero_smul, smul_zero, sub_zero]


private abbrev timeDomain := timeMeasure 0 (finish steps 0)

private theorem memLp_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (continuous : ContinuousOn f (Icc 0 (finish steps 0))) :
    MemLp f 2 (timeDomain steps) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t inside
  exact bound t inside

private theorem memLp_onCells {E : Type*} [NormedAddCommGroup E] (values : Fin n → E) :
    MemLp (fun t => ∑ i, (cell steps 0 i).indicator (fun _ => values i) t) 2 (timeDomain steps) :=
  memLp_finsetSum Finset.univ fun i _ => MemLp.indicator measurableSet_Ioc (memLp_const (values i))

theorem stepSlope_memLp : MemLp (stepSlope data steps) 2 (timeDomain steps) :=
  memLp_onCells steps (slope data steps)

private theorem stepFlux_memLp : MemLp (stepFlux data steps) 2 (timeDomain steps) :=
  memLp_onCells steps (flux data steps)

private theorem stepSource_memLp : MemLp (stepSource data steps) 2 (timeDomain steps) :=
  memLp_onCells steps (nodeSource data steps)

private theorem in_cell {t : ℝ} (inside : t ∈ Ioc 0 (finish steps 0)) :
    ∃ i, t ∈ cell steps 0 i := by
  let nodes (k : ℕ) := grid steps 0 (min k n) (min_le_right k n)
  have last : t ≤ nodes n := by simpa only [nodes, min_self, finish] using inside.2
  have existsNode : ∃ k : ℕ, t ≤ nodes k := ⟨n, last⟩
  let k := Nat.find existsNode
  have leLast : k ≤ n := Nat.find_min' existsNode last
  have atNode : t ≤ nodes k := Nat.find_spec existsNode
  have positive : 0 < k := by
    by_contra! nonpositive
    have zero : k = 0 := Nat.eq_zero_of_le_zero nonpositive
    rw [zero] at atNode
    simp only [nodes, Nat.zero_min, grid_zero] at atNode
    exact (not_le_of_gt inside.1) atNode
  let i : Fin n := ⟨k - 1, by omega⟩
  have stepEq : (i : ℕ) + 1 = k := by dsimp only [i]; omega
  have before : nodes i < t := lt_of_not_ge (Nat.find_min existsNode (show (i : ℕ) < k by
    dsimp only [i]
    omega))
  refine ⟨i, ?_, ?_⟩
  · simpa only [nodes, min_eq_left i.isLt.le, cellStart] using before
  · rw [← stepEq] at atNode
    simpa only [nodes, min_eq_left (Nat.succ_le_of_lt i.isLt), cellEnd] using atNode

private theorem ae_in_cell : ∀ᵐ t ∂timeDomain steps, ∃ i, t ∈ cell steps 0 i := by
  change ∀ᵐ t ∂volume.restrict (Icc 0 (finish steps 0)), _
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := finish steps 0))]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact in_cell steps ht

private theorem node_distance (i : Fin n) {t : ℝ} (inside : t ∈ cell steps 0 i) :
    t ∈ Icc 0 (finish steps 0) ∧ cellEnd steps 0 i ∈ Icc 0 (finish steps 0) ∧
    dist t (cellEnd steps 0 i) ≤ mesh steps := by
  have submit := cell_subset steps 0 i inside
  have endMember := cell_subset steps 0 i
    (show cellEnd steps 0 i ∈ cell steps 0 i from ⟨cell_positive steps 0 i, le_rfl⟩)
  refine ⟨⟨submit.1.le, submit.2⟩, ⟨endMember.1.le, endMember.2⟩, ?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr inside.2)]
  exact (show cellEnd steps 0 i - t ≤ (steps i).1 by
    rw [cellEnd_eq]
    linarith only [inside.1]).trans (step_le_mesh steps i)

private theorem coefficient_bounded (t : ℝ) : MemLp (data.K t) ∞ (depthMeasure h) := by
  have slice : Continuous (data.K t) :=
    data.continuous.comp (continuous_const.prodMk continuous_id)
  refine memLp_top_of_bound slice.aestronglyMeasurable B (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (data.positive.le.trans (data.band t y).1)]
  exact (data.band t y).2

private def coefficientAt (t : ℝ) : Lp ℝ ∞ (depthMeasure h) :=
  (coefficient_bounded data t).toLp (data.K t)

private theorem coefficientAt_coe (t : ℝ) :
    ⇑(coefficientAt data t) =ᵐ[depthMeasure h] data.K t :=
  (coefficient_bounded data t).coeFn_toLp

private theorem coefficientAt_node (i : Fin n) :
    coefficientAt data (cellEnd steps 0 i) = nodeCoefficient data steps i :=
  Lp.ext ((coefficientAt_coe data _).trans (nodeCoefficient_coe data steps i).symm)

/-- The original, unsampled coefficient multiplies the same reconstructed slope. -/
def physicalFlux (t : ℝ) : SlabL2 h := fluxMap (coefficientAt data t) (stepSlope data steps t)

theorem physicalFlux_coe (t : ℝ) :
    ⇑(physicalFlux data steps t) =ᵐ[depthMeasure h] fun y => data.K t y * stepSlope data steps t y := by
  filter_upwards [fluxMap_coe (coefficientAt data t) (stepSlope data steps t),
    coefficientAt_coe data t] with y measured actual
  rw [physicalFlux, measured, actual]

private theorem flux_difference_le (s t : ℝ) (z : SlabL2 h) {C : ℝ}
    (modulus : ∀ y ∈ Icc 0 h, ‖data.K s y - data.K t y‖ ≤ C) :
    ‖fluxMap (coefficientAt data s) z - fluxMap (coefficientAt data t) z‖ ≤ C * ‖z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (fluxMap (coefficientAt data s) z) (fluxMap (coefficientAt data t) z),
    fluxMap_coe (coefficientAt data s) z, fluxMap_coe (coefficientAt data t) z,
    coefficientAt_coe data s, coefficientAt_coe data t,
    ae_restrict_mem (μ := volume) (s := Icc 0 h) measurableSet_Icc] with y diff first second ks kt inside
  rw [diff, Pi.sub_apply, first, second, ks, kt, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (modulus y inside) (norm_nonneg _)

private theorem flux_family_continuousOn (z : SlabL2 h) :
    ContinuousOn (fun t => fluxMap (coefficientAt data t) z) (Icc 0 (finish steps 0)) := by
  apply Metric.continuousOn_iff.mpr
  intro t ht ε positive
  have uniform := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 (finish steps 0) ×ˢ Icc 0 h)).uniformContinuousOn_of_continuous data.continuous.continuousOn
  obtain ⟨δ, hδ, control⟩ := Metric.uniformContinuousOn_iff.mp uniform
    (ε / (1 + ‖z‖)) (div_pos positive (by positivity))
  refine ⟨δ, hδ, fun s hs close => ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (flux_difference_le data s t z (C := ε / (1 + ‖z‖)) ?_)
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [positive]
  · intro y hy
    exact (control (s, y) ⟨hs, hy⟩ (t, y) ⟨ht, hy⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using close)).le

theorem physicalFlux_memLp : MemLp (physicalFlux data steps) 2 (timeDomain steps) := by
  have pieces : MemLp (fun t => ∑ i, (cell steps 0 i).indicator
      (fun s => fluxMap (coefficientAt data s) (slope data steps i)) t) 2 (timeDomain steps) :=
    memLp_finsetSum Finset.univ fun i _ => MemLp.indicator measurableSet_Ioc
      (memLp_continuousOn steps (flux_family_continuousOn data steps (slope data steps i)))
  apply (memLp_congr_ae ?_).mp pieces
  filter_upwards [ae_in_cell steps] with t ht
  obtain ⟨i, member⟩ := ht
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem member, physicalFlux, stepSlope_onCell data steps i member]
  · intro j _ different
    exact Set.indicator_of_notMem (fun other =>
      Set.disjoint_left.mp (cells_disjoint steps 0 different) other member) _
  · exact fun absent => False.elim (absent (Finset.mem_univ i))

private theorem slope_quadrature :
    (∫ t, ‖stepSlope data steps t‖ ^ 2 ∂timeDomain steps) =
      ∑ i, (steps i).1 * ‖slope data steps i‖ ^ 2 := by
  let F := fun t => ‖stepSlope data steps t‖ ^ 2
  have onCell (i : Fin n) : (Ioo (cellStart steps 0 i) (cellEnd steps 0 i)).EqOn F
      (fun _ => ‖slope data steps i‖ ^ 2) := by
    intro t ht
    dsimp only [F]
    rw [stepSlope_onCell data steps i ⟨ht.1, ht.2.le⟩]
  have cellIntegrable (i : Fin n) : IntervalIntegrable F volume (cellStart steps 0 i) (cellEnd steps 0 i) := by
    apply (intervalIntegrable_congr_uIoo (g := fun _ => ‖slope data steps i‖ ^ 2) ?_).mpr
      (continuous_const.intervalIntegrable _ _)
    rw [uIoo_of_le (cell_positive steps 0 i).le]
    exact onCell i
  change (∫ t, F t ∂timeDomain steps) = _
  rw [timeDomain, timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (start_le_finish steps 0), ← (integral_cells steps 0 F cellIntegrable).2]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_congr_Ioo_of_le (cell_positive steps 0 i).le (onCell i),
    intervalIntegral.integral_const, cellEnd_eq, add_sub_cancel_left, smul_eq_mul]

/-- The finite source energy on the exact right-endpoint grid. -/
def sourceEnergy : ℝ := ∑ i, (steps i).1 * (h / κ) * (nodeSource data steps i) ^ 2

theorem slope_energy_bound :
    (∫ t, ‖stepSlope data steps t‖ ^ 2 ∂timeDomain steps) ≤ sourceEnergy data steps / κ := by
  rw [slope_quadrature]
  have energy := prefix_energy data steps n le_rfl
  simp only [Fin.castLE_refl] at energy
  have increments : (0 : ℝ) ≤ ∑ i, ‖increment data steps i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  apply (le_div_iff₀ data.positive).mpr
  unfold sourceEnergy
  rw [Finset.sum_mul]
  simp_rw [show ∀ i : Fin n, (steps i).1 * ‖slope data steps i‖ ^ 2 * κ =
    (steps i).1 * κ * ‖slope data steps i‖ ^ 2 from fun _ => by ring]
  linarith only [energy, increments, sq_nonneg ‖state data steps n le_rfl‖]


private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {θ : ℝ → ℝ} (fLp : MemLp f 2 (timeDomain steps)) (test : MemLp θ 2 (timeDomain steps)) :
    Integrable (fun t => θ t • f t) (timeDomain steps) :=
  memLp_one_iff_integrable.mp (fLp.smul test)

private theorem weighted_norm_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] {f : ℝ → E} {g : ℝ → G} {θ : ℝ → ℝ} {C : ℝ}
    (fLp : MemLp f 2 (timeDomain steps)) (gLp : MemLp g 2 (timeDomain steps))
    (test : MemLp θ 2 (timeDomain steps)) (nonnegative : 0 ≤ C)
    (comparison : ∀ᵐ t ∂timeDomain steps, ‖f t‖ ≤ C * ‖g t‖) :
    ‖∫ t, θ t • f t ∂timeDomain steps‖ ≤
      C * Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeDomain steps) *
        Real.sqrt (∫ t, ‖g t‖ ^ 2 ∂timeDomain steps) := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun t => norm_nonneg (θ t)))
    (Eventually.of_forall (fun t => norm_nonneg (f t)))
    (by simpa only [ENNReal.ofReal_ofNat] using test.norm)
    (by simpa only [ENNReal.ofReal_ofNat] using fLp.norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at holder
  have squares : (∫ t, ‖f t‖ ^ 2 ∂timeDomain steps) ≤
      C ^ 2 * (∫ t, ‖g t‖ ^ 2 ∂timeDomain steps) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (fLp.integrable_norm_pow (by norm_num))
      ((gLp.integrable_norm_pow (by norm_num)).const_mul _)
    filter_upwards [comparison] with t pointwise
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (f t)) pointwise 2
  calc
    _ ≤ ∫ t, ‖θ t • f t‖ ∂timeDomain steps := norm_integral_le_integral_norm _
    _ = ∫ t, ‖θ t‖ * ‖f t‖ ∂timeDomain steps := by simp only [norm_smul]
    _ ≤ _ := holder
    _ ≤ Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeDomain steps) *
        Real.sqrt (C ^ 2 * ∫ t, ‖g t‖ ^ 2 ∂timeDomain steps) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt squares) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq nonnegative]
      ring

private def loadMap : ℝ →L[ℝ] StrongDual ℝ (SlabL2 h) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (traceAt h 0)

/-- Replacing the affine mass by its right-state values and the sampled
weak action by the actual diffusivity and flux charges three errors. The
time moduli need only apply on the original physical time-depth window. -/
theorem weak_residual_bound (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ)
    (qContinuous : ContinuousOn data.q (Icc 0 (finish steps 0))) {ωq ωK : ℝ}
    (qNonnegative : 0 ≤ ωq) (KNonnegative : 0 ≤ ωK)
    (qOscillation : ∀ s ∈ Icc 0 (finish steps 0), ∀ t ∈ Icc 0 (finish steps 0),
      dist s t ≤ mesh steps → ‖data.q s - data.q t‖ ≤ ωq)
    (KOscillation : ∀ s ∈ Icc 0 (finish steps 0), ∀ t ∈ Icc 0 (finish steps 0),
      dist s t ≤ mesh steps → ∀ y ∈ Icc 0 h, ‖data.K s y - data.K t y‖ ≤ ωK) :
    ‖(∫ t, deriv θ t • pivot (inclusion h data.depth) (stepState data steps t)
          ∂timeDomain steps) +
        (∫ t, θ t • weakRhs h data.q (physicalFlux data steps) t ∂timeDomain steps) -
          θ (finish steps 0) • pivot (inclusion h data.depth) (state data steps n le_rfl)‖ ≤
      ‖inclusion h data.depth‖ * Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeDomain steps) *
        Real.sqrt (mesh steps / 3 * sourceEnergy data steps) +
      (ωq * ‖traceAt h 0‖) * Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeDomain steps) *
        Real.sqrt (finish steps 0) +
      ωK * Real.sqrt (∫ t, ‖θ t‖ ^ 2 ∂timeDomain steps) *
        Real.sqrt (sourceEnergy data steps / κ) := by
  let I := inclusion h data.depth
  let δu (t : ℝ) := affine data steps t - stepState data steps t
  let δq (t : ℝ) := (data.q t - stepSource data steps t) • traceAt h 0
  let δF (t : ℝ) := innerSL ℝ (physicalFlux data steps t - stepFlux data steps t)
  have θLp := memLp_continuousOn steps smooth.continuous.continuousOn
  have θ'Lp := memLp_continuousOn steps (smooth.continuous_deriv (by norm_num)).continuousOn
  have stepLp : MemLp (stepState data steps) 2 (timeDomain steps) :=
    I.comp_memLp' (stepSlope_memLp data steps)
  have δuLp : MemLp δu 2 (timeDomain steps) :=
    (memLp_continuousOn steps (affine_continuous data steps).continuousOn).sub stepLp
  have massLp := (pivot I).comp_memLp' δuLp
  have δqLp : MemLp δq 2 (timeDomain steps) :=
    loadMap.comp_memLp' ((memLp_continuousOn steps qContinuous).sub (stepSource_memLp data steps))
  have δFLp : MemLp δF 2 (timeDomain steps) :=
    (innerSL ℝ).comp_memLp' ((physicalFlux_memLp data steps).sub (stepFlux_memLp data steps))
  have sampledLp : MemLp (weakRhs h (stepSource data steps) (stepFlux data steps)) 2 (timeDomain steps) :=
    (loadMap.comp_memLp' (stepSource_memLp data steps)).sub ((innerSL ℝ).comp_memLp' (stepFlux_memLp data steps))
  have massSplit :
      (∫ t, deriv θ t • pivot I (affine data steps t) ∂timeDomain steps) =
        (∫ t, deriv θ t • pivot I (stepState data steps t) ∂timeDomain steps) +
        (∫ t, deriv θ t • pivot I (δu t) ∂timeDomain steps) := by
    have stepTerm : Integrable (fun t => deriv θ t • pivot I (stepState data steps t)) (timeDomain steps) :=
      weighted_integrable steps ((pivot I).comp_memLp' stepLp) θ'Lp
    have defectTerm : Integrable (fun t => deriv θ t • pivot I (δu t)) (timeDomain steps) :=
      weighted_integrable steps massLp θ'Lp
    rw [← integral_add stepTerm defectTerm]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [δu, map_sub, smul_sub]
      abel
  have actionSplit :
      (∫ t, θ t • weakRhs h data.q (physicalFlux data steps) t ∂timeDomain steps) =
        (∫ t, θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t ∂timeDomain steps) +
        (∫ t, θ t • δq t ∂timeDomain steps) - (∫ t, θ t • δF t ∂timeDomain steps) := by
    have first := weighted_integrable steps sampledLp θLp
    have second := weighted_integrable steps δqLp θLp
    have third := weighted_integrable steps δFLp θLp
    have both : Integrable (fun t => θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t +
        θ t • δq t) (timeDomain steps) := first.add second
    rw [← integral_add first second, ← integral_sub both third]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [weakRhs, δq, δF, map_sub, sub_smul, smul_sub]
      abel
  have exactBalance := boundary_formula data steps θ smooth
  simp only [state_zero, map_zero, smul_zero, sub_zero] at exactBalance
  rw [massSplit] at exactBalance
  have massBound := weighted_norm_le steps massLp δuLp θ'Lp (norm_nonneg I)
    (Eventually.of_forall (fun t => pivot_norm_le I (δu t)))
  have massGap := gap_bound data steps
  have massFinal := massBound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt massGap)
    (mul_nonneg (norm_nonneg I) (Real.sqrt_nonneg _)))
  have sourcePointwise : ∀ᵐ t ∂timeDomain steps, ‖δq t‖ ≤ (ωq * ‖traceAt h 0‖) * ‖(1 : ℝ)‖ := by
    filter_upwards [ae_in_cell steps] with t ht
    obtain ⟨i, member⟩ := ht
    have ⟨time, node, distance⟩ := node_distance steps i member
    dsimp only [δq]
    rw [norm_smul, stepSource_onCell data steps i member, norm_one, mul_one]
    exact mul_le_mul_of_nonneg_right (qOscillation t time _ node distance) (norm_nonneg _)
  have sourceBound := weighted_norm_le steps δqLp (memLp_const (1 : ℝ)) θLp
    (mul_nonneg qNonnegative (norm_nonneg (traceAt h 0))) sourcePointwise
  have timeLength : (∫ _ : ℝ, ‖(1 : ℝ)‖ ^ 2 ∂timeDomain steps) = finish steps 0 := by
    simp [timeDomain, timeMeasure, integral_const,
      Real.volume_real_Icc_of_le (start_le_finish steps 0), smul_eq_mul]
  rw [timeLength] at sourceBound
  have fluxPointwise : ∀ᵐ t ∂timeDomain steps, ‖δF t‖ ≤ ωK * ‖stepSlope data steps t‖ := by
    filter_upwards [ae_in_cell steps] with t ht
    obtain ⟨i, member⟩ := ht
    have ⟨time, node, distance⟩ := node_distance steps i member
    dsimp only [δF]
    rw [innerSL_apply_norm, physicalFlux, stepSlope_onCell data steps i member,
      stepFlux_onCell data steps i member, flux, ← coefficientAt_node data steps i]
    exact flux_difference_le data t _ _ (KOscillation t time _ node distance)
  have fluxBound := weighted_norm_le steps δFLp (stepSlope_memLp data steps) θLp KNonnegative fluxPointwise
  have fluxFinal := fluxBound.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (slope_energy_bound data steps)) (mul_nonneg KNonnegative (Real.sqrt_nonneg _)))
  rw [actionSplit, ← exactBalance]
  have algebra :
      (∫ t, deriv θ t • pivot I (stepState data steps t) ∂timeDomain steps) +
        ((∫ t, θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t ∂timeDomain steps) +
         (∫ t, θ t • δq t ∂timeDomain steps) - (∫ t, θ t • δF t ∂timeDomain steps)) -
        ((∫ t, deriv θ t • pivot I (stepState data steps t) ∂timeDomain steps) +
         (∫ t, deriv θ t • pivot I (δu t) ∂timeDomain steps) +
         (∫ t, θ t • weakRhs h (stepSource data steps) (stepFlux data steps) t ∂timeDomain steps)) =
      -(∫ t, deriv θ t • pivot I (δu t) ∂timeDomain steps) +
        (∫ t, θ t • δq t ∂timeDomain steps) - (∫ t, θ t • δF t ∂timeDomain steps) := by abel
  rw [algebra]
  apply (norm_sub_le _ _).trans
  apply add_le_add _ fluxFinal
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add massFinal sourceBound


/-- The original linear ramp supplies its mesh modulus with its actual duration. -/
theorem ramp_source_mesh_bound (qEnd : ℝ) (positive : 0 < finish steps 0)
    (qFormula : ∀ t ∈ Icc 0 (finish steps 0), data.q t = qEnd * t / finish steps 0)
    {s t : ℝ} (start : s ∈ Icc 0 (finish steps 0)) (stop : t ∈ Icc 0 (finish steps 0))
    (near : dist s t ≤ mesh steps) :
    ‖data.q s - data.q t‖ ≤ (‖qEnd‖ / finish steps 0) * mesh steps := by
  rw [qFormula s start, qFormula t stop, ← sub_div, ← mul_sub, norm_div, norm_mul,
    Real.norm_of_nonneg positive.le, ← dist_eq_norm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left near (div_nonneg (norm_nonneg _) positive.le)

end
end Navier.Semantics.DriftNearUniformImplicitTests

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.cell_test_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.cell_test_identity

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.boundary_formula

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.from_rest_test_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.from_rest_test_identity

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.stepSlope_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.stepSlope_memLp

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.physicalFlux_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.physicalFlux_coe

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.physicalFlux_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.physicalFlux_memLp

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.slope_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.slope_energy_bound

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.weak_residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.weak_residual_bound

/-- info: 'Navier.Semantics.DriftNearUniformImplicitTests.ramp_source_mesh_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitTests.ramp_source_mesh_bound
