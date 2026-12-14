import Navier.Semantics.DriftNearUniformImplicitTests
import Navier.Semantics.DriftNearUniformSections
import Navier.Semantics.DriftNearUniformWeakFlux
import Mathlib.Order.Interval.Set.Union

/-! Compactness inputs on one physical window for the original implicit histories. -/

namespace Navier.Semantics.DriftNearUniformImplicitCompactness

open Filter MeasureTheory Set
open DriftNearUniformEnergy (prefixMeasure)
open DriftNearUniformImplicitHistory
open DriftNearUniformImplicitTests (sourceEnergy slope_energy_bound stepSlope_memLp physicalFlux physicalFlux_coe)
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSections (time_depth_measure)
open DriftNearUniformSlab (SlabL2 inclusion)
open FreeSurfaceHilbertDiscreteHistory (elapsed)
open FreeSurfaceHilbertTimeReconstruction (cell cellEnd cellStart cell_positive cell_subset
  cellEnd_eq finish grid grid_zero mesh mesh_nonneg)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open scoped BigOperators ENNReal Topology

set_option autoImplicit false

noncomputable section

variable {h κ B : ℝ} (data : Data h κ B)
variable {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})

/-- The actual finite slope slices, represented on the product window. -/
def depthSlope (t y : ℝ) : ℝ :=
  ∑ i, (cell steps 0 i).indicator (fun _ => slope data steps i y) t

theorem depthSlope_contact (t : ℝ) :
    ⇑(stepSlope data steps t) =ᵐ[depthMeasure h] depthSlope data steps t := by
  let pieces (i : Fin n) := (cell steps 0 i).indicator (fun _ => slope data steps i) t
  have sum := Lp.coeFn_fun_finsetSum Finset.univ pieces
  change ⇑(stepSlope data steps t) =ᵐ[depthMeasure h] (fun y => ∑ i, pieces i y) at sum
  have item (i : Fin n) : ⇑(pieces i) =ᵐ[depthMeasure h]
      fun y => (cell steps 0 i).indicator (fun _ => slope data steps i y) t := by
    by_cases member : t ∈ cell steps 0 i
    · simp only [pieces, Set.indicator_of_mem member]
      exact EventuallyEq.rfl
    · simp only [pieces, Set.indicator_of_notMem member]
      exact Lp.coeFn_zero ℝ 2 (depthMeasure h)
  filter_upwards [sum, ae_all_iff.mpr item] with y hy same
  rw [hy, depthSlope]
  exact Finset.sum_congr rfl fun i _ => same i

theorem depthSlope_memLp :
    MemLp (Function.uncurry (depthSlope data steps)) 2 (prefixMeasure h (finish steps 0)) := by
  rw [← time_depth_measure]
  let pieces (i : Fin n) (p : ℝ × ℝ) :=
    (cell steps 0 i ×ˢ (univ : Set ℝ)).indicator (fun s => slope data steps i s.2) p
  have bounded : MemLp (fun p => ∑ i, pieces i p) 2
      ((timeMeasure 0 (finish steps 0)).prod (depthMeasure h)) :=
    memLp_finsetSum Finset.univ fun i _ => MemLp.indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)
      ((Lp.memLp (slope data steps i)).comp_snd (timeMeasure 0 (finish steps 0)))
  convert bounded using 1
  funext p
  simp only [Function.uncurry, depthSlope]
  apply Finset.sum_congr rfl
  intro i _
  by_cases member : p.1 ∈ cell steps 0 i
  · have both : p ∈ cell steps 0 i ×ˢ (univ : Set ℝ) := ⟨member, mem_univ _⟩
    simp only [pieces, Set.indicator_of_mem member,
      Set.indicator_of_mem both]
  · have missing : p ∉ cell steps 0 i ×ˢ (univ : Set ℝ) := fun both => member both.1
    simp only [pieces, Set.indicator_of_notMem member,
      Set.indicator_of_notMem missing]

theorem depthSlope_energy :
    ‖(depthSlope_memLp data steps).toLp (Function.uncurry (depthSlope data steps))‖ ^ 2 =
      ∫ t, ‖stepSlope data steps t‖ ^ 2 ∂timeMeasure 0 (finish steps 0) := by
  let f := Function.uncurry (depthSlope data steps)
  have member := depthSlope_memLp data steps
  calc
    _ = ∫ p, f p ^ 2 ∂prefixMeasure h (finish steps 0) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [member.coeFn_toLp] with p same
      simp only [f, same, RCLike.inner_apply, conj_trivial, pow_two]
    _ = _ := by
      have integrable := member.integrable_sq
      rw [← time_depth_measure] at integrable ⊢
      rw [integral_prod _ integrable]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by
        change (∫ y, depthSlope data steps t y ^ 2 ∂depthMeasure h) = ‖stepSlope data steps t‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [depthSlope_contact data steps t] with y same
        simp only [same, RCLike.inner_apply, conj_trivial, pow_two]

private theorem node_in_window (i : Fin n) : cellEnd steps 0 i ∈ Icc 0 (finish steps 0) := by
  have member : cellEnd steps 0 i ∈ cell steps 0 i := ⟨cell_positive steps 0 i, le_rfl⟩
  exact Ioc_subset_Icc_self (cell_subset steps 0 i member)

private theorem prefix_width (k : ℕ) (bound : k ≤ n) :
    (∑ i : Fin k, (steps (i.castLE bound)).1) = grid steps 0 k bound := by
  change _ = 0 + ∑ i : Fin k, (steps (i.castLE bound)).1
  exact (zero_add _).symm

private theorem prefix_source_energy_le {Q : ℝ}
    (forcing : ∀ t ∈ Icc 0 (finish steps 0), ‖data.q t‖ ≤ Q)
    (k : ℕ) (bound : k ≤ n) :
    (∑ i : Fin k, (steps (i.castLE bound)).1 * (h / κ) * (nodeSource data steps (i.castLE bound)) ^ 2) ≤
      (h / κ) * Q ^ 2 * grid steps 0 k bound := by
  calc
    _ ≤ ∑ i : Fin k, ((h / κ) * Q ^ 2) * (steps (i.castLE bound)).1 := by
      apply Finset.sum_le_sum
      intro j _
      let i := j.castLE bound
      have square := pow_le_pow_left₀ (norm_nonneg (data.q (cellEnd steps 0 i)))
        (forcing _ (node_in_window steps i)) 2
      rw [Real.norm_eq_abs, sq_abs] at square
      unfold nodeSource
      simpa only [i, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left square (mul_nonneg (steps i).2.le (div_nonneg data.depth data.positive.le))
    _ = _ := by rw [← Finset.mul_sum, prefix_width steps k bound]

theorem source_energy_le {Q : ℝ} (forcing : ∀ t ∈ Icc 0 (finish steps 0), ‖data.q t‖ ≤ Q) :
    sourceEnergy data steps ≤ (h / κ) * Q ^ 2 * finish steps 0 := by
  simpa only [Fin.castLE_refl, sourceEnergy, finish] using prefix_source_energy_le data steps forcing n le_rfl

private theorem state_at_node_le {Q : ℝ} (forcing : ∀ t ∈ Icc 0 (finish steps 0), ‖data.q t‖ ≤ Q)
    (k : ℕ) (bound : k ≤ n) :
    ‖state data steps k bound‖ ^ 2 ≤ (h / κ) * Q ^ 2 * grid steps 0 k bound := by
  have energy := prefix_energy data steps k bound
  have upper := prefix_source_energy_le data steps forcing k bound
  have increments : (0 : ℝ) ≤ ∑ i : Fin k, ‖increment data steps (i.castLE bound)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have slopes : 0 ≤ ∑ i : Fin k, (steps (i.castLE bound)).1 * κ *
      ‖slope data steps (i.castLE bound)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (steps (i.castLE bound)).2.le data.positive.le) (sq_nonneg _)
  linarith only [energy, upper, increments, slopes]

private theorem find_cell {t : ℝ} (time : t ∈ Ioc 0 (finish steps 0)) :
    ∃ i, t ∈ cell steps 0 i := by
  let nodes (k : ℕ) := grid steps 0 (min k n) (min_le_right k n)
  have inRange : t ∈ Ioc (nodes 0) (nodes n) := by
    simpa only [nodes, Nat.zero_min, min_self, grid_zero, finish] using time
  have covered := Ioc_subset_biUnion_Ioc n nodes inRange
  obtain ⟨k, part⟩ := mem_iUnion.mp covered
  obtain ⟨k_in, contact⟩ := mem_iUnion.mp part
  let i : Fin n := ⟨k, Finset.mem_range.mp k_in⟩
  refine ⟨i, ?_⟩
  simpa only [nodes, min_eq_left i.isLt.le, min_eq_left (Nat.succ_le_of_lt i.isLt),
    cell, cellStart, cellEnd, i] using contact

/-- The actual affine velocity has a uniform from-rest bound at every
original time, including within the first cell. -/
theorem affine_trace_energy_le {Q : ℝ}
    (forcing : ∀ t ∈ Icc 0 (finish steps 0), ‖data.q t‖ ≤ Q)
    {t : ℝ} (time : t ∈ Icc 0 (finish steps 0)) :
    ‖affine data steps t‖ ^ 2 ≤ (h / κ) * Q ^ 2 * t := by
  rcases eq_or_lt_of_le time.1 with zero | positive
  · subst t
    rw [affine_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
  obtain ⟨i, member⟩ := find_cell steps ⟨positive, time.2⟩
  let a := cellStart steps 0 i
  let b := cellEnd steps 0 i
  let α := (t - a) / (steps i).1
  have αpos : 0 ≤ α := div_nonneg (sub_nonneg.mpr member.1.le) (steps i).2.le
  have αle : α ≤ 1 := by
    apply (div_le_iff₀ (steps i).2).mpr
    have right : t ≤ a + (steps i).1 := (cellEnd_eq steps 0 i) ▸ member.2
    linarith only [right]
  have αcomp : 0 ≤ 1 - α := sub_nonneg.mpr αle
  let left := state data steps i i.isLt.le
  let right := state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)
  let c := (h / κ) * Q ^ 2
  have left_bound : ‖left‖ ^ 2 ≤ c * a := state_at_node_le data steps forcing i i.isLt.le
  have right_bound : ‖right‖ ^ 2 ≤ c * b :=
    state_at_node_le data steps forcing (i + 1) (Nat.succ_le_of_lt i.isLt)
  have affine_eq : affine data steps t = (1 - α) • left + α • right := by
    have actual := affine_onCell data steps i ⟨member.1.le, member.2⟩
    change affine data steps t = left + α • (right - left) at actual
    rw [actual, smul_sub, sub_smul, one_smul]
    abel
  have triangle : ‖affine data steps t‖ ≤ (1 - α) * ‖left‖ + α * ‖right‖ := by
    rw [affine_eq]
    calc
      _ ≤ ‖(1 - α) • left‖ + ‖α • right‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg αcomp, Real.norm_of_nonneg αpos]
  have interp : (1 - α) * a + α * b = t := by
    have scaled : α * (steps i).1 = t - a := div_mul_cancel₀ _ (steps i).2.ne'
    calc
      _ = a + α * (steps i).1 := by rw [show b = a + (steps i).1 from cellEnd_eq steps 0 i]; ring
      _ = t := by rw [scaled]; ring
  calc
    _ ≤ ((1 - α) * ‖left‖ + α * ‖right‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) triangle 2
    _ ≤ (1 - α) * ‖left‖ ^ 2 + α * ‖right‖ ^ 2 := by
      apply sub_nonneg.mp
      calc
        _ = α * (1 - α) * (‖left‖ - ‖right‖) ^ 2 := by ring
        _ ≥ 0 := mul_nonneg (mul_nonneg αpos αcomp) (sq_nonneg _)
    _ ≤ (1 - α) * (c * a) + α * (c * b) := add_le_add
      (mul_le_mul_of_nonneg_left left_bound αcomp) (mul_le_mul_of_nonneg_left right_bound αpos)
    _ = c * t := by rw [← interp]; ring

private theorem separated_memLp {T : ℝ} {θ : ℝ → ℝ}
    (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    MemLp (fun p : ℝ × ℝ => θ p.1 * w p.2) 2 (prefixMeasure h T) := by
  rw [← time_depth_measure]
  apply (memLp_two_iff_integrable_sq (test.1.comp_fst.mul (Lp.memLp w).1.comp_snd)).mpr
  change Integrable (fun p : ℝ × ℝ => (θ p.1 * w p.2) ^ 2) _
  simpa only [mul_pow] using test.integrable_sq.mul_prod (Lp.memLp w).integrable_sq

private theorem section_pairing {T : ℝ} {F : ℝ × ℝ → ℝ} {v : ℝ → SlabL2 h}
    (member : MemLp F 2 (prefixMeasure h T))
    (contact : ∀ᵐ t ∂timeMeasure 0 T, ⇑(v t) =ᵐ[depthMeasure h] fun y => F (t, y))
    {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (v t) w ∂timeMeasure 0 T) =
      ∫ p, (θ p.1 * w p.2) * F p ∂prefixMeasure h T := by
  have paired := (separated_memLp test w).integrable_mul member
  have product : Integrable (fun p : ℝ × ℝ => (θ p.1 * w p.2) * F p) (prefixMeasure h T) := paired
  rw [← time_depth_measure] at product ⊢
  rw [integral_prod _ product]
  apply integral_congr_ae
  filter_upwards [contact] with t actual
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actual] with y fit
  simp only [RCLike.inner_apply, conj_trivial, fit, mul_assoc]

/-- Testing the actual right-state velocity is a separated test of the slope field. -/
theorem step_mass_pairing {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 (finish steps 0)))
    (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (stepState data steps t) w ∂timeMeasure 0 (finish steps 0)) =
      ∫ p, (θ p.1 * ((inclusion h data.depth).adjoint w) p.2) *
        depthSlope data steps p.1 p.2 ∂prefixMeasure h (finish steps 0) := by
  have contact : ∀ᵐ t ∂timeMeasure 0 (finish steps 0),
      ⇑(stepSlope data steps t) =ᵐ[depthMeasure h] depthSlope data steps t :=
    Eventually.of_forall (depthSlope_contact data steps)
  change _ = ∫ p, (θ p.1 * ((inclusion h data.depth).adjoint w) p.2) *
    Function.uncurry (depthSlope data steps) p ∂prefixMeasure h (finish steps 0)
  rw [← section_pairing (depthSlope_memLp data steps) contact test]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change θ t * inner ℝ (inclusion h data.depth (stepSlope data steps t)) w =
      θ t * inner ℝ (stepSlope data steps t) ((inclusion h data.depth).adjoint w)
    rw [(inclusion h data.depth).adjoint_inner_right]

private theorem coefficient_memLp (T : ℝ) :
    MemLp (Function.uncurry data.K) ∞ (prefixMeasure h T) := by
  refine memLp_top_of_bound data.continuous.aestronglyMeasurable B (Eventually.of_forall fun p => ?_)
  rw [Function.uncurry, Real.norm_of_nonneg (data.positive.le.trans (data.band p.1 p.2).1)]
  exact (data.band p.1 p.2).2

/-- The flux used in the original weak equation pairs against the same slope field. -/
theorem physical_flux_pairing {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 (finish steps 0)))
    (w : SlabL2 h) :
    (∫ t, θ t * inner ℝ (physicalFlux data steps t) w ∂timeMeasure 0 (finish steps 0)) =
      ∫ p, (θ p.1 * w p.2) * (data.K p.1 p.2 * depthSlope data steps p.1 p.2)
        ∂prefixMeasure h (finish steps 0) := by
  have fluxMem : MemLp (fun p : ℝ × ℝ => data.K p.1 p.2 * depthSlope data steps p.1 p.2)
      2 (prefixMeasure h (finish steps 0)) :=
    (depthSlope_memLp data steps).mul' (coefficient_memLp data (finish steps 0))
  apply section_pairing fluxMem _ test w
  exact Eventually.of_forall fun t => by
    filter_upwards [physicalFlux_coe data steps t, depthSlope_contact data steps t] with y flux slope
    rw [flux, slope]


private theorem affine_memLp : MemLp (affine data steps) 2 (timeMeasure 0 (finish steps 0)) := by
  have continuous := (affine_continuous data steps).continuousOn (s := Icc 0 (finish steps 0))
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous
  refine (memLp_const C).mono' (continuous.aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t inside
  exact bound t inside

private theorem inner_test_integrable {T : ℝ} {v : ℝ → SlabL2 h} {θ : ℝ → ℝ}
    (vLp : MemLp v 2 (timeMeasure 0 T)) (test : MemLp θ 2 (timeMeasure 0 T))
    (w : SlabL2 h) : Integrable (fun t => θ t * inner ℝ (v t) w) (timeMeasure 0 T) := by
  have paired : MemLp (fun t => inner ℝ (v t) w) 2 (timeMeasure 0 T) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm w] using
      (innerSL ℝ w).comp_memLp' vLp
  exact test.integrable_mul paired

private theorem target_test_integrals {T : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (prefixMeasure h T)) (g : ℝ × ℝ → ℝ) :
    (∫ p, hf.toLp f p * g p ∂prefixMeasure h T) = ∫ p, f p * g p ∂prefixMeasure h T := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p actual
  rw [actual]

section Sequence

variable {T : ℝ} {N : ℕ → ℕ} (schedule : (j : ℕ) → Fin (N j) → {r : ℝ // 0 < r})
variable (fixed : ∀ j, finish (schedule j) 0 = T)

include fixed
private theorem affine_test_gap_tendsto
    (meshes : Tendsto (fun j => mesh (schedule j)) atTop (𝓝 0)) {E : ℝ}
    (energy : ∀ j, sourceEnergy data (schedule j) ≤ E)
    {θ : ℝ → ℝ} (test : MemLp θ 2 (timeMeasure 0 T)) (w : SlabL2 h) :
    Tendsto (fun j => ∫ t, θ t * inner ℝ (affine data (schedule j) t -
        stepState data (schedule j) t) w ∂timeMeasure 0 T) atTop (𝓝 0) := by
  let d (j : ℕ) (t : ℝ) := affine data (schedule j) t - stepState data (schedule j) t
  have d_window (j : ℕ) : MemLp (d j) 2 (timeMeasure 0 T) := by
    rw [← fixed j]
    exact (affine_memLp data (schedule j)).sub
      ((inclusion h data.depth).comp_memLp' (stepSlope_memLp data (schedule j)))
  have θw : MemLp (fun t => θ t • w) 2 (timeMeasure 0 T) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight w).comp_memLp' test
  let wTest := θw.toLp (fun t => θ t • w)
  have pair (j : ℕ) :
      (∫ t, θ t * inner ℝ (d j t) w ∂timeMeasure 0 T) =
        inner ℝ ((d_window j).toLp (d j)) wTest := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(d_window j).coeFn_toLp, θw.coeFn_toLp] with t a b
    simp only [wTest, a, b, real_inner_smul_right]
  have mass_bound (j : ℕ) : ‖(d_window j).toLp (d j)‖ ≤ Real.sqrt (mesh (schedule j) / 3 * E) := by
    apply Real.le_sqrt_of_sq_le
    have square : ‖(d_window j).toLp (d j)‖ ^ 2 =
        ∫ t, ‖d j t‖ ^ 2 ∂timeMeasure 0 T := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(d_window j).coeFn_toLp] with t actual
      rw [actual, real_inner_self_eq_norm_sq]
    rw [square]
    have finite := gap_bound data (schedule j)
    rw [fixed j] at finite
    exact finite.trans (mul_le_mul_of_nonneg_left (energy j) (by
      exact div_nonneg (mesh_nonneg (schedule j)) (by norm_num)))
  have normPair (j : ℕ) : ‖∫ t, θ t * inner ℝ (d j t) w ∂timeMeasure 0 T‖ ≤
      Real.sqrt (mesh (schedule j) / 3 * E) * ‖wTest‖ := by
    rw [pair]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mass_bound j) (norm_nonneg _))
  have scalar : Tendsto (fun j => mesh (schedule j) / 3 * E) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (meshes.div_const 3).mul_const E
  apply squeeze_zero_norm normPair
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
    (((Real.continuous_sqrt.tendsto 0).comp scalar).mul_const ‖wTest‖)

/-- One weak subsequence of the actual right-state slopes gives the
original-coefficient flux and the same tested mass for both reconstructions. -/
theorem exists_weak_physical_subsequence
    (meshes : Tendsto (fun j => mesh (schedule j)) atTop (𝓝 0))
    (forcing : ContinuousOn data.q (Icc 0 T)) :
    ∃ (u : Lp ℝ 2 (prefixMeasure h T)) (indices : ℕ → ℕ), StrictMono indices ∧
      (∀ ψ : Lp ℝ 2 (prefixMeasure h T),
        Tendsto (fun j => ∫ p, ψ p * depthSlope data (schedule (indices j)) p.1 p.2 ∂prefixMeasure h T)
          atTop (𝓝 (∫ p, ψ p * u p ∂prefixMeasure h T)) ∧
        Tendsto (fun j => ∫ p, (data.K p.1 p.2 * depthSlope data (schedule (indices j)) p.1 p.2) * ψ p
          ∂prefixMeasure h T) atTop (𝓝 (∫ p, (data.K p.1 p.2 * u p) * ψ p ∂prefixMeasure h T))) ∧
      ∀ θ : ℝ → ℝ, MemLp θ 2 (timeMeasure 0 T) → ∀ w : SlabL2 h,
        let target := ∫ p, (θ p.1 * ((inclusion h data.depth).adjoint w) p.2) * u p ∂prefixMeasure h T
        Tendsto (fun j => ∫ t, θ t * inner ℝ (stepState data (schedule (indices j)) t) w ∂timeMeasure 0 T)
          atTop (𝓝 target) ∧
        Tendsto (fun j => ∫ t, θ t * inner ℝ (affine data (schedule (indices j)) t) w ∂timeMeasure 0 T)
          atTop (𝓝 target) := by
  obtain ⟨Q, q_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn forcing
  let E := (h / κ) * Q ^ 2 * T
  have energy (j : ℕ) : sourceEnergy data (schedule j) ≤ E := by
    have bounds : ∀ t ∈ Icc 0 (finish (schedule j) 0), ‖data.q t‖ ≤ Q := by
      rw [fixed j]
      exact q_bound
    simpa only [E, fixed j] using source_energy_le data (schedule j) bounds
  have slopeLp (j : ℕ) : MemLp (Function.uncurry (depthSlope data (schedule j))) 2 (prefixMeasure h T) := by
    rw [← fixed j]
    exact depthSlope_memLp data (schedule j)
  have slopeBound (j : ℕ) :
      ‖(slopeLp j).toLp (Function.uncurry (depthSlope data (schedule j)))‖ ≤ Real.sqrt (E / κ) := by
    apply Real.le_sqrt_of_sq_le
    have sq := (depthSlope_energy data (schedule j)).trans_le (slope_energy_bound data (schedule j))
    rw [Lp.norm_toLp] at sq ⊢
    rw [← fixed j]
    exact sq.trans (div_le_div_of_nonneg_right (energy j) data.positive.le)
  have coefficient := coefficient_memLp data T
  have absK (_ : ℕ) : ∀ᵐ p ∂prefixMeasure h T, ‖data.K p.1 p.2‖ ≤ B :=
    Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (data.positive.le.trans (data.band p.1 p.2).1)]
      exact (data.band p.1 p.2).2
  obtain ⟨u, indices, increasing, _, pair⟩ := DriftNearUniformWeakFlux.exists_weak_slope_and_flux
    (Kₙ := fun _ => data.K) (Vy := fun j => depthSlope data (schedule j))
    (fun _ => coefficient.1) coefficient absK
    (Eventually.of_forall fun _ => tendsto_const_nhds) slopeLp slopeBound
  refine ⟨u, indices, increasing, pair, fun θ test w => ?_⟩
  dsimp only
  let formTest (p : ℝ × ℝ) := θ p.1 * ((inclusion h data.depth).adjoint w) p.2
  have testLp : MemLp formTest 2 (prefixMeasure h T) := separated_memLp test ((inclusion h data.depth).adjoint w)
  have stepPair (j : ℕ) :
      (∫ t, θ t * inner ℝ (stepState data (schedule j) t) w ∂timeMeasure 0 T) =
        ∫ p, formTest p * depthSlope data (schedule j) p.1 p.2 ∂prefixMeasure h T := by
    have timeTest : MemLp θ 2 (timeMeasure 0 (finish (schedule j) 0)) := by
      rwa [fixed j]
    simpa only [formTest, fixed j] using step_mass_pairing data (schedule j) timeTest w
  have step_limit : Tendsto
      (fun j => ∫ t, θ t * inner ℝ (stepState data (schedule (indices j)) t) w ∂timeMeasure 0 T) atTop
      (𝓝 (∫ p, formTest p * u p ∂prefixMeasure h T)) := by
    simpa only [target_test_integrals testLp, ← stepPair] using (pair (testLp.toLp formTest)).1
  refine ⟨step_limit, ?_⟩
  have stepLp (j : ℕ) : MemLp (stepState data (schedule j)) 2 (timeMeasure 0 T) := by
    rw [← fixed j]
    exact (inclusion h data.depth).comp_memLp' (stepSlope_memLp data (schedule j))
  have affLp (j : ℕ) : MemLp (affine data (schedule j)) 2 (timeMeasure 0 T) := by
    rw [← fixed j]
    exact affine_memLp data (schedule j)
  have split (j : ℕ) :
      (∫ t, θ t * inner ℝ (affine data (schedule j) t) w ∂timeMeasure 0 T) =
        (∫ t, θ t * inner ℝ (stepState data (schedule j) t) w ∂timeMeasure 0 T) +
        (∫ t, θ t * inner ℝ (affine data (schedule j) t - stepState data (schedule j) t) w
          ∂timeMeasure 0 T) := by
    have gapTest : Integrable (fun t => θ t * inner ℝ
        (affine data (schedule j) t - stepState data (schedule j) t) w) (timeMeasure 0 T) :=
      inner_test_integrable ((affLp j).sub (stepLp j)) test w
    rw [← integral_add (inner_test_integrable (stepLp j) test w) gapTest]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      change θ t * inner ℝ (affine data (schedule j) t) w = θ t * inner ℝ (stepState data (schedule j) t) w +
        θ t * inner ℝ (affine data (schedule j) t - stepState data (schedule j) t) w
      rw [inner_sub_left, mul_sub]
      ring
  simpa only [Function.comp_def, ← split, add_zero] using step_limit.add
    ((affine_test_gap_tendsto data schedule fixed meshes energy test w).comp increasing.tendsto_atTop)

end Sequence

end
end Navier.Semantics.DriftNearUniformImplicitCompactness

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.depthSlope_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.depthSlope_contact

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.depthSlope_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.depthSlope_memLp

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.depthSlope_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.depthSlope_energy

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.source_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.source_energy_le

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.affine_trace_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.affine_trace_energy_le

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.step_mass_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.step_mass_pairing

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.physical_flux_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.physical_flux_pairing

/-- info: 'Navier.Semantics.DriftNearUniformImplicitCompactness.exists_weak_physical_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitCompactness.exists_weak_physical_subsequence
