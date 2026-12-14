import Navier.Semantics.DriftNearUniformImplicitStep
import Navier.Semantics.FreeSurfaceHilbertTimeReconstruction

/-! Finite implicit histories on the original physical time grid. -/

namespace Navier.Semantics.DriftNearUniformImplicitHistory

open Set MeasureTheory
open DriftNearUniformLimit (depthMeasure)
open DriftNearUniformSlab (SlabL2 inclusion traceAt)
open DriftNearUniformWeakEnergy (weakRhs)
open DriftNearUniformImplicitStep
open FreeSurfaceHilbertTimeRegularization (timeMeasure pivot)
open FreeSurfaceHilbertTimeReconstruction (grid finish cellStart cellEnd cell ramp mesh)
open FreeSurfaceHilbertTimeReconstruction
  (ramp_before ramp_after ramp_on_cell ramp_continuous grid_zero grid_mono cellEnd_eq cell_positive
    cell_order cells_disjoint start_le_finish step_le_mesh mesh_nonneg integral_cells)
open scoped BigOperators ENNReal Topology

set_option autoImplicit false

noncomputable section

/-- The coefficient and signed source are the original functions of physical time. -/
structure Data (h κ B : ℝ) where
  depth : 0 ≤ h
  positive : 0 < κ
  K : ℝ → ℝ → ℝ
  q : ℝ → ℝ
  continuous : Continuous (Function.uncurry K)
  band : ∀ t y, K t y ∈ Icc κ B

variable {h κ B : ℝ} (data : Data h κ B)
variable {n : ℕ} (steps : Fin n → {r : ℝ // 0 < r})

private theorem coefficient_bounded (t : ℝ) : MemLp (data.K t) ∞ (depthMeasure h) := by
  have slice : Continuous (data.K t) :=
    data.continuous.comp (continuous_const.prodMk continuous_id)
  refine memLp_top_of_bound slice.aestronglyMeasurable B (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (data.positive.le.trans (data.band t y).1)]
  exact (data.band t y).2

/-- The coefficient at the actual right endpoint of the physical time cell. -/
def nodeCoefficient (i : Fin n) : Lp ℝ ∞ (depthMeasure h) :=
  (coefficient_bounded data (cellEnd steps 0 i)).toLp (data.K (cellEnd steps 0 i))

theorem nodeCoefficient_coe (i : Fin n) :
    ⇑(nodeCoefficient data steps i) =ᵐ[depthMeasure h] data.K (cellEnd steps 0 i) :=
  (coefficient_bounded data (cellEnd steps 0 i)).coeFn_toLp

private theorem nodeCoefficient_lower (i : Fin n) :
    ∀ᵐ y ∂depthMeasure h, κ ≤ nodeCoefficient data steps i y := by
  filter_upwards [nodeCoefficient_coe data steps i] with y same
  rw [same]
  exact (data.band (cellEnd steps 0 i) y).1

/-- The original source is sampled at the same physical endpoint. -/
def nodeSource (i : Fin n) : ℝ := data.q (cellEnd steps 0 i)

private def advanceSlope (i : Fin n) (previous : SlabL2 h) : SlabL2 h :=
  resolvent data.depth (nodeCoefficient data steps i) data.positive (steps i).2
    (nodeCoefficient_lower data steps i) previous (nodeSource data steps i)

/-- Nodal velocities start from rest and use the actual anchored slope of each solve. -/
def state : (k : ℕ) → k ≤ n → SlabL2 h
  | 0, _ => 0
  | k + 1, bound =>
    inclusion h data.depth
      (advanceSlope data steps ⟨k, Nat.lt_of_succ_le bound⟩ (state k (Nat.le_of_succ_le bound)))

def slope (i : Fin n) : SlabL2 h :=
  advanceSlope data steps i (state data steps i i.isLt.le)

theorem state_zero : state data steps 0 (Nat.zero_le n) = 0 := rfl

theorem state_succ (i : Fin n) :
    state data steps (i + 1) (Nat.succ_le_of_lt i.isLt) = inclusion h data.depth (slope data steps i) := rfl

theorem state_succ_coe (i : Fin n) :
    ⇑(state data steps (i + 1) (Nat.succ_le_of_lt i.isLt)) =ᵐ[depthMeasure h]
      fun y => traceAt h y (slope data steps i) := by
  rw [state_succ]
  exact DriftNearUniformSlab.inclusion_coe data.depth (slope data steps i)

def flux (i : Fin n) : SlabL2 h := fluxMap (nodeCoefficient data steps i) (slope data steps i)

theorem flux_coe (i : Fin n) :
    ⇑(flux data steps i) =ᵐ[depthMeasure h] fun y =>
      data.K (cellEnd steps 0 i) y * slope data steps i y := by
  filter_upwards [fluxMap_coe (nodeCoefficient data steps i) (slope data steps i),
    nodeCoefficient_coe data steps i] with y product same
  rw [flux, product, same]

theorem flux_norm_le (i : Fin n) : ‖flux data steps i‖ ≤ B * ‖slope data steps i‖ := by
  apply fluxMap_norm_le
  filter_upwards [nodeCoefficient_coe data steps i] with y same
  rw [same, Real.norm_of_nonneg (data.positive.le.trans (data.band (cellEnd steps 0 i) y).1)]
  exact (data.band (cellEnd steps 0 i) y).2

theorem slope_equation (i : Fin n) :
    stepForm data.depth (nodeCoefficient data steps i) (steps i).1 (slope data steps i) =
      stepLoad data.depth (steps i).1 (state data steps i i.isLt.le) (nodeSource data steps i) :=
  resolvent_spec data.depth (nodeCoefficient data steps i) data.positive (steps i).2
    (nodeCoefficient_lower data steps i) (state data steps i i.isLt.le) (nodeSource data steps i)

def increment (i : Fin n) : SlabL2 h :=
  state data steps (i + 1) (Nat.succ_le_of_lt i.isLt) - state data steps i i.isLt.le

theorem node_dual_balance (i : Fin n) :
    (steps i).1⁻¹ • pivot (inclusion h data.depth) (increment data steps i) =
      weakRhs h (fun _ => nodeSource data steps i) (fun _ => flux data steps i) 0 := by
  exact step_dual_balance data.depth _ _ _ _ (slope_equation data steps i)

private theorem sum_castLE_succ {E : Type*} [AddCommMonoid E]
    (values : Fin n → E) (k : ℕ) (bound : k + 1 ≤ n) :
    (∑ i : Fin (k + 1), values (i.castLE bound)) =
      (∑ i : Fin k, values (i.castLE (Nat.le_of_succ_le bound))) + values ⟨k, Nat.lt_of_succ_le bound⟩ := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-- All prefixes retain velocity energy, squared increments and depth dissipation. -/
theorem prefix_energy (k : ℕ) (bound : k ≤ n) :
    ‖state data steps k bound‖ ^ 2 +
      (∑ i : Fin k, ‖increment data steps (i.castLE bound)‖ ^ 2) +
      (∑ i : Fin k, (steps (i.castLE bound)).1 * κ * ‖slope data steps (i.castLE bound)‖ ^ 2) ≤
      ∑ i : Fin k, (steps (i.castLE bound)).1 * (h / κ) * (nodeSource data steps (i.castLE bound)) ^ 2 := by
  induction k with
  | zero => simp [state_zero]
  | succ k ih =>
    let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
    have previous := ih (Nat.le_of_succ_le bound)
    have next := step_energy_bound data.depth (nodeCoefficient data steps i) data.positive (steps i).2
      (nodeCoefficient_lower data steps i) (state data steps i i.isLt.le) (slope data steps i)
      (nodeSource data steps i) (slope_equation data steps i)
    rw [← state_succ data steps i] at next
    change ‖state data steps (k + 1) bound‖ ^ 2 + ‖increment data steps i‖ ^ 2 +
      (steps i).1 * κ * ‖slope data steps i‖ ^ 2 ≤
      ‖state data steps k (Nat.le_of_succ_le bound)‖ ^ 2 +
        (steps i).1 * (h / κ) * (nodeSource data steps i) ^ 2 at next
    rw [sum_castLE_succ (fun j => ‖increment data steps j‖ ^ 2) k bound,
      sum_castLE_succ (fun j => (steps j).1 * κ * ‖slope data steps j‖ ^ 2) k bound,
      sum_castLE_succ (fun j => (steps j).1 * (h / κ) * (nodeSource data steps j) ^ 2) k bound]
    linarith only [previous, next]

theorem increment_energy :
    (∑ i : Fin n, ‖increment data steps i‖ ^ 2) ≤
      ∑ i : Fin n, (steps i).1 * (h / κ) * (nodeSource data steps i) ^ 2 := by
  have full := prefix_energy data steps n le_rfl
  simp only [Fin.castLE_refl] at full
  have dissipation : 0 ≤ ∑ i : Fin n, (steps i).1 * κ * ‖slope data steps i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (steps i).2.le data.positive.le) (sq_nonneg _)
  linarith only [full, dissipation, sq_nonneg ‖state data steps n le_rfl‖]

private def onCells {E : Type*} [AddCommMonoid E] (values : Fin n → E) (t : ℝ) : E :=
  ∑ i, (cell steps 0 i).indicator (fun _ => values i) t

private theorem onCells_eq {E : Type*} [AddCommMonoid E] (values : Fin n → E) (i : Fin n)
    {t : ℝ} (member : t ∈ cell steps 0 i) : onCells steps values t = values i := by
  unfold onCells
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem member _
  · intro j _ different
    exact Set.indicator_of_notMem (fun other => Set.disjoint_left.mp (cells_disjoint steps 0 different)
      other member) _
  · exact fun absent => False.elim (absent (Finset.mem_univ i))

def stepSlope : ℝ → SlabL2 h := onCells steps (slope data steps)
def stepFlux : ℝ → SlabL2 h := onCells steps (flux data steps)
def stepSource : ℝ → ℝ := onCells steps (nodeSource data steps)
def stepState (t : ℝ) : SlabL2 h := inclusion h data.depth (stepSlope data steps t)

theorem stepSlope_onCell (i : Fin n) {t : ℝ} (member : t ∈ cell steps 0 i) :
    stepSlope data steps t = slope data steps i := onCells_eq steps _ i member

theorem stepFlux_onCell (i : Fin n) {t : ℝ} (member : t ∈ cell steps 0 i) :
    stepFlux data steps t = flux data steps i := onCells_eq steps _ i member

theorem stepSource_onCell (i : Fin n) {t : ℝ} (member : t ∈ cell steps 0 i) :
    stepSource data steps t = data.q (cellEnd steps 0 i) := onCells_eq steps _ i member

theorem stepState_onCell (i : Fin n) {t : ℝ} (member : t ∈ cell steps 0 i) :
    stepState data steps t = state data steps (i + 1) (Nat.succ_le_of_lt i.isLt) := by
  rw [stepState, stepSlope_onCell data steps i member, state_succ]

/-- Continuous interpolation of the same increments used in the discrete balance. -/
def affine (t : ℝ) : SlabL2 h := ∑ i, ramp steps 0 i t • increment data steps i

theorem affine_continuous : Continuous (affine data steps) :=
  continuous_finsetSum _ fun i _ => (ramp_continuous steps 0 i).smul continuous_const

theorem affine_zero : affine data steps 0 = 0 := by
  have starts (i : Fin n) : (0 : ℝ) ≤ cellStart steps 0 i := by
    have order := grid_mono steps 0 0 i (Nat.zero_le n) i.isLt.le (Nat.zero_le i)
    rw [grid_zero] at order
    exact order
  simp only [affine, fun i => ramp_before steps 0 i (starts i), zero_smul, Finset.sum_const_zero]

private theorem ramp_change (i j : Fin n) {t : ℝ}
    (member : t ∈ Icc (cellStart steps 0 i) (cellEnd steps 0 i)) :
    ramp steps 0 j t - ramp steps 0 j (cellStart steps 0 i) =
      if j = i then (t - cellStart steps 0 i) / (steps i).1 else 0 := by
  by_cases same : j = i
  · subst j
    rw [ramp_on_cell steps 0 i member, ramp_before steps 0 i le_rfl, sub_zero, if_pos rfl]
  · rw [if_neg same]
    rcases lt_or_gt_of_ne same with before | after
    · have order := cell_order steps 0 before
      rw [ramp_after steps 0 j (order.trans member.1), ramp_after steps 0 j order, sub_self]
    · have order := cell_order steps 0 after
      rw [ramp_before steps 0 j (member.2.trans order),
        ramp_before steps 0 j (member.1.trans (member.2.trans order)), sub_self]

private theorem affine_from_start (i : Fin n) {t : ℝ}
    (member : t ∈ Icc (cellStart steps 0 i) (cellEnd steps 0 i)) :
    affine data steps t = affine data steps (cellStart steps 0 i) +
      ((t - cellStart steps 0 i) / (steps i).1) • increment data steps i := by
  apply (sub_eq_iff_eq_add.mp ?_).trans (add_comm _ _)
  calc
    _ = ∑ j, (ramp steps 0 j t - ramp steps 0 j (cellStart steps 0 i)) • increment data steps j := by
      simp only [affine, sub_smul, Finset.sum_sub_distrib]
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · rw [ramp_change steps i i member, if_pos rfl]
      · intro j _ different
        rw [ramp_change steps i j member, if_neg different, zero_smul]
      · exact fun absent => False.elim (absent (Finset.mem_univ i))

theorem affine_grid (k : ℕ) (bound : k ≤ n) :
    affine data steps (grid steps 0 k bound) = state data steps k bound := by
  induction k with
  | zero => rw [grid_zero, affine_zero, state_zero]
  | succ k ih =>
    let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
    have formula := affine_from_start data steps i
      (show cellEnd steps 0 i ∈ Icc (cellStart steps 0 i) (cellEnd steps 0 i) from
        ⟨(cell_positive steps 0 i).le, le_rfl⟩)
    have ratio : (cellEnd steps 0 i - cellStart steps 0 i) / (steps i).1 = 1 := by
      rw [cellEnd_eq, add_sub_cancel_left, div_self (steps i).2.ne']
    rw [ratio, one_smul] at formula
    change affine data steps (grid steps 0 (k + 1) bound) =
      affine data steps (grid steps 0 k (Nat.le_of_succ_le bound)) + increment data steps i at formula
    rw [formula, ih (Nat.le_of_succ_le bound)]
    change state data steps k (Nat.le_of_succ_le bound) +
        (state data steps (k + 1) bound - state data steps k (Nat.le_of_succ_le bound)) = _
    abel

theorem affine_onCell (i : Fin n) {t : ℝ}
    (member : t ∈ Icc (cellStart steps 0 i) (cellEnd steps 0 i)) :
    affine data steps t = state data steps i i.isLt.le +
      ((t - cellStart steps 0 i) / (steps i).1) • increment data steps i := by
  rw [affine_from_start data steps i member]
  exact congrArg (fun x => x + _) (affine_grid data steps i i.isLt.le)

theorem affine_deriv_onCell (i : Fin n) {t : ℝ}
    (member : t ∈ Ioo (cellStart steps 0 i) (cellEnd steps 0 i)) :
    HasDerivAt (affine data steps) ((steps i).1⁻¹ • increment data steps i) t := by
  have derivative := (hasDerivAt_const t (state data steps i i.isLt.le)).add
    ((((hasDerivAt_id t).sub_const (cellStart steps 0 i)).div_const (steps i).1).smul_const
      (increment data steps i))
  simp only [zero_add, one_div] at derivative
  apply derivative.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds member.1 member.2] with s hs
  exact affine_onCell data steps i hs

/-- The affine velocity yields the exact original weak action on each open cell. -/
theorem affine_dual_deriv_onCell (i : Fin n) {t : ℝ}
    (member : t ∈ Ioo (cellStart steps 0 i) (cellEnd steps 0 i)) :
    HasDerivAt (fun s => pivot (inclusion h data.depth) (affine data steps s))
      (weakRhs h (stepSource data steps) (stepFlux data steps) t) t := by
  have inside : t ∈ cell steps 0 i := ⟨member.1, member.2.le⟩
  have derivative := (pivot (inclusion h data.depth)).hasFDerivAt.comp_hasDerivAt t
    (affine_deriv_onCell data steps i member)
  have rhs : (steps i).1⁻¹ • pivot (inclusion h data.depth) (increment data steps i) =
      weakRhs h (stepSource data steps) (stepFlux data steps) t := by
    rw [node_dual_balance]
    simp only [weakRhs, stepSource, stepFlux, onCells_eq steps _ i inside, nodeSource]
  simpa only [Function.comp_def, map_smul, rhs] using derivative

theorem gap_onCell (i : Fin n) {t : ℝ} (member : t ∈ cell steps 0 i) :
    affine data steps t - stepState data steps t =
      ((t - cellEnd steps 0 i) / (steps i).1) • increment data steps i := by
  rw [affine_onCell data steps i ⟨member.1.le, member.2⟩, stepState_onCell data steps i member]
  have ratio : (t - cellEnd steps 0 i) / (steps i).1 = (t - cellStart steps 0 i) / (steps i).1 - 1 := by
    rw [cellEnd_eq]
    field_simp [(steps i).2.ne']
    ring
  rw [ratio, sub_smul, one_smul]
  unfold increment
  abel

private theorem gap_scalar_integral (s δ : ℝ) (positive : 0 < δ) :
    (∫ t in s..s + δ, ((t - (s + δ)) / δ) ^ 2) = δ / 3 := by
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ 2), integral_pow]
  field_simp [positive.ne']
  ring

/-- Exact integrated squared gap between the affine and right-state reconstructions. -/
theorem gap_quadrature :
    (∫ t, ‖affine data steps t - stepState data steps t‖ ^ 2 ∂timeMeasure 0 (finish steps 0)) =
      (1 / 3 : ℝ) * ∑ i, (steps i).1 * ‖increment data steps i‖ ^ 2 := by
  let F (t : ℝ) := ‖affine data steps t - stepState data steps t‖ ^ 2
  have localIdentity (i : Fin n) : (Ioo (cellStart steps 0 i) (cellEnd steps 0 i)).EqOn F
      (fun t => ((t - cellEnd steps 0 i) / (steps i).1) ^ 2 * ‖increment data steps i‖ ^ 2) := by
    intro t member
    dsimp only [F]
    rw [gap_onCell data steps i ⟨member.1, member.2.le⟩, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have localIntegrable (i : Fin n) : IntervalIntegrable F volume (cellStart steps 0 i) (cellEnd steps 0 i) := by
    apply (intervalIntegrable_congr_uIoo (f := F)
      (g := fun t => ((t - cellEnd steps 0 i) / (steps i).1) ^ 2 * ‖increment data steps i‖ ^ 2) ?_).mpr
      (((continuous_id.sub continuous_const).div_const _).pow 2 |>.mul continuous_const |>.intervalIntegrable _ _)
    rw [uIoo_of_le (cell_positive steps 0 i).le]
    exact localIdentity i
  have assembled := integral_cells steps 0 F localIntegrable
  change (∫ t, F t ∂timeMeasure 0 (finish steps 0)) = _
  rw [timeMeasure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (start_le_finish steps 0), ← assembled.2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_congr_Ioo_of_le (cell_positive steps 0 i).le (localIdentity i),
    intervalIntegral.integral_mul_const, cellEnd_eq, gap_scalar_integral _ _ (steps i).2]
  ring

theorem gap_bound :
    (∫ t, ‖affine data steps t - stepState data steps t‖ ^ 2 ∂timeMeasure 0 (finish steps 0)) ≤
      mesh steps / 3 * ∑ i, (steps i).1 * (h / κ) * (nodeSource data steps i) ^ 2 := by
  rw [gap_quadrature]
  have scale : (∑ i, (steps i).1 * ‖increment data steps i‖ ^ 2) ≤
      mesh steps * ∑ i, ‖increment data steps i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (step_le_mesh steps i) (sq_nonneg _)
  calc
    _ ≤ (1 / 3 : ℝ) * (mesh steps * ∑ i, ‖increment data steps i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left scale (by norm_num)
    _ = mesh steps / 3 * ∑ i, ‖increment data steps i‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (increment_energy data steps) (div_nonneg (mesh_nonneg steps) (by norm_num))

end
end Navier.Semantics.DriftNearUniformImplicitHistory

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.nodeCoefficient_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.nodeCoefficient_coe

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.state_succ_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.state_succ_coe

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.flux_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.flux_coe

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.node_dual_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.node_dual_balance

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.prefix_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.prefix_energy

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.increment_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.increment_energy

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.affine_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.affine_grid

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.affine_dual_deriv_onCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.affine_dual_deriv_onCell

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.gap_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.gap_quadrature

/-- info: 'Navier.Semantics.DriftNearUniformImplicitHistory.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftNearUniformImplicitHistory.gap_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.integral_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertTimeReconstruction.integral_cells
