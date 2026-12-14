import Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction
import Navier.Semantics.FreeSurfaceEvolutionDiscreteHistoryRegressions

/-! Actual finite-grid controls, null edits and the first form-range obstruction. -/

namespace Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions

open Set MeasureTheory FreeSurfacePhysical FreeSurfaceCellCertificate FreeSurfaceHilbert
  FreeSurfaceHilbertRegressions FreeSurfaceStateSpace FreeSurfaceTimeRegularization
  FreeSurfaceSourceReconstruction FreeSurfaceEvolutionResolvent FreeSurfaceEvolutionResolventRegressions
  FreeSurfaceEvolutionDiscreteHistory FreeSurfaceEvolutionDiscreteHistoryRegressions
  FreeSurfaceEvolutionTimeReconstruction
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem empty_grid_retains_arbitrary_initial_only (p : Point) (initial : X p) (a : ℝ)
    (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ (V p)) :
    finish h a = a ∧ mesh h = 0 ∧
      (∀ t, affineState p h f initial a t = initial ∧ rightForm p h f initial a t = 0 ∧
        stepLoad p h f a t = 0 ∧ stepDual p h f initial a t = 0) ∧
      (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) = 0 := by
  have endpoint : finish h a = a := by simp [finish, grid, elapsed]
  refine ⟨endpoint, by simp [mesh], ?_, ?_⟩
  · intro t
    have outside : t ∉ Ioc a (finish h a) := by rw [endpoint, Ioc_self]; exact notMem_empty t
    exact ⟨by simp [affineState], steps_outside p h f initial a outside⟩
  · rw [mismatch_quadrature]
    simp

theorem one_cell_is_actual_affine_segment (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) (initial : X p) (a θ : ℝ) (lower : 0 ≤ θ) (upper : θ ≤ 1) :
    affineState p (fun _ : Fin 1 => h) (fun _ => f) initial a (a + θ * h.1) =
      (1 - θ) • initial + θ • state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) := by
  have member : a + θ * h.1 ∈ Icc (cellStart (fun _ : Fin 1 => h) a 0)
      (cellEnd (fun _ : Fin 1 => h) a 0) := by
    rw [cellEnd_eq, show cellStart (fun _ : Fin 1 => h) a 0 = a from grid_zero _ _]
    constructor <;> nlinarith [h.2]
  rw [affineState_on_cell p (fun _ : Fin 1 => h) (fun _ => f) initial a 0 member]
  have ratio : (a + θ * h.1 - cellStart (fun _ : Fin 1 => h) a 0) / h.1 = θ := by
    rw [show cellStart (fun _ : Fin 1 => h) a 0 = a from grid_zero _ _]
    field_simp [h.2.ne']
    ring
  rw [ratio]
  change initial + θ • (state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) - initial) = _
  rw [smul_sub, sub_smul, one_smul]
  abel

theorem unequal_two_cells_have_exact_third (p : Point) (f : Fin 2 → StrongDual ℝ (V p))
    (initial : X p) (a : ℝ) :
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    finish h a = a + 4 ∧ mesh h = 3 ∧
      (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) =
        (‖increment p h f initial 0‖ ^ 2 + 3 * ‖increment p h f initial 1‖ ^ 2) / 3 := by
  intro h
  have endpoint : finish h a = a + 4 := by
    change a + ∑ i : Fin 2, (h i).1 = a + 4
    rw [Fin.sum_univ_two]
    norm_num [h]
  have maximum : mesh h = 3 := by
    apply le_antisymm
    · unfold mesh
      rw [dif_pos ⟨0, Finset.mem_univ _⟩]
      apply Finset.sup'_le
      intro i _
      fin_cases i <;> norm_num [h]
    · exact step_le_mesh h 1
  refine ⟨endpoint, maximum, ?_⟩
  rw [mismatch_quadrature, Fin.sum_univ_two]
  norm_num [h]
  ring

theorem constant_test_cancels_internal_boundaries (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) :
    (∫ t, stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      pivot p (state p h f initial n le_rfl) - pivot p initial := by
  have identity := boundary_formula p h f initial a (fun _ => 1) contDiff_const
  simpa only [deriv_const, zero_smul, integral_zero, zero_add, one_smul, sub_zero] using identity

theorem linear_test_retains_negative_defect (p : Point) (f : Fin 2 → StrongDual ℝ (V p))
    (initial : X p) (a : ℝ) :
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    (∫ t, formPivot p (rightForm p h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, t • stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      (a + 4) • pivot p (state p h f initial 2 (by omega)) - a • pivot p initial -
        (∫ t, defect p h f initial a t ∂timeMeasure a (finish h a)) := by
  intro h
  have endpoint : finish h a = a + 4 := (unequal_two_cells_have_exact_third p f initial a).1
  have identity := boundary_formula p h f initial a id contDiff_id
  simpa only [deriv_id, id_eq, one_smul, endpoint] using identity

theorem first_actual_affine_cell_has_no_W_lift (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) (a : ℝ) :
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ w : W p, stateInclusion p w ≠
        affineState p (fun _ : Fin 1 => h) (fun _ => f) initial a (a + θ * h.1) := by
  obtain ⟨initial, outside, segment⟩ := first_affine_segment_has_no_form_representative p h f
  refine ⟨initial, outside, fun θ lower upper w => ?_⟩
  rw [one_cell_is_actual_affine_segment p h f initial a θ lower upper.le]
  exact segment θ lower upper w

private theorem equilibrium_nodes (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (eta : PhaseVector) (k : ℕ) (bound : k ≤ n) :
    state p h (fun _ => normalForceDual p (kappa p.1 • eta)) (encodeState p 0 eta) k bound =
      encodeState p 0 eta := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin n := ⟨k, Nat.lt_of_succ_le bound⟩
    change stateStep p (h i).1 (h i).2
      (state p h _ _ k (Nat.le_of_succ_le bound)) _ = _
    rw [ih (Nat.le_of_succ_le bound)]
    exact (physical_equilibrium_step p (h i).1 (h i).2 eta).2

theorem signed_equilibrium_zero_integrated_but_not_initial_point_mismatch {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) :
    let p := nominalPoint
    let f : Fin n → StrongDual ℝ (V p) := fun _ => normalForceDual p (kappa p.1 • signedHeight)
    let initial := encodeState p 0 signedHeight
    normalForceDual p (kappa p.1 • signedHeight) ≠ 0 ∧
      (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) = 0 ∧
      ‖affineState p h f initial a a - stateInclusion p (rightForm p h f initial a a)‖ ^ 2 = 4 := by
  intro p f initial
  have increments : ∀ i, increment p h f initial i = 0 := by
    intro i
    change state p h f initial (i + 1) (Nat.succ_le_of_lt i.isLt) -
      state p h f initial i i.isLt.le = 0
    rw [equilibrium_nodes, equilibrium_nodes, sub_self]
  refine ⟨(signed_joint_physical_load_is_nonzero p).1, ?_, ?_⟩
  · rw [mismatch_quadrature]
    simp only [increments, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero]
  · rw [affineState_before p h f initial a le_rfl,
      (steps_outside p h f initial a (by exact fun member => (lt_irrefl a) member.1)).1,
      map_zero, sub_zero]
    rw [encodeState_norm_sq, norm_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [p, nominalPoint, kappa, signedHeight]

theorem null_endpoint_step_edit_preserves_integral_and_anchors (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p)) (initial : X p)
    (a : ℝ) (edited : W p) :
    (∫ t, ‖Function.update (rightForm p h f initial a) a edited t‖ ^ 2
      ∂timeMeasure a (finish h a)) = formEnergy p h f initial n le_rfl ∧
      affineState p h f initial a a = initial ∧
      affineState p h f initial a (finish h a) = state p h f initial n le_rfl := by
  classical
  refine ⟨?_, affineState_before p h f initial a le_rfl, affineState_after p h f initial a le_rfl⟩
  rw [← rightForm_quadrature p h f initial a]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne a)] with t different
  rw [Function.update_of_ne different]

theorem homogeneous_mismatch_has_no_load_term (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (initial : X p) (a : ℝ) :
    (∫ t, ‖affineState p h (fun _ => 0) initial a t -
      stateInclusion p (rightForm p h (fun _ => 0) initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) ≤ mesh h / 3 * ‖initial‖ ^ 2 := by
  have bound := mismatch_bound p h (fun _ => 0) initial a
  have zeroLoad : loadEnergy p h (fun _ => 0) n le_rfl = 0 := by
    change (∑ i, (h i).1 * ‖(0 : StrongDual ℝ (V p))‖ ^ 2) = 0
    simp
  simpa only [zeroLoad, zero_div, add_zero] using bound

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (k : ℕ) (bound : k ≤ n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellStart

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellEnd

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    Set ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ),
    grid h a 0 (Nat.zero_le n) = a :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_zero

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (k : ℕ) (bound : k + 1 ≤ n),
    grid h a (k + 1) bound = grid h a k (Nat.le_of_succ_le bound) + (h ⟨k, Nat.lt_of_succ_le bound⟩).1 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_succ

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) (order : k ≤ l),
    grid h a k hk ≤ grid h a l hl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_mono

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) (order : k < l),
    grid h a k hk < grid h a l hl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_strict

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    cellEnd h a i = cellStart h a i + (h i).1 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellEnd_eq

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    cellStart h a i < cellEnd h a i :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_positive

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) {i j : Fin n} (order : i < j),
    cellEnd h a i ≤ cellStart h a j :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_order

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    cell h a i ⊆ Ioc a (finish h a) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_subset

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    {i j : Fin n} (different : i ≠ j),
    Disjoint (cell h a i) (cell h a j) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cells_disjoint

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ),
    a ≤ finish h a :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.start_le_finish

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n) (t : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n),
    Continuous (ramp h a i) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_continuous

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n)
    {t : ℝ} (before : t ≤ cellStart h a i),
    ramp h a i t = 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_before

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n)
    {t : ℝ} (after : cellEnd h a i ≤ t),
    ramp h a i t = 1 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_after

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ Icc (cellStart h a i) (cellEnd h a i)),
    ramp h a i t = (t - cellStart h a i) / (h i).1 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_on_cell

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a t : ℝ),
    X p :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a t : ℝ),
    W p :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (a t : ℝ),
    StrongDual ℝ (V p) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a t : ℝ),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a t : ℝ),
    StrongDual ℝ (W p) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    Continuous (affineState p h f initial a) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_continuous

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ)
    (i : Fin n) (k : ℕ) (bound : k ≤ n),
    ramp h a i (grid h a k bound) = if i.val < k then 1 else 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_grid

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) (k : ℕ) (bound : k ≤ n),
    affineState p h f initial a (grid h a k bound) = state p h f initial k bound :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_grid

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) {t : ℝ} (before : t ≤ a),
    affineState p h f initial a t = initial :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_before

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) {t : ℝ} (after : finish h a ≤ t),
    affineState p h f initial a t = state p h f initial n le_rfl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_after

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ Icc (cellStart h a i) (cellEnd h a i)),
    affineState p h f initial a t = state p h f initial i i.isLt.le +
      ((t - cellStart h a i) / (h i).1) • increment p h f initial i :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_on_cell

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ Ioo (cellStart h a i) (cellEnd h a i)),
    HasDerivAt (affineState p h f initial a) ((h i).1⁻¹ • increment p h f initial i) t :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_hasDerivAt

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i),
    rightForm p h f initial a t = formState p h f initial i :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_on_cell

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i),
    stepLoad p h f a t = f i :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_on_cell

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i),
    stepDual p h f initial a t = dualDerivative p h f initial i :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_on_cell

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) {t : ℝ}
    (outside : t ∉ Ioc a (finish h a)),
    rightForm p h f initial a t = 0 ∧ stepLoad p h f a t = 0 ∧ stepDual p h f initial a t = 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.steps_outside

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a t : ℝ),
    stepDual p h f initial a t = momentumInsert p (stepLoad p h f a t) -
      coupledForm p (rightForm p h f initial a t) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.step_balance

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    MemLp (affineState p h f initial a) 2 (timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_memL2

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    MemLp (rightForm p h f initial a) 2 (timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_memL2

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (a : ℝ),
    MemLp (stepLoad p h f a) 2 (timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_memL2

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    MemLp (stepDual p h f initial a) 2 (timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_memL2

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    MemLp (fun t => affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t))
      2 (timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_memL2

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    MemLp (defect p h f initial a) 2 (timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_memL2

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖rightForm p h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      formEnergy p h f initial n le_rfl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_quadrature

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (a : ℝ),
    (∫ t, ‖stepLoad p h f a t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      loadEnergy p h f n le_rfl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_quadrature

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖stepDual p h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) =
      dualEnergy p h f initial n le_rfl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_quadrature

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ) (i : Fin n)
    {t : ℝ} (member : t ∈ cell h a i),
    affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t) =
      ((t - cellEnd h a i) / (h i).1) • increment p h f initial i :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_on_cell

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) =
      (1 / 3 : ℝ) * ∑ i, (h i).1 * ‖increment p h f initial i‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_quadrature

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}),
    ℝ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mesh

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}) (i : Fin n),
    (h i).1 ≤ mesh h :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.step_le_mesh

example : ∀ {n : ℕ} (h : Fin n → {r : ℝ // 0 < r}),
    0 ≤ mesh h :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mesh_nonneg

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) ≤
      mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖rightForm p h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      ‖initial‖ ^ 2 + loadEnergy p h f n le_rfl +
        elapsed h n le_rfl * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_integral_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖stepDual p h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      2 * loadEnergy p h f n le_rfl + 2 * ‖coupledForm p‖ ^ 2 *
        (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl +
          elapsed h n le_rfl * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_integral_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ),
    (∫ t, deriv θ t • pivot p (affineState p h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • pivot p (state p h f initial n le_rfl) - θ a • pivot p initial :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affine_boundary_formula

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ),
    (∫ t, deriv θ t • formPivot p (rightForm p h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, θ t • stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      θ (finish h a) • pivot p (state p h f initial n le_rfl) - θ a • pivot p initial -
        (∫ t, deriv θ t • defect p h f initial a t ∂timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.boundary_formula

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a t : ℝ),
    ‖defect p h f initial a t‖ ≤
      ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_norm_le

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, ‖defect p h f initial a t‖ ^ 2 ∂timeMeasure a (finish h a)) ≤
      mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_integral_bound

example : ∀ (p : Point) {n : ℕ} (h : Fin n → {r : ℝ // 0 < r})
    (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ)
    (θ : ℝ → ℝ) (smooth : ContDiff ℝ 1 θ),
    ‖∫ t, deriv θ t • defect p h f initial a t ∂timeMeasure a (finish h a)‖ ≤
      Real.sqrt (∫ t, ‖deriv θ t‖ ^ 2 ∂timeMeasure a (finish h a)) *
        Real.sqrt (mesh h / 3 * (‖initial‖ ^ 2 + loadEnergy p h f n le_rfl / 2)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.test_defect_bound

example : ∀ (p : Point) (initial : X p) (a : ℝ)
    (h : Fin 0 → {r : ℝ // 0 < r}) (f : Fin 0 → StrongDual ℝ (V p)),
    finish h a = a ∧ mesh h = 0 ∧
      (∀ t, affineState p h f initial a t = initial ∧ rightForm p h f initial a t = 0 ∧
        stepLoad p h f a t = 0 ∧ stepDual p h f initial a t = 0) ∧
      (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) = 0 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.empty_grid_retains_arbitrary_initial_only

example : ∀ (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) (initial : X p) (a θ : ℝ) (lower : 0 ≤ θ) (upper : θ ≤ 1),
    affineState p (fun _ : Fin 1 => h) (fun _ => f) initial a (a + θ * h.1) =
      (1 - θ) • initial + θ • state p (fun _ : Fin 1 => h) (fun _ => f) initial 1 (by omega) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.one_cell_is_actual_affine_segment

example : ∀ (p : Point) (f : Fin 2 → StrongDual ℝ (V p))
    (initial : X p) (a : ℝ),
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    finish h a = a + 4 ∧ mesh h = 3 ∧
      (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) =
        (‖increment p h f initial 0‖ ^ 2 + 3 * ‖increment p h f initial 1‖ ^ 2) / 3 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.unequal_two_cells_have_exact_third

example : ∀ (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p)) (initial : X p) (a : ℝ),
    (∫ t, stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      pivot p (state p h f initial n le_rfl) - pivot p initial :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.constant_test_cancels_internal_boundaries

example : ∀ (p : Point) (f : Fin 2 → StrongDual ℝ (V p))
    (initial : X p) (a : ℝ),
    let h : Fin 2 → {r : ℝ // 0 < r} := ![⟨1, by norm_num⟩, ⟨3, by norm_num⟩]
    (∫ t, formPivot p (rightForm p h f initial a t) ∂timeMeasure a (finish h a)) +
      (∫ t, t • stepDual p h f initial a t ∂timeMeasure a (finish h a)) =
      (a + 4) • pivot p (state p h f initial 2 (by omega)) - a • pivot p initial -
        (∫ t, defect p h f initial a t ∂timeMeasure a (finish h a)) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.linear_test_retains_negative_defect

example : ∀ (p : Point) (h : {r : ℝ // 0 < r})
    (f : StrongDual ℝ (V p)) (a : ℝ),
    ∃ initial : X p, (∀ w : W p, stateInclusion p w ≠ initial) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∀ w : W p, stateInclusion p w ≠
        affineState p (fun _ : Fin 1 => h) (fun _ => f) initial a (a + θ * h.1) :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.first_actual_affine_cell_has_no_W_lift

example : ∀ {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (a : ℝ),
    let p := nominalPoint
    let f : Fin n → StrongDual ℝ (V p) := fun _ => normalForceDual p (kappa p.1 • signedHeight)
    let initial := encodeState p 0 signedHeight
    normalForceDual p (kappa p.1 • signedHeight) ≠ 0 ∧
      (∫ t, ‖affineState p h f initial a t - stateInclusion p (rightForm p h f initial a t)‖ ^ 2
        ∂timeMeasure a (finish h a)) = 0 ∧
      ‖affineState p h f initial a a - stateInclusion p (rightForm p h f initial a a)‖ ^ 2 = 4 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.signed_equilibrium_zero_integrated_but_not_initial_point_mismatch

example : ∀ (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (f : Fin n → StrongDual ℝ (V p)) (initial : X p)
    (a : ℝ) (edited : W p),
    (∫ t, ‖Function.update (rightForm p h f initial a) a edited t‖ ^ 2
      ∂timeMeasure a (finish h a)) = formEnergy p h f initial n le_rfl ∧
      affineState p h f initial a a = initial ∧
      affineState p h f initial a (finish h a) = state p h f initial n le_rfl :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.null_endpoint_step_edit_preserves_integral_and_anchors

example : ∀ (p : Point) {n : ℕ}
    (h : Fin n → {r : ℝ // 0 < r}) (initial : X p) (a : ℝ),
    (∫ t, ‖affineState p h (fun _ => 0) initial a t -
      stateInclusion p (rightForm p h (fun _ => 0) initial a t)‖ ^ 2
      ∂timeMeasure a (finish h a)) ≤ mesh h / 3 * ‖initial‖ ^ 2 :=
  @Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.homogeneous_mismatch_has_no_load_term

end PublicStatementGuards

end
end Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.finish

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellStart

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellEnd

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_zero

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_succ

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_mono

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.grid_strict

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellEnd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cellEnd_eq

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_positive

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_order

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cell_subset

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cells_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.cells_disjoint

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.start_le_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.start_le_finish

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_continuous

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_before

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_after

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_continuous

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.ramp_grid

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_grid

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_before

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_after

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_hasDerivAt

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.steps_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.steps_outside

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.step_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.step_balance

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affineState_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_memL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_memL2

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepLoad_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_on_cell

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_quadrature

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mesh

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.step_le_mesh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.step_le_mesh

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mesh_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mesh_nonneg

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.mismatch_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.rightForm_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.stepDual_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affine_boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.affine_boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.boundary_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.boundary_formula

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.defect_integral_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.test_defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstruction.test_defect_bound

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.empty_grid_retains_arbitrary_initial_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.empty_grid_retains_arbitrary_initial_only

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.one_cell_is_actual_affine_segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.one_cell_is_actual_affine_segment

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.unequal_two_cells_have_exact_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.unequal_two_cells_have_exact_third

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.constant_test_cancels_internal_boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.constant_test_cancels_internal_boundaries

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.linear_test_retains_negative_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.linear_test_retains_negative_defect

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.first_actual_affine_cell_has_no_W_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.first_actual_affine_cell_has_no_W_lift

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.signed_equilibrium_zero_integrated_but_not_initial_point_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.signed_equilibrium_zero_integrated_but_not_initial_point_mismatch

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.null_endpoint_step_edit_preserves_integral_and_anchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.null_endpoint_step_edit_preserves_integral_and_anchors

/-- info: 'Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.homogeneous_mismatch_has_no_load_term' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceEvolutionTimeReconstructionRegressions.homogeneous_mismatch_has_no_load_term
