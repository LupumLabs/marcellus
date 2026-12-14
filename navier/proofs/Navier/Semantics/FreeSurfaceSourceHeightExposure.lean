import Navier.Semantics.FreeSurfaceSourceLoadComparison

/-! Joint height coefficients and original-mass covered contributions. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceHeightExposure

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceCellCertificate FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin
  FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceLoadComparison
  FreeSurfaceEvolutionWeakSolution
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem physicalHeight_norm_le (p : Point) (x : X p) :
    ‖physicalHeight p x‖ ≤ ‖x‖ / heightScale p := by
  have identity := physical_state_norm_sq p x
  have positive := heightScale_pos p
  have squares : (‖physicalHeight p x‖ * heightScale p) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [mul_pow, heightScale_sq]
    nlinarith [sq_nonneg ‖velocity p x‖]
  apply (le_div_iff₀ positive).2
  exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) positive.le) (norm_nonneg _)).1 squares

theorem height_difference_norm_le (p : Point) (x y : X p) :
    ‖physicalHeight p x - physicalHeight p y‖ ≤ ‖x - y‖ / heightScale p := by
  simpa only [map_sub] using physicalHeight_norm_le p (x - y)

theorem transport_physicalHeight {first second : Point} (same : first = second) (x : X first) :
    physicalHeight second (stateTransport same x) = physicalHeight first x := by
  subst second
  rfl

theorem sourceState_physicalHeight (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start t) =
      height r start t := by
  rw [sourceState_encode, encodeState_physicalHeight]

theorem source_height_q44_endpoints (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) (phase : Fin 2) :
    physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start start) phase =
        (Word.wordValue (Evolution.phaseWord r.eta_start phase) : ℝ) / 2 ^ 44 ∧
      physicalHeight (actualPhysicalPoint r parameters)
        (sourceState r parameters start (start + step)) phase =
          (Word.wordValue (Evolution.phaseWord r.eta_end phase) : ℝ) / 2 ^ 44 := by
  simp only [sourceState_physicalHeight, height, affine_start, affine_end, decode_apply, and_self]

theorem height_eq_of_fields (first second : free_surface.CellReconstruction)
    (atStart : first.eta_start = second.eta_start) (atEnd : first.eta_end = second.eta_end)
    (start t : ℝ) : height first start t = height second start t := by
  simp only [height, atStart, atEnd]

def originalMass (shutter : ℝ → ℝ) : ℝ := ∫ t, shutter t

def coveredExposure (shutter observed : ℝ → ℝ) (start finish : ℝ)
    (coefficients : ℝ → PhaseVector) : PhaseVector :=
  (originalMass shutter)⁻¹ • ∫ t in start..finish, observed t • coefficients t

def physicalHeightExposure (p : Point) (shutter observed : ℝ → ℝ) (U : ℝ → X p) : PhaseVector :=
  (originalMass shutter)⁻¹ • ∫ t, observed t • physicalHeight p (U t)

theorem observed_integrable {shutter observed : ℝ → ℝ}
    (hs : Integrable shutter) (ho : AEStronglyMeasurable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t) : Integrable observed := by
  apply hs.mono' ho
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (coverage t).1]
  exact (coverage t).2

theorem coveredExposure_eq_global (shutter observed : ℝ → ℝ) (start finish : ℝ)
    (ordered : start ≤ finish) (coefficients : ℝ → PhaseVector)
    (support : ∀ t ∉ Icc start finish, observed t = 0) :
    coveredExposure shutter observed start finish coefficients =
      (originalMass shutter)⁻¹ • ∫ t, observed t • coefficients t := by
  unfold coveredExposure
  congr 1
  rw [intervalIntegral.integral_of_le ordered, ← integral_Icc_eq_integral_Ioc]
  rw [← integral_indicator measurableSet_Icc]
  congr 1
  funext t
  by_cases inside : t ∈ Icc start finish
  · exact indicator_of_mem inside _
  · rw [indicator_of_notMem inside, support t inside, zero_smul]

private theorem weighted_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {observed : ℝ → ℝ} (ho : Integrable observed) {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : IntegrableOn (fun t => observed t • f t) (Icc a b) := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ho.restrict.smul_bdd C (hf.aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht => bound t ht)

private theorem integrable_of_support {a b : ℝ} {f : ℝ → PhaseVector}
    (hf : IntegrableOn f (Icc a b)) (support : ∀ t ∉ Icc a b, f t = 0) : Integrable f := by
  have indicator : Integrable ((Icc a b).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).2 hf
  apply indicator.congr
  filter_upwards [] with t
  by_cases inside : t ∈ Icc a b
  · exact indicator_of_mem inside _
  · rw [indicator_of_notMem inside, support t inside]

private theorem integral_cells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (start : ℝ) (n : ℕ) (f : ℝ → E)
    (cellIntegrable : ∀ i : Fin n, IntervalIntegrable f volume (cellStart start i.val)
      (cellStart start i.val + step)) :
    IntervalIntegrable f volume start (cellStart start n) ∧
      (∑ i : Fin n, ∫ t in cellStart start i.val..cellStart start i.val + step, f t) =
        ∫ t in start..cellStart start n, f t := by
  induction n with
  | zero => simp only [cellStart_zero, Finset.univ_eq_empty, Finset.sum_empty,
      intervalIntegral.integral_same, and_true]; exact IntervalIntegrable.refl
  | succ n ih =>
    obtain ⟨previous, identity⟩ := ih (fun i => cellIntegrable i.castSucc)
    have next : IntervalIntegrable f volume (cellStart start n) (cellStart start n + step) := by
      simpa only [Fin.val_last] using cellIntegrable (Fin.last n)
    refine ⟨by simpa only [cellStart_succ] using previous.trans next, ?_⟩
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, ∫ t in cellStart start i.val..cellStart start i.val + step, f t) +
      (∫ t in cellStart start n..cellStart start n + step, f t) = _
    rw [identity, cellStart_succ]
    exact intervalIntegral.integral_add_adjacent_intervals previous next

section Execution

variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}

theorem prefixSource_physicalHeight (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (i : Fin receipts.length) (t : ℝ) :
    physicalHeight (view.point ⟨0, nonempty⟩) (prefixSource view nonempty start i t) =
      height (view.receipt i).reconstruction (cellStart start i.val) t := by
  simp only [prefixSource, ExecutionView.transport, transport_physicalHeight, sourceState_physicalHeight]

theorem prefix_height_q44_endpoints (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (i : Fin receipts.length) (phase : Fin 2) :
    physicalHeight (view.point ⟨0, nonempty⟩)
        (prefixSource view nonempty start i (cellStart start i.val)) phase =
      (Word.wordValue (Evolution.phaseWord (view.receipt i).reconstruction.eta_start phase) : ℝ) / 2 ^ 44 ∧
    physicalHeight (view.point ⟨0, nonempty⟩)
        (prefixSource view nonempty start i (cellStart start i.val + step)) phase =
      (Word.wordValue (Evolution.phaseWord (view.receipt i).reconstruction.eta_end phase) : ℝ) / 2 ^ 44 := by
  simp only [prefixSource_physicalHeight, height, affine_start, affine_end, decode_apply, and_self]

def postStateCap (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ) : ℝ :=
  Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
    (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
      ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64 +
        Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
          ‖announcedLoad view nonempty start x - external x‖ ^ 2)

def preStateCap (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ) : ℝ :=
  Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
    (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
      ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 +
        Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
          ‖announcedLoad view nonempty start x - external x‖ ^ 2)

/- The half-open history is an integration representative, with terminal value zero. -/
def heightHistory (view : ExecutionView execution) (start t : ℝ) : PhaseVector :=
  ∑ i : Fin receipts.length, (Ico (cellStart start i.val) (cellStart start i.val + step)).indicator
    (height (view.receipt i).reconstruction (cellStart start i.val)) t

def sourceExposure (view : ExecutionView execution) (start : ℝ) (shutter observed : ℝ → ℝ) :
    PhaseVector := coveredExposure shutter observed start (cellStart start receipts.length)
      (heightHistory view start)

private theorem cell_le_end (start : ℝ) (index : ℕ) :
    cellStart start index ≤ cellStart start index + step :=
  le_add_of_nonneg_right (by norm_num [step])

private theorem global_order (start : ℝ) (n : ℕ) : start ≤ cellStart start n := by
  simpa only [cellStart_zero] using cellStart_mono start (Nat.zero_le n)

private theorem cell_subset (start : ℝ) (i : Fin receipts.length) :
    Icc (cellStart start i.val) (cellStart start i.val + step) ⊆
      Icc start (cellStart start receipts.length) := by
  intro t inside
  refine ⟨(global_order start i.val).trans inside.1, inside.2.trans ?_⟩
  rw [← cellStart_succ]
  exact cellStart_mono start i.isLt

theorem heightHistory_cell (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length)
    {t : ℝ} (inside : t ∈ Ioo (cellStart start i.val) (cellStart start i.val + step)) :
    heightHistory view start t = height (view.receipt i).reconstruction (cellStart start i.val) t := by
  have off (j : Fin receipts.length) (different : j ≠ i) :
      t ∉ Ico (cellStart start j.val) (cellStart start j.val + step) := by
    intro other
    have differentValue : j.val ≠ i.val := fun h => different (Fin.ext h)
    rcases lt_or_gt_of_ne differentValue with before | after
    · have ordered : cellStart start j.val + step ≤ cellStart start i.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans inside.1.le)) other.2
    · have ordered : cellStart start i.val + step ≤ cellStart start j.val := by
        rw [← cellStart_succ]
        exact cellStart_mono start (by omega)
      exact (not_lt_of_ge (ordered.trans other.1)) inside.2
  rw [heightHistory, Finset.sum_eq_single i]
  · exact indicator_of_mem (show t ∈ Ico (cellStart start i.val) (cellStart start i.val + step)
      from ⟨inside.1.le, inside.2⟩) _
  · intro j _ different
    exact indicator_of_notMem (off j different) _
  · simp

theorem heightHistory_cell_ae (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length) :
    heightHistory view start =ᵐ[cellMeasure (cellStart start i.val)]
      height (view.receipt i).reconstruction (cellStart start i.val) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne (cellStart start i.val)),
    ae_restrict_of_ae (volume.ae_ne (cellStart start i.val + step))] with t ht left right
  exact heightHistory_cell view start i ⟨lt_of_le_of_ne ht.1 left.symm, lt_of_le_of_ne ht.2 right⟩

theorem heightHistory_terminal (view : ExecutionView execution) (start : ℝ) :
    heightHistory view start (cellStart start receipts.length) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply indicator_of_notMem
  intro inside
  have ordered : cellStart start i.val + step ≤ cellStart start receipts.length := by
    rw [← cellStart_succ]
    exact cellStart_mono start i.isLt
  exact (not_lt_of_ge ordered) inside.2

theorem heightHistory_outside (view : ExecutionView execution) (start t : ℝ)
    (outside : t ∉ Icc start (cellStart start receipts.length)) : heightHistory view start t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply indicator_of_notMem
  intro inside
  exact outside (cell_subset start i ⟨inside.1, inside.2.le⟩)

private theorem cap_continuous (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) :
    ContinuousOn (postStateCap view nonempty start external initial i)
        (Icc start (cellStart start receipts.length)) ∧
      ContinuousOn (preStateCap view nonempty start external initial i)
        (Icc start (cellStart start receipts.length)) := by
  have integrable : IntegrableOn (fun t => ‖announcedLoad view nonempty start t - external t‖ ^ 2)
      (Icc start (cellStart start receipts.length)) := by
    simpa only [timeMeasure, IntegrableOn, Pi.sub_apply] using
      ((announcedLoad_memLp view nonempty start).sub hf).norm.integrable_sq
  have primitive : ContinuousOn (fun t => ∫ x in start..t,
      ‖announcedLoad view nonempty start x - external x‖ ^ 2)
        (Icc start (cellStart start receipts.length)) := by
    have onUnordered : IntegrableOn
        (fun t => ‖announcedLoad view nonempty start t - external t‖ ^ 2)
        (uIcc start (cellStart start receipts.length)) := by
      simpa only [uIcc_of_le (global_order start _)] using integrable
    simpa only [uIcc_of_le (global_order start _)] using
      intervalIntegral.continuousOn_primitive_interval onUnordered
  constructor
  · exact continuousOn_const.add (continuousOn_const.mul primitive).sqrt
  · exact continuousOn_const.add (continuousOn_const.mul primitive).sqrt

private theorem weighted_source_cell_integrable (view : ExecutionView execution) (start : ℝ)
    {observed : ℝ → ℝ} (ho : Integrable observed) (i : Fin receipts.length) :
    IntegrableOn (fun t => observed t • height (view.receipt i).reconstruction (cellStart start i.val) t)
      (Icc (cellStart start i.val) (cellStart start i.val + step)) :=
  weighted_integrable ho (affine_continuous _ _ _).continuousOn

private theorem weighted_heightHistory_cell_integrable (view : ExecutionView execution) (start : ℝ)
    {observed : ℝ → ℝ} (ho : Integrable observed) (i : Fin receipts.length) :
    IntegrableOn (fun t => observed t • heightHistory view start t)
      (Icc (cellStart start i.val) (cellStart start i.val + step)) := by
  apply (weighted_source_cell_integrable view start ho i).congr
  exact (heightHistory_cell_ae view start i).symm.mono
    (fun t ht => congrArg (fun value : PhaseVector => observed t • value) ht)

theorem sourceExposure_partition (view : ExecutionView execution) (start : ℝ)
    (shutter observed : ℝ → ℝ) (ho : Integrable observed) :
    sourceExposure view start shutter observed = (originalMass shutter)⁻¹ •
      ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
        observed t • height (view.receipt i).reconstruction (cellStart start i.val) t := by
  have cellIntegrable (i : Fin receipts.length) :
      IntervalIntegrable (fun t => observed t • heightHistory view start t) volume
        (cellStart start i.val) (cellStart start i.val + step) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (cell_le_end start i.val)).2
    exact weighted_heightHistory_cell_integrable view start ho i
  have partition := (integral_cells start receipts.length _ cellIntegrable).2
  rw [sourceExposure, coveredExposure, ← partition]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply intervalIntegral.integral_congr_Ioo_of_le (cell_le_end start i.val)
  intro t ht
  exact congrArg (fun value : PhaseVector => observed t • value) (heightHistory_cell view start i ht)

theorem sourceExposure_eq_global (view : ExecutionView execution) (start : ℝ)
    (shutter observed : ℝ → ℝ)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0) :
    sourceExposure view start shutter observed =
      (originalMass shutter)⁻¹ • ∫ t, observed t • heightHistory view start t :=
  coveredExposure_eq_global shutter observed start _ (global_order start _) _ support

theorem exposure_difference_partition (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (shutter observed : ℝ → ℝ)
    (ho : Integrable observed) (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length))) :
    coveredExposure shutter observed start (cellStart start receipts.length)
        (fun t => physicalHeight (view.point ⟨0, nonempty⟩) (U t)) -
      sourceExposure view start shutter observed =
        (originalMass shutter)⁻¹ • ∑ i : Fin receipts.length,
          ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t • (physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
              height (view.receipt i).reconstruction (cellStart start i.val) t) := by
  have hc : ContinuousOn (fun t => physicalHeight (view.point ⟨0, nonempty⟩) (U t))
      (Icc start (cellStart start receipts.length)) :=
    (physicalHeight (view.point ⟨0, nonempty⟩)).continuous.comp_continuousOn continuous
  have cellIntegrable (i : Fin receipts.length) := weighted_integrable ho (hc.mono (cell_subset start i))
  have interval (i : Fin receipts.length) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (cell_le_end start i.val)).2 (cellIntegrable i)
  have partition := (integral_cells start receipts.length _ interval).2
  rw [coveredExposure, ← partition, sourceExposure_partition view start shutter observed ho,
    ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_sub (interval i)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (cell_le_end start i.val)).2
      (weighted_source_cell_integrable view start ho i))]
  congr 1
  funext t
  exact (smul_sub (observed t) _ _).symm

theorem exposure_integrable (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (observed : ℝ → ℝ) (ho : Integrable observed)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0)
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length))) :
    Integrable (fun t => observed t • physicalHeight (view.point ⟨0, nonempty⟩) (U t)) ∧
      Integrable (fun t => observed t • heightHistory view start t) := by
  constructor
  · apply integrable_of_support
    · exact weighted_integrable ho
        ((physicalHeight (view.point ⟨0, nonempty⟩)).continuous.comp_continuousOn continuous)
    · intro t outside
      rw [support t outside, zero_smul]
  · apply integrable_of_support
    · apply (intervalIntegrable_iff_integrableOn_Icc_of_le (global_order start receipts.length)).1
      apply (integral_cells start receipts.length _ ?_).1
      intro i
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (cell_le_end start i.val)).2
        (weighted_heightHistory_cell_integrable view start ho i)
    · intro t outside
      rw [support t outside, zero_smul]

private theorem height_bound_of_state_bound (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (i : Fin receipts.length)
    (U : ℝ → X (view.point ⟨0, nonempty⟩)) (t B : ℝ)
    (bound : ‖U t - prefixSource view nonempty start i t‖ ≤ B) :
    ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
      height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
        B / heightScale (view.point ⟨0, nonempty⟩) := by
  have projection := height_difference_norm_le (view.point ⟨0, nonempty⟩) (U t)
    (prefixSource view nonempty start i t)
  rw [prefixSource_physicalHeight] at projection
  exact projection.trans (div_le_div_of_nonneg_right bound (heightScale_pos _).le)

private theorem exposure_norm_bound (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (shutter observed : ℝ → ℝ)
    (ho : Integrable observed) (mass : 0 < originalMass shutter)
    (nonnegative : ∀ t, 0 ≤ observed t)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0)
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length)))
    (caps : Fin receipts.length → ℝ → ℝ)
    (capContinuous : ∀ i, ContinuousOn (caps i) (Icc start (cellStart start receipts.length)))
    (stateBound : ∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val)
      (cellStart start i.val + step), ‖U t - prefixSource view nonempty start i t‖ ≤ caps i t) :
    ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
      sourceExposure view start shutter observed‖ ≤
        (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
          ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t * caps i t := by
  rw [physicalHeightExposure, ← coveredExposure_eq_global shutter observed start _
    (global_order start _) _ support,
    exposure_difference_partition view nonempty start shutter observed ho U continuous]
  let piece (i : Fin receipts.length) : PhaseVector :=
    ∫ t in cellStart start i.val..cellStart start i.val + step,
      observed t • (physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
        height (view.receipt i).reconstruction (cellStart start i.val) t)
  have each (i : Fin receipts.length) : ‖piece i‖ ≤
      (∫ t in cellStart start i.val..cellStart start i.val + step, observed t * caps i t) /
        heightScale (view.point ⟨0, nonempty⟩) := by
    have scalar : IntervalIntegrable (fun t => observed t * caps i t) volume
        (cellStart start i.val) (cellStart start i.val + step) := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le (cell_le_end start i.val)).2
      simpa only [smul_eq_mul] using weighted_integrable ho ((capContinuous i).mono (cell_subset start i))
    have comparison : ∀ᵐ t ∂volume, t ∈ Ioc (cellStart start i.val) (cellStart start i.val + step) →
        ‖observed t • (physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
          height (view.receipt i).reconstruction (cellStart start i.val) t)‖ ≤
            (observed t * caps i t) / heightScale (view.point ⟨0, nonempty⟩) := by
      filter_upwards [] with t
      intro inside
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nonnegative t)]
      calc
        observed t * ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
            height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
          observed t * (caps i t / heightScale (view.point ⟨0, nonempty⟩)) :=
            mul_le_mul_of_nonneg_left (height_bound_of_state_bound view nonempty start i U t _
              (stateBound i t ⟨inside.1.le, inside.2⟩)) (nonnegative t)
        _ = _ := by ring
    have bound := intervalIntegral.norm_integral_le_of_norm_le (cell_le_end start i.val)
      comparison (scalar.div_const (heightScale (view.point ⟨0, nonempty⟩)))
    simpa only [piece, intervalIntegral.integral_div] using bound
  change ‖(originalMass shutter)⁻¹ • ∑ i : Fin receipts.length, piece i‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 mass)]
  calc
    (originalMass shutter)⁻¹ * ‖∑ i : Fin receipts.length, piece i‖ ≤
        (originalMass shutter)⁻¹ * ∑ i : Fin receipts.length, ‖piece i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 mass.le)
    _ ≤ (originalMass shutter)⁻¹ * ∑ i : Fin receipts.length,
        (∫ t in cellStart start i.val..cellStart start i.val + step, observed t * caps i t) /
          heightScale (view.point ⟨0, nonempty⟩) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => each i)) (inv_nonneg.2 mass.le)
    _ = _ := by rw [← Finset.sum_div]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem external_height_certificate (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
      (cellStart start receipts.length) u (evolutionRhs _ external u))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length)))
    (ae : U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) :
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
        height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
          postStateCap view nonempty start external (U start) i t / heightScale (view.point ⟨0, nonempty⟩)) ∧
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
        height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
          preStateCap view nonempty start external (U start) i t / heightScale (view.point ⟨0, nonempty⟩)) := by
  obtain ⟨post, pre⟩ := external_source_certificate view nonempty start external u U hf hu weak continuous ae
  exact ⟨fun i t inside => height_bound_of_state_bound view nonempty start i U t _ (post i t inside),
    fun i t inside => height_bound_of_state_bound view nonempty start i U t _ (pre i t inside)⟩

theorem external_exposure_certificate (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
      (cellStart start receipts.length) u (evolutionRhs _ external u))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length)))
    (ae : U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t))
    (shutter observed : ℝ → ℝ) (hs : Integrable shutter) (ho : AEStronglyMeasurable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t) (mass : 0 < originalMass shutter)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0) :
    ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
      sourceExposure view start shutter observed‖ ≤
        (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
          ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t * postStateCap view nonempty start external (U start) i t ∧
    ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
      sourceExposure view start shutter observed‖ ≤
        (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
          ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t * preStateCap view nonempty start external (U start) i t := by
  have weight := observed_integrable hs ho coverage
  obtain ⟨post, pre⟩ := external_source_certificate view nonempty start external u U hf hu weak continuous ae
  refine ⟨exposure_norm_bound view nonempty start shutter observed weight mass
    (fun t => (coverage t).1) support U continuous (postStateCap view nonempty start external (U start))
    (fun i => (cap_continuous view nonempty start external hf (U start) i).1) post, ?_⟩
  exact exposure_norm_bound view nonempty start shutter observed weight mass
    (fun t => (coverage t).1) support U continuous (preStateCap view nonempty start external (U start))
    (fun i => (cap_continuous view nonempty start external hf (U start) i).2) pre

theorem external_height_exposure_exists (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ)
    (hs : Integrable shutter) (ho : AEStronglyMeasurable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t) (mass : 0 < originalMass shutter)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0) :
    ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩)),
      MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
      HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length)
        u (evolutionRhs _ external u) ∧
      ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
      (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
      U start = initial ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
          height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
            postStateCap view nonempty start external initial i t / heightScale (view.point ⟨0, nonempty⟩)) ∧
      (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
        ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
          height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
            preStateCap view nonempty start external initial i t / heightScale (view.point ⟨0, nonempty⟩)) ∧
      ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
        sourceExposure view start shutter observed‖ ≤
          (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
            ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
              observed t * postStateCap view nonempty start external initial i t ∧
      ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
        sourceExposure view start shutter observed‖ ≤
          (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
            ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
              observed t * preStateCap view nonempty start external initial i t := by
  have ordered : start < cellStart start receipts.length := by
    unfold cellStart
    have count : (0 : ℝ) < receipts.length := by exact_mod_cast nonempty
    exact lt_add_of_pos_right start (mul_pos count (by norm_num [step]))
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial⟩ :=
    weak_solution_exists _ start _ ordered external hf initial
  obtain ⟨postHeight, preHeight⟩ :=
    external_height_certificate view nonempty start external u U hf hu weak continuous ae
  obtain ⟨postExposure, preExposure⟩ := external_exposure_certificate view nonempty start external
    u U hf hu weak continuous ae shutter observed hs ho coverage mass support
  exact ⟨u, U, hu, weak, continuous, ae, atInitial,
    by simpa only [atInitial] using postHeight,
    by simpa only [atInitial] using preHeight,
    by simpa only [atInitial] using postExposure,
    by simpa only [atInitial] using preExposure⟩

end Execution

end
end Navier.Semantics.FreeSurfaceSourceHeightExposure
