import Navier.Semantics.FreeSurfaceSourceHeightExposure
import Navier.Semantics.FreeSurfaceSourceLoadComparisonRegressions

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions

open Set Filter MeasureTheory FreeSurfacePhysical FreeSurfaceHilbert FreeSurfaceStateSpace
  FreeSurfaceCellCertificate FreeSurfaceTimeRegularization FreeSurfaceTimeCertificate
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceSourceReconstruction FreeSurfaceSourceJoin
  FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceLoadComparison
  FreeSurfaceSourceCharges
  FreeSurfaceEvolutionWeakSolution FreeSurfaceSourceHeightExposure
  FreeSurfaceEvolutionResolventRegressions FreeSurfaceSourceChargesRegressions
  FreeSurfaceSourceLoadComparisonRegressions
open scoped Topology ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem sharp_signed_pure_height (p : Point) :
    velocity p (encodeState p 0 signedHeight) = 0 ∧
      physicalHeight p (encodeState p 0 signedHeight) 0 = 1 ∧
      physicalHeight p (encodeState p 0 signedHeight) 1 = -1 ∧
      ‖physicalHeight p (encodeState p 0 signedHeight)‖ =
        ‖encodeState p 0 signedHeight‖ / heightScale p ∧
      0 < ‖physicalHeight p (encodeState p 0 signedHeight)‖ := by
  have signedNonzero : signedHeight ≠ 0 := by
    intro zero
    have phase := congrArg (fun value : PhaseVector => value 0) zero
    norm_num [signedHeight] at phase
  refine ⟨encodeState_velocity _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [encodeState_physicalHeight]
    norm_num [signedHeight]
  · rw [encodeState_physicalHeight]
    norm_num [signedHeight]
  · rw [encodeState_physicalHeight, ← physicalKinematicInsert_apply, physicalKinematicInsert_norm]
    change ‖signedHeight‖ = heightScale p * ‖signedHeight‖ / heightScale p
    field_simp [(heightScale_pos p).ne']
  · rw [encodeState_physicalHeight]
    exact norm_pos_iff.mpr signedNonzero

theorem both_charts_preserve_height (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    height { r with chart := .Cubic } start t = height { r with chart := .Quintic } start t ∧
      physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters .Cubic) =
        physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters .Quintic) := by
  exact ⟨height_eq_of_fields _ _ rfl rfl start t, by rw [boundaryX_physicalHeight, boundaryX_physicalHeight]⟩

private def fullShutter (start : ℝ) : ℝ → ℝ :=
  (Icc start (start + step)).indicator (fun _ => 2)

private def halfObserved (start : ℝ) : ℝ → ℝ :=
  (Icc start (start + step / 2)).indicator (fun _ => 1)

private theorem density_weights (start : ℝ) :
    Integrable (fullShutter start) ∧ AEStronglyMeasurable (halfObserved start) ∧
      (∀ t, 0 ≤ halfObserved start t ∧ halfObserved start t ≤ fullShutter start t) ∧
      originalMass (fullShutter start) = 2 * step ∧
      originalMass (halfObserved start) = step / 2 ∧
      (∀ t ∉ Icc start (start + step), halfObserved start t = 0) := by
  have order : start ≤ start + step := le_add_of_nonneg_right (by norm_num [step])
  have halfOrder : start ≤ start + step / 2 := le_add_of_nonneg_right (by norm_num [step])
  have half : start + step / 2 ≤ start + step := by norm_num [step]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (integrable_indicator_iff measurableSet_Icc).2 (integrable_const (2 : ℝ))
  · exact aestronglyMeasurable_const.indicator measurableSet_Icc
  · intro t
    by_cases covered : t ∈ Icc start (start + step / 2)
    · have represented : t ∈ Icc start (start + step) := ⟨covered.1, covered.2.trans half⟩
      norm_num [halfObserved, fullShutter, covered, represented]
    · by_cases represented : t ∈ Icc start (start + step)
      · norm_num [halfObserved, fullShutter, covered, represented]
      · norm_num [halfObserved, fullShutter, covered, represented]
  · rw [originalMass, fullShutter, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le order,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · rw [originalMass, halfObserved, integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le halfOrder,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  · intro t outside
    have absent : t ∉ Icc start (start + step / 2) :=
      fun inside => outside ⟨inside.1, inside.2.trans half⟩
    exact indicator_of_notMem absent _

theorem partial_coverage_retains_original_mass (start : ℝ) :
    let shutter := (Icc start (start + step)).indicator (fun _ : ℝ => (2 : ℝ))
    let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
    originalMass shutter = 2 * step ∧ originalMass shutter ≠ 1 ∧
      originalMass observed = step / 2 ∧
      coveredExposure shutter observed start (start + step) (fun _ => signedHeight) =
        (1 / 4 : ℝ) • signedHeight ∧
      coveredExposure shutter observed start (start + step) (fun _ => signedHeight) ≠ signedHeight := by
  dsimp only
  obtain ⟨_, _, _, fullMass, observedMass, support⟩ := density_weights start
  have exactExposure : coveredExposure (fullShutter start) (halfObserved start) start (start + step)
      (fun _ => signedHeight) = (1 / 4 : ℝ) • signedHeight := by
    rw [coveredExposure_eq_global _ _ _ _ (le_add_of_nonneg_right (by norm_num [step])) _ support,
      integral_smul_const, ← originalMass, fullMass, observedMass, smul_smul]
    congr 1
    norm_num [step]
  refine ⟨fullMass, ?_, observedMass, exactExposure, ?_⟩
  · change originalMass (fullShutter start) ≠ 1
    rw [fullMass]
    norm_num [step]
  · change coveredExposure (fullShutter start) (halfObserved start) start (start + step)
      (fun _ => signedHeight) ≠ signedHeight
    rw [exactExposure]
    intro equal
    have phase := congrArg (fun value : PhaseVector => value 0) equal
    norm_num [PiLp.smul_apply, signedHeight] at phase

theorem actual_signed_source_height_and_exposure
    (chart : free_surface.Chart) (event : Bool) (start : ℝ) :
    ∃ owner receipt after remaining,
      ∃ execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining,
      ∃ view : ExecutionView execution,
        free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
        receipt.reconstruction.old_chart = chart ∧
        receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 0 = 1 / 16384 ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 1 = -(1 / 16384) ∧
        (∀ phase : Fin 2,
          physicalHeight (view.point ⟨0, Nat.zero_lt_succ 0⟩)
              (prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ start) phase =
            (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_start phase) : ℝ) / 2 ^ 44 ∧
          physicalHeight (view.point ⟨0, Nat.zero_lt_succ 0⟩)
              (prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ (start + step)) phase =
            (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end phase) : ℝ) / 2 ^ 44) ∧
        let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
        let offset := normalForceDual p (kappa p.1 • signedHeight)
        let external : ℝ → StrongDual ℝ (V p) :=
          fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
        let shutter := (Icc start (start + step)).indicator (fun _ : ℝ => (2 : ℝ))
        let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
        offset ≠ 0 ∧
        0 < ∫ x in start..(start + step), ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2 ∧
        originalMass shutter = 2 * step ∧ originalMass observed = step / 2 ∧
        ∀ initial : X p, ∃ (u : ℝ → W p) (U : ℝ → X p),
          MemLp u 2 (timeMeasure start (cellStart start [receipt].length)) ∧
          HasWeakTimeDerivative p start (cellStart start [receipt].length) u (evolutionRhs p external u) ∧
          ContinuousOn U (Icc start (cellStart start [receipt].length)) ∧
          (U =ᵐ[timeMeasure start (cellStart start [receipt].length)] fun t => stateInclusion p (u t)) ∧
          U start = initial ∧
          (∀ t ∈ Icc start (start + step),
            ‖physicalHeight p (U t) - height receipt.reconstruction start t‖ ≤
              postStateCap view (Nat.zero_lt_succ 0) start external initial ⟨0, Nat.zero_lt_succ 0⟩ t /
                heightScale p ∧
            ‖physicalHeight p (U t) - height receipt.reconstruction start t‖ ≤
              preStateCap view (Nat.zero_lt_succ 0) start external initial ⟨0, Nat.zero_lt_succ 0⟩ t /
                heightScale p) ∧
          ‖physicalHeightExposure p shutter observed U - sourceExposure view start shutter observed‖ ≤
            (1 / (2 * step * heightScale p)) * ∫ t in start..(start + step),
              observed t * postStateCap view (Nat.zero_lt_succ 0) start external initial
                ⟨0, Nat.zero_lt_succ 0⟩ t ∧
          ‖physicalHeightExposure p shutter observed U - sourceExposure view start shutter observed‖ ≤
            (1 / (2 * step * heightScale p)) * ∫ t in start..(start + step),
              observed t * preStateCap view (Nat.zero_lt_succ 0) start external initial
                ⟨0, Nat.zero_lt_succ 0⟩ t := by
  obtain ⟨owner, receipt, after, remaining, execution, view, call, oldChart, newChart, q0, q1, source⟩ :=
    actual_signed_chart_with_positive_external_mismatch chart event start
  refine ⟨owner, receipt, after, remaining, execution, view, call, oldChart, newChart, q0, q1, ?_, ?_⟩
  · intro phase
    simpa only [cellStart_zero, ExecutionView.receipt, List.getElem_cons_zero] using
      prefix_height_q44_endpoints view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ phase
  · dsimp only at source ⊢
    obtain ⟨nonzero, _, positiveMismatch, _⟩ := source
    let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
    let offset := normalForceDual p (kappa p.1 • signedHeight)
    let external : ℝ → StrongDual ℝ (V p) :=
      fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
    obtain ⟨hs, ho, coverage, fullMass, observedMass, support⟩ := density_weights start
    refine ⟨nonzero, positiveMismatch, fullMass, observedMass, ?_⟩
    intro initial
    have hf : MemLp external 2 (timeMeasure start (cellStart start [receipt].length)) :=
      (announcedLoad_memLp view (Nat.zero_lt_succ 0) start).add (memLp_const offset)
    have finish : cellStart start [receipt].length = start + step := by
      simp only [List.length_cons, List.length_nil, Nat.zero_add, cellStart_succ, cellStart_zero]
    have supportGlobal : ∀ t ∉ Icc start (cellStart start [receipt].length), halfObserved start t = 0 := by
      simpa only [finish] using support
    have massPositive : 0 < originalMass (fullShutter start) := by
      rw [fullMass]
      norm_num [step]
    obtain ⟨u, U, hu, weak, continuous, ae, atInitial, postHeight, preHeight, postExposure, preExposure⟩ :=
      external_height_exposure_exists view (Nat.zero_lt_succ 0) start external hf initial
        (fullShutter start) (halfObserved start) hs ho coverage massPositive supportGlobal
    have collapse (f : Fin [receipt].length → ℝ) :
        (∑ i, f i) = f ⟨0, Nat.zero_lt_succ 0⟩ := by
      apply Finset.sum_eq_single
      · intro i _ different
        have zero : i.val = 0 := by have bound := i.isLt; simp only [List.length_cons,
          List.length_nil, Nat.zero_add] at bound; omega
        exact (different (Fin.ext zero)).elim
      · intro absent
        exact (absent (Finset.mem_univ _)).elim
    refine ⟨u, U, hu, weak, continuous, ae, atInitial, ?_, ?_, ?_⟩
    · intro t inside
      have cellInside : t ∈ Icc (cellStart start 0) (cellStart start 0 + step) := by
        simpa only [cellStart_zero] using inside
      exact ⟨by simpa only [cellStart_zero, ExecutionView.receipt, List.getElem_cons_zero,
          external, offset, p] using postHeight ⟨0, Nat.zero_lt_succ 0⟩ t cellInside,
        by simpa only [cellStart_zero, ExecutionView.receipt, List.getElem_cons_zero,
          external, offset, p] using preHeight ⟨0, Nat.zero_lt_succ 0⟩ t cellInside⟩
    · rw [fullMass, collapse] at postExposure
      simpa only [cellStart_zero, fullShutter, halfObserved, external, offset, p] using postExposure
    · rw [fullMass, collapse] at preExposure
      simpa only [cellStart_zero, fullShutter, halfObserved, external, offset, p] using preExposure

theorem empty_exposure_requires_no_point (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner)
    (start : ℝ) (shutter observed : ℝ → ℝ) :
    ∃ view : ExecutionView (Success.Executed.nil owner budget),
      heightHistory view start = 0 ∧ sourceExposure view start shutter observed = 0 := by
  obtain ⟨view, _⟩ := empty_execution_needs_no_external_carrier owner budget invariant start
  refine ⟨view, ?_, ?_⟩
  · funext t
    simp [heightHistory]
  · simp [sourceExposure, coveredExposure, cellStart_zero]

section PublicStatementGuards

set_option linter.unusedVariables false

example : ∀ (p : Point) (x : X p),
    ‖physicalHeight p x‖ ≤ ‖x‖ / heightScale p :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeight_norm_le

example : ∀ (p : Point) (x y : X p),
    ‖physicalHeight p x - physicalHeight p y‖ ≤ ‖x - y‖ / heightScale p :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.height_difference_norm_le

example : ∀ {first second : Point} (same : first = second) (x : X first),
    physicalHeight second (stateTransport same x) = physicalHeight first x :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.transport_physicalHeight

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start t) =
      height r start t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceState_physicalHeight

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) (phase : Fin 2),
    physicalHeight (actualPhysicalPoint r parameters) (sourceState r parameters start start) phase =
        (Word.wordValue (Evolution.phaseWord r.eta_start phase) : ℝ) / 2 ^ 44 ∧
      physicalHeight (actualPhysicalPoint r parameters)
        (sourceState r parameters start (start + step)) phase =
          (Word.wordValue (Evolution.phaseWord r.eta_end phase) : ℝ) / 2 ^ 44 :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.source_height_q44_endpoints

example : ∀ (first second : free_surface.CellReconstruction)
    (atStart : first.eta_start = second.eta_start) (atEnd : first.eta_end = second.eta_end)
    (start t : ℝ),
    height first start t = height second start t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.height_eq_of_fields

example : ∀ (shutter : ℝ → ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass

example : ∀ (shutter observed : ℝ → ℝ) (start finish : ℝ)
    (coefficients : ℝ → PhaseVector),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure

example : ∀ (p : Point) (shutter observed : ℝ → ℝ) (U : ℝ → X p),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeightExposure

example : ∀ {shutter observed : ℝ → ℝ}
    (hs : Integrable shutter) (ho : AEStronglyMeasurable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t),
    Integrable observed :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.observed_integrable

example : ∀ (shutter observed : ℝ → ℝ) (start finish : ℝ)
    (ordered : start ≤ finish) (coefficients : ℝ → PhaseVector)
    (support : ∀ t ∉ Icc start finish, observed t = 0),
    coveredExposure shutter observed start finish coefficients =
      (originalMass shutter)⁻¹ • ∫ t, observed t • coefficients t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure_eq_global

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (i : Fin receipts.length) (t : ℝ),
    physicalHeight (view.point ⟨0, nonempty⟩) (prefixSource view nonempty start i t) =
      height (view.receipt i).reconstruction (cellStart start i.val) t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.prefixSource_physicalHeight

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (i : Fin receipts.length) (phase : Fin 2),
    physicalHeight (view.point ⟨0, nonempty⟩)
        (prefixSource view nonempty start i (cellStart start i.val)) phase =
      (Word.wordValue (Evolution.phaseWord (view.receipt i).reconstruction.eta_start phase) : ℝ) / 2 ^ 44 ∧
    physicalHeight (view.point ⟨0, nonempty⟩)
        (prefixSource view nonempty start i (cellStart start i.val + step)) phase =
      (Word.wordValue (Evolution.phaseWord (view.receipt i).reconstruction.eta_end phase) : ℝ) / 2 ^ 44 :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.prefix_height_q44_endpoints

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.postStateCap

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ),
    ℝ :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.preStateCap

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start t : ℝ),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ) (shutter observed : ℝ → ℝ),
    PhaseVector :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length)
    {t : ℝ} (inside : t ∈ Ioo (cellStart start i.val) (cellStart start i.val + step)),
    heightHistory view start t = height (view.receipt i).reconstruction (cellStart start i.val) t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_cell

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ) (i : Fin receipts.length),
    heightHistory view start =ᵐ[cellMeasure (cellStart start i.val)]
      height (view.receipt i).reconstruction (cellStart start i.val) :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_cell_ae

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ),
    heightHistory view start (cellStart start receipts.length) = 0 :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_terminal

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start t : ℝ)
    (outside : t ∉ Icc start (cellStart start receipts.length)),
    heightHistory view start t = 0 :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_outside

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ)
    (shutter observed : ℝ → ℝ) (ho : Integrable observed),
    sourceExposure view start shutter observed = (originalMass shutter)⁻¹ •
      ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
        observed t • height (view.receipt i).reconstruction (cellStart start i.val) t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure_partition

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ)
    (shutter observed : ℝ → ℝ)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0),
    sourceExposure view start shutter observed =
      (originalMass shutter)⁻¹ • ∫ t, observed t • heightHistory view start t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure_eq_global

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ) (shutter observed : ℝ → ℝ)
    (ho : Integrable observed) (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length))),
    coveredExposure shutter observed start (cellStart start receipts.length)
        (fun t => physicalHeight (view.point ⟨0, nonempty⟩) (U t)) -
      sourceExposure view start shutter observed =
        (originalMass shutter)⁻¹ • ∑ i : Fin receipts.length,
          ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t • (physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
              height (view.receipt i).reconstruction (cellStart start i.val) t) :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.exposure_difference_partition

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length)
    (start : ℝ) (observed : ℝ → ℝ) (ho : Integrable observed)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0)
    (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length))),
    Integrable (fun t => observed t • physicalHeight (view.point ⟨0, nonempty⟩) (U t)) ∧
      Integrable (fun t => observed t • heightHistory view start t) :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.exposure_integrable

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (u : ℝ → W (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (hu : MemLp u 2 (timeMeasure start (cellStart start receipts.length)))
    (weak : HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start
      (cellStart start receipts.length) u (evolutionRhs _ external u))
    (continuous : ContinuousOn U (Icc start (cellStart start receipts.length)))
    (ae : U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)),
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
        height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
          postStateCap view nonempty start external (U start) i t / heightScale (view.point ⟨0, nonempty⟩)) ∧
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖physicalHeight (view.point ⟨0, nonempty⟩) (U t) -
        height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
          preStateCap view nonempty start external (U start) i t / heightScale (view.point ⟨0, nonempty⟩)) :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_certificate

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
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
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0),
    ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
      sourceExposure view start shutter observed‖ ≤
        (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
          ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t * postStateCap view nonempty start external (U start) i t ∧
    ‖physicalHeightExposure (view.point ⟨0, nonempty⟩) shutter observed U -
      sourceExposure view start shutter observed‖ ≤
        (1 / (originalMass shutter * heightScale (view.point ⟨0, nonempty⟩))) *
          ∑ i : Fin receipts.length, ∫ t in cellStart start i.val..cellStart start i.val + step,
            observed t * preStateCap view nonempty start external (U start) i t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.external_exposure_certificate

example : ∀ {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution)
    (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩)) (shutter observed : ℝ → ℝ)
    (hs : Integrable shutter) (ho : AEStronglyMeasurable observed)
    (coverage : ∀ t, 0 ≤ observed t ∧ observed t ≤ shutter t) (mass : 0 < originalMass shutter)
    (support : ∀ t ∉ Icc start (cellStart start receipts.length), observed t = 0),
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
              observed t * preStateCap view nonempty start external initial i t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_exposure_exists

example : ∀ (p : Point),
    velocity p (encodeState p 0 signedHeight) = 0 ∧
      physicalHeight p (encodeState p 0 signedHeight) 0 = 1 ∧
      physicalHeight p (encodeState p 0 signedHeight) 1 = -1 ∧
      ‖physicalHeight p (encodeState p 0 signedHeight)‖ =
        ‖encodeState p 0 signedHeight‖ / heightScale p ∧
      0 < ‖physicalHeight p (encodeState p 0 signedHeight)‖ :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.sharp_signed_pure_height

example : ∀ (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ),
    height { r with chart := .Cubic } start t = height { r with chart := .Quintic } start t ∧
      physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters .Cubic) =
        physicalHeight (actualPhysicalPoint r parameters) (boundaryX r parameters .Quintic) :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.both_charts_preserve_height

example : ∀ (start : ℝ),
    let shutter := (Icc start (start + step)).indicator (fun _ : ℝ => (2 : ℝ))
    let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
    originalMass shutter = 2 * step ∧ originalMass shutter ≠ 1 ∧
      originalMass observed = step / 2 ∧
      coveredExposure shutter observed start (start + step) (fun _ => signedHeight) =
        (1 / 4 : ℝ) • signedHeight ∧
      coveredExposure shutter observed start (start + step) (fun _ => signedHeight) ≠ signedHeight :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.partial_coverage_retains_original_mass

example : ∀ (chart : free_surface.Chart) (event : Bool) (start : ℝ),
    ∃ owner receipt after remaining,
      ∃ execution : Success.Executed owner ⟨1#u32⟩ [signedPacket event] [receipt] after remaining,
      ∃ view : ExecutionView execution,
        free_surface.commit.Producer.advance owner (signedPacket event) ⟨1#u32⟩ =
          ok (.Ok receipt, after, remaining) ∧
        receipt.reconstruction.old_chart = chart ∧
        receipt.reconstruction.chart = (if event then oppositeChart chart else chart) ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 0 = 1 / 16384 ∧
        endpointQ receipt.reconstruction.parameters receipt.reconstruction.force_start
          receipt.reconstruction.eta_start 1 = -(1 / 16384) ∧
        (∀ phase : Fin 2,
          physicalHeight (view.point ⟨0, Nat.zero_lt_succ 0⟩)
              (prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ start) phase =
            (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_start phase) : ℝ) / 2 ^ 44 ∧
          physicalHeight (view.point ⟨0, Nat.zero_lt_succ 0⟩)
              (prefixSource view (Nat.zero_lt_succ 0) start ⟨0, Nat.zero_lt_succ 0⟩ (start + step)) phase =
            (Word.wordValue (Evolution.phaseWord receipt.reconstruction.eta_end phase) : ℝ) / 2 ^ 44) ∧
        let p := view.point ⟨0, Nat.zero_lt_succ 0⟩
        let offset := normalForceDual p (kappa p.1 • signedHeight)
        let external : ℝ → StrongDual ℝ (V p) :=
          fun t => announcedLoad view (Nat.zero_lt_succ 0) start t + offset
        let shutter := (Icc start (start + step)).indicator (fun _ : ℝ => (2 : ℝ))
        let observed := (Icc start (start + step / 2)).indicator (fun _ : ℝ => (1 : ℝ))
        offset ≠ 0 ∧
        0 < ∫ x in start..(start + step), ‖announcedLoad view (Nat.zero_lt_succ 0) start x - external x‖ ^ 2 ∧
        originalMass shutter = 2 * step ∧ originalMass observed = step / 2 ∧
        ∀ initial : X p, ∃ (u : ℝ → W p) (U : ℝ → X p),
          MemLp u 2 (timeMeasure start (cellStart start [receipt].length)) ∧
          HasWeakTimeDerivative p start (cellStart start [receipt].length) u (evolutionRhs p external u) ∧
          ContinuousOn U (Icc start (cellStart start [receipt].length)) ∧
          (U =ᵐ[timeMeasure start (cellStart start [receipt].length)] fun t => stateInclusion p (u t)) ∧
          U start = initial ∧
          (∀ t ∈ Icc start (start + step),
            ‖physicalHeight p (U t) - height receipt.reconstruction start t‖ ≤
              postStateCap view (Nat.zero_lt_succ 0) start external initial ⟨0, Nat.zero_lt_succ 0⟩ t /
                heightScale p ∧
            ‖physicalHeight p (U t) - height receipt.reconstruction start t‖ ≤
              preStateCap view (Nat.zero_lt_succ 0) start external initial ⟨0, Nat.zero_lt_succ 0⟩ t /
                heightScale p) ∧
          ‖physicalHeightExposure p shutter observed U - sourceExposure view start shutter observed‖ ≤
            (1 / (2 * step * heightScale p)) * ∫ t in start..(start + step),
              observed t * postStateCap view (Nat.zero_lt_succ 0) start external initial
                ⟨0, Nat.zero_lt_succ 0⟩ t ∧
          ‖physicalHeightExposure p shutter observed U - sourceExposure view start shutter observed‖ ≤
            (1 / (2 * step * heightScale p)) * ∫ t in start..(start + step),
              observed t * preStateCap view (Nat.zero_lt_succ 0) start external initial
                ⟨0, Nat.zero_lt_succ 0⟩ t :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.actual_signed_source_height_and_exposure

example : ∀ (owner : free_surface.Producer)
    (budget : free_surface.UpdateBudget) (invariant : Success.OwnerInvariant owner)
    (start : ℝ) (shutter observed : ℝ → ℝ),
    ∃ view : ExecutionView (Success.Executed.nil owner budget),
      heightHistory view start = 0 ∧ sourceExposure view start shutter observed = 0 :=
  @Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.empty_exposure_requires_no_point

end PublicStatementGuards

section PublicValueGuards

set_option linter.unusedVariables false

example (shutter : ℝ → ℝ) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass shutter =
      ∫ t, shutter t := rfl

example (shutter observed : ℝ → ℝ) (start finish : ℝ)
    (coefficients : ℝ → PhaseVector) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure shutter observed start finish coefficients =
      (originalMass shutter)⁻¹ • ∫ t in start..finish, observed t • coefficients t := rfl

example (p : Point) (shutter observed : ℝ → ℝ) (U : ℝ → X p) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeightExposure p shutter observed U =
      (originalMass shutter)⁻¹ • ∫ t, observed t • physicalHeight p (U t) := rfl

example {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.postStateCap view nonempty start external initial i t =
      Real.sqrt (‖initial - prefixSource view nonempty start ⟨0, nonempty⟩ start‖ ^ 2 +
    (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
      ((kinematicSum receipts (i.val + 1) : ℝ) + internalJumpSum receipts i.val) / 2 ^ 64 +
        Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
          ‖announcedLoad view nonempty start x - external x‖ ^ 2) := rfl

example {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (i : Fin receipts.length) (t : ℝ) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.preStateCap view nonempty start external initial i t =
      Real.sqrt (‖initial - prefixOldBoundary view nonempty ⟨0, nonempty⟩‖ ^ 2 +
    (residualSum receipts (i.val + 1) : ℝ) / 2 ^ 81) +
      ((kinematicSum receipts (i.val + 1) : ℝ) + allJumpSum receipts (i.val + 1)) / 2 ^ 64 +
        Real.sqrt ((1 / 2 : ℝ) * ∫ x in start..t,
          ‖announcedLoad view nonempty start x - external x‖ ^ 2) := rfl

example {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start t : ℝ) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory view start t =
      ∑ i : Fin receipts.length, (Ico (cellStart start i.val) (cellStart start i.val + step)).indicator
    (height (view.receipt i).reconstruction (cellStart start i.val)) t := rfl

example {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (start : ℝ) (shutter observed : ℝ → ℝ) :
    Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure view start shutter observed =
      coveredExposure shutter observed start (cellStart start receipts.length)
      (heightHistory view start) := rfl

end PublicValueGuards

end
end Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeight_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeight_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.height_difference_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.height_difference_norm_le

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.transport_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.transport_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceState_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceState_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.source_height_q44_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.source_height_q44_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.height_eq_of_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.height_eq_of_fields

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.originalMass

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeightExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.physicalHeightExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.observed_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.observed_integrable

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure_eq_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.coveredExposure_eq_global

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.prefixSource_physicalHeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.prefixSource_physicalHeight

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.prefix_height_q44_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.prefix_height_q44_endpoints

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.postStateCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.postStateCap

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.preStateCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.preStateCap

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_cell

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_cell_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_cell_ae

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_terminal

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.heightHistory_outside

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure_partition

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure_eq_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.sourceExposure_eq_global

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.exposure_difference_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.exposure_difference_partition

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.exposure_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.exposure_integrable

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_certificate

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.external_exposure_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.external_exposure_certificate

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_exposure_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposure.external_height_exposure_exists

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.sharp_signed_pure_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.sharp_signed_pure_height

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.both_charts_preserve_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.both_charts_preserve_height

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.partial_coverage_retains_original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.partial_coverage_retains_original_mass

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.actual_signed_source_height_and_exposure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.actual_signed_source_height_and_exposure

/-- info: 'Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.empty_exposure_requires_no_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSourceHeightExposureRegressions.empty_exposure_requires_no_point
