import Navier.Semantics.FreeSurfaceModalCandidatePhysical

/-! Finite physical fields associated with actual fixed-primary transcripts.
The retained modes are candidates for different target equations; no multimode
producer evolution or numerical trigonometric certificate is asserted. -/

namespace Navier.Semantics.FreeSurfaceModalPresentation

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourcePrefix FreeSurfaceModalCandidatePrefix FreeSurfaceModalCandidatePhysical
  FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateComparison
  FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceModeIndex
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface
open scoped Topology ENNReal RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

/-- Actual source and observation constructors, attempted packets, and completed
typed transcript. A source can be associated with several target modes. -/
structure Source where
  producer : free_surface.Producer
  cells : Slice NavierFreeSurfaceObservationSource.free_surface.observation.CellMass
  shutter : NavierFreeSurfaceObservationSource.free_surface.observation.Shutter
  history : Observation.History
  final : Observation.History
  budget : free_surface.UpdateBudget
  remaining : free_surface.UpdateBudget
  attempts : List (Slice Std.U8)
  packets : List (Slice Std.U8)
  receipts : List free_surface.CellReceipt
  shutterCall : NavierFreeSurfaceObservationSource.free_surface.observation.Shutter.new cells = ok (.Ok shutter)
  historyCall : NavierFreeSurfaceObservationSource.free_surface.observation.History.new producer shutter = ok history
  transcript : ObservationExecution.Transcript history budget attempts packets receipts final remaining
  complete : final.completed = final.shutter.length
  invariant : Success.OwnerInvariant producer
  legal : Success.LegalPrefix producer.sequence producer.current.force (SuccessWindow.events producer.ledger) packets

namespace Source

def comparison (s : Source) := transcript_modal_comparison s.producer s.cells s.shutter s.history s.final
  s.budget s.remaining s.attempts s.packets s.receipts s.shutterCall s.historyCall s.transcript s.complete s.invariant s.legal

def debit (s : Source) : free_surface.UpdateBudget := Classical.choose s.comparison
theorem wrapper (s : Source) : Observation.Executed s.history ⟨513#u32⟩ s.packets s.receipts s.final s.debit :=
  Classical.choose (Classical.choose_spec s.comparison)
def view (s : Source) : ExecutionView (Observation.executed_source s.wrapper) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec s.comparison))
theorem nonempty (s : Source) : 0 < s.receipts.length :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s.comparison)))
abbrev first (s : Source) : Fin s.receipts.length := ⟨0, s.nonempty⟩
abbrev point (s : Source) : Point := s.view.positivePoint s.first

/-- The accepted prefix comparison on the actual execution view selected by
`transcript_modal_comparison`. Explicit witness types keep clients independent
of the nested existential representation of that terminal. -/
theorem conclusions (s : Source) (mode : Index) (start : ℝ)
    (external : (i : Fin s.receipts.length) → ℝ → StrongDual ℝ (V (s.view.positivePoint i) (frequency mode)))
    (reference : (i : Fin s.receipts.length) → ℝ → W (s.view.positivePoint i) (frequency mode))
    (U : ℝ → X s.point (frequency mode))
    (evidence : CompatiblePrefix s.view s.nonempty (frequency mode) start external reference U) :
    ∀ i : Fin s.receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step),
      ‖U t - prefixCandidate s.view s.nonempty (frequency mode) start i t‖ ≤
        Real.sqrt (‖U start - prefixBefore s.view s.nonempty (frequency mode) s.first‖ ^ 2 +
          accumulated (energyCost s.view (frequency mode) start external) (i.val + 1)) +
          accumulated (linearCost s.view (frequency mode)) (i.val + 1) +
            jumpCost s.view (frequency mode) s.first :=
  prefix_pre_bound s.view s.nonempty (frequency mode) start external reference U evidence

end Source

/-- A selected actual receipt, common physical parameter point and common time
domain. Compatibility describes a weak reference, never a supplied error cap. -/
structure Track (p : Point) (mode : Index) (a b : ℝ) where
  source : Source
  samePoint : source.point = p
  start : ℝ
  cell : Fin source.receipts.length
  covers : Icc a b ⊆ Icc (cellStart start cell.val) (cellStart start cell.val + step)
  external : (i : Fin source.receipts.length) → ℝ → StrongDual ℝ (V (source.view.positivePoint i) (frequency mode))
  reference : (i : Fin source.receipts.length) → ℝ → W (source.view.positivePoint i) (frequency mode)
  U : ℝ → X source.point (frequency mode)
  compatible : CompatiblePrefix source.view source.nonempty (frequency mode) start external reference U

namespace Track

variable {p : Point} {mode : Index} {a b : ℝ}

def referenceAmplitude (track : Track p mode a b) (t : ℝ) : PhaseVector :=
  physicalHeight track.source.point (frequency mode) (track.U t)

def candidateAmplitude (track : Track p mode a b) (t : ℝ) : PhaseVector :=
  FreeSurfaceSourceCell.height (track.source.view.receipt track.cell).reconstruction
    (cellStart track.start track.cell.val) t

def initialCharge (track : Track p mode a b) : ℝ :=
  ‖track.U track.start - prefixBefore track.source.view track.source.nonempty (frequency mode) track.source.first‖ ^ 2

def energyCharge (track : Track p mode a b) : ℝ :=
  accumulated (energyCost track.source.view (frequency mode) track.start track.external) (track.cell.val + 1)

def linearCharge (track : Track p mode a b) : ℝ :=
  accumulated (linearCost track.source.view (frequency mode)) (track.cell.val + 1) +
    jumpCost track.source.view (frequency mode) track.source.first

/-- Initial energy, source residual and external load stay inside the root;
kinematic and all chart jumps remain additive outside it. -/
def radius (track : Track p mode a b) : ℝ := Real.sqrt (track.initialCharge + track.energyCharge) + track.linearCharge

theorem state_error (track : Track p mode a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖track.U t - prefixCandidate track.source.view track.source.nonempty (frequency mode) track.start track.cell t‖ ≤ track.radius := by
  have result := track.source.conclusions mode track.start track.external track.reference track.U track.compatible
    track.cell t (track.covers ht)
  exact result.trans_eq (add_assoc _ _ _)

theorem radius_nonneg (track : Track p mode a b) (domain : a ≤ b) : 0 ≤ track.radius :=
  (norm_nonneg _).trans (track.state_error ⟨le_rfl, domain⟩)

end Track

def heightFactor (p : Point) (k : Frequency) : ℝ := Real.sqrt 2 / heightScale p k

theorem heightFactor_pos (p : Point) (k : Frequency) : 0 < heightFactor p k :=
  div_pos (Real.sqrt_pos.2 (by norm_num)) (heightScale_pos p k)

theorem physical_height_error (p : Point) (k : Frequency) (u v : X p k) (x : Horizontal) :
    |height k.wavevector (physicalHeight p k u) x - height k.wavevector (physicalHeight p k v) x| ≤
      heightFactor p k * ‖u - v‖ := by
  have subtract : height k.wavevector (physicalHeight p k (u - v)) x =
      height k.wavevector (physicalHeight p k u) x - height k.wavevector (physicalHeight p k v) x := by
    rw [map_sub, sub_eq_add_neg, height_add, ← neg_one_smul ℝ (physicalHeight p k v), height_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  rw [← subtract]
  exact (height_bound k.wavevector _ x).trans ((mul_le_mul_of_nonneg_left (physicalHeight_bound p k (u - v))
    (Real.sqrt_nonneg _)).trans_eq (by dsimp [heightFactor]; ring))

theorem Track.height_error {p : Point} {mode : Index} {a b : ℝ} (track : Track p mode a b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : Horizontal) :
    |height mode.1 (track.referenceAmplitude t) x - height mode.1 (track.candidateAmplitude t) x| ≤
      heightFactor p (frequency mode) * track.radius := by
  have bound := (physical_height_error track.source.point (frequency mode) (track.U t)
    (prefixCandidate track.source.view track.source.nonempty (frequency mode) track.start track.cell t) x).trans
      (mul_le_mul_of_nonneg_left (track.state_error ht) (heightFactor_pos _ _).le)
  rw [prefixCandidate_physicalHeight] at bound
  have factor : heightFactor track.source.point (frequency mode) = heightFactor p (frequency mode) :=
    congrArg (fun q => heightFactor q (frequency mode)) track.samePoint
  rw [← factor]
  exact bound

theorem Track.slope_error {p : Point} {mode : Index} {a b : ℝ} (track : Track p mode a b)
    {t : ℝ} (ht : t ∈ Icc a b) (x : Horizontal) :
    ‖gradient mode.1 (track.referenceAmplitude t) x - gradient mode.1 (track.candidateAmplitude t) x‖ ≤
      slopeFactor p (frequency mode) * track.radius := by
  have bound := (physical_gradient_error track.source.point (frequency mode) (track.U t)
    (prefixCandidate track.source.view track.source.nonempty (frequency mode) track.start track.cell t) x).trans
      (mul_le_mul_of_nonneg_left (track.state_error ht) (slopeFactor_pos _ _).le)
  rw [prefixCandidate_physicalHeight] at bound
  have factor : slopeFactor track.source.point (frequency mode) = slopeFactor p (frequency mode) :=
    congrArg (fun q => slopeFactor q (frequency mode)) track.samePoint
  rw [← factor]
  exact bound

/-- A finite set of canonical modes prevents duplicates and opposite sign pairs. -/
def band (modes : Finset Index) : Band modes where
  frequency i := frequency i.1
  distinct := by intro i j same; apply Subtype.ext; exact Subtype.ext same
  noOpposite := by intro i j; exact positive_neg_exclusive i.1.2 j.1.2

def fieldHeight {modes : Finset Index} (amplitude : modes → PhaseVector) : Horizontal → ℝ :=
  bandHeight (band modes) amplitude

def fieldGradient {modes : Finset Index} (amplitude : modes → PhaseVector) (x : Horizontal) : SlopeVector :=
  ∑ i, gradient i.1.1 (amplitude i) x

theorem fieldHeight_sum {modes : Finset Index} (amplitude : modes → PhaseVector) (x : Horizontal) :
    fieldHeight amplitude x = ∑ i, height i.1.1 (amplitude i) x := rfl

theorem fieldGradient_derivative {modes : Finset Index} (amplitude : modes → PhaseVector)
    (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => fieldHeight amplitude (x + s • Pi.single j 1)) (fieldGradient amplitude x j) 0 := by
  have bound := bandHeight_hasDerivAt (band modes) amplitude (Pi.single j 1) x
  convert! bound using 1
  simp [fieldGradient, WithLp.ofLp_sum, bandSlope, band, gradient_apply, frequency_wavevector]

structure Family (p : Point) (modes : Finset Index) (a b : ℝ) where
  domain : a ≤ b
  tracks : (i : modes) → Track p i.1 a b

namespace Family
variable {p : Point} {modes : Finset Index} {a b : ℝ}

def referenceHeight (family : Family p modes a b) (t : ℝ) := fieldHeight (fun i => (family.tracks i).referenceAmplitude t)
def candidateHeight (family : Family p modes a b) (t : ℝ) := fieldHeight (fun i => (family.tracks i).candidateAmplitude t)
def referenceGradient (family : Family p modes a b) (t : ℝ) := fieldGradient (fun i => (family.tracks i).referenceAmplitude t)
def candidateGradient (family : Family p modes a b) (t : ℝ) := fieldGradient (fun i => (family.tracks i).candidateAmplitude t)
def heightRadius (family : Family p modes a b) : ℝ := ∑ i, heightFactor p (frequency i.1) * (family.tracks i).radius
def slopeRadius (family : Family p modes a b) : ℝ := ∑ i, slopeFactor p (frequency i.1) * (family.tracks i).radius

theorem uniform_error (family : Family p modes a b) {t : ℝ} (ht : t ∈ Icc a b) (x : Horizontal) :
    |family.referenceHeight t x - family.candidateHeight t x| ≤ family.heightRadius ∧
    ‖family.referenceGradient t x - family.candidateGradient t x‖ ≤ family.slopeRadius := by
  constructor
  · change |(∑ i, height i.1.1 ((family.tracks i).referenceAmplitude t) x) -
      ∑ i, height i.1.1 ((family.tracks i).candidateAmplitude t) x| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => (family.tracks i).height_error ht x))
  · change ‖(∑ i, gradient i.1.1 ((family.tracks i).referenceAmplitude t) x) -
      ∑ i, gradient i.1.1 ((family.tracks i).candidateAmplitude t) x‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => (family.tracks i).slope_error ht x))

theorem actual_derivatives (family : Family p modes a b) (t : ℝ) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => family.referenceHeight t (x + s • Pi.single j 1)) (family.referenceGradient t x j) 0 ∧
    HasDerivAt (fun s : ℝ => family.candidateHeight t (x + s • Pi.single j 1)) (family.candidateGradient t x j) 0 :=
  ⟨fieldGradient_derivative _ x j, fieldGradient_derivative _ x j⟩

/-- Numerical error is relative to the retained candidate; the actual omitted
tail is relative to the retained reference. Both inputs must be proved separately. -/
theorem additive_errors (family : Family p modes a b) {t : ℝ} (ht : t ∈ Icc a b) (x : Horizontal)
    (fullHeight numericalHeight : ℝ) (fullGradient numericalGradient : SlopeVector)
    (heightTail slopeTail numericalHeightRadius numericalSlopeRadius : ℝ)
    (tailHeight : |fullHeight - family.referenceHeight t x| ≤ heightTail)
    (tailSlope : ‖fullGradient - family.referenceGradient t x‖ ≤ slopeTail)
    (numericHeight : |family.candidateHeight t x - numericalHeight| ≤ numericalHeightRadius)
    (numericSlope : ‖family.candidateGradient t x - numericalGradient‖ ≤ numericalSlopeRadius) :
    |fullHeight - numericalHeight| ≤ heightTail + family.heightRadius + numericalHeightRadius ∧
    ‖fullGradient - numericalGradient‖ ≤ slopeTail + family.slopeRadius + numericalSlopeRadius := by
  have physical := family.uniform_error ht x
  constructor
  · calc
      _ ≤ |fullHeight - family.referenceHeight t x| + |family.referenceHeight t x - numericalHeight| := abs_sub_le _ _ _
      _ ≤ heightTail + (|family.referenceHeight t x - family.candidateHeight t x| +
          |family.candidateHeight t x - numericalHeight|) := add_le_add tailHeight (abs_sub_le _ _ _)
      _ ≤ _ := by linarith [physical.1, numericHeight]
  · calc
      _ ≤ ‖fullGradient - family.referenceGradient t x‖ + ‖family.referenceGradient t x - numericalGradient‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ slopeTail + (‖family.referenceGradient t x - family.candidateGradient t x‖ +
          ‖family.candidateGradient t x - numericalGradient‖) := add_le_add tailSlope (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ _ := by linarith [physical.2, numericSlope]

end Family
end
end Navier.Semantics.FreeSurfaceModalPresentation
