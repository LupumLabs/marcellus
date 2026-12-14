import Navier.FreeSurface.PrimarySlopeEnvelope
import Navier.Semantics.FreeSurfaceObservationAccuracy
import Navier.Semantics.FreeSurfacePhysicalFourierBasis

/-! Uniform physical vector slopes of the actual admitted primary-mode history. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceObservationSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfacePrimarySlopeEnvelope

open MeasureTheory Set FreeSurfaceCellCertificate FreeSurfaceSourceCell
  FreeSurfaceSourcePrefix FreeSurfaceSourceGlobalCertificate FreeSurfaceSourceLoadComparison
  FreeSurfaceSourceHeightExposure FreeSurfaceSourceSpatialObservation FreeSurfaceSourceObservationEnvelope
  FreeSurfaceHorizontalRealization FreeSurfacePhysicalFourier FreeSurfaceStateSpace FreeSurfaceHilbert
  FreeSurfaceTimeRegularization FreeSurfaceEvolutionWeakSolution FreeSurfaceObservationAccuracy FreeSurfaceObservationShutter
open scoped BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

noncomputable section

theorem primary_gradient_derivative (a : PhaseVector) (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => FreeSurfaceHorizontalRealization.height primaryWavevector a
      (x + s • Pi.single j 1)) (gradient primaryWavevector a x j) 0 := by
  rw [gradient_apply]
  exact height_hasDerivAt primaryWavevector a (Pi.single j 1) x

theorem primary_gradient_bound (a : PhaseVector) (x : Horizontal) :
    ‖gradient primaryWavevector a x‖ ≤ 2 * ‖a‖ := by
  have second : gradient primaryWavevector a x 1 = 0 := by
    simp [gradient, FreeSurfaceHorizontalRealization.slope, directionFactor, angle, primaryWavevector]
  have first : gradient primaryWavevector a x 0 = slope primaryWavevector a ![1, 0] x := rfl
  have square := EvolutionBounds.norm_sq (gradient primaryWavevector a x)
  rw [first, second, zero_pow (by decide : 2 ≠ 0), add_zero] at square
  have normEq : ‖gradient primaryWavevector a x‖ = |slope primaryWavevector a ![1, 0] x| := by
    nlinarith [norm_nonneg (gradient primaryWavevector a x), abs_nonneg (slope primaryWavevector a ![1, 0] x),
      sq_abs (slope primaryWavevector a ![1, 0] x)]
  have bound := slope_bound primaryWavevector a ![1, 0] x
  have root : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have slopeBound : |slope primaryWavevector a ![1, 0] x| ≤ Real.sqrt 2 * ‖a‖ := by
    simpa [directionFactor, angle, primaryWavevector] using bound
  rw [normEq]
  exact slopeBound.trans (mul_le_mul_of_nonneg_right root (norm_nonneg _))

theorem primary_gradient_sub (a b : PhaseVector) (x : Horizontal) :
    gradient primaryWavevector (a - b) x = gradient primaryWavevector a x - gradient primaryWavevector b x := by
  rw [sub_eq_add_neg, gradient_add, ← neg_one_smul ℝ b, gradient_smul]
  simp only [Pi.add_apply, neg_one_smul, Pi.neg_apply, sub_eq_add_neg]

theorem primary_gradient_error (p : FreeSurfaceHilbert.Point) (u v : X p) (x : Horizontal) :
    ‖gradient primaryWavevector (physicalHeight p u) x - gradient primaryWavevector (physicalHeight p v) x‖ ≤
      2 * ‖u - v‖ := by
  rw [← primary_gradient_sub]
  exact (primary_gradient_bound _ _).trans (mul_le_mul_of_nonneg_left (physicalHeight_error_le_state p u v) (by norm_num))

def errorCap (envelope : PrimarySlopeEnvelope.Envelope) : ℝ := (envelope.error.value.val : ℝ) / 2 ^ 32
def referenceCap (envelope : PrimarySlopeEnvelope.Envelope) : ℝ := (envelope.reference.value.val : ℝ) / 2 ^ 32

def SlopeEnclosure {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
    {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
    {execution : Success.Executed owner budget packets receipts final remaining}
    (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
    (envelope : PrimarySlopeEnvelope.Envelope)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) : Prop :=
  ∃ (u : ℝ → W (view.point ⟨0, nonempty⟩))
    (U : ℝ → X (view.point ⟨0, nonempty⟩)),
    MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
    HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length) u (evolutionRhs _ external u) ∧
    ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
    (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧
    U start = initial ∧
    (∀ a x j, HasDerivAt (fun s : ℝ => FreeSurfaceHorizontalRealization.height primaryWavevector a
      (x + s • Pi.single j 1)) (gradient primaryWavevector a x j) 0) ∧
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step), ∀ x,
      ‖gradient primaryWavevector (physicalHeight _ (U t)) x -
        gradient primaryWavevector (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x‖ ≤
        errorCap envelope) ∧
    (∀ i : Fin receipts.length, ∀ t ∈ Icc (cellStart start i.val) (cellStart start i.val + step), ∀ x,
      ‖gradient primaryWavevector (physicalHeight _ (U t)) x‖ ≤ referenceCap envelope)

section Wrapper
variable {history final : Observation.History} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {wrapper : Observation.Executed history budget packets receipts final remaining}

theorem executed_slope_envelope (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (view : ExecutionView (Observation.executed_source wrapper)) (nonempty : 0 < receipts.length)
    (start : ℝ) (premises : PrimarySlopeEnvelope.StatePremises) (envelope : PrimarySlopeEnvelope.Envelope)
    (actual : free_surface.observation.History.slope_envelope final premises = ok (.Ok envelope))
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
    (initial : X (view.point ⟨0, nonempty⟩))
    (initialBound : StateInitialInterpretation view nonempty start premises initial)
    (loadBound : StateLoadInterpretation view nonempty start premises external) :
    SlopeEnclosure view nonempty start envelope external initial := by
  obtain ⟨_, _, _, radius, jumps, state, selected, numeric, errorEq, referenceEq⟩ :=
    PrimarySlopeEnvelope.source_success final premises envelope actual
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial, stateError⟩ :=
    external_state_envelope_exists (wrapper := wrapper) producer cells shutter shutterCall historyCall view nonempty start
      premises radius jumps state selected numeric external hf initial initialBound loadBound
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  have fold := ObservationHistory.executed_meaning wrapper (by
    have same := Result.ok.inj ((Observation.new_exact producer shutter).symm.trans historyCall)
    have hs : history.shutter = shutter := (congrArg free_surface.observation.History.shutter same).symm
    simpa only [hs] using admitted.length_bound)
  have sourceHeight (i : Fin receipts.length) (t : ℝ)
      (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) :
      ‖FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t‖ ≤
        (final.accumulation.height_q32.val : ℝ) / 2 ^ 32 := by
    apply affine_bound
    · exact decoded_height_bound _ _ (fold.height_start _ (List.getElem_mem i.isLt))
    · exact decoded_height_bound _ _ (fold.height_end _ (List.getElem_mem i.isLt))
    · exact inside
  have errorReal : errorCap envelope = 2 * ((state.val : ℝ) / 2 ^ 32) := by
    simp only [errorCap, errorEq, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have referenceReal : referenceCap envelope =
      2 * ((final.accumulation.height_q32.val : ℝ) / 2 ^ 32 + (state.val : ℝ) / 2 ^ 32) := by
    simp only [referenceCap, referenceEq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have error (i : Fin receipts.length) (t : ℝ)
      (inside : t ∈ Icc (cellStart start i.val) (cellStart start i.val + step)) (x : Horizontal) :
      ‖gradient primaryWavevector (physicalHeight _ (U t)) x -
        gradient primaryWavevector (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x‖ ≤
        errorCap envelope := by
    have estimate := (primary_gradient_error _ (U t) (prefixSource view nonempty start i t) x).trans
      (mul_le_mul_of_nonneg_left (stateError i t inside) (by norm_num))
    rw [prefixSource_physicalHeight] at estimate
    simpa only [errorReal] using estimate
  refine ⟨u, U, hu, weak, continuous, ae, atInitial, primary_gradient_derivative, error, ?_⟩
  intro i t inside x
  have source := (primary_gradient_bound
    (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x).trans
    (mul_le_mul_of_nonneg_left (sourceHeight i t inside) (by norm_num))
  have triangle := norm_le_norm_sub_add
    (gradient primaryWavevector (physicalHeight _ (U t)) x)
    (gradient primaryWavevector (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) t) x)
  rw [referenceReal]
  have total := triangle.trans (add_le_add (error i t inside x) source)
  rw [errorReal] at total
  linarith

end Wrapper

/-- Actual constructors and the typed-attempt transcript supply the source facts.
The physical preparation and load interpretations remain separate premises. -/
theorem transcript_primary_slope_envelope (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (attempts packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (premises : PrimarySlopeEnvelope.StatePremises) (envelope : PrimarySlopeEnvelope.Envelope)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (transcript : ObservationExecution.Transcript history budget attempts packets receipts final remaining)
    (actual : free_surface.observation.History.slope_envelope final premises = ok (.Ok envelope))
    (invariant : Success.OwnerInvariant producer)
    (legal : Success.LegalPrefix producer.sequence producer.current.force (SuccessWindow.events producer.ledger) packets) :
    envelope.history = final ∧ envelope.premises = premises ∧ PrimarySlopeEnvelope.Projections envelope ∧
      ∃ missing, free_surface.observation.PrimarySlopeEnvelope.missing_mass envelope = ok missing ∧
        missing.val = shutter.original.val - shutter.covered.val ∧
        ∃ debit, ∃ execution : Observation.Executed history ⟨513#u32⟩ packets receipts final debit,
          ∃ view : ExecutionView (Observation.executed_source execution), ∃ nonempty : 0 < receipts.length,
            final.start = producer.current ∧ final.shutter = shutter ∧ receipts.length = shutter.length.val ∧
            ∀ (start : ℝ) (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
              (_hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
              (initial : X (view.point ⟨0, nonempty⟩)),
              StateInitialInterpretation view nonempty start premises initial →
              StateLoadInterpretation view nonempty start premises external →
              SlopeEnclosure view nonempty start envelope external initial := by
  obtain ⟨complete, owned, declared, _⟩ := PrimarySlopeEnvelope.source_success final premises envelope actual
  obtain ⟨debit, execution, ⟨view⟩, atStart, fixed, length, nonempty⟩ := ObservationExecution.transcript_view
    producer cells shutter history final budget remaining attempts packets receipts shutterCall historyCall transcript complete invariant legal
  have admitted := ObservationShutter.new_success cells shutter shutterCall
  have massCoverage : envelope.history.shutter.covered.val ≤ envelope.history.shutter.original.val := by
    simpa only [owned, fixed] using admitted.coverage
  obtain ⟨missing, missingCall, missingValue⟩ := PrimarySlopeEnvelope.missing_mass_success envelope massCoverage
  refine ⟨owned, declared, PrimarySlopeEnvelope.projections _, missing, missingCall, ?_,
    debit, execution, view, nonempty, atStart, fixed, length, ?_⟩
  · simpa only [owned, fixed] using missingValue
  · intro start external hf initial initialBound loadBound
    exact executed_slope_envelope (wrapper := execution) producer cells shutter shutterCall historyCall view nonempty start
      premises envelope actual external hf initial initialBound loadBound

/-- Each node declares its source cell side, including at jump endpoints.
The mass equalities identify this finite rule; they do not certify quadrature. -/
structure FiniteSamples (n : ℕ) (shutter : free_surface.observation.Shutter) (start : ℝ) where
  nodes : Fin n → ℕ
  time : (i : Fin n) → Fin (nodes i) → ℝ
  hit : (i : Fin n) → Fin (nodes i) → Horizontal
  original : (i : Fin n) → Fin (nodes i) → ℝ
  covered : (i : Fin n) → Fin (nodes i) → ℝ
  coverage : ∀ i j, 0 ≤ covered i j ∧ covered i j ≤ original i j
  original_cell : ∀ i, ∑ j, original i j = weights n shutter ObservationShutter.originalWord i
  covered_cell : ∀ i, ∑ j, covered i j = weights n shutter ObservationShutter.coveredWord i
  inside : ∀ i j, time i j ∈ Icc (cellStart start i.val) (cellStart start i.val + step)

theorem finite_samples_mass (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    {n : ℕ} (length : n = shutter.length.val) {start : ℝ} (samples : FiniteSamples n shutter start) :
    (∑ i, ∑ j, samples.original i j) = (shutter.original.val : ℝ) ∧
    (∑ i, ∑ j, samples.covered i j) = (shutter.covered.val : ℝ) ∧
    (∑ i, ∑ j, (samples.original i j - samples.covered i j)) =
      ((shutter.original.val - shutter.covered.val : ℕ) : ℝ) := by
  subst n
  obtain ⟨original, covered⟩ := ObservationHistory.shutter_mass_sum cells shutter actual
  have originalReal : (∑ i, weights shutter.length.val shutter ObservationShutter.originalWord i) =
      (shutter.original.val : ℝ) := by
    simp only [weights, ObservationShutter.originalWord]
    exact_mod_cast original
  have coveredReal : (∑ i, weights shutter.length.val shutter ObservationShutter.coveredWord i) =
      (shutter.covered.val : ℝ) := by
    simp only [weights, ObservationShutter.coveredWord]
    exact_mod_cast covered
  have originalSum : (∑ i, ∑ j, samples.original i j) = (shutter.original.val : ℝ) := by
    simp only [samples.original_cell, originalReal]
  have coveredSum : (∑ i, ∑ j, samples.covered i j) = (shutter.covered.val : ℝ) := by
    simp only [samples.covered_cell, coveredReal]
  refine ⟨originalSum, coveredSum, ?_⟩
  simp only [Finset.sum_sub_distrib, originalSum, coveredSum]
  exact (Nat.cast_sub (R := ℝ) (ObservationShutter.new_success cells shutter actual).coverage).symm

abbrev SampleField {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) := (i : Fin n) → Fin (samples.nodes i) → SlopeVector

def retainedE1 {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) (reference source : SampleField samples) : ℝ :=
  (∑ i, ∑ j, samples.covered i j * ‖reference i j - source i j‖) / shutter.original.val

def retainedE2 {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) (reference source : SampleField samples) : ℝ :=
  (∑ i, ∑ j, samples.covered i j * ‖reference i j - source i j‖ ^ 2) / shutter.original.val

/-- Covered and omitted copies share the same original hit labels. -/
def zeroFilledE1 {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) (reference source : SampleField samples) : ℝ :=
  (∑ i, ∑ j, (samples.covered i j * ‖reference i j - source i j‖ +
    (samples.original i j - samples.covered i j) * ‖reference i j‖)) / shutter.original.val

def zeroFilledE2 {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) (reference source : SampleField samples) : ℝ :=
  (∑ i, ∑ j, (samples.covered i j * ‖reference i j - source i j‖ ^ 2 +
    (samples.original i j - samples.covered i j) * ‖reference i j‖ ^ 2)) / shutter.original.val

theorem finite_weighted_sum_le {n : ℕ} (nodes : Fin n → ℕ)
    (w f : (i : Fin n) → Fin (nodes i) → ℝ) (B : ℝ)
    (nonnegative : ∀ i j, 0 ≤ w i j) (bound : ∀ i j, f i j ≤ B) :
    (∑ i, ∑ j, w i j * f i j) ≤ (∑ i, ∑ j, w i j) * B := by
  calc
    _ ≤ ∑ i, ∑ j, w i j * B := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
      (fun j _ => mul_le_mul_of_nonneg_left (bound i j) (nonnegative i j)))
    _ = _ := by simp only [Finset.sum_mul]

theorem retained_errors (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    {n : ℕ} (length : n = shutter.length.val) {start : ℝ} (samples : FiniteSamples n shutter start)
    (reference source : SampleField samples) (B : ℝ) (nonnegative : 0 ≤ B)
    (error : ∀ i j, ‖reference i j - source i j‖ ≤ B) :
    retainedE1 samples reference source ≤ (shutter.covered.val : ℝ) / shutter.original.val * B ∧
    retainedE2 samples reference source ≤ (shutter.covered.val : ℝ) / shutter.original.val * B ^ 2 := by
  have mass := finite_samples_mass cells shutter actual length samples
  have denominator : 0 ≤ (shutter.original.val : ℝ) := Nat.cast_nonneg _
  have first := finite_weighted_sum_le samples.nodes samples.covered
    (fun i j => ‖reference i j - source i j‖) B (fun i j => (samples.coverage i j).1) error
  have second := finite_weighted_sum_le samples.nodes samples.covered
    (fun i j => ‖reference i j - source i j‖ ^ 2) (B ^ 2) (fun i j => (samples.coverage i j).1)
    (fun i j => (sq_le_sq₀ (norm_nonneg _) nonnegative).mpr (error i j))
  rw [mass.2.1] at first second
  constructor
  · exact (div_le_div_of_nonneg_right first denominator).trans_eq (by ring)
  · exact (div_le_div_of_nonneg_right second denominator).trans_eq (by ring)

theorem zero_filled_errors (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    {n : ℕ} (length : n = shutter.length.val) {start : ℝ} (samples : FiniteSamples n shutter start)
    (reference source : SampleField samples) (B R : ℝ) (error_nonnegative : 0 ≤ B) (reference_nonnegative : 0 ≤ R)
    (error : ∀ i j, ‖reference i j - source i j‖ ≤ B) (bound : ∀ i j, ‖reference i j‖ ≤ R) :
    zeroFilledE1 samples reference source ≤
      (shutter.covered.val : ℝ) / shutter.original.val * B +
        ((shutter.original.val - shutter.covered.val : ℕ) : ℝ) / shutter.original.val * R ∧
    zeroFilledE2 samples reference source ≤
      (shutter.covered.val : ℝ) / shutter.original.val * B ^ 2 +
        ((shutter.original.val - shutter.covered.val : ℕ) : ℝ) / shutter.original.val * R ^ 2 := by
  have mass := finite_samples_mass cells shutter actual length samples
  have denominator : 0 ≤ (shutter.original.val : ℝ) := Nat.cast_nonneg _
  have covered1 := finite_weighted_sum_le samples.nodes samples.covered
    (fun i j => ‖reference i j - source i j‖) B (fun i j => (samples.coverage i j).1) error
  have missing1 := finite_weighted_sum_le samples.nodes (fun i j => samples.original i j - samples.covered i j)
    (fun i j => ‖reference i j‖) R (fun i j => sub_nonneg.mpr (samples.coverage i j).2) bound
  have covered2 := finite_weighted_sum_le samples.nodes samples.covered
    (fun i j => ‖reference i j - source i j‖ ^ 2) (B ^ 2) (fun i j => (samples.coverage i j).1)
    (fun i j => (sq_le_sq₀ (norm_nonneg _) error_nonnegative).mpr (error i j))
  have missing2 := finite_weighted_sum_le samples.nodes (fun i j => samples.original i j - samples.covered i j)
    (fun i j => ‖reference i j‖ ^ 2) (R ^ 2) (fun i j => sub_nonneg.mpr (samples.coverage i j).2)
    (fun i j => (sq_le_sq₀ (norm_nonneg _) reference_nonnegative).mpr (bound i j))
  rw [mass.2.1] at covered1 covered2
  rw [mass.2.2] at missing1 missing2
  constructor
  · unfold zeroFilledE1
    simp only [Finset.sum_add_distrib]
    exact (div_le_div_of_nonneg_right (add_le_add covered1 missing1) denominator).trans_eq (by ring)
  · unfold zeroFilledE2
    simp only [Finset.sum_add_distrib]
    exact (div_le_div_of_nonneg_right (add_le_add covered2 missing2) denominator).trans_eq (by ring)

/-- This premise concerns the same vector field at the same hits. A scalar
observation discrepancy supplies no such inequality. -/
theorem uniform_vector_physical_composition {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) (physical reference source : SampleField samples) (B R P : ℝ)
    (error : ∀ i j, ‖reference i j - source i j‖ ≤ B) (bound : ∀ i j, ‖reference i j‖ ≤ R)
    (physical_discrepancy : ∀ i j, ‖physical i j - reference i j‖ ≤ P) :
    (∀ i j, ‖physical i j - source i j‖ ≤ B + P) ∧ (∀ i j, ‖physical i j‖ ≤ R + P) := by
  constructor
  · intro i j
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (physical_discrepancy i j) (error i j)).trans_eq (by ring))
  · intro i j
    exact (norm_le_norm_sub_add _ _).trans
      ((add_le_add (physical_discrepancy i j) (bound i j)).trans_eq (by ring))

def FiniteErrorBounds {n : ℕ} {shutter : free_surface.observation.Shutter} {start : ℝ}
    (samples : FiniteSamples n shutter start) (reference source : SampleField samples) (B R : ℝ) : Prop :=
  retainedE1 samples reference source ≤ (shutter.covered.val : ℝ) / shutter.original.val * B ∧
  retainedE2 samples reference source ≤ (shutter.covered.val : ℝ) / shutter.original.val * B ^ 2 ∧
  zeroFilledE1 samples reference source ≤ (shutter.covered.val : ℝ) / shutter.original.val * B +
    ((shutter.original.val - shutter.covered.val : ℕ) : ℝ) / shutter.original.val * R ∧
  zeroFilledE2 samples reference source ≤ (shutter.covered.val : ℝ) / shutter.original.val * B ^ 2 +
    ((shutter.original.val - shutter.covered.val : ℕ) : ℝ) / shutter.original.val * R ^ 2

theorem finite_error_bounds (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    {n : ℕ} (length : n = shutter.length.val) {start : ℝ} (samples : FiniteSamples n shutter start)
    (reference source : SampleField samples) (B R : ℝ) (error_nonnegative : 0 ≤ B) (reference_nonnegative : 0 ≤ R)
    (error : ∀ i j, ‖reference i j - source i j‖ ≤ B) (bound : ∀ i j, ‖reference i j‖ ≤ R) :
    FiniteErrorBounds samples reference source B R := by
  obtain ⟨retained1, retained2⟩ := retained_errors cells shutter actual length samples reference source B error_nonnegative error
  obtain ⟨missing1, missing2⟩ := zero_filled_errors cells shutter actual length samples reference source B R
    error_nonnegative reference_nonnegative error bound
  exact ⟨retained1, retained2, missing1, missing2⟩

theorem physical_finite_errors (cells : Slice free_surface.observation.CellMass)
    (shutter : free_surface.observation.Shutter)
    (actual : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    {n : ℕ} (length : n = shutter.length.val) {start : ℝ} (samples : FiniteSamples n shutter start)
    (physical reference source : SampleField samples) (B R P : ℝ)
    (error_nonnegative : 0 ≤ B) (reference_nonnegative : 0 ≤ R) (physical_nonnegative : 0 ≤ P)
    (error : ∀ i j, ‖reference i j - source i j‖ ≤ B) (bound : ∀ i j, ‖reference i j‖ ≤ R)
    (physical_discrepancy : ∀ i j, ‖physical i j - reference i j‖ ≤ P) :
    FiniteErrorBounds samples physical source (B + P) (R + P) := by
  obtain ⟨physicalError, physicalBound⟩ := uniform_vector_physical_composition samples physical reference source B R P
    error bound physical_discrepancy
  exact finite_error_bounds cells shutter actual length samples physical source (B + P) (R + P)
    (add_nonneg error_nonnegative physical_nonnegative) (add_nonneg reference_nonnegative physical_nonnegative)
    physicalError physicalBound

section ActualSamples
variable {owner final : free_surface.Producer} {budget remaining : free_surface.UpdateBudget}
  {packets : List (Slice Std.U8)} {receipts : List free_surface.CellReceipt}
  {execution : Success.Executed owner budget packets receipts final remaining}
variable (view : ExecutionView execution) (nonempty : 0 < receipts.length) (start : ℝ)
  {shutter : free_surface.observation.Shutter} (samples : FiniteSamples receipts.length shutter start)

def referenceSamples (U : ℝ → X (view.point ⟨0, nonempty⟩)) : SampleField samples :=
  fun i j => gradient primaryWavevector (physicalHeight _ (U (samples.time i j))) (samples.hit i j)

def sourceSamples : SampleField samples :=
  fun i j => gradient primaryWavevector
    (FreeSurfaceSourceCell.height (view.receipt i).reconstruction (cellStart start i.val) (samples.time i j)) (samples.hit i j)

def ReferenceSolution (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
    (initial : X (view.point ⟨0, nonempty⟩)) (U : ℝ → X (view.point ⟨0, nonempty⟩)) : Prop :=
  ∃ u : ℝ → W (view.point ⟨0, nonempty⟩),
    MemLp u 2 (timeMeasure start (cellStart start receipts.length)) ∧
    HasWeakTimeDerivative (view.point ⟨0, nonempty⟩) start (cellStart start receipts.length) u (evolutionRhs _ external u) ∧
    ContinuousOn U (Icc start (cellStart start receipts.length)) ∧
    (U =ᵐ[timeMeasure start (cellStart start receipts.length)] fun t => stateInclusion _ (u t)) ∧ U start = initial

def FiniteEnclosure (envelope : PrimarySlopeEnvelope.Envelope)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩))) (initial : X (view.point ⟨0, nonempty⟩)) : Prop :=
  ∃ U : ℝ → X (view.point ⟨0, nonempty⟩), ReferenceSolution view nonempty start external initial U ∧
    (∀ i j, ‖referenceSamples view nonempty start samples U i j - sourceSamples view start samples i j‖ ≤ errorCap envelope) ∧
    (∀ i j, ‖referenceSamples view nonempty start samples U i j‖ ≤ referenceCap envelope) ∧
    FiniteErrorBounds samples (referenceSamples view nonempty start samples U) (sourceSamples view start samples)
      (errorCap envelope) (referenceCap envelope) ∧
    ∀ (P : ℝ) (physical : SampleField samples), 0 ≤ P →
      (∀ i j, ‖physical i j - referenceSamples view nonempty start samples U i j‖ ≤ P) →
      FiniteErrorBounds samples physical (sourceSamples view start samples) (errorCap envelope + P) (referenceCap envelope + P)

/-- These bounds concern the same actual reference trace and the same source
cells. The separate physical premise is a uniform vector discrepancy. -/
theorem finite_errors_of_enclosure (cells : Slice free_surface.observation.CellMass)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (length : receipts.length = shutter.length.val) (envelope : PrimarySlopeEnvelope.Envelope)
    (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩))) (initial : X (view.point ⟨0, nonempty⟩))
    (enclosure : SlopeEnclosure view nonempty start envelope external initial) :
    FiniteEnclosure view nonempty start samples envelope external initial := by
  obtain ⟨u, U, hu, weak, continuous, ae, atInitial, _, error, bound⟩ := enclosure
  have errorAt : ∀ i j, ‖referenceSamples view nonempty start samples U i j - sourceSamples view start samples i j‖ ≤
      errorCap envelope := fun i j => error i (samples.time i j) (samples.inside i j) (samples.hit i j)
  have boundAt : ∀ i j, ‖referenceSamples view nonempty start samples U i j‖ ≤ referenceCap envelope :=
    fun i j => bound i (samples.time i j) (samples.inside i j) (samples.hit i j)
  have errors := finite_error_bounds cells shutter shutterCall length samples
    (referenceSamples view nonempty start samples U) (sourceSamples view start samples) (errorCap envelope) (referenceCap envelope)
    (by unfold errorCap; positivity) (by unfold referenceCap; positivity) errorAt boundAt
  refine ⟨U, ⟨u, hu, weak, continuous, ae, atInitial⟩, errorAt, boundAt, errors, ?_⟩
  intro P physical nonnegative physical_discrepancy
  exact physical_finite_errors cells shutter shutterCall length samples physical
    (referenceSamples view nonempty start samples U) (sourceSamples view start samples)
    (errorCap envelope) (referenceCap envelope) P
    (by unfold errorCap; positivity) (by unfold referenceCap; positivity) nonnegative errorAt boundAt physical_discrepancy

end ActualSamples

/-- The finite strong errors consume the emitted envelope and actual execution.
Both model and conditional physical conclusions keep the original shutter mass. -/
theorem transcript_primary_slope_errors (producer : free_surface.Producer)
    (cells : Slice free_surface.observation.CellMass) (shutter : free_surface.observation.Shutter)
    (history final : Observation.History) (budget remaining : free_surface.UpdateBudget)
    (attempts packets : List (Slice Std.U8)) (receipts : List free_surface.CellReceipt)
    (premises : PrimarySlopeEnvelope.StatePremises) (envelope : PrimarySlopeEnvelope.Envelope)
    (start : ℝ) (samples : FiniteSamples receipts.length shutter start)
    (shutterCall : free_surface.observation.Shutter.new cells = ok (.Ok shutter))
    (historyCall : free_surface.observation.History.new producer shutter = ok history)
    (transcript : ObservationExecution.Transcript history budget attempts packets receipts final remaining)
    (actual : free_surface.observation.History.slope_envelope final premises = ok (.Ok envelope))
    (invariant : Success.OwnerInvariant producer)
    (legal : Success.LegalPrefix producer.sequence producer.current.force (SuccessWindow.events producer.ledger) packets) :
    envelope.history = final ∧ envelope.premises = premises ∧ PrimarySlopeEnvelope.Projections envelope ∧
      ∃ missing, free_surface.observation.PrimarySlopeEnvelope.missing_mass envelope = ok missing ∧
        missing.val = shutter.original.val - shutter.covered.val ∧
        ∃ debit, ∃ execution : Observation.Executed history ⟨513#u32⟩ packets receipts final debit,
          ∃ view : ExecutionView (Observation.executed_source execution), ∃ nonempty : 0 < receipts.length,
            final.start = producer.current ∧ final.shutter = shutter ∧ receipts.length = shutter.length.val ∧
            ∀ (external : ℝ → StrongDual ℝ (V (view.point ⟨0, nonempty⟩)))
              (_hf : MemLp external 2 (timeMeasure start (cellStart start receipts.length)))
              (initial : X (view.point ⟨0, nonempty⟩)),
              StateInitialInterpretation view nonempty start premises initial →
              StateLoadInterpretation view nonempty start premises external →
              FiniteEnclosure view nonempty start samples envelope external initial := by
  obtain ⟨owned, declared, projected, missing, missingCall, missingValue,
    debit, execution, view, nonempty, atStart, fixed, length, enclosed⟩ :=
    transcript_primary_slope_envelope producer cells shutter history final budget remaining attempts packets receipts
      premises envelope shutterCall historyCall transcript actual invariant legal
  refine ⟨owned, declared, projected, missing, missingCall, missingValue,
    debit, execution, view, nonempty, atStart, fixed, length, ?_⟩
  intro external hf initial initialBound loadBound
  exact finite_errors_of_enclosure view nonempty start samples cells shutterCall length envelope external initial
    (enclosed start external hf initial initialBound loadBound)

end
end Navier.Semantics.FreeSurfacePrimarySlopeEnvelope
