import Navier.FreeSurfaceResponseCurl.MatchedPoint

/-! The original backward Euler and Radau receipt rows determine the curl at
every real coordinate on the cell clock. Three exact modal returns identify
its time polynomial at a fixed depth. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.TimeQuadratic

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt Sector shape)
open Navier.FreeSurfaceResponseDetailSource.ArrayFacts (entry)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters amplitude capturedRows
  captured_temporal captured_depth captured_frequency cellValue_weights originalParameters)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open FreeSurfaceModeTraction FreeSurfacePhaseEnclosure
open free_surface.response.catalogue_observation (CellLocalTime)
open free_surface.response.vorticity
open Source
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def node : Fin 3 → ℝ := ![0, 1 / 2, 1]

@[simp] theorem node_zero : node 0 = 0 := rfl
@[simp] theorem node_mid : node 1 = 1 / 2 := rfl
@[simp] theorem node_last : node 2 = 1 := rfl

/-- The binary64 words passed to the native evaluator at the three nodes. -/
def nodeTime (j : Fin 3) : CellLocalTime :=
  ⟨(![0#u64, 0x3fe0000000000000#u64, 0x3ff0000000000000#u64] : Fin 3 → U64) j⟩

theorem nodeTime_admitted (j : Fin 3) : CatalogueObservation.TimeWord.Admitted (nodeTime j).bits.val := by
  unfold CatalogueObservation.TimeWord.Admitted
  fin_cases j <;> decide

theorem nodeTime_value (j : Fin 3) : wordValue (nodeTime j).bits.val = node j := by
  fin_cases j
  · exact Navier.FreeSurfaceResponseDetail.wordValue_zero
  · change wordValue 0x3fe0000000000000 = (1 : ℝ) / 2
    have decoded : BinaryEncoding.decode .binary64 (0x3fe0000000000000 % 2 ^ 63) = some (2 ^ 1073) := by
      set_option exponentiation.threshold 2048 in decide
    simp only [wordValue, decoded, if_pos (by decide : 0x3fe0000000000000 / 2 ^ 63 = 0),
      Nat.cast_pow, Nat.cast_ofNat]
    rw [show (1074 : ℕ) = 1073 + 1 from rfl, pow_succ (2 : ℝ) 1073, ← div_div,
      div_self (by positivity)]
  · change wordValue 0x3ff0000000000000 = 1
    have decoded : BinaryEncoding.decode .binary64 (0x3ff0000000000000 % 2 ^ 63) = some (2 ^ 1074) :=
      CatalogueObservation.TimeWord.one_decoded
    simp only [wordValue, decoded, if_pos (by decide : 0x3ff0000000000000 / 2 ^ 63 = 0),
      Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ 1074 ≠ 0)]

/-- Lagrange interpolation at the normalized cell times `0`, `1/2`, and `1`. -/
def interpolate (left mid right theta : ℝ) : ℝ :=
  ((1 - theta) * (1 - 2 * theta)) * left + (4 * theta * (1 - theta)) * mid +
    (theta * (2 * theta - 1)) * right

private theorem amplitude_interpolate (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (sector : Sector) (i : Fin 8) (theta : ℝ) :
    let row := capturedRows receipt mode phase
    amplitude row sector i theta = interpolate
      (amplitude row sector i 0) (amplitude row sector i (1 / 2)) (amplitude row sector i 1) theta := by
  dsimp only
  by_cases active : i.val < (entry (capturedRows receipt mode phase).order sector.index).val
  · simp only [amplitude, if_pos active, cellValue_weights, captured_temporal]
    cases receipt.method <;>
      simp [Navier.FreeSurfaceResponseSource.Capture.stageCount, interpolate] <;> ring
  · simp [amplitude, active, interpolate]

private theorem depth_jet_interpolate (receipt : Receipt) (mode : Fin 3) (phase : Fin 2)
    (jet : DepthJet) (r theta : ℝ) :
    let row := capturedRows receipt mode phase
    jet.value row theta r = interpolate
      (jet.value row 0 r) (jet.value row (1 / 2) r) (jet.value row 1 r) theta := by
  simp only [DepthJet.value_eq]
  calc
    _ = ∑ i : Fin 8, interpolate (amplitude (capturedRows receipt mode phase) jet.sector i 0)
          (amplitude (capturedRows receipt mode phase) jet.sector i (1 / 2))
          (amplitude (capturedRows receipt mode phase) jet.sector i 1) theta *
          (jet.differentiate (shape jet.sector i)).eval r := by
      apply Finset.sum_congr rfl
      intro i _
      rw [amplitude_interpolate receipt mode phase jet.sector i theta]
    _ = _ := by
      simp only [interpolate, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem rows_coefficient_interpolate (receipt : Receipt) (r theta : ℝ)
    (mode axis : Fin 3) (phase : Fin 2) :
    let rows := capturedRows receipt
    rowsCoefficient rows theta r mode axis phase = interpolate
      (rowsCoefficient rows 0 r mode axis phase) (rowsCoefficient rows (1 / 2) r mode axis phase)
      (rowsCoefficient rows 1 r mode axis phase) theta := by
  fin_cases axis <;> fin_cases phase <;>
    simp [rowsCoefficient, clearedCoefficient, phaseTurn_apply, rowJets,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    simp only [depth_jet_interpolate (theta := theta), interpolate] <;> ring_nf

/-- The physical modal coefficient at a real local time, in the receipt's own chart. -/
def receiptCoefficientAt (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (theta : ℝ) (depth : VorticityDepth) (mode axis : Fin 3) : PhaseVector :=
  let rows := capturedRows receipt
  depthCoefficient (originalParameters receipt admitted) (rowPolynomials .poloidal rows theta)
    (rowPolynomials .transverse rows theta) (wordValue depth.bits.val) mode axis

private theorem rows_coefficient_at_eq (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (theta : ℝ) (mode axis : Fin 3) :
    rowsCoefficient (capturedRows receipt) theta (wordValue depth.bits.val) mode axis =
      receiptCoefficientAt receipt admitted theta depth mode axis := by
  have sameWave : rowWave (capturedRows receipt mode 0) = (responseBand.frequency mode).wavevector :=
    funext (captured_frequency receipt mode 0)
  dsimp only [rowsCoefficient]
  rw [← captured_depth receipt admitted 0 0, sameWave]
  change clearedCoefficient (originalParameters receipt admitted).physical.1.depth
    (originalParameters receipt admitted).fundamental (responseBand.frequency mode).wavevector
    _ _ _ _ axis = _
  rw [clearedCoefficient_eq]
  rfl

theorem receipt_coefficient_interpolate (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (theta : ℝ) (mode axis : Fin 3) (phase : Fin 2) :
    receiptCoefficientAt receipt admitted theta depth mode axis phase = interpolate
      (receiptCoefficientAt receipt admitted (node 0) depth mode axis phase)
      (receiptCoefficientAt receipt admitted (node 1) depth mode axis phase)
      (receiptCoefficientAt receipt admitted (node 2) depth mode axis phase) theta := by
  have rows := rows_coefficient_interpolate receipt (wordValue depth.bits.val) theta mode axis phase
  simpa only [rows_coefficient_at_eq receipt admitted depth, node_zero, node_mid, node_last] using rows

/-- The three node words and their qualified modal returns share one receipt and depth. -/
structure Samples (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) where
  time : Fin 3 → CellLocalTime
  modes : Fin 3 → Array VorticityMode 3#usize
  time_eq : ∀ j, wordValue (time j).bits.val = node j
  meaning : ∀ j, ReceiptCurlMeaning receipt admitted depth (time j) (modes j)

def Samples.ofSource (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (time : Fin 3 → CellLocalTime)
    (input : Fin 3 → VorticityWords) (modes : Fin 3 → Array VorticityMode 3#usize)
    (time_eq : ∀ j, wordValue (time j).bits.val = node j)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (timeAdmitted : ∀ j, CatalogueObservation.TimeWord.Admitted (time j).bits.val)
    (captured : ∀ j, capture_words receipt depth (time j) = ok (.Ok (input j)))
    (evaluated : ∀ j, kernel.evaluate (input j) = ok (.Ok (modes j))) :
    Samples receipt admitted depth :=
  ⟨time, modes, time_eq, fun j => successful_source_vorticity receipt depth (time j)
    (input j) (modes j) admitted depthAdmitted (timeAdmitted j) (captured j) (evaluated j)⟩

def Samples.ofNodeSource (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (depth : VorticityDepth) (input : Fin 3 → VorticityWords)
    (modes : Fin 3 → Array VorticityMode 3#usize)
    (depthAdmitted : CatalogueObservation.TimeWord.Admitted depth.bits.val)
    (captured : ∀ j, capture_words receipt depth (nodeTime j) = ok (.Ok (input j)))
    (evaluated : ∀ j, kernel.evaluate (input j) = ok (.Ok (modes j))) :
    Samples receipt admitted depth :=
  Samples.ofSource receipt admitted depth nodeTime input modes nodeTime_value depthAdmitted
    nodeTime_admitted captured evaluated

private theorem sample_coefficient_eq {receipt : Receipt} {admitted : AdmittedParameters receipt}
    {depth : VorticityDepth} (samples : Samples receipt admitted depth)
    (j mode axis : Fin 3) (phase : Fin 2) :
    receiptCoefficientAt receipt admitted (node j) depth mode axis phase =
      (MatchedPoint.coefficientQ (coefficientAt (entry (samples.modes j) mode) axis phase) : ℝ) := by
  rw [← samples.time_eq j, MatchedPoint.coefficientQ_cast]
  exact (congrArg (fun a : PhaseVector => a phase)
    (((samples.meaning j).modes mode).coefficient_eq axis)).symm

/-- The interpolant uses each return's signed numerator, binary exponent, and denominator. -/
theorem coefficient_eq {receipt : Receipt} {admitted : AdmittedParameters receipt}
    {depth : VorticityDepth} (samples : Samples receipt admitted depth)
    (theta : ℝ) (mode axis : Fin 3) (phase : Fin 2) :
    receiptCoefficientAt receipt admitted theta depth mode axis phase = interpolate
      (MatchedPoint.coefficientQ (coefficientAt (entry (samples.modes 0) mode) axis phase) : ℝ)
      (MatchedPoint.coefficientQ (coefficientAt (entry (samples.modes 1) mode) axis phase) : ℝ)
      (MatchedPoint.coefficientQ (coefficientAt (entry (samples.modes 2) mode) axis phase) : ℝ) theta := by
  rw [receipt_coefficient_interpolate, sample_coefficient_eq samples, sample_coefficient_eq samples,
    sample_coefficient_eq samples]

theorem coefficient_difference_eq {candidate control : Receipt}
    {candidateAdmitted : AdmittedParameters candidate} {controlAdmitted : AdmittedParameters control}
    {depth : VorticityDepth} (candidateSamples : Samples candidate candidateAdmitted depth)
    (controlSamples : Samples control controlAdmitted depth) (theta : ℝ) (mode axis : Fin 3)
    (phase : Fin 2) :
    receiptCoefficientAt candidate candidateAdmitted theta depth mode axis phase -
      receiptCoefficientAt control controlAdmitted theta depth mode axis phase = interpolate
      (MatchedPoint.coefficientDifference (candidateSamples.modes 0) (controlSamples.modes 0) mode axis phase : ℝ)
      (MatchedPoint.coefficientDifference (candidateSamples.modes 1) (controlSamples.modes 1) mode axis phase : ℝ)
      (MatchedPoint.coefficientDifference (candidateSamples.modes 2) (controlSamples.modes 2) mode axis phase : ℝ)
      theta := by
  rw [coefficient_eq candidateSamples, coefficient_eq controlSamples]
  simp only [MatchedPoint.coefficientDifference, Rat.cast_sub, interpolate]
  ring

/-- The original start and duration words decode to one affine physical clock. -/
structure CommonClock (candidate control : Receipt) : Prop where
  candidate_start_finite : Navier.FreeSurfaceResponseSource.Meaning.FiniteWord candidate.start
  control_start_finite : Navier.FreeSurfaceResponseSource.Meaning.FiniteWord control.start
  candidate_duration_positive : PositiveWord candidate.duration.bits.val
  control_duration_positive : PositiveWord control.duration.bits.val
  start_eq : wordValue candidate.start.bits.val = wordValue control.start.bits.val
  duration_eq : wordValue candidate.duration.bits.val = wordValue control.duration.bits.val

def cellSeconds (receipt : Receipt) (theta : ℝ) : ℝ :=
  wordValue receipt.start.bits.val + wordValue receipt.duration.bits.val * theta

theorem CommonClock.cellSeconds_eq {candidate control : Receipt} (clock : CommonClock candidate control)
    (theta : ℝ) : cellSeconds candidate theta = cellSeconds control theta := by
  simp only [cellSeconds, clock.start_eq, clock.duration_eq]

theorem same_parameters (candidate control : Receipt)
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (words : candidate.operator.«parameters».bits = control.operator.«parameters».bits) :
    originalParameters candidate candidateAdmitted = originalParameters control controlAdmitted := by
  unfold originalParameters
  change Navier.FreeSurfaceResponseSource.Admission.AdmittedPrefix
    candidate.operator.«parameters».bits 6 at candidateAdmitted
  generalize candidate.operator.«parameters».bits = candidateBits at candidateAdmitted words ⊢
  subst candidateBits
  rfl

private theorem turn_curl_eq (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (durationPositive : PositiveWord receipt.duration.bits.val) (depth : VorticityDepth)
    (turns : Horizontal) (theta : ℝ) (axis : Fin 3) :
    let p := originalParameters receipt admitted
    cartesianCurl (MatchedPoint.velocityAt receipt admitted (cellSeconds receipt theta))
      (p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth) (p.period • turns) axis =
      turnHeight (fun mode => receiptCoefficientAt receipt admitted theta depth mode axis) turns := by
  have localTime : (cellSeconds receipt theta - wordValue receipt.start.bits.val) /
      wordValue receipt.duration.bits.val = theta := by
    simp [cellSeconds, (wordValue_positive _ durationPositive).ne']
  simp only [MatchedPoint.velocityAt, localTime]
  exact cartesianCurl_turn_eq _ _ _ _ _ _

def phaseValue (wave : Array I32 2#usize) (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (phase : Fin 2) : ℝ :=
  if phase = 0 then Real.sqrt 2 * Real.cos (inputAngle wave point)
  else Real.sqrt 2 * Real.sin (inputAngle wave point)

theorem phaseValue_enclosed (wave : Array I32 2#usize)
    (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (enclosure : free_surface.phase.PhaseEnclosure) (phase : Fin 2)
    (actual : NavierFreeSurfacePhaseSource.free_surface.phase.evaluate wave point = ok enclosure) :
    Contains (MatchedPoint.phaseInterval enclosure phase) (phaseValue wave point phase) := by
  have bounds := successful_encloses wave point enclosure actual
  by_cases cosine : phase = 0
  · simpa only [MatchedPoint.phaseInterval, phaseValue, if_pos cosine] using bounds.cosine
  · simpa only [MatchedPoint.phaseInterval, phaseValue, if_neg cosine] using bounds.sine

private theorem catalogue_wave (mode : Fin 3) :
    FreeSurfacePhaseFields.wavevector (entry free_surface.response.WAVES mode) =
      (responseBand.frequency mode).wavevector := by
  rw [catalogue_words]
  funext coordinate
  fin_cases mode <;> fin_cases coordinate <;> with_unfolding_all rfl

private theorem turnHeight_phase_sum (coefficients : Fin 3 → PhaseVector)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) :
    turnHeight coefficients (turnCoordinates point) =
      ∑ mode : Fin 3, ∑ phase : Fin 2, coefficients mode phase *
        phaseValue (entry free_surface.response.WAVES mode) point phase := by
  have position : FreeSurfacePhaseFields.position point = (2 * Real.pi) • turnCoordinates point := by
    funext j
    change 2 * Real.pi * ((entry point j).word.val : ℝ) / _ =
      (2 * Real.pi) * (((entry point j).word.val : ℝ) / _)
    ring
  unfold turnHeight bandHeight
  rw [← position]
  apply Finset.sum_congr rfl
  intro mode _
  rw [← catalogue_wave mode, FreeSurfacePhaseFields.height_formula, Fin.sum_univ_two]
  simp [phaseValue]

/-- Signed Cartesian curl difference at the given physical point and cell time. -/
def curlDifferenceAt {candidate control : Receipt} (candidateAdmitted : AdmittedParameters candidate)
    (controlAdmitted : AdmittedParameters control) (depth : VorticityDepth)
    (point : Array free_surface.phase.TurnCoordinate 2#usize) (theta : ℝ) (axis : Fin 3) : ℝ :=
  let p := originalParameters control controlAdmitted
  let z := p.physical.1.depth * wordValue depth.bits.val - p.physical.1.depth
  let x := p.period • turnCoordinates point
  let seconds := cellSeconds candidate theta
  cartesianCurl (MatchedPoint.velocityAt candidate candidateAdmitted seconds) z x axis -
    cartesianCurl (MatchedPoint.velocityAt control controlAdmitted seconds) z x axis

/-- At any real cell coordinate, the signed coefficient interpolants give the
Cartesian curl difference at the same physical point and affine instant. -/
theorem curl_difference_eq {candidate control : Receipt}
    {candidateAdmitted : AdmittedParameters candidate} {controlAdmitted : AdmittedParameters control}
    {depth : VorticityDepth} (candidateSamples : Samples candidate candidateAdmitted depth)
    (controlSamples : Samples control controlAdmitted depth)
    (sameParameters : candidate.operator.«parameters».bits = control.operator.«parameters».bits)
    (clock : CommonClock candidate control) (point : Array free_surface.phase.TurnCoordinate 2#usize)
    (theta : ℝ) (axis : Fin 3) :
    curlDifferenceAt candidateAdmitted controlAdmitted depth point theta axis =
      ∑ mode : Fin 3, ∑ phase : Fin 2, interpolate
        (MatchedPoint.coefficientDifference (candidateSamples.modes 0) (controlSamples.modes 0) mode axis phase : ℝ)
        (MatchedPoint.coefficientDifference (candidateSamples.modes 1) (controlSamples.modes 1) mode axis phase : ℝ)
        (MatchedPoint.coefficientDifference (candidateSamples.modes 2) (controlSamples.modes 2) mode axis phase : ℝ)
        theta * phaseValue (entry free_surface.response.WAVES mode) point phase := by
  have candidateCurl := turn_curl_eq candidate candidateAdmitted clock.candidate_duration_positive
    depth (turnCoordinates point) theta axis
  have controlCurl := turn_curl_eq control controlAdmitted clock.control_duration_positive
    depth (turnCoordinates point) theta axis
  dsimp only at candidateCurl controlCurl
  rw [same_parameters candidate control candidateAdmitted controlAdmitted sameParameters] at candidateCurl
  simp only [curlDifferenceAt]
  rw [candidateCurl, clock.cellSeconds_eq theta, controlCurl, turnHeight_phase_sum, turnHeight_phase_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro mode _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro phase _
  rw [← sub_mul, coefficient_difference_eq candidateSamples controlSamples]

end
end Navier.FreeSurfaceResponseCurl.TimeQuadratic
