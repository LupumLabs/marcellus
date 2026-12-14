import Navier.Semantics.FreeSurfaceModalPresentationFixtures
import Navier.Semantics.FreeSurfaceModalPresentationReference

/-! A nonzero actual three-mode physical field and independently constructed
compatible references on a common positive-duration source cell. -/

namespace Navier.Semantics.FreeSurfaceModalPresentationRegressions

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
  FreeSurfaceSourceCell FreeSurfaceSourceDual FreeSurfaceModalCandidateLift FreeSurfaceModalCandidateResidual
  FreeSurfaceModalCandidateBounds FreeSurfaceModalCandidateComparison FreeSurfaceModalCandidatePrefix
  FreeSurfaceModalCandidatePhysical FreeSurfaceModalCandidateReference FreeSurfaceModeIndex
  FreeSurfaceModeTraction FreeSurfaceSourcePrefix FreeSurfacePhysicalFourier FreeSurfaceHorizontalRealization
  FreeSurfaceModalPresentation FreeSurfaceModalPresentationFixtures
open Aeneas Aeneas.Std Result NavierFreeSurfaceSource Navier.FreeSurface ObservationRegressions
open scoped Topology ENNReal RealInnerProductSpace BigOperators

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

noncomputable section

abbrev diagonal : Index := FreeSurfaceModalCandidateRegressions.diagonal
abbrev parameters : Success.ParametersAdmitted stationaryReconstruction.parameters := unit_parameters_admitted
abbrev point : Point := actualPositivePoint stationaryReconstruction parameters
def modes : Finset Index := {xAxis 0, yAxis 0, diagonal}
def amplitude : PhaseVector := decode stationaryHeight
def scale : ℝ := Real.sqrt 2 / 2 ^ 44
def sample : Horizontal := ![Real.pi / 2, 0]

theorem modes_distinct : xAxis 0 ≠ yAxis 0 ∧ xAxis 0 ≠ diagonal ∧ yAxis 0 ≠ diagonal := by
  constructor
  · intro same
    have := congrArg (fun i : Index => i.1 0) same
    norm_num [xAxis, yAxis] at this
  constructor
  · intro same
    have := congrArg (fun i : Index => i.1 1) same
    norm_num [xAxis, FreeSurfaceModalCandidateRegressions.diagonal] at this
  · intro same
    have := congrArg (fun i : Index => i.1 0) same
    norm_num [yAxis, FreeSurfaceModalCandidateRegressions.diagonal] at this

theorem modes_card : modes.card = 3 := by simp [modes, modes_distinct.1, modes_distinct.2.1, modes_distinct.2.2]

theorem point_fields : point.1.depth = 1 ∧ point.1.density = 1 ∧
    point.1.viscosity = 1 ∧ point.1.gravity = 1 ∧ point.1.surfaceTension = 1 := by
  norm_num [point, actualPositivePoint, actualPhysicalPoint, FreeSurfaceHilbert.toPositivePoint, stationaryReconstruction, physicalParameters,
    FreeSurfacePhysical.parametersOfRatios, unitParameters, Admission.numerator, Admission.denominator,
    Admission.ratioWord, AdmissionRegressions.uniformRatios, Array.make]

theorem source_point : source.point = point := by
  apply Subtype.ext
  change physicalParameters (source.view.receipt source.first).reconstruction.parameters = _
  rw [source_receipt]
  rfl

theorem amplitude_apply (i : Fin 2) : amplitude i = (1 : ℝ) / 2 ^ 44 := by
  fin_cases i <;> norm_num [amplitude, decode_apply, stationaryHeight, Evolution.phaseWord, Array.make, Word.wordValue]

theorem amplitude_norm : ‖amplitude‖ = scale := by
  have square := EvolutionBounds.norm_sq amplitude
  simp only [amplitude_apply] at square
  have root := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold scale; positivity : 0 ≤ scale)).mp
  rw [square]
  dsimp [scale]
  field_simp
  nlinarith

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem stationary_kappa : FreeSurfacePhysical.kappa (physicalParameters unitParameters) = 2 :=
  FreeSurfaceModalCandidateRegressions.stationary_kappa

theorem stationary_decode : decode stationaryForce = (2 : ℝ) • amplitude := by
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [decode_apply, amplitude_apply, stationaryForce, Evolution.phaseWord,
    Array.make, Word.wordValue, PiLp.smul_apply]

theorem stationary_q (start t : ℝ) : q stationaryReconstruction start t = 0 := by
  simp only [q, FreeSurfaceSourceCell.height, forcing, stationaryReconstruction, affine, sub_self, smul_zero, add_zero,
    stationary_kappa, stationary_decode, amplitude]

theorem stationary_rate : qDot stationaryReconstruction = 0 := by simp [qDot, stationaryReconstruction]

theorem stationary_height (start t : ℝ) : FreeSurfaceSourceCell.height stationaryReconstruction start t = amplitude := by
  simp [FreeSurfaceSourceCell.height, stationaryReconstruction, affine, amplitude]

theorem stationary_qCap : qCap stationaryReconstruction = 0 := by
  have endpoint : endpointQ unitParameters stationaryForce stationaryHeight = 0 := by
    simp only [endpointQ, stationary_kappa, stationary_decode, amplitude, sub_self]
  simp only [qCap, stationaryReconstruction, endpoint, norm_zero, max_self]

theorem stationary_kinematic (k : Frequency) : kinematicCap stationaryReconstruction parameters k = 0 := by
  have rate : FreeSurfaceSourceCharges.heightRate stationaryReconstruction = 0 := by
    simp [FreeSurfaceSourceCharges.heightRate, stationaryReconstruction]
  rw [kinematicCap, stationary_qCap, rate]
  simp

theorem stationary_cap (k : Frequency) : residualCap stationaryReconstruction parameters k =
    traceCap point k * |2 - restoringWeight point k| * scale := by
  have target : targetCap stationaryReconstruction parameters k = |2 - restoringWeight point k| * scale := by
    change max ‖decode stationaryForce - restoringWeight point k • decode stationaryHeight‖
      ‖decode stationaryForce - restoringWeight point k • decode stationaryHeight‖ = _
    rw [max_self, stationary_decode]
    change ‖(2 : ℝ) • amplitude - restoringWeight point k • amplitude‖ = _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, amplitude_norm]
  rw [residualCap, target, stationary_qCap, stationary_rate, norm_zero]
  ring

theorem retained_weight (mode : Index) (inside : mode ∈ modes) :
    restoringWeight point (frequency mode) = if mode = diagonal then 3 else 2 := by
  simp only [modes, Finset.mem_insert, Finset.mem_singleton] at inside
  rcases inside with rfl | rfl | rfl <;>
    norm_num [restoringWeight, waveNumber_sq, waveSquare, frequency, xAxis, yAxis,
      FreeSurfaceModalCandidateRegressions.diagonal, point_fields.2.1, point_fields.2.2.2.1,
      point_fields.2.2.2.2]

theorem trace_le_one (k : Frequency) : traceCap point k ≤ 1 := by
  have lam := waveNumber_ge_one k
  rw [traceCap, point_fields.2.2.1]
  have root : 1 ≤ Real.sqrt (2 * 1 * waveNumber k) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    nlinarith
  exact (inv_le_one₀ (Real.sqrt_pos.2 (by nlinarith))).2 root

theorem cap_retained (mode : Index) (inside : mode ∈ modes) :
    residualCap stationaryReconstruction parameters (frequency mode) ≤ if mode = diagonal then scale else 0 := by
  rw [stationary_cap, retained_weight mode inside]
  split_ifs
  · norm_num only [show (2 : ℝ) - 3 = -1 from by norm_num, abs_neg, abs_one, mul_one]
    exact (mul_le_mul_of_nonneg_right (trace_le_one _) scale_pos.le).trans_eq (one_mul _)
  · norm_num

theorem diagonal_defect (start t : ℝ) :
    residual stationaryReconstruction parameters (frequency diagonal) start t ≠ 0 := by
  have gap : restoringGap point (frequency diagonal) = 1 := by
    rw [restoringGap_eq, FreeSurfaceModalCandidateRegressions.diagonal_square, point_fields.2.2.2.2]
    norm_num
  have formula := stationary_residual stationaryReconstruction parameters (frequency diagonal) start t
    (stationary_q start t) stationary_rate
  rw [stationary_height, gap, one_smul] at formula
  intro zero
  have evaluated := congrArg (fun f => f (chartLift point (frequency diagonal) .Cubic amplitude)) formula
  rw [zero] at evaluated
  simp only [zero_apply, neg_apply, normalLoad_apply, normalVelocityTrace_inclusion,
    chartLift_normalTrace, inner_smul_right, real_inner_self_eq_norm_mul_norm, amplitude_norm] at evaluated
  have beta : 0 < (FreeSurfacePolynomial.beta (Meaning.semanticWords .Cubic) : ℝ) := by
    norm_num [Meaning.semanticWords, FreeSurfacePolynomial.cubic_beta]
  have positive := mul_pos beta (mul_pos scale_pos scale_pos)
  linarith

theorem factors_retained (mode : Index) (inside : mode ∈ modes) :
    heightFactor point (frequency mode) ≤ 1 ∧ slopeFactor point (frequency mode) ≤ 2 := by
  have weight := retained_weight mode inside
  have K : 2 ≤ restoringWeight point (frequency mode) := by split_ifs at weight <;> linarith
  have hs : Real.sqrt 2 ≤ heightScale point (frequency mode) := Real.sqrt_le_sqrt K
  constructor
  · exact (div_le_one (heightScale_pos _ _)).2 hs
  · have sq : waveSquare (frequency mode) ≤ 2 := by
      have identity : restoringWeight point (frequency mode) = 1 + waveSquare (frequency mode) := by
        simp [restoringWeight, waveNumber_sq, point_fields.2.1, point_fields.2.2.2.1, point_fields.2.2.2.2]
      split_ifs at weight <;> linarith
    have lam : waveNumber (frequency mode) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt sq
    have two : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    apply (div_le_iff₀ (heightScale_pos _ _)).2
    calc
      _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul_of_nonneg_left lam (Real.sqrt_nonneg _)
      _ ≤ 2 * heightScale point (frequency mode) := (mul_le_mul_of_nonneg_right two (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))

theorem accumulated_one (cost : Fin source.receipts.length → ℝ) :
    accumulated cost 1 = cost source.first := by
  simp [accumulated, source_length, Source.first]

/-- The references are obtained from weak-solution existence with a prescribed
kinetic initial state, rather than by assuming the desired field comparison. -/
theorem stationary_track_exists (mode : Index) (inside : mode ∈ modes) :
    ∃ track : Track point mode 0 step,
      track.source = source ∧
      (∀ t, track.candidateAmplitude t = amplitude) ∧
      track.radius ≤ if mode = diagonal then scale / 4 else 0 := by
  let k := frequency mode
  obtain ⟨external, reference, U, compatible, initial, load⟩ := one_cell_reference source source_length mode 0
    (prefixBefore source.view source.nonempty k source.first) 0
  let track : Track point mode 0 step :=
    ⟨source, source_point, 0, source.first, by
      intro t ht
      simpa only [Source.first, cellStart_zero, zero_add] using ht,
      external, reference, U, compatible⟩
  have noJump : jumpCost source.view k source.first = 0 := by
    simp only [jumpCost, jumpCap, source_receipt, stationaryReconstruction, ↓reduceIte]
  have kinematic : kinematicCost source.view k source.first = 0 := by
    simp only [kinematicCost, source_receipt, stationary_kinematic, mul_zero]
  have noLoad : loadCharge (source.view.receipt source.first).reconstruction (source.view.parameters source.first) k 0
      (external source.first) = 0 := by
    dsimp only [k]
    rw [load]
    simp [loadCharge, displacedLoad_defect]
  have formula : track.radius = Real.sqrt (step * residualCap stationaryReconstruction parameters k ^ 2) := by
    change Real.sqrt (‖U 0 - prefixBefore source.view source.nonempty k source.first‖ ^ 2 +
      accumulated (energyCost source.view k 0 external) 1) +
        (accumulated (linearCost source.view k) 1 + jumpCost source.view k source.first) = _
    rw [initial, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      accumulated_one, accumulated_one, noJump]
    simp only [linearCost, Source.first, ↓reduceIte, kinematic, add_zero]
    rw [energyCost, cellStart_zero, noLoad, add_zero]
    simp only [source_receipt]
  refine ⟨track, rfl, ?_, ?_⟩
  · intro t
    simpa only [Track.candidateAmplitude, track, source_receipt, Source.first, cellStart_zero] using stationary_height 0 t
  · rw [formula]
    have cap := cap_retained mode inside
    by_cases diagonalMode : mode = diagonal
    · rw [if_pos diagonalMode] at cap ⊢
      apply (Real.sqrt_le_iff).2
      refine ⟨by unfold scale; positivity, ?_⟩
      have square := (sq_le_sq₀ (residualCap_nonneg _ _ _) scale_pos.le).2 cap
      norm_num [step] at *
      nlinarith
    · rw [if_neg diagonalMode] at cap ⊢
      have zero : residualCap stationaryReconstruction parameters k = 0 := le_antisymm cap (residualCap_nonneg _ _ _)
      simp [zero]

def tracks (i : modes) : Track point i.1 0 step := Classical.choose (stationary_track_exists i.1 i.2)
def family : Family point modes 0 step := ⟨by norm_num [step], tracks⟩

theorem tracks_candidate (i : modes) (t : ℝ) : (tracks i).candidateAmplitude t = amplitude :=
  (Classical.choose_spec (stationary_track_exists i.1 i.2)).2.1 t

theorem tracks_radius (i : modes) : (tracks i).radius ≤ if i.1 = diagonal then scale / 4 else 0 :=
  (Classical.choose_spec (stationary_track_exists i.1 i.2)).2.2

theorem family_height_allowance : family.heightRadius ≤ scale / 4 := by
  unfold Family.heightRadius family
  have each (i : modes) : heightFactor point (frequency i.1) * (tracks i).radius ≤
      if i.1 = diagonal then scale / 4 else 0 := by
    by_cases same : i.1 = diagonal
    · rw [if_pos same]
      exact (mul_le_mul_of_nonneg_left (tracks_radius i) (heightFactor_pos _ _).le).trans
        (by rw [if_pos same]; exact (mul_le_mul_of_nonneg_right (factors_retained i.1 i.2).1 (by unfold scale; positivity)).trans_eq (one_mul _))
    · rw [if_neg same]
      have bound := mul_le_mul_of_nonneg_left (tracks_radius i) (heightFactor_pos point (frequency i.1)).le
      simpa only [if_neg same, mul_zero] using bound
  refine (Finset.sum_le_sum (fun i _ => each i)).trans_eq ?_
  classical
  rw [Finset.sum_coe_sort modes (fun i : Index => if i = diagonal then scale / 4 else 0)]
  simp [modes]

theorem family_slope_allowance : family.slopeRadius ≤ scale / 2 := by
  have each (i : modes) : slopeFactor point (frequency i.1) * (tracks i).radius ≤
      if i.1 = diagonal then scale / 2 else 0 := by
    by_cases same : i.1 = diagonal
    · rw [if_pos same]
      exact (mul_le_mul_of_nonneg_left (tracks_radius i) (slopeFactor_pos _ _).le).trans
        (by rw [if_pos same]; have := mul_le_mul_of_nonneg_right (factors_retained i.1 i.2).2 (by unfold scale; positivity : 0 ≤ scale / 4); linarith)
    · rw [if_neg same]
      have bound := mul_le_mul_of_nonneg_left (tracks_radius i) (slopeFactor_pos point (frequency i.1)).le
      simpa only [if_neg same, mul_zero] using bound
  change (∑ i, slopeFactor point (frequency i.1) * (tracks i).radius) ≤ _
  refine (Finset.sum_le_sum (fun i _ => each i)).trans_eq ?_
  classical
  rw [Finset.sum_coe_sort modes (fun i : Index => if i = diagonal then scale / 2 else 0)]
  simp [modes]

theorem sample_height (t : ℝ) : family.candidateHeight t sample = 3 * scale := by
  change (∑ i : modes, height i.1.1 ((tracks i).candidateAmplitude t) sample) = _
  simp only [tracks_candidate]
  rw [Finset.sum_coe_sort modes (fun i : Index => height i.1 amplitude sample)]
  simp [modes, height_apply,
    angle, amplitude_apply, sample, xAxis, yAxis, FreeSurfaceModalCandidateRegressions.diagonal, scale]
  ring

theorem sample_gradient (t : ℝ) : family.candidateGradient t sample = WithLp.toLp 2 ![-2 * scale, 0] := by
  change (∑ i : modes, gradient i.1.1 ((tracks i).candidateAmplitude t) sample) = _
  simp only [tracks_candidate]
  rw [Finset.sum_coe_sort modes (fun i : Index => gradient i.1 amplitude sample)]
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [modes, gradient_apply, FreeSurfaceHorizontalRealization.slope,
      directionFactor, angle, amplitude_apply, sample, xAxis, yAxis,
      FreeSurfaceModalCandidateRegressions.diagonal, scale]; ring

theorem sample_slope_norm (t : ℝ) : ‖family.candidateGradient t sample‖ = 2 * scale := by
  rw [sample_gradient]
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold scale; positivity : 0 ≤ 2 * scale)).mp
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem actual_phases_and_point : 0 < amplitude 0 ∧ 0 < amplitude 1 ∧ sample ≠ 0 := by
  rw [amplitude_apply, amplitude_apply]
  refine ⟨by positivity, by positivity, ?_⟩
  intro same
  have zero := congrFun same 0
  simp only [sample, Matrix.cons_val_zero, Pi.zero_apply, div_eq_zero_iff] at zero
  exact zero.elim Real.pi_ne_zero (by norm_num)

def cancellationAmplitude (mode : Index) : PhaseVector :=
  if mode = xAxis 0 then WithLp.toLp 2 ![1, 0]
  else if mode = yAxis 0 then -(WithLp.toLp 2 ![1, 0]) else 0

/-- Signed modal coefficient cancellation at one point supplies no uniform
physical error bound. Spatial phases can turn it into a nonzero field. -/
theorem cancellation_control :
    (∑ i ∈ modes, cancellationAmplitude i) = 0 ∧
    fieldHeight (fun i : modes => cancellationAmplitude i.1) ![0, 0] = 0 ∧
    fieldHeight (fun i : modes => cancellationAmplitude i.1) ![Real.pi, 0] = -2 * Real.sqrt 2 := by
  have different := modes_distinct
  constructor
  · simp [modes, cancellationAmplitude, different.1, different.2.1, different.2.2,
      Ne.symm different.1, Ne.symm different.2.1, Ne.symm different.2.2]
  constructor <;>
    rw [fieldHeight_sum, Finset.sum_coe_sort modes (fun i : Index => height i.1 (cancellationAmplitude i) _)] <;>
    simp [modes, cancellationAmplitude, height_apply, xAxis, yAxis,
      FreeSurfaceModalCandidateRegressions.diagonal, angle]; ring

/-- Non-collinear unit and diagonal modes share the same actual two-phase
source cell and parameter point. The uniform allowance is at most one twelfth
of the sample height and one quarter of its Euclidean slope magnitude. -/
theorem actual_three_mode_presentation :
    modes.card = 3 ∧ 0 < step ∧ (∀ i : modes, (family.tracks i).source = source) ∧
    (∀ start t, residual stationaryReconstruction parameters (frequency diagonal) start t ≠ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) step, ∀ x,
      |family.referenceHeight t x - family.candidateHeight t x| ≤ scale / 4 ∧
      ‖family.referenceGradient t x - family.candidateGradient t x‖ ≤ scale / 2) ∧
    (∀ t, 0 < family.candidateHeight t sample ∧ 0 < ‖family.candidateGradient t sample‖ ∧
      family.heightRadius ≤ |family.candidateHeight t sample| / 12 ∧
      family.slopeRadius ≤ ‖family.candidateGradient t sample‖ / 4) ∧
    (∀ t (x : Horizontal) (j : Fin 2),
      HasDerivAt (fun s : ℝ => family.referenceHeight t (x + s • Pi.single j 1)) (family.referenceGradient t x j) 0 ∧
      HasDerivAt (fun s : ℝ => family.candidateHeight t (x + s • Pi.single j 1)) (family.candidateGradient t x j) 0) := by
  refine ⟨modes_card, by norm_num [step], ?_, diagonal_defect, ?_, ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (stationary_track_exists i.1 i.2)).1
  · intro t ht x
    have result := family.uniform_error ht x
    exact ⟨result.1.trans family_height_allowance, result.2.trans family_slope_allowance⟩
  · intro t
    rw [sample_height, sample_slope_norm, abs_of_pos (mul_pos (by norm_num) scale_pos)]
    constructor
    · exact mul_pos (by norm_num) scale_pos
    constructor
    · exact mul_pos (by norm_num) scale_pos
    constructor <;> linarith [family_height_allowance, family_slope_allowance]
  · exact family.actual_derivatives

end
end Navier.Semantics.FreeSurfaceModalPresentationRegressions
