import Navier.FreeSurface.Success
import Navier.FreeSurface.Meaning
import Navier.Semantics.FreeSurfaceTimeCertificate
import Navier.Semantics.FreeSurfacePhasePath

/-! Physical denotation and time-action bounds for an actual source cell.

The real start time is supplied independently of the wrapping sequence number.
The forcing below denotes the represented affine packet, not an attestation of
an external physical load. Physical Fourier projection remains a separate map.
-/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceCell

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePhysical
  FreeSurfaceCellCertificate FreeSurfaceTimeCertificate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def physicalParameters (parameters : free_surface.Parameters24) : Parameters :=
  parametersOfRatios (fun i => Admission.numerator parameters.ratios i.val)
    (fun i => Admission.denominator parameters.ratios i.val)

theorem parameters_inBox {parameters : free_surface.Parameters24}
    (admitted : Success.ParametersAdmitted parameters) : InBox (physicalParameters parameters) := by
  apply parametersOfRatios_inBox
  constructor
  · intro i
    exact (admitted.1 i.val i.isLt).2.1
  · intro i
    exact (admitted.1 i.val i.isLt).2.2.2.2.1
  · intro i
    exact (admitted.1 i.val i.isLt).2.2.2.2.2

theorem kappa_denotes {parameters : free_surface.Parameters24}
    (admitted : Success.ParametersAdmitted parameters) :
    Evolution.kappa parameters = kappa (physicalParameters parameters) := by
  have value := congrArg (fun x : ℚ => (x : ℝ))
    (Admission.kappa_rational parameters.ratios admitted.1)
  simpa [Evolution.kappa, admitted.2.1, admitted.2.2, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_add, Rat.cast_mul, Admission.ratioValue,
    physicalParameters, parametersOfRatios, kappa] using value

def decode (phase : free_surface.Q44Phase) : PhaseVector :=
  (1 / 2 ^ 44 : ℝ) • Evolution.phaseVector phase

theorem decode_apply (phase : free_surface.Q44Phase) (i : Fin 2) :
    decode phase i = (Word.wordValue (Evolution.phaseWord phase i) : ℝ) / 2 ^ 44 := by
  simp only [decode, PiLp.smul_apply, smul_eq_mul, Evolution.phaseVector_apply]
  ring_nf

def endpointQ (parameters : free_surface.Parameters24) (force eta : free_surface.Q44Phase) :
    PhaseVector := decode force - kappa (physicalParameters parameters) • decode eta

theorem endpointQ_denotes {parameters : free_surface.Parameters24}
    (admitted : Success.ParametersAdmitted parameters) (force eta : free_surface.Q44Phase) :
    endpointQ parameters force eta = (1 / 2 ^ 44 : ℝ) • Evolution.qVector parameters force eta := by
  have positive := (Success.parameter_bounds parameters admitted).2.1
  rw [Evolution.qVector_relation parameters force eta positive, kappa_denotes admitted]
  simp only [endpointQ, decode, smul_sub, smul_smul]
  congr 1
  ring_nf

theorem endpointQ_bound {parameters : free_surface.Parameters24}
    (admitted : Success.ParametersAdmitted parameters) (force eta : free_surface.Q44Phase)
    (ball : Evolution.QBall parameters force eta) :
    ‖endpointQ parameters force eta‖ ≤ amplitudeCap := by
  rw [endpointQ_denotes admitted, norm_smul, Real.norm_eq_abs]
  have bound := (Evolution.q_ball_iff_norm parameters force eta
    (Success.parameter_bounds parameters admitted).2.1).mp ball
  have scaled := mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44)
  norm_num [amplitudeCap] at scaled ⊢
  exact scaled

theorem beta_denotes {chart : free_surface.Chart} {word : Std.U64}
    (actual : free_surface.profile.Chart.beta_q48 chart = ok word) :
    (word.val : ℝ) / 2 ^ 48 = (beta (Meaning.semanticWords chart) : ℝ) := by
  obtain ⟨coefficients, coefficientsCall, words⟩ := Meaning.coefficients_success chart
  have value := congrArg (fun x : ℚ => (x : ℝ)) (Meaning.beta_denotes coefficientsCall actual)
  simpa only [words, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using value

theorem beta_nonneg (chart : free_surface.Chart) :
    0 ≤ (beta (Meaning.semanticWords chart) : ℝ) := by
  cases chart <;> norm_num [Meaning.semanticWords, cubic_beta, quintic_beta]

theorem source_rounding_sharp (parameters : free_surface.Parameters24)
    (force before after : free_surface.Q44Phase) (q : Word.Pair) (word : Std.U64)
    (positive : 0 < parameters.kappa_denominator.val)
    (meaning : Evolution.QMeaning parameters force before q)
    (actual : ∀ i, reference.free_surface.advance (Evolution.phaseWord before i)
      (Word.component q i) word parameters.kappa_denominator = ok (.Ok (Evolution.phaseWord after i))) :
    ‖Evolution.roundingError parameters force before after word‖ ≤ Real.sqrt 2 / 2 := by
  apply half_coordinates_norm
  intro i
  have half := (Word.advance_half_unit (Evolution.phaseWord before i) (Evolution.phaseWord after i)
    (Word.component q i) word parameters.kappa_denominator (actual i)).1
  rw [(meaning i).1] at half
  have bounded := EvolutionBounds.rounding_component
    (Word.wordValue (Evolution.phaseWord before i)) (Word.wordValue (Evolution.phaseWord after i))
    (Evolution.qNumerator parameters force before i) word.val parameters.kappa_denominator.val positive half
  have product : (word.val : ℝ) / 2 ^ 53 *
      ((Evolution.qNumerator parameters force before i : ℝ) / parameters.kappa_denominator.val) =
      (Evolution.qNumerator parameters force before i : ℝ) * word.val /
        ((parameters.kappa_denominator.val : ℝ) * 2 ^ 53) := by ring_nf
  simpa only [Evolution.roundingError, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Evolution.phaseVector_apply, Evolution.qVector_apply, product] using bounded

def roundingError (r : free_surface.CellReconstruction) : PhaseVector :=
  decode r.eta_end - decode r.eta_start -
    (step * (beta (Meaning.semanticWords r.chart) : ℝ)) •
      endpointQ r.parameters r.force_start r.eta_start

theorem receipt_rounding (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (meaning : Success.ReceiptMeaning owner bytes receipt) :
    ‖roundingError receipt.reconstruction‖ ≤ roundingRadius := by
  obtain ⟨piece, word, q, _, parameters, _, etaStart, forceStart, _, _, _, _, betaCall,
    qMeaning, advances, _, _⟩ := meaning
  have sharp := source_rounding_sharp owner.parameters piece.force_start owner.current.eta
    receipt.reconstruction.eta_end q word (Success.parameter_bounds _ invariant.1).2.1 qMeaning advances
  have identity : roundingError receipt.reconstruction = (1 / 2 ^ 44 : ℝ) •
      Evolution.roundingError owner.parameters piece.force_start owner.current.eta
        receipt.reconstruction.eta_end word := by
    unfold roundingError
    rw [parameters, etaStart, forceStart, endpointQ_denotes invariant.1]
    ext i
    simp only [decode, Evolution.roundingError, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← beta_denotes betaCall]
    norm_num [step]
    ring_nf
  rw [identity, norm_smul, Real.norm_eq_abs]
  have scaled := mul_le_mul_of_nonneg_left sharp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 44)]
  calc
    _ ≤ (1 / 2 ^ 44 : ℝ) * (Real.sqrt 2 / 2) := scaled
    _ = roundingRadius := by norm_num [roundingRadius]; ring_nf

def residualWord (chart : free_surface.Chart) : ℕ :=
  match chart with
  | .Cubic => 199424442726489
  | .Quintic => 138013731186640

/-- Consequences of the source receipt, not additional admission premises. -/
structure ReceiptBounds (receipt : free_surface.CellReceipt) : Prop where
  parameters : Success.ParametersAdmitted receipt.reconstruction.parameters
  initial : Evolution.QBall receipt.reconstruction.parameters
    receipt.reconstruction.force_start receipt.reconstruction.eta_start
  final : Evolution.QBall receipt.reconstruction.parameters
    receipt.reconstruction.force_end receipt.reconstruction.eta_end
  slew : ‖decode receipt.reconstruction.force_end - decode receipt.reconstruction.force_start‖ ≤
    step * sourceSlewCap
  charge : receipt.charge.residual_squared.val = residualWord receipt.reconstruction.chart

theorem receipt_bounds (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) : ReceiptBounds receipt := by
  obtain ⟨piece, word, q, pieceMeaning, parameters, _, etaStart, forceStart, forceEnd,
    _, _, _, betaCall, qMeaning, advances, chargeCall, _⟩ := meaning
  have checks := admitted
  simp only [Admission.PacketAdmitted, Admission.PacketChecks, Admission.ChecksPass] at checks
  obtain ⟨_, _, _, _, _, continuous, _, _, slew, _⟩ := checks
  have start : piece.force_start = owner.current.force :=
    pieceMeaning.1.trans (Success.continuous_eq bytes _ continuous)
  have initial : Evolution.QBall owner.parameters piece.force_start owner.current.eta := by
    simpa only [start] using invariant.2.2.1
  have slewBound : ‖Evolution.phaseVector piece.force_end - Evolution.phaseVector piece.force_start‖ ≤ 2 ^ 27 := by
    apply (Success.slew_norm _ _).mp
    simpa only [pieceMeaning.1, pieceMeaning.2.1] using slew
  obtain ⟨expected, expectedCall, betaLower, betaUpper, _⟩ := Evolution.beta_bounds receipt.reconstruction.chart
  have same : expected = word := Result.ok.inj (expectedCall.symm.trans betaCall)
  subst expected
  obtain ⟨_, positive, _, kappaLower, kappaUpper⟩ := Success.parameter_bounds owner.parameters invariant.1
  have final := Evolution.q_ball_preserved owner.parameters piece.force_start piece.force_end
    owner.current.eta receipt.reconstruction.eta_end q word positive kappaLower kappaUpper
    betaLower betaUpper initial slewBound qMeaning advances
  refine ⟨by simpa only [parameters] using invariant.1,
    by simpa only [parameters, forceStart, etaStart] using initial,
    by simpa only [parameters, forceEnd] using final, ?_, ?_⟩
  · rw [forceStart, forceEnd]
    simp only [decode, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 44)]
    exact (mul_le_mul_of_nonneg_left slewBound (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 44)).trans_eq
      (by norm_num [step, sourceSlewCap])
  · exact (Meaning.charge_words_of_success chargeCall).2.1

def height (r : free_surface.CellReconstruction) (start : ℝ) : ℝ → PhaseVector :=
  affine start (decode r.eta_start) (decode r.eta_end)

def forcing (r : free_surface.CellReconstruction) (start : ℝ) : ℝ → PhaseVector :=
  affine start (decode r.force_start) (decode r.force_end)

def q (r : free_surface.CellReconstruction) (start t : ℝ) : PhaseVector :=
  forcing r start t - kappa (physicalParameters r.parameters) • height r start t

def qDot (r : free_surface.CellReconstruction) : PhaseVector :=
  (1 / step : ℝ) • ((decode r.force_end - decode r.force_start) -
    kappa (physicalParameters r.parameters) • (decode r.eta_end - decode r.eta_start))

theorem height_deriv (r : free_surface.CellReconstruction) (start t : ℝ) :
    HasDerivAt (height r start) ((1 / step : ℝ) • (decode r.eta_end - decode r.eta_start)) t :=
  affine_deriv start (decode r.eta_start) (decode r.eta_end) t

theorem forcing_deriv (r : free_surface.CellReconstruction) (start t : ℝ) :
    HasDerivAt (forcing r start) ((1 / step : ℝ) • (decode r.force_end - decode r.force_start)) t :=
  affine_deriv start (decode r.force_start) (decode r.force_end) t

theorem q_affine (r : free_surface.CellReconstruction) (start t : ℝ) :
    q r start t = affine start (endpointQ r.parameters r.force_start r.eta_start)
      (endpointQ r.parameters r.force_end r.eta_end) t :=
  affine_sub_smul start _ _ _ _ _ t

theorem q_endpoints (r : free_surface.CellReconstruction) (start : ℝ) :
    q r start start = endpointQ r.parameters r.force_start r.eta_start ∧
      q r start (start + step) = endpointQ r.parameters r.force_end r.eta_end := by
  simp only [q_affine, affine_start, affine_end, and_self]

theorem q_deriv (r : free_surface.CellReconstruction) (start t : ℝ) :
    HasDerivAt (q r start) (qDot r) t :=
  affine_sub_smul_deriv start _ _ _ _ _ t

/-- Endpoint inspection gives the exact maximum for the entire represented cell. -/
theorem q_norm_max (r : free_surface.CellReconstruction) (start : ℝ) :
    IsGreatest ((fun t => ‖q r start t‖) '' Icc start (start + step))
      (max ‖endpointQ r.parameters r.force_start r.eta_start‖
        ‖endpointQ r.parameters r.force_end r.eta_end‖) := by
  simp_rw [q_affine]
  exact affine_norm_max _ _ _

theorem receipt_q_bound (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) {t : ℝ}
    (inside : t ∈ Icc start (start + step)) :
    ‖q receipt.reconstruction start t‖ ≤ amplitudeCap := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  apply le_trans ((q_norm_max receipt.reconstruction start).2 ⟨t, inside, rfl⟩)
  exact max_le (endpointQ_bound bounds.parameters _ _ bounds.initial)
    (endpointQ_bound bounds.parameters _ _ bounds.final)

theorem qDot_decomposition (r : free_surface.CellReconstruction) :
    qDot r = (1 / step : ℝ) • (decode r.force_end - decode r.force_start) -
      (kappa (physicalParameters r.parameters) * (beta (Meaning.semanticWords r.chart) : ℝ)) •
        endpointQ r.parameters r.force_start r.eta_start -
      (kappa (physicalParameters r.parameters) / step) • roundingError r :=
  phase_slope_decomposition _ _ (endpointQ r.parameters r.force_start r.eta_start)
    (kappa (physicalParameters r.parameters)) (beta (Meaning.semanticWords r.chart) : ℝ)

theorem receipt_qDot_bound (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) :
    ‖qDot receipt.reconstruction‖ ≤ velocityCap (Meaning.semanticWords receipt.reconstruction.chart) := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  rw [qDot_decomposition]
  exact phase_slope_bound (parameters_inBox bounds.parameters) (beta_nonneg _)
    bounds.slew (endpointQ_bound bounds.parameters _ _ bounds.initial)
    (receipt_rounding owner bytes receipt invariant meaning)

theorem receipt_coefficients (owner : free_surface.Producer) (bytes : Slice Std.U8)
    (receipt : free_surface.CellReceipt) (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    ∀ᵐ t ∂cellMeasure start, ‖q receipt.reconstruction start t‖ ≤ amplitudeCap ∧
      ‖qDot receipt.reconstruction‖ ≤ velocityCap (Meaning.semanticWords receipt.reconstruction.chart) := by
  unfold cellMeasure
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨receipt_q_bound owner bytes receipt invariant admitted meaning start ht,
    receipt_qDot_bound owner bytes receipt invariant admitted meaning⟩

/-- Force minus the reconstructed inertia, viscous form and surface restoring load. -/
def representedResidual (r : free_surface.CellReconstruction) (start t : ℝ) (phi : PhaseTest) : ℝ :=
  (∑ i, forcing r start t i * (phi i).top) -
    (∑ i, qDot r i * mass (physicalParameters r.parameters) (profile (Meaning.semanticWords r.chart)) (phi i)) -
    (∑ i, q r start t i * form (physicalParameters r.parameters) (profile (Meaning.semanticWords r.chart)) (phi i)) -
    kappa (physicalParameters r.parameters) * (∑ i, height r start t i * (phi i).top)

theorem represented_weak_identity (r : free_surface.CellReconstruction) (start t : ℝ) (phi : PhaseTest) :
    representedResidual r start t phi = coreResidual (physicalParameters r.parameters)
      (Meaning.semanticWords r.chart) (q r start t) (qDot r) phi := by
  simp only [representedResidual, coreResidual, phaseResidual, q, Fin.sum_univ_two,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring_nf

def fullRepresentedResidual {Test : Type*} (r : free_surface.CellReconstruction) (start : ℝ)
    (project : Test → PhaseTest) (Gamma : ℝ → Test → ℝ) (t : ℝ) (test : Test) : ℝ :=
  representedResidual r start t (project test) + Gamma t test

private theorem chart_time_action_bound {Test : Type*} {p : Parameters} (box : InBox p)
    (chart : free_surface.Chart) (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm p (project v) ≤ energy v)
    (values derivatives : ℝ → PhaseVector) (Gamma : ℝ → Test → ℝ) (envelope : ℝ → ℝ)
    (coefficients : ∀ᵐ t ∂cellMeasure start,
      ‖values t‖ ≤ amplitudeCap ∧ ‖derivatives t‖ ≤ velocityCap (Meaning.semanticWords chart))
    (envelope_memLp : MemLp envelope 2 (cellMeasure start))
    (envelope_budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2)
    (omitted : ∀ᵐ t ∂cellMeasure start, ∀ v, |Gamma t v| ≤ envelope t * energy v) :
    SquaredActionBound start energy
      (fullResidual p (Meaning.semanticWords chart) project values derivatives Gamma)
      ((residualWord chart : ℝ) / 2 ^ 80) := by
  cases chart
  · exact cubic_time_action_bound box start project energy projection values derivatives Gamma envelope
      coefficients envelope_memLp envelope_budget omitted
  · exact quintic_time_action_bound box start project energy projection values derivatives Gamma envelope
      coefficients envelope_memLp envelope_budget omitted

/-- Source facts discharge the represented coefficient bounds. Gamma remains an
independent action on the full test with its temporal L2 budget. -/
theorem receipt_time_action_with_omission {Test : Type*}
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters) (project v) ≤ energy v)
    (Gamma : ℝ → Test → ℝ) (envelope : ℝ → ℝ)
    (envelope_memLp : MemLp envelope 2 (cellMeasure start))
    (envelope_budget : (∫ t, envelope t ^ 2 ∂cellMeasure start) ≤ step * omissionCap ^ 2)
    (omitted : ∀ᵐ t ∂cellMeasure start, ∀ v, |Gamma t v| ≤ envelope t * energy v) :
    SquaredActionBound start energy
      (fullRepresentedResidual receipt.reconstruction start project Gamma)
      ((receipt.charge.residual_squared.val : ℝ) / 2 ^ 80) := by
  have bounds := receipt_bounds owner bytes receipt invariant admitted meaning
  have result := chart_time_action_bound (parameters_inBox bounds.parameters)
    receipt.reconstruction.chart start project energy projection
    (q receipt.reconstruction start) (fun _ => qDot receipt.reconstruction) Gamma envelope
    (receipt_coefficients owner bytes receipt invariant admitted meaning start)
    envelope_memLp envelope_budget omitted
  have same : fullRepresentedResidual receipt.reconstruction start project Gamma =
      fullResidual (physicalParameters receipt.reconstruction.parameters)
        (Meaning.semanticWords receipt.reconstruction.chart) project
        (q receipt.reconstruction start) (fun _ => qDot receipt.reconstruction) Gamma := by
    funext t test
    exact congrArg (fun x => x + Gamma t test)
      (represented_weak_identity receipt.reconstruction start t (project test))
  rw [same, bounds.charge]
  exact result

/-- Exact represented affine packets have Gamma = 0. The projection is still
explicit for an independently supplied larger physical test carrier. -/
theorem receipt_exact_piece_projected_action {Test : Type*}
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt)
    (start : ℝ) (project : Test → PhaseTest) (energy : Test → ℝ)
    (projection : ∀ v, phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters) (project v) ≤ energy v) :
    SquaredActionBound start energy
      (fun t v => representedResidual receipt.reconstruction start t (project v))
      ((receipt.charge.residual_squared.val : ℝ) / 2 ^ 80) := by
  have result := receipt_time_action_with_omission owner bytes receipt invariant admitted meaning
    start project energy projection (fun _ _ => 0) (fun _ => 0) (by simp)
    (by norm_num [step, omissionCap]) (Filter.Eventually.of_forall (fun _ _ => by simp))
  simpa only [SquaredActionBound, fullRepresentedResidual, add_zero] using result

/-- Concrete two-phase vertical action bound at the actual emitted Q80 charge. -/
theorem receipt_exact_piece_action
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    SquaredActionBound start (phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters))
      (representedResidual receipt.reconstruction start)
      ((receipt.charge.residual_squared.val : ℝ) / 2 ^ 80) :=
  receipt_exact_piece_projected_action owner bytes receipt invariant admitted meaning start id
    (phaseEnergyNorm (physicalParameters receipt.reconstruction.parameters)) (fun _ => le_rfl)

end
end Navier.Semantics.FreeSurfaceSourceCell
