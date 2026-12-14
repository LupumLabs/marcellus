import Navier.FreeSurfaceResponseCurl.TimeQuadratic

/-! Continuous depth and time polynomials of the signed physical curl, with
contact to the successful modal evaluator on the full depth/time grid. -/

open Aeneas Aeneas.Std Result NavierCurlSource

namespace Navier.FreeSurfaceResponseCurl.VolumeSource

open Polynomial
open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters capturedRows
  originalParameters captured_depth captured_frequency)
open Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceModeTraction
open free_surface.response.vorticity Source

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

noncomputable section

/-- The normalized depth coordinates sent verbatim as binary64 words. -/
def depthWord (i : Fin 10) : VorticityDepth :=
  ⟨(![0#u64, 0x3fb0000000000000#u64, 0x3fc0000000000000#u64, 0x3fd0000000000000#u64,
    0x3fd8000000000000#u64, 0x3fe0000000000000#u64, 0x3fe4000000000000#u64,
    0x3fe8000000000000#u64, 0x3fec000000000000#u64, 0x3ff0000000000000#u64] : Fin 10 → U64) i⟩

def depthSixteenths : Fin 10 → ℕ := ![0, 1, 2, 4, 6, 8, 10, 12, 14, 16]

theorem depthWord_admitted (i : Fin 10) :
    CatalogueObservation.TimeWord.Admitted (depthWord i).bits.val := by
  unfold CatalogueObservation.TimeWord.Admitted
  fin_cases i <;> decide

theorem depthWord_value (i : Fin 10) :
    wordValue (depthWord i).bits.val = (depthSixteenths i : ℝ) / 16 := by
  have decoded : BinaryEncoding.decode .binary64 ((depthWord i).bits.val % 2 ^ 63) =
      some (depthSixteenths i * 2 ^ 1070) := by
    set_option exponentiation.threshold 2048 in
    fin_cases i <;> decide
  have positiveSign : (depthWord i).bits.val / 2 ^ 63 = 0 := by
    fin_cases i <;> decide
  simp only [wordValue, decoded, if_pos positiveSign, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (1074 : ℕ) = 1070 + 4 from rfl, pow_add, mul_comm (depthSixteenths i : ℝ)]
  rw [mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ 1070 ≠ 0)]
  norm_num

/-- The discrete source calls all refer to one receipt, with the same clock and
depth word definitions used for the candidate and the control. -/
structure SourceSamples (receipt : Receipt) where
  input : Fin 10 → Fin 3 → VorticityWords
  modes : Fin 10 → Fin 3 → Array VorticityMode 3#usize
  captured : ∀ i j,
    capture_words receipt (depthWord i) (TimeQuadratic.nodeTime j) = ok (.Ok (input i j))
  evaluated : ∀ i j, kernel.evaluate (input i j) = ok (.Ok (modes i j))

def SourceSamples.timeSamples {receipt : Receipt} (samples : SourceSamples receipt)
    (admitted : AdmittedParameters receipt) (i : Fin 10) :
    TimeQuadratic.Samples receipt admitted (depthWord i) :=
  TimeQuadratic.Samples.ofNodeSource receipt admitted (depthWord i) (samples.input i) (samples.modes i)
    (depthWord_admitted i) (samples.captured i) (samples.evaluated i)

/-- The signed physical coefficient at any normalized depth and cell time. -/
def receiptDepthCoefficient (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (r theta : ℝ) (mode axis : Fin 3) : PhaseVector :=
  let rows := capturedRows receipt
  depthCoefficient (originalParameters receipt admitted) (rowPolynomials .poloidal rows theta)
    (rowPolynomials .transverse rows theta) r mode axis

def coefficientDifferenceAt {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (mode axis : Fin 3) (phase : Fin 2) (r theta : ℝ) : ℝ :=
  receiptDepthCoefficient candidate candidateAdmitted r theta mode axis phase -
    receiptDepthCoefficient control controlAdmitted r theta mode axis phase

def sampleDifference {candidate control : Receipt} (candidateSamples : SourceSamples candidate)
    (controlSamples : SourceSamples control) (mode axis : Fin 3) (phase : Fin 2)
    (i : Fin 10) (j : Fin 3) : ℚ :=
  MatchedPoint.coefficientDifference (candidateSamples.modes i j) (controlSamples.modes i j)
    mode axis phase

theorem sample_difference_eq {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (candidateSamples : SourceSamples candidate) (controlSamples : SourceSamples control)
    (mode axis : Fin 3) (phase : Fin 2) (i : Fin 10) (j : Fin 3) :
    (sampleDifference candidateSamples controlSamples mode axis phase i j : ℝ) =
      coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase
        (wordValue (depthWord i).bits.val) (TimeQuadratic.node j) := by
  have candidateMeaning := (candidateSamples.timeSamples candidateAdmitted i).meaning j
  have controlMeaning := (controlSamples.timeSamples controlAdmitted i).meaning j
  change ReceiptCurlMeaning candidate candidateAdmitted (depthWord i) (TimeQuadratic.nodeTime j)
    (candidateSamples.modes i j) at candidateMeaning
  change ReceiptCurlMeaning control controlAdmitted (depthWord i) (TimeQuadratic.nodeTime j)
    (controlSamples.modes i j) at controlMeaning
  have candidateCoefficient := congrArg (fun v : PhaseVector => v phase)
    ((candidateMeaning.modes mode).coefficient_eq axis)
  have controlCoefficient := congrArg (fun v : PhaseVector => v phase)
    ((controlMeaning.modes mode).coefficient_eq axis)
  rw [sampleDifference, MatchedPoint.coefficientDifference, Rat.cast_sub,
    MatchedPoint.coefficientQ_cast, MatchedPoint.coefficientQ_cast]
  change _ = coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase
    (wordValue (depthWord i).bits.val) (TimeQuadratic.node j)
  rw [← TimeQuadratic.nodeTime_value]
  exact congrArg₂ (fun x y : ℝ => x - y) candidateCoefficient controlCoefficient

private def turnDepth (pair : Fin 2 → Polynomial ℝ) : Fin 2 → Polynomial ℝ :=
  ![pair 1, -pair 0]

private def depthCurlPolynomial (p : Parameters) (w b : DepthPolynomials)
    (mode axis : Fin 3) (phase : Fin 2) : Polynomial ℝ :=
  let k := responseBand.frequency mode
  let h := p.physical.1.depth
  let poloidal := turnDepth (fun i => (p.waveSquare k * h ^ 2)⁻¹ •
    (w mode i).derivative.derivative - w mode i)
  let transverse := (b mode phase).derivative
  ![perpendicular p k 0 • poloidal phase - (wave p k 0 / h) • transverse,
    perpendicular p k 1 • poloidal phase - (wave p k 1 / h) • transverse,
    p.waveSquare k • turnDepth (b mode) phase] axis

private theorem depthCurlPolynomial_eval (p : Parameters) (w b : DepthPolynomials)
    (mode axis : Fin 3) (phase : Fin 2) (r : ℝ) :
    (depthCurlPolynomial p w b mode axis phase).eval r = depthCoefficient p w b r mode axis phase := by
  fin_cases axis <;> fin_cases phase <;>
    simp [depthCurlPolynomial, turnDepth, depthCoefficient, modalCoefficient, poloidalDifference,
      phaseTurn_apply, evaluateDepth, differentiateDepth, Polynomial.eval_smul, smul_eq_mul]

private theorem natDegree_turnDepth_le (pair : Fin 2 → Polynomial ℝ) (n : ℕ)
    (bound : ∀ i, (pair i).natDegree ≤ n) (phase : Fin 2) :
    (turnDepth pair phase).natDegree ≤ n := by
  fin_cases phase
  · exact bound 1
  · change (-pair 0).natDegree ≤ n
    simpa only [natDegree_neg] using bound 0

private theorem natDegree_sub_bounded {p q : Polynomial ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p - q).natDegree ≤ n :=
  (natDegree_sub_le _ _).trans (max_le hp hq)

private theorem natDegree_smul_bounded (c : ℝ) {p : Polynomial ℝ} {n : ℕ}
    (bound : p.natDegree ≤ n) : (c • p).natDegree ≤ n :=
  (natDegree_smul_le c p).trans bound

private theorem depthCurlPolynomial_degree (p : Parameters) (w b : DepthPolynomials)
    (mode axis : Fin 3) (phase : Fin 2) (hw : ∀ i, (w mode i).natDegree ≤ 9)
    (hb : ∀ i, (b mode i).natDegree ≤ 9) :
    (depthCurlPolynomial p w b mode axis phase).natDegree ≤ 9 := by
  let k := responseBand.frequency mode
  let h := p.physical.1.depth
  have derivativeBound (q : Polynomial ℝ) (bound : q.natDegree ≤ 9) :
      q.derivative.natDegree ≤ 9 :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans bound)
  have poloidal : (turnDepth (fun i => (p.waveSquare k * h ^ 2)⁻¹ •
      (w mode i).derivative.derivative - w mode i) phase).natDegree ≤ 9 := by
    apply natDegree_turnDepth_le
    intro i
    exact natDegree_sub_bounded (natDegree_smul_bounded _
      (derivativeBound _ (derivativeBound _ (hw i)))) (hw i)
  have transverse := derivativeBound _ (hb phase)
  fin_cases axis
  · exact natDegree_sub_bounded (natDegree_smul_bounded _ poloidal)
      (natDegree_smul_bounded _ transverse)
  · exact natDegree_sub_bounded (natDegree_smul_bounded _ poloidal)
      (natDegree_smul_bounded _ transverse)
  · exact natDegree_smul_bounded _ (natDegree_turnDepth_le _ _ hb phase)

private theorem receipt_depth_polynomial (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (mode axis : Fin 3) (phase : Fin 2) (theta : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 9 ∧
      ∀ r, p.eval r = receiptDepthCoefficient receipt admitted r theta mode axis phase := by
  let rows := capturedRows receipt
  let w := rowPolynomials .poloidal rows theta
  let b := rowPolynomials .transverse rows theta
  let p := originalParameters receipt admitted
  refine ⟨depthCurlPolynomial p w b mode axis phase, depthCurlPolynomial_degree p w b mode axis phase
    (fun i => JetArithmetic.rowPolynomial_degree (rows mode i) theta .poloidal)
    (fun i => JetArithmetic.rowPolynomial_degree (rows mode i) theta .transverse), ?_⟩
  exact depthCurlPolynomial_eval p w b mode axis phase

theorem difference_depth_polynomial {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (mode axis : Fin 3) (phase : Fin 2) (theta : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 9 ∧
      ∀ r, p.eval r = coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r theta := by
  obtain ⟨p, hp, p_eq⟩ := receipt_depth_polynomial candidate candidateAdmitted mode axis phase theta
  obtain ⟨q, hq, q_eq⟩ := receipt_depth_polynomial control controlAdmitted mode axis phase theta
  exact ⟨p - q, natDegree_sub_bounded hp hq, fun r => by
    simp only [Polynomial.eval_sub, p_eq, q_eq, coefficientDifferenceAt]⟩

private theorem rows_coefficient_eq (receipt : Receipt) (admitted : AdmittedParameters receipt)
    (r theta : ℝ) (mode axis : Fin 3) :
    rowsCoefficient (capturedRows receipt) theta r mode axis =
      receiptDepthCoefficient receipt admitted r theta mode axis := by
  have sameWave : rowWave (capturedRows receipt mode 0) = (responseBand.frequency mode).wavevector :=
    funext (captured_frequency receipt mode 0)
  dsimp only [rowsCoefficient]
  rw [← captured_depth receipt admitted 0 0, sameWave]
  change clearedCoefficient (originalParameters receipt admitted).physical.1.depth
    (originalParameters receipt admitted).fundamental (responseBand.frequency mode).wavevector
    _ _ _ _ axis = _
  rw [clearedCoefficient_eq]
  rfl

theorem coefficient_difference_interpolate {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (mode axis : Fin 3) (phase : Fin 2) (r theta : ℝ) :
    let f := coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r
    f theta = TimeQuadratic.interpolate (f 0) (f (1 / 2)) (f 1) theta := by
  have candidateInterp := TimeQuadratic.rows_coefficient_interpolate candidate r theta mode axis phase
  have controlInterp := TimeQuadratic.rows_coefficient_interpolate control r theta mode axis phase
  dsimp only at candidateInterp controlInterp ⊢
  simp only [rows_coefficient_eq candidate candidateAdmitted] at candidateInterp
  simp only [rows_coefficient_eq control controlAdmitted] at controlInterp
  simp only [coefficientDifferenceAt, candidateInterp, controlInterp, TimeQuadratic.interpolate]
  ring

private def timePolynomial (left mid right : ℝ) : Polynomial ℝ :=
  monomial 2 (2 * left - 4 * mid + 2 * right) + monomial 1 (4 * mid - 3 * left - right) + C left

theorem difference_time_polynomial {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (mode axis : Fin 3) (phase : Fin 2) (r : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 ∧
      ∀ theta, p.eval theta = coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r theta := by
  let f := coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase r
  refine ⟨timePolynomial (f 0) (f (1 / 2)) (f 1), ?_, ?_⟩
  · unfold timePolynomial
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_monomial_le _) ((natDegree_monomial_le _).trans (by decide))) (by simp)
  · intro theta
    change _ = f theta
    rw [show f theta = TimeQuadratic.interpolate (f 0) (f (1 / 2)) (f 1) theta from
      coefficient_difference_interpolate candidateAdmitted controlAdmitted mode axis phase r theta]
    simp [timePolynomial, TimeQuadratic.interpolate]
    ring

theorem coefficientDifference_continuous {candidate control : Receipt}
    (candidateAdmitted : AdmittedParameters candidate) (controlAdmitted : AdmittedParameters control)
    (mode axis : Fin 3) (phase : Fin 2) :
    Continuous (fun q : ℝ × ℝ =>
      coefficientDifferenceAt candidateAdmitted controlAdmitted mode axis phase q.1 q.2) := by
  obtain ⟨p₀, _, eq₀⟩ := difference_depth_polynomial candidateAdmitted controlAdmitted mode axis phase 0
  obtain ⟨p₁, _, eq₁⟩ := difference_depth_polynomial candidateAdmitted controlAdmitted mode axis phase (1 / 2)
  obtain ⟨p₂, _, eq₂⟩ := difference_depth_polynomial candidateAdmitted controlAdmitted mode axis phase 1
  conv in coefficientDifferenceAt _ _ _ _ _ _ _ =>
    rw [coefficient_difference_interpolate candidateAdmitted controlAdmitted mode axis phase]
  simp only [← eq₀, ← eq₁, ← eq₂, TimeQuadratic.interpolate]
  fun_prop

end
end Navier.FreeSurfaceResponseCurl.VolumeSource
