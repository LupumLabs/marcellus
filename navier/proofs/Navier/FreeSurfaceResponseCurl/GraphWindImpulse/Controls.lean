import Navier.FreeSurfaceResponseCurl.Continuation.Rows
import Navier.FreeSurfaceResponseCurl.Projection.ControlsProfiles

/-! Flat, single-mode controls with opposite terminal and full-cell wind work. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls

open Polynomial Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponse.ResidualPolynomial (RationalParameters)
open Navier.FreeSurfaceResponseSource.Capture (stageCount)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open Navier.Semantics FreeSurfacePolynomialDenotation FreeSurfaceHorizontalRealization FreeSurfaceCellCertificate
open FreeSurfaceModeTraction
open Navier.FreeSurfaceResponseDetail (Sector)
open Continuation
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def unitParameters : RationalParameters where
  depth := 1
  density := 1
  viscosity := 1
  gravity := 1
  surfaceTension := 1
  fundamental := 1
  depth_pos := by norm_num
  density_pos := by norm_num
  viscosity_pos := by norm_num
  gravity_pos := by norm_num
  surfaceTension_pos := by norm_num
  fundamental_pos := by norm_num

def flatOrder : Projection.Order
  | .poloidal => 2
  | .transverse => 1

private def shearLoad (b : ℚ) (m : Fin 3) : TractionQ :=
  ⟨0, fun ax ph => if m = 0 ∧ ax = 1 ∧ ph = 0 then b else 0⟩

def flatCell (method : Method) : WindCell where
  parameters := unitParameters
  order := flatOrder
  frequency := responseBand.frequency
  duration := match method with
    | .BackwardEuler => 1
    | .RadauIIA => 1 / 16
  method := method
  startLoad := shearLoad (match method with
    | .BackwardEuler => -12
    | .RadauIIA => -260)
  endLoad := shearLoad 4

def amplitude (method : Method) : Polynomial ℚ :=
  match method with
  | .BackwardEuler => C 3
  | .RadauIIA => C 30 - C 54 * X + C 27 * X ^ 2

def traction (method : Method) : Polynomial ℚ :=
  match method with
  | .BackwardEuler => C (-12) + C 16 * X
  | .RadauIIA => C (-260) + C 264 * X

def flatState (a : ℚ) : StageState :=
  ⟨fun s m ph i => if s = .transverse ∧ m = 0 ∧ ph = 0 ∧ i = 0 then a else 0, 0⟩

def flatOld (method : Method) : StageState := flatState ((amplitude method).eval 0)

def flatStages (method : Method) : Stages :=
  fun j => flatState ((amplitude method).eval (stageNode method j))

private theorem flatState_coordinate (a : ℚ) (m : Fin 3) (row : Fin 17) (ph : Fin 2) :
    (flatState a).coordinate m row ph = if row = transverseRow 0 ∧ m = 0 ∧ ph = 0 then a else 0 := by
  rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · have different : poloidalRow i ≠ transverseRow 0 := by
      intro eq
      have h : i.val = 8 := congrArg Fin.val eq
      omega
    simp [flatState, different]
  · have same : transverseRow i = transverseRow 0 ↔ i = 0 := by
      constructor
      · intro eq
        have h : 8 + i.val = 8 := congrArg Fin.val eq
        exact Fin.ext (by change i.val = 0; omega)
      · rintro rfl
        rfl
    simp [flatState, same, and_comm, and_left_comm]
  · have different : heightRow ≠ transverseRow 0 := by decide
    simp [flatState, different]

private theorem stageRate_coordinate_flat (method : Method) (stage : Fin 2)
    (m : Fin 3) (row : Fin 17) (ph : Fin 2) :
    (stageRate method (flatCell method).duration (flatOld method) (flatStages method) stage).coordinate
      m row ph =
    if row = transverseRow 0 ∧ m = 0 ∧ ph = 0 then
      stageRateQ method (flatCell method).duration ((amplitude method).eval 0)
        ((amplitude method).eval (stageNode method 0)) ((amplitude method).eval (stageNode method 1)) stage
    else 0 := by
  simp only [stageRate_coordinate, flatOld, flatStages, flatState_coordinate]
  split_ifs
  · rfl
  · cases method <;> simp [stageRateQ]

private theorem flat_active (method : Method) (row : Fin 17)
    (active : (flatCell method).ActiveRow row) :
    row = poloidalRow 0 ∨ row = poloidalRow 1 ∨ row = transverseRow 0 ∨ row = heightRow := by
  rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · have hi : i.val < 2 := by
      change Reconstruction.active 2 1 (poloidalRow i) = 1 at active
      simp [Reconstruction.active, poloidalRow, i.isLt] at active
      omega
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> simp
  · have hi : i = 0 := by
      have high : ¬ 8 + i.val < 8 := by omega
      have low : 8 + i.val < 16 := by omega
      change Reconstruction.active 2 1 (transverseRow i) = 1 at active
      simpa [Reconstruction.active, transverseRow, high, low] using active
    simp [hi]
  · simp

private theorem transverse_entries :
    transverseMassQ unitParameters (responseBand.frequency 0) 0 0 = 1 / 3 ∧
      transverseStrainQ unitParameters (responseBand.frequency 0) 0 0 = 4 / 3 := by
  have shape : (transversePotential 0).polynomial.derivative = (X : Polynomial ℚ) :=
    Projection.Controls.shape_transverse_zero
  have square : (X : Polynomial ℚ) ^ 2 = monomial 2 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  have unitMoment : FreeSurfacePolynomial.moment (1 : Polynomial ℚ) = 1 := by
    simpa only [map_one] using moment_C (1 : ℚ)
  constructor <;>
    norm_num [transverseMassQ, transverseStrainQ, unitParameters, shape, RationalParameters.lambda,
      catalogue_words, ← sq, square, moment_monomial, unitMoment,
      FreeSurfacePolynomial.moment_add]

private theorem flat_force (method : Method) (stage : Fin 2) (m : Fin 3) (row : Fin 17)
    (ph : Fin 2) (active : (flatCell method).ActiveRow row) :
    forceQ unitParameters (responseBand.frequency m) ((flatCell method).load m stage) row ph =
    if row = transverseRow 0 ∧ m = 0 ∧ ph = 0 then
      (traction method).eval (stageNode method stage)
    else 0 := by
  by_cases hm : m = 0
  · subst m
    rcases flat_active method row active with rfl | rfl | rfl | rfl
    all_goals simp only [forceQ, rowKind_poloidal, rowKind_transverse, rowKind_height]
    all_goals cases method <;> fin_cases stage <;> fin_cases ph <;>
      norm_num [WindCell.load, flatCell, shearLoad, TractionQ.affine,
        poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ, transverseQ, waveQ,
        catalogue_words, unitParameters, poloidalRow, transverseRow, heightRow,
        poloidalTop, poloidalSlope, transverseTop, traction, stageNode] <;> decide
  · rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    all_goals cases method <;>
      simp [forceQ, WindCell.load, flatCell, shearLoad, TractionQ.affine, hm,
        poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ, transverseQ]

/-- All active rows, including the uncoupled poloidal and height rows, solve
the actual original wind stage equations for these flat controls. -/
theorem flat_fits (method : Method) :
    (flatCell method).Fits (flatOld method) (flatStages method) := by
  intro m stage row ph stageActive rowActive
  have coeff : activeQ flatOrder (transverseRow 0) = 1 := by
    simp [activeQ, flatOrder]
  change (∑ j : Fin 17, activeQ flatOrder j *
      (massQ unitParameters (responseBand.frequency m) j row *
        (stageRate method (flatCell method).duration (flatOld method) (flatStages method) stage).coordinate m j ph +
      spatialQ unitParameters (responseBand.frequency m) j row *
        (flatStages method stage).coordinate m j ph)) -
      forceQ unitParameters (responseBand.frequency m) ((flatCell method).load m stage) row ph = 0
  rw [Finset.sum_eq_single (transverseRow 0), flat_force method stage m row ph rowActive,
    coeff, one_mul, stageRate_coordinate_flat, flatStages, flatState_coordinate]
  · by_cases phase : m = 0 ∧ ph = 0
    · obtain ⟨rfl, rfl⟩ := phase
      rcases flat_active method row rowActive with rfl | rfl | rfl | rfl
      · simp [massQ, spatialQ, show poloidalRow 0 ≠ transverseRow 0 by decide]
      · simp [massQ, spatialQ, show poloidalRow 1 ≠ transverseRow 0 by decide]
      · rw [massQ, spatialQ]
        simp only [rowKind_transverse, transverse_entries.1, transverse_entries.2, true_and, if_true]
        cases method with
        | BackwardEuler =>
          have first : stage = 0 := by
            change stage.val < 1 at stageActive
            exact Fin.ext (by change stage.val = 0; omega)
          subst stage
          norm_num [amplitude, traction, stageNode, stageRateQ, flatCell]
        | RadauIIA =>
          fin_cases stage <;> norm_num [amplitude, traction, stageNode, stageRateQ, flatCell]
      · simp [massQ, spatialQ, show heightRow ≠ transverseRow 0 by decide]
    · simp [phase]
  · intro j _ different
    simp [stageRate_coordinate_flat, flatStages, flatState_coordinate, different]
  · simp

theorem flat_physical_stage_rows (method : Method) (m : Fin 3) (stage : Fin 2)
    (row : Fin 17) (ph : Fin 2)
    (stageActive : stage.val < stageCount (flatCell method).method)
    (rowActive : (flatCell method).ActiveRow row) :
    (flatCell method).physicalStageRow (flatOld method).coefficients
      (fun j => (flatStages method j).coefficients) m stage row ph = 0 :=
  (flatCell method).fitted_physical_rows _ _ (flat_fits method) m stage row ph stageActive rowActive

/-- A shared normalization gives the actual Cartesian flat-lid power for the
unit transverse cosine, with velocity and shear using the same unit-mean basis. -/
def xCosine (p : Parameters) (a : ℝ) : Horizontal → ℝ :=
  physicalHeight p (fun m => WithLp.toLp 2 ![if m = 0 then a else 0, 0])

theorem xCosine_power (p : Parameters) (a b : ℝ) :
    normalizedMean p (fun x => xCosine p a x * xCosine p b x) = a * b := by
  rw [xCosine, xCosine, Projection.physicalHeight_mean_pair]
  simp [Fin.sum_univ_two]

def flatRate (a : ℝ) : Projection.RealRate :=
  fun s m ph i => if s = .transverse ∧ m = 0 ∧ ph = 0 ∧ i = 0 then a else 0

theorem flatRate_original (a : ℚ) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8) :
    flatRate (a : ℝ) s m ph i = ((flatState a).velocity s m ph i : ℝ) := by
  change (if s = .transverse ∧ m = 0 ∧ ph = 0 ∧ i = 0 then (a : ℝ) else 0) =
    ((if s = .transverse ∧ m = 0 ∧ ph = 0 ∧ i = 0 then a else 0 : ℚ) : ℝ)
  split_ifs <;> simp

def flatVelocity (a : ℝ) : Transport.SlabVelocity :=
  Projection.activeVelocity unitParameters.parameters flatOrder (flatRate a)

def flatApplied (b : ℝ) (x : Horizontal) (i : Fin 3) : ℝ :=
  if i = 1 then xCosine unitParameters.parameters b x else 0

theorem flatVelocity_lid (a : ℝ) (x : Horizontal) (i : Fin 3) :
    flatVelocity a 0 x i = flatApplied a x i := by
  let p := unitParameters.parameters
  let b : DepthPolynomials := fun m ph => if m = 0 ∧ ph = 0 then C a * X else 0
  have poloidal : Projection.realActiveProfile flatOrder (flatRate a) .poloidal = 0 := by
    funext m ph
    simp [Projection.realActiveProfile, flatRate]
  have transverse : Projection.realActiveProfile flatOrder (flatRate a) .transverse = b := by
    have shape : FreeSurfaceResponseDetail.shape .transverse 0 = (X : Polynomial ℝ) := by
      simp [← Stretching.shapeQ_map, Projection.Controls.shape_transverse_zero, realPolynomial]
    funext m ph
    rw [Projection.realActiveProfile, Finset.sum_eq_single (0 : Fin 8)]
    · by_cases h : m = 0 ∧ ph = 0 <;> simp [flatOrder, flatRate, b, shape, h]
    · intro j _ hj
      simp [flatRate, hj]
    · simp
  have chart : depthCoordinate p 0 = 1 := by
    norm_num [p, depthCoordinate, unitParameters, RationalParameters.parameters]
  have components (m : Fin 3) (i : Fin 3) :
      Stretching.modalVelocity p (responseBand.frequency m) (evaluateDepth 0 m 1)
        (evaluateDepth (differentiateDepth 0) m 1) (evaluateDepth b m 1) i =
      if i = 1 then WithLp.toLp 2 ![if m = 0 then a else 0, 0] else 0 := by
    have axes : ∀ j : Fin 3, j = Fin.last 2 ∨ j = (0 : Fin 2).castSucc ∨ j = (1 : Fin 2).castSucc :=
      by decide
    rcases axes i with rfl | rfl | rfl
    all_goals
      simp only [Stretching.modalVelocity, Fin.lastCases_last, Fin.lastCases_castSucc]
      apply PiLp.ext
      intro ph
      fin_cases m <;> fin_cases ph <;>
        norm_num [horizontalCoefficient, perpendicular, evaluateDepth, differentiateDepth, b,
          phaseTurn_apply, p, wave, unitParameters, RationalParameters.parameters, catalogue_words,
          Fin.reduceFinMk, Matrix.cons_val_two, show (Fin.last 2 : Fin 3) = 2 from rfl,
          show (2 : Fin 3) ≠ 1 by decide]
  change Projection.activeVelocity p flatOrder (flatRate a) 0 x i = _
  rw [Projection.activeVelocity, poloidal, transverse, Transport.physicalVelocity_eq_height, chart]
  simp only [components, flatApplied]
  by_cases vertical : i = 1
  · simp [vertical, xCosine, p]
  · simp [vertical, physicalHeight, bandHeight, height_apply]

/-- The time variable is the original normalized coordinate. Multiplication
by the original duration converts the integral to work in physical seconds. -/
def fullWork (method : Method) : ℝ :=
  ((flatCell method).duration : ℝ) * ∫ θ in (0 : ℝ)..1,
    normalizedMean unitParameters.parameters (fun x =>
      xCosine unitParameters.parameters (Projection.evalQ θ (amplitude method)) x *
      xCosine unitParameters.parameters (Projection.evalQ θ (traction method)) x)

theorem fullWork_eq_physical_lid (method : Method) :
    fullWork method = ((flatCell method).duration : ℝ) * ∫ θ in (0 : ℝ)..1,
      normalizedMean unitParameters.parameters (fun x =>
        ∑ i, flatVelocity (Projection.evalQ θ (amplitude method)) 0 x i *
          flatApplied (Projection.evalQ θ (traction method)) x i) := by
  simp only [fullWork, flatVelocity_lid]
  have density (a b : ℝ) (x : Horizontal) :
      (∑ i, flatApplied a x i * flatApplied b x i) =
      xCosine unitParameters.parameters a x * xCosine unitParameters.parameters b x := by
    simp [flatApplied]
  simp_rw [density]

def terminalPower (method : Method) : ℝ :=
  normalizedMean unitParameters.parameters (fun x =>
    xCosine unitParameters.parameters (Projection.evalQ 1 (amplitude method)) x *
    xCosine unitParameters.parameters (Projection.evalQ 1 (traction method)) x)

def radauStageWork : ℝ :=
  ((flatCell .RadauIIA).duration : ℝ) *
    ((3 / 4) * normalizedMean unitParameters.parameters (fun x =>
      xCosine unitParameters.parameters (Projection.evalQ (1 / 3) (amplitude .RadauIIA)) x *
      xCosine unitParameters.parameters (Projection.evalQ (1 / 3) (traction .RadauIIA)) x) +
      (1 / 4) * terminalPower .RadauIIA)

private theorem work_eq_moment (method : Method) :
    fullWork method = (((flatCell method).duration *
      FreeSurfacePolynomial.moment (amplitude method * traction method) : ℚ) : ℝ) := by
  simp only [fullWork, xCosine_power, Rat.cast_mul, Projection.evalQ, ← map_mul]
  rw [← FreeSurfacePolynomial.integral_eval]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp [Stretching.CellPolynomial.timeValueRingHom, Polynomial.eval_map]

theorem backward_euler_terminal_sign_counterexample :
    (flatCell .BackwardEuler).Fits (flatOld .BackwardEuler) (flatStages .BackwardEuler) ∧
      terminalPower .BackwardEuler = 12 ∧ fullWork .BackwardEuler = -12 := by
  refine ⟨flat_fits _, ?_, ?_⟩
  · norm_num [terminalPower, xCosine_power, Projection.evalQ, Stretching.CellPolynomial.timeValueRingHom,
      amplitude, traction]
  · rw [work_eq_moment]
    have poly : amplitude .BackwardEuler * traction .BackwardEuler =
        C (-36) + monomial 1 (48 : ℚ) := by
      simp only [amplitude, traction, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one,
        map_neg, Polynomial.C_ofNat]
      ring
    norm_num [poly, flatCell, FreeSurfacePolynomial.moment_add, moment_monomial, moment_C, moment_neg]

theorem radau_terminal_sign_and_stage_quadrature_counterexample :
    (flatCell .RadauIIA).Fits (flatOld .RadauIIA) (flatStages .RadauIIA) ∧
      terminalPower .RadauIIA = 12 ∧ fullWork .RadauIIA = -(1065 / 8) ∧ radauStageWork = -(483 / 4) := by
  have terminal : terminalPower .RadauIIA = 12 := by
    norm_num [terminalPower, xCosine_power, Projection.evalQ, Stretching.CellPolynomial.timeValueRingHom,
      amplitude, traction]
  refine ⟨flat_fits _, terminal, ?_, ?_⟩
  · rw [work_eq_moment]
    have poly : amplitude .RadauIIA * traction .RadauIIA =
        C (-7800) + monomial 1 21960 - monomial 2 21276 + monomial 3 (7128 : ℚ) := by
      simp only [amplitude, traction, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one,
        map_neg, Polynomial.C_ofNat]
      ring
    norm_num [poly, flatCell, FreeSurfacePolynomial.moment_add, moment_sub, moment_monomial, moment_C, moment_neg]
  · norm_num [radauStageWork, terminal, xCosine_power, Projection.evalQ, Stretching.CellPolynomial.timeValueRingHom,
      amplitude, traction, flatCell]

def freeDecayCell : WindCell := { (flatCell .RadauIIA).zeroLoad with duration := 1 }

def freeDecayStages : Stages := fun stage => flatState (if stage = 0 then 7 / 19 else -1 / 19)

theorem freeDecay_fits : freeDecayCell.Fits (flatState 1) freeDecayStages := by
  intro m stage row ph _ activeRow
  have selected : activeQ flatOrder (transverseRow 0) = 1 := by simp [activeQ, flatOrder]
  have force : forceQ unitParameters (responseBand.frequency m) TractionQ.zero row ph = 0 := by
    rcases row_cases row with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
      simp [forceQ, TractionQ.zero, poloidalForceQ, transverseForceQ, turnedLongitudinalQ,
        longitudinalQ, transverseQ]
  have noLoad : freeDecayCell.load m stage = TractionQ.zero :=
    (flatCell .RadauIIA).zeroLoad_load m stage
  rw [noLoad]
  change (∑ j : Fin 17, activeQ flatOrder j *
    (massQ unitParameters (responseBand.frequency m) j row *
      (stageRate .RadauIIA 1 (flatState 1) freeDecayStages stage).coordinate m j ph +
    spatialQ unitParameters (responseBand.frequency m) j row * (freeDecayStages stage).coordinate m j ph)) -
    forceQ unitParameters (responseBand.frequency m) TractionQ.zero row ph = 0
  rw [force, sub_zero, Finset.sum_eq_single (transverseRow 0), selected, one_mul]
  · simp only [stageRate_coordinate, freeDecayStages, flatState_coordinate, true_and]
    by_cases phase : m = 0 ∧ ph = 0
    · obtain ⟨rfl, rfl⟩ := phase
      rcases flat_active .RadauIIA row activeRow with rfl | rfl | rfl | rfl
      · simp [massQ, spatialQ]
      · simp [massQ, spatialQ]
      · rw [massQ, spatialQ]
        simp only [rowKind_transverse, transverse_entries.1, transverse_entries.2]
        fin_cases stage <;> norm_num [stageRateQ]
      · simp [massQ, spatialQ]
    · simp [phase, stageRateQ]
  · intro j _ different
    simp [stageRate_coordinate, freeDecayStages, flatState_coordinate, different, stageRateQ]
  · simp

def freeDecayEnergy (θ : ℝ) : ℝ :=
  (transverseMassQ unitParameters (responseBand.frequency 0) 0 0 : ℝ) *
    (Navier.FreeSurfaceResponse.Temporal.quadratic 1 (7 / 19) (-1 / 19) θ) ^ 2 / 2

/-- The actual transverse mass and viscous rows have zero residual and the
endpoint is contractive. The quadratic interpolant can regain energy inside
that very cell. -/
theorem radau_dense_energy_nonmonotone :
    freeDecayCell.Fits (flatState 1) freeDecayStages ∧
      freeDecayEnergy (2 / 3) < freeDecayEnergy 1 ∧ freeDecayEnergy 1 < freeDecayEnergy 0 := by
  refine ⟨freeDecay_fits, ?_, ?_⟩ <;>
    norm_num [freeDecayEnergy, transverse_entries.1, Navier.FreeSurfaceResponse.Temporal.quadratic]

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Controls
