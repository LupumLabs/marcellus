import Lean.Util.CollectAxioms
import Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions

/-! Exact owned body, public boundary, safety and axiom census. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationAudit
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

run_cmd do
  let env ← getEnv
  let modules := ["Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions"]
  let expected := ["Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.frequency","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.detector","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.gain","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.row","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.gain_pos","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.detector_moment","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.row_norm","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.field","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_denotes","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_formula","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_difference","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_difference_bound","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.rawPhase","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.raw_field","Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.raw_observation","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.boxDensity","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.exposure","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.boxExposure","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.coveredBoxExposure","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.box_mass","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.box_exposure_eq","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.zero_start_box_exposure","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_box_exposure_eq","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_constant","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.observation_continuousOn","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_difference_bound","Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.box_difference_bound","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.envelope","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.average","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.envelope_continuous","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.integral_shift_five_halves","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.envelope_integral","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.box_polynomial_error_bound","Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.reference_candidate_box_bound","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.same_centered_detector","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.sine_phases_are_null","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.opposite_raw_cosines_cancel","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.both_raw_cosines_reinforce","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.pure_sine_shutter_null","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.half_coverage_keeps_original_mass","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.full_constant_box","Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.initial_mismatches_remain"]
  let owned := env.constants.toList.filterMap fun (declName, constInfo) => do
    let index ← env.getModuleIdxFor? declName
    if modules.contains env.header.moduleNames[index.toNat]!.toString then some (declName, constInfo) else none
  for moduleName in modules do
    unless owned.any (fun (declName, _) => match env.getModuleIdxFor? declName with
      | some index => env.header.moduleNames[index.toNat]!.toString == moduleName
      | none => false) do throwError "observation module absent: {moduleName}"
  let publicNames := owned.filterMap fun (declName, _) =>
    if !declName.isInternal && modules.contains declName.getPrefix.toString then some declName.toString else none
  unless publicNames.length == expected.length && expected.all publicNames.contains do
    throwError "observation public inventory changed: {publicNames}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut rows : Array Json := #[]
  for (declName, constInfo) in owned do
    if constInfo.isUnsafe || constInfo.isPartial then throwError "unsafe or partial owned declaration: {declName}"
    match constInfo with
    | .axiomInfo _ => throwError "new owned axiom: {declName}"
    | _ => pure ()
    unless (constInfo.value? (allowOpaque := true)).isSome do throwError "owned body unavailable: {declName}"
    let axioms ← Lean.collectAxioms declName
    for axiomName in axioms do
      unless allowed.contains axiomName do throwError "unapproved axiom {axiomName} from {declName}"
    let statement ← liftTermElabM <| withOptions (fun options =>
      ((options.setBool `pp.fullNames true).setBool `pp.universes true).setBool `pp.proofs false)
      (Meta.ppExpr constInfo.type)
    rows := rows.push (Json.mkObj [
      ("name", toJson declName.toString), ("statement", toJson statement.pretty),
      ("is_unsafe", toJson constInfo.isUnsafe), ("is_partial", toJson constInfo.isPartial),
      ("body_available", toJson true), ("axioms", toJson (axioms.toList.map Name.toString))])
  let mut imports : Array Json := #[]
  for moduleName in env.header.moduleNames do
    if moduleName.toString.startsWith "Navier." then
      let file ← liftIO (Lean.findOLean moduleName)
      imports := imports.push (Json.mkObj [
        ("module", toJson moduleName.toString), ("lookup", toJson file.toString)])
  let report := Json.mkObj [
    ("status", toJson "pass"), ("scope", toJson "four new two-mode observation modules only"),
    ("modules", toJson modules), ("owned_count", toJson owned.length),
    ("public_names", toJson publicNames), ("owned", Json.arr rows),
    ("allowed_axioms", toJson (allowed.map Name.toString)), ("navier_imports", Json.arr imports)]
  if let some destination ← liftIO (IO.getEnv "NAVIER_SURFACE_ACTIVE_OBSERVATION_AUDIT") then
    let file := System.FilePath.mk destination
    unless file.isAbsolute do throwError "observation audit path must be absolute"
    if ← liftIO file.pathExists then throwError "observation audit path already exists"
    liftIO (IO.FS.writeFile file (report.pretty ++ "\n"))

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.detector_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.detector_moment

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.raw_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.raw_observation

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_difference_bound

/-- info: 'Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.reference_candidate_box_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.reference_candidate_box_bound

end Navier.Semantics.FreeSurfaceSurfaceActiveObservationAudit

namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeKineticRegressions
open FreeSurfaceHorizontalRealization FreeSurfaceFiniteFootprint
open scoped BigOperators RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

example : Rectangle :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.detector

example : ∀ (_i : Fin 2), moment detector (frequency _i).wavevector = row :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.detector_moment

example : ∀ (_a : Fin 2 → PhaseVector) (_x : Horizontal), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.field

example : ∀ (_i : Fin 2), Frequency :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.frequency

example : ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.gain

example : 0 < gain :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.gain_pos

example : ∀ (_a : Fin 2 → PhaseVector), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation

example : ∀ (_a : Fin 2 → PhaseVector), observation _a = heightFunctional detector (frequency 0).wavevector (_a 0) +
      heightFunctional detector (frequency 1).wavevector (_a 1) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_denotes

example : ∀ (_a _b : Fin 2 → PhaseVector), observation _a - observation _b = gain * ((_a 0 0 - _b 0 0) + (_a 1 0 - _b 1 0)) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_difference

example : ∀ (_a _b : Fin 2 → PhaseVector), |observation _a - observation _b| ≤ gain * (‖_a 0 - _b 0‖ + ‖_a 1 - _b 1‖) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_difference_bound

example : ∀ (_a : Fin 2 → PhaseVector), observation _a = gain * (_a 0 0 + _a 1 0) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.observation_formula

example : ∀ (_c : ℝ), PhaseVector :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.rawPhase

example : ∀ (_H _J : ℝ) (_x : Horizontal), field ![rawPhase _H, rawPhase _J] _x = _H * Real.cos (_x 0) + _J * Real.cos (2 * _x 1) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.raw_field

example : ∀ (_H _J : ℝ), detector.mean (fun _x => _H * Real.cos (_x 0) + _J * Real.cos (2 * _x 1)) =
      (2 * Real.sqrt 2 / Real.pi) * (_H + _J) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.raw_observation

example : PhaseVector :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.row

example : ‖row‖ = gain :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial.row_norm

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationSpatial

namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter

open Set MeasureTheory FreeSurfaceCellCertificate
open FreeSurfaceSurfaceActiveObservationSpatial
open FreeSurfaceSourceHeightExposure (originalMass)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

example : ℝ → ℝ → ℝ → ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.boxDensity

example : ∀ (_s _T : ℝ) (_a : ℝ → Fin 2 → PhaseVector), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.boxExposure

example : ∀ {_s _T : ℝ} (_positive : _s < _T) (_a _b : ℝ → Fin 2 → PhaseVector)
    (_continuousA : ∀ _i, ContinuousOn (fun _t => _a _t _i) (Icc _s _T))
    (_continuousB : ∀ _i, ContinuousOn (fun _t => _b _t _i) (Icc _s _T))
    (_e : Fin 2 → ℝ → ℝ) (_continuousE : ∀ _i, ContinuousOn (_e _i) (Icc _s _T))
    (_error : ∀ _i, ∀ _t ∈ Icc _s _T, ‖_a _t _i - _b _t _i‖ ≤ _e _i _t), |boxExposure _s _T _a - boxExposure _s _T _b| ≤ gain / (_T - _s) * ∫ _t in _s.._T, _e 0 _t + _e 1 _t :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.box_difference_bound

example : ∀ {_s _T : ℝ} (_ordered : _s ≤ _T) (_a : ℝ → Fin 2 → PhaseVector), boxExposure _s _T _a = (_T - _s)⁻¹ * ∫ t in _s.._T, observation (_a t) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.box_exposure_eq

example : ∀ {_s _T : ℝ} (_ordered : _s ≤ _T), originalMass (boxDensity _s _T) = _T - _s :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.box_mass

example : ∀ (_s _T _u _v : ℝ) (_a : ℝ → Fin 2 → PhaseVector), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.coveredBoxExposure

example : ∀ {_s _T _u _v : ℝ} (_original : _s ≤ _T) (_retained : _u ≤ _v)
    (_a : ℝ → Fin 2 → PhaseVector), coveredBoxExposure _s _T _u _v _a = (_T - _s)⁻¹ * ∫ t in _u.._v, observation (_a t) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_box_exposure_eq

example : ∀ {_s _T _u _v : ℝ} (_original : _s ≤ _T) (_retained : _u ≤ _v)
    (_a : Fin 2 → PhaseVector), coveredBoxExposure _s _T _u _v (fun _ => _a) = (_v - _u) / (_T - _s) * observation _a :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_constant

example : ∀ {_s _T _u _v : ℝ} (_positive : _s < _T) (_retained : _u ≤ _v)
    (_inside : Icc _u _v ⊆ Icc _s _T) (_a _b : ℝ → Fin 2 → PhaseVector)
    (_continuousA : ∀ _i, ContinuousOn (fun _t => _a _t _i) (Icc _s _T))
    (_continuousB : ∀ _i, ContinuousOn (fun _t => _b _t _i) (Icc _s _T))
    (_e : Fin 2 → ℝ → ℝ) (_continuousE : ∀ _i, ContinuousOn (_e _i) (Icc _s _T))
    (_error : ∀ _i, ∀ _t ∈ Icc _s _T, ‖_a _t _i - _b _t _i‖ ≤ _e _i _t), |coveredBoxExposure _s _T _u _v _a - coveredBoxExposure _s _T _u _v _b| ≤
      gain / (_T - _s) * ∫ _t in _u.._v, _e 0 _t + _e 1 _t :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.covered_difference_bound

example : ∀ (_shutter _observed : ℝ → ℝ) (_a : ℝ → Fin 2 → PhaseVector), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.exposure

example : ∀ {_s _T : ℝ} (_a : ℝ → Fin 2 → PhaseVector)
    (_continuous : ∀ _i, ContinuousOn (fun _t => _a _t _i) (Icc _s _T)), ContinuousOn (fun _t => observation (_a _t)) (Icc _s _T) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.observation_continuousOn

example : ∀ {_T : ℝ} (_positive : 0 < _T) (_a : ℝ → Fin 2 → PhaseVector), boxExposure 0 _T _a = _T⁻¹ * ∫ t in (0 : ℝ).._T, observation (_a t) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter.zero_start_box_exposure

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationShutter

namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily FreeSurfaceModeStateSpace
open FreeSurfaceModeKineticStability FreeSurfaceModeKineticCandidate FreeSurfaceModeKineticHeight FreeSurfaceModeTraction
open FreeSurfaceSurfaceActiveObservationSpatial FreeSurfaceSurfaceActiveObservationShutter
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open FreeSurfaceModeWeakEnergy (HasWeakTimeDerivative)
open FreeSurfaceModeWeakSolution (evolutionRhs)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

example : ∀ (_H0 _cH _E0 _delta _A _B _duration : ℝ), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.average

example : ∀ {_a _b : ℝ} (_ordered : _a < _b)
    (_reference _candidate : ℝ → Fin 2 → PhaseVector)
    (_continuousReference : ∀ _i, ContinuousOn (fun _t => _reference _t _i) (Icc _a _b))
    (_continuousCandidate : ∀ _i, ContinuousOn (fun _t => _candidate _t _i) (Icc _a _b))
    (_H0 _cH _E0 _delta _A _B : Fin 2 → ℝ)
    (_error : ∀ _i, ∀ _t ∈ Icc _a _b, ‖_reference _t _i - _candidate _t _i‖ ≤
      envelope (_H0 _i) (_cH _i) (_E0 _i) (_delta _i) (_A _i) (_B _i) _a _b _t), |boxExposure _a _b _reference - boxExposure _a _b _candidate| ≤
      gain * (average (_H0 0) (_cH 0) (_E0 0) (_delta 0) (_A 0) (_B 0) (_b - _a) +
        average (_H0 1) (_cH 1) (_E0 1) (_delta 1) (_A 1) (_B 1) (_b - _a)) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.box_polynomial_error_bound

example : ∀ (_H0 _cH _E0 _delta _A _B _a _b _t : ℝ), ℝ :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.envelope

example : ∀ (_H0 _cH _E0 _delta _A _B _a _b : ℝ), Continuous (envelope _H0 _cH _E0 _delta _A _B _a _b) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.envelope_continuous

example : ∀ {_a _b : ℝ} (_ordered : _a ≤ _b) (_H0 _cH _E0 _delta _A _B : ℝ), (∫ t in _a.._b, envelope _H0 _cH _E0 _delta _A _B _a _b t) =
      (_b - _a) * average _H0 _cH _E0 _delta _A _B (_b - _a) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.envelope_integral

example : ∀ {_a _b : ℝ} (_ordered : _a ≤ _b), (∫ t in _a.._b, (t - _a) ^ 2 * Real.sqrt (t - _a)) =
      (2 / 7 : ℝ) * (_b - _a) ^ 3 * Real.sqrt (_b - _a) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.integral_shift_five_halves

example : ∀ (_p : Point) {_a _b : ℝ} (_ordered : _a < _b)
    (_u : (_i : Fin 2) → ℝ → W _p (frequency _i))
    (_h : (_i : Fin 2) → ℝ → H _p (frequency _i))
    (_r : (_i : Fin 2) → ℝ → StrongDual ℝ (V _p (frequency _i)))
    (_U : (_i : Fin 2) → ℝ → X _p (frequency _i))
    (_C _dC : (_i : Fin 2) → ℝ → W _p (frequency _i))
    (_hu : ∀ _i, MemLp (_u _i) 2 (timeMeasure _a _b))
    (_hh : ∀ _i, MemLp (_h _i) 2 (timeMeasure _a _b))
    (_hr : ∀ _i, MemLp (_r _i) 2 (timeMeasure _a _b))
    (_weak : ∀ _i, HasWeakTimeDerivative _p (frequency _i) _a _b (_u _i)
      (evolutionRhs _p (frequency _i) (mixedLoad _p (frequency _i) (_h _i) (_r _i)) (_u _i)))
    (_continuousU : ∀ _i, ContinuousOn (_U _i) (Icc _a _b))
    (_aeU : ∀ _i, _U _i =ᵐ[timeMeasure _a _b] fun _t => stateInclusion _p (frequency _i) (_u _i _t))
    (_derivative : ∀ _i _t, HasDerivAt (_C _i) (_dC _i _t) _t)
    (_continuousDC : ∀ _i, Continuous (_dC _i))
    (_kinematic : ∀ _i _t, formPhysicalHeight _p (frequency _i) (_dC _i _t) =
      normalVelocityTrace _p (frequency _i) (formVelocity _p (frequency _i) (_C _i _t)))
    (_delta _A _B : Fin 2 → ℝ)
    (_positiveDelta : ∀ _i, 0 ≤ _delta _i) (_positiveA : ∀ _i, 0 ≤ _A _i) (_positiveB : ∀ _i, 0 ≤ _B _i)
    (_boundH : ∀ _i _x, _x ∈ Icc _a _b → ‖kineticResidual _p (frequency _i) (_h _i) (_dC _i) _x‖ ≤ _delta _i)
    (_boundR : ∀ _i _x, _x ∈ Icc _a _b →
      ‖formResidual _p (frequency _i) (_r _i) (_C _i) _x‖ ≤ _A _i * (_x - _a) + _B _i * (_x - _a) ^ 2), |boxExposure _a _b (fun _t _i => physicalHeight _p (frequency _i) (_U _i _t)) -
      boxExposure _a _b (fun _t _i => formPhysicalHeight _p (frequency _i) (_C _i _t))| ≤
        gain * ∑ _i : Fin 2,
          average ‖physicalHeight _p (frequency _i) (_U _i _a) - formPhysicalHeight _p (frequency _i) (_C _i _a)‖
            (Real.sqrt (waveNumber (frequency _i) / _p.1.density))
            ‖_U _i _a - stateInclusion _p (frequency _i) (_C _i _a)‖ (_delta _i) (_A _i) (_B _i) (_b - _a) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope.reference_candidate_box_bound

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationEnvelope

namespace Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions

open Set MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceModeFamilyRegressions FreeSurfaceModeKineticRegressions
open FreeSurfaceFiniteFootprint
open FreeSurfaceSurfaceActiveObservationSpatial FreeSurfaceSurfaceActiveObservationShutter
open FreeSurfaceSurfaceActiveObservationEnvelope
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

example : ∀ {_H _J : ℝ} (_positiveH : 0 < _H) (_positiveJ : 0 < _J), 0 < detector.mean (fun _x => _H * Real.cos (_x 0) + _J * Real.cos (2 * _x 1)) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.both_raw_cosines_reinforce

example : ∀ {_a _b : ℝ} (_positive : _a < _b) (_z : Fin 2 → PhaseVector), boxExposure _a _b (fun _ => _z) = observation _z :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.full_constant_box

example : coveredBoxExposure 0 2 0 1 (fun _ => ![WithLp.toLp 2 ![1, 0], 0]) = gain / 2 :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.half_coverage_keeps_original_mass

example : ∀ (_H0 _cH _E0 _delta _duration : ℝ), average _H0 _cH _E0 _delta 0 0 _duration =
      _H0 + _cH * (_E0 * _duration / 2 + _delta * _duration ^ 2 / 6) :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.initial_mismatches_remain

example : ∀ (_c : ℝ), observation ![rawPhase _c, rawPhase (-_c)] = 0 :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.opposite_raw_cosines_cancel

example : ∀ {_a _b : ℝ} (_ordered : _a ≤ _b) (_u _v : ℝ → ℝ), boxExposure _a _b (fun _t => ![WithLp.toLp 2 ![0, _u _t], WithLp.toLp 2 ![0, _v _t]]) = 0 :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.pure_sine_shutter_null

example : moment detector unitX.wavevector = row ∧ moment detector doubleY.wavevector = row :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.same_centered_detector

example : ∀ (_u _v : ℝ), observation ![WithLp.toLp 2 ![0, _u], WithLp.toLp 2 ![0, _v]] = 0 :=
  @Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions.sine_phases_are_null

end
end Navier.Semantics.FreeSurfaceSurfaceActiveObservationRegressions
