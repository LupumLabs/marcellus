import Max.Whitney.WhitneyAnnulusReplayTables

/-! The public extracted admission and application paths on the assembled annulus. -/

namespace Max.WhitneyAnnulusReplay

open Aeneas Aeneas.Std Result Matrix
open scoped Max.WhitneyAnnulusEval
open MaxWhitneyAnnulusSource.whitney_remesh
open Max.WhitneyAnnulusPrimitives (successfulReservations)
open WhitneyAnnulusFixture RemeshingWhitneyAnnulusPeriod RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyAnnulusUniqueness (ReturnLaws)
open WhitneyAnnulusReplayTables

set_option autoImplicit false

abbrev Verdict (α : Type) := Result (core.result.Result α annulus.PlanarTimeEdgeError)

def runLoop (step : annulus.PlanarVacuumStep) :
    Verdict (annulus.PlanarTimeEdgeResult annulus.PlanarLoopCirculation) := do
  let admitted ← remap.verify_loop_time_edge successfulReservations fullRadius literalBudget literalWrite
  match admitted with
  | .Err error => ok (.Err error)
  | .Ok edge => annulus.VerifiedPlanarLoopTimeEdge.apply successfulReservations edge step

def runHarmonic (step : annulus.PlanarVacuumStep) :
    Verdict (annulus.PlanarTimeEdgeResult annulus.PlanarHarmonicAmplitude) := do
  let admitted ← remap.verify_harmonic_time_edge successfulReservations fullRadius amplitudeBudget
    amplitudeWrite representatives
  match admitted with
  | .Err error => ok (.Err error)
  | .Ok edge => annulus.VerifiedPlanarHarmonicTimeEdge.apply successfulReservations edge step

structure Readings where
  incoming : ℚ
  evolved : ℚ
  returned : ℚ

structure Outcome where
  electric : List ℚ
  magnetic : List ℚ
  readings : Readings

def observed (report : annulus.PlanarTimeEdgeResult PublicWord) : Outcome :=
  ⟨report.coarse.electric.val.map wordValue, report.coarse.magnetic.val.map wordValue,
    ⟨wordValue report.before, wordValue report.after_midpoint, wordValue report.after_coarsening⟩⟩

def successful (run : Verdict (annulus.PlanarTimeEdgeResult PublicWord)) : Option Outcome :=
  match run with
  | .ok (.Ok report) => some (observed report)
  | _ => none

private def expected (field : State 16 8) (readings : Readings) : Option Outcome :=
  some ⟨List.ofFn field.electric, List.ofFn field.magnetic, readings⟩

/-- The complete signed field decoded from a returned Rust report. -/
def CoarseBinding (report : annulus.PlanarTimeEdgeResult PublicWord) (state : State 16 8) : Prop :=
  report.coarse.electric.val.map wordValue = List.ofFn state.electric ∧
    report.coarse.magnetic.val.map wordValue = List.ofFn state.magnetic

/-- The source returned a report whose entire decoded field satisfies the physical laws. -/
def CertifiedReturn (run : Verdict (annulus.PlanarTimeEdgeResult PublicWord))
    (before after : State 18 9) (out : State 16 8) (readings : Readings) (budget : PublicWord) : Prop :=
  ∃ report, run = .ok (.Ok report) ∧ (observed report).readings = readings ∧
    CoarseBinding report out ∧
    ∀ state, CoarseBinding report state → ReturnLaws before after state (wordValue budget)

private theorem certify {run : Verdict (annulus.PlanarTimeEdgeResult PublicWord)}
    {before after : State 18 9} {out : State 16 8} {readings : Readings} {budget : PublicWord}
    (replay : successful run = expected out readings)
    (laws : ReturnLaws before after out (wordValue budget)) :
    CertifiedReturn run before after out readings budget := by
  cases run with
  | div => cases replay
  | fail _ => cases replay
  | ok native =>
    cases native with
    | Err _ => cases replay
    | Ok report =>
      have agrees : observed report = ⟨List.ofFn out.electric, List.ofFn out.magnetic, readings⟩ :=
        Option.some.inj replay
      have binds : CoarseBinding report out := ⟨congrArg Outcome.electric agrees, congrArg Outcome.magnetic agrees⟩
      refine ⟨report, rfl, congrArg Outcome.readings agrees, binds, ?_⟩
      intro state binding
      have electric := List.ofFn_injective (binding.1.symm.trans binds.1)
      have magnetic := List.ofFn_injective (binding.2.symm.trans binds.2)
      have eq : state = out := by cases state; cases out; congr
      rwa [eq]

def literalReadings (before after : State 18 9) : Readings :=
  ⟨(finePeriod *ᵥ before.electric) 0, (finePeriod *ᵥ after.electric) 0,
    (period *ᵥ (applyWriter rawDetailRow after).electric) 0⟩

def harmonicReadings (before after : State 18 9) : Readings :=
  ⟨(fineAmplitude *ᵥ before.electric) 0, (fineAmplitude *ᵥ after.electric) 0,
    (coarseAmplitude *ᵥ (applyWriter harmonicDetailRow after).electric) 0⟩

private def literalExpected (before after : State 18 9) : Option Outcome :=
  expected (applyWriter rawDetailRow after) (literalReadings before after)

private def harmonicExpected (before after : State 18 9) : Option Outcome :=
  expected (applyWriter harmonicDetailRow after) (harmonicReadings before after)

private theorem literal_laws {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    ReturnLaws before after (applyWriter rawDetailRow after) rawExcess := by
  obtain ⟨curl, flux, gauss⟩ := writer_observations rawDetailRow after
  exact ⟨vacuum_midpoint_energy step, curl, flux, gauss, writer_time_gauss rawDetailRow step,
    (vacuum_time_edge_gains step).1⟩

private theorem harmonic_laws {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    ReturnLaws before after (applyWriter harmonicDetailRow after) harmonicExcess := by
  obtain ⟨curl, flux, gauss⟩ := writer_observations harmonicDetailRow after
  exact ⟨vacuum_midpoint_energy step, curl, flux, gauss, writer_time_gauss harmonicDetailRow step,
    (vacuum_time_edge_gains step).2⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 1000000

private theorem seeded_literal_model : literalExpected seededBefore seededAfter =
    expected ⟨(44 / 53 : ℚ) • coarseHarmonic.col 0, 0⟩ ⟨1, 44 / 53, 44 / 53⟩ := by
  have incoming : (finePeriod *ᵥ seededBefore.electric) 0 = 1 := by
    change (finePeriod *ᵥ (inject *ᵥ coarseHarmonic.col 0)) 0 = 1
    rw [mulVec_mulVec, period_nested, Matrix.mul_assoc, detail_coordinates.1, Matrix.mul_one]
    decide +kernel
  have readout : literalReadings seededBefore seededAfter = ⟨1, 44 / 53, 44 / 53⟩ := by
    simp only [literalReadings, incoming, seeded_fine_readings.1, seeded_coarse_readings.1]
  simp only [literalExpected, expected, readout, seeded_coarse_fields.1, seeded_coarse_fields.2.2]

private theorem seeded_harmonic_model : harmonicExpected seededBefore seededAfter =
    expected ⟨coarseHarmonic.col 0, 0⟩ ⟨1, 1, 1⟩ := by
  have incoming : (fineAmplitude *ᵥ seededBefore.electric) 0 = 1 := by
    rw [← vacuum_midpoint_amplitude seeded_midpoint, seeded_fine_readings.2]
  have readout : harmonicReadings seededBefore seededAfter = ⟨1, 1, 1⟩ := by
    simp only [harmonicReadings, incoming, seeded_fine_readings.2, seeded_coarse_readings.2.2.2]
  simp only [harmonicExpected, expected, readout, seeded_coarse_fields.2.1, seeded_coarse_fields.2.2]

private def electricSeed (i : Fin 16) : ℚ := if i = 2 then 2 else 0
private def signedFlux : Fin 8 → ℚ := ![2, 0, 0, 0, 0, 0, 0, -2]

private theorem signed_electric_returns :
    (applyWriter rawDetailRow signedAfter).electric = electricSeed + (-18 / 53 : ℚ) • coarseHarmonic.col 0 ∧
    (applyWriter harmonicDetailRow signedAfter).electric = electricSeed := by
  have seeded (row : RemeshingWhitneyControls.Mat 1 2) :
      (applyWriter row seededAfter).electric = coarseHarmonic.col 0 + writer row *ᵥ fineWave := by
    change writer row *ᵥ (inject *ᵥ coarseHarmonic.col 0 + (1 : ℚ) • fineWave) = _
    rw [one_smul, mulVec_add, mulVec_mulVec, writer_reproduces, one_mulVec]
  have literalPulse : writer rawDetailRow *ᵥ fineWave = (-9 / 53 : ℚ) • coarseHarmonic.col 0 := by
    have pulse := (seeded rawDetailRow).symm.trans seeded_coarse_fields.1
    funext i
    have eq := congrFun pulse i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at eq ⊢
    linarith only [eq]
  have harmonicPulse : writer harmonicDetailRow *ᵥ fineWave = 0 :=
    add_eq_left.mp ((seeded harmonicDetailRow).symm.trans seeded_coarse_fields.2.1)
  have signed (row : RemeshingWhitneyControls.Mat 1 2) :
      (applyWriter row signedAfter).electric = electricSeed + (2 : ℚ) • (writer row *ᵥ fineWave) := by
    change writer row *ᵥ (inject *ᵥ electricSeed + (2 : ℚ) • fineWave) = _
    rw [mulVec_add, mulVec_mulVec, writer_reproduces, one_mulVec, mulVec_smul]
  rw [signed, signed, literalPulse, harmonicPulse, smul_zero, add_zero, smul_smul]
  norm_num

private theorem signed_literal_model : literalExpected signedBefore signedAfter =
    expected ⟨electricSeed + (-18 / 53 : ℚ) • coarseHarmonic.col 0, signedFlux⟩ ⟨0, -18 / 53, -18 / 53⟩ := by
  have incoming : (finePeriod *ᵥ signedBefore.electric) 0 = 0 := by
    change (finePeriod *ᵥ (inject *ᵥ electricSeed)) 0 = 0
    rw [mulVec_mulVec, period_nested, Matrix.mul_assoc, detail_coordinates.1, Matrix.mul_one]
    decide +kernel
  have evolved : (finePeriod *ᵥ signedAfter.electric) 0 = -18 / 53 := by
    have coarse := signed_coarse_readings.1
    change (period *ᵥ (rawWriter *ᵥ signedAfter.electric)) 0 = _ at coarse
    simpa only [mulVec_mulVec, raw_writer_period] using coarse
  have readout : literalReadings signedBefore signedAfter = ⟨0, -18 / 53, -18 / 53⟩ := by
    simp only [literalReadings, incoming, evolved, signed_coarse_readings.1]
  simp only [literalExpected, expected, readout, signed_electric_returns.1, (signed_coarse_fields rawDetailRow).2, signedFlux]

private theorem signed_harmonic_model : harmonicExpected signedBefore signedAfter =
    expected ⟨electricSeed, signedFlux⟩
      ⟨73230979 / 143444178, 73230979 / 143444178, 73230979 / 143444178⟩ := by
  have evolved : (fineAmplitude *ᵥ signedAfter.electric) 0 = 73230979 / 143444178 := by
    have coarse := signed_coarse_readings.2
    change (coarseAmplitude *ᵥ (harmonicWriter *ᵥ signedAfter.electric)) 0 = _ at coarse
    simpa only [mulVec_mulVec, harmonic_writer_amplitude] using coarse
  have incoming : (fineAmplitude *ᵥ signedBefore.electric) 0 = 73230979 / 143444178 := by
    rwa [← vacuum_midpoint_amplitude signed_midpoint]
  have readout : harmonicReadings signedBefore signedAfter =
      ⟨73230979 / 143444178, 73230979 / 143444178, 73230979 / 143444178⟩ := by
    simp only [harmonicReadings, incoming, evolved, signed_coarse_readings.2]
  simp only [harmonicExpected, expected, readout, signed_electric_returns.2,
    (signed_coarse_fields harmonicDetailRow).2, signedFlux]

theorem seeded_literal_replay :
    successful (runLoop seededStep) = literalExpected seededBefore seededAfter := by
  rw [runLoop, remap_eq, literal_eq, seeded_eq, admit_literal, seeded_literal_model]
  simp only [bind_tc_ok, annulus.VerifiedPlanarLoopTimeEdge.apply, annulus.TimeEdge.apply,
    show vacuum.verify successfulReservations literalEdge.writer.geometry seededWords = .ok (.Ok ()) from verify_seeded]
  conv_lhs => cbv
  conv_rhs => cbv
  rfl'

theorem seeded_harmonic_replay :
    successful (runHarmonic seededStep) = harmonicExpected seededBefore seededAfter := by
  rw [runHarmonic, remap_eq, harmonic_eq, representatives_eq, seeded_eq, admit_harmonic, seeded_harmonic_model]
  simp only [bind_tc_ok, annulus.VerifiedPlanarHarmonicTimeEdge.apply, annulus.TimeEdge.apply,
    show vacuum.verify successfulReservations harmonicEdge.writer.geometry seededWords = .ok (.Ok ()) from verify_seeded]
  conv_lhs => cbv
  conv_rhs => cbv
  rfl'

theorem signed_literal_replay :
    successful (runLoop signedStep) = literalExpected signedBefore signedAfter := by
  rw [runLoop, remap_eq, literal_eq, signed_eq, admit_literal, signed_literal_model]
  simp only [bind_tc_ok, annulus.VerifiedPlanarLoopTimeEdge.apply, annulus.TimeEdge.apply,
    show vacuum.verify successfulReservations literalEdge.writer.geometry signedWords = .ok (.Ok ()) from verify_signed]
  conv_lhs => cbv
  rfl'

theorem signed_harmonic_replay :
    successful (runHarmonic signedStep) = harmonicExpected signedBefore signedAfter := by
  rw [runHarmonic, remap_eq, harmonic_eq, representatives_eq, signed_eq, admit_harmonic, signed_harmonic_model]
  simp only [bind_tc_ok, annulus.VerifiedPlanarHarmonicTimeEdge.apply, annulus.TimeEdge.apply,
    show vacuum.verify successfulReservations harmonicEdge.writer.geometry signedWords = .ok (.Ok ()) from verify_signed]
  conv_lhs => cbv
  rfl'

theorem rejects_zero_duration (edge : annulus.VerifiedPlanarLoopTimeEdge)
    (before after : annulus.PlanarFineField) :
    annulus.VerifiedPlanarLoopTimeEdge.apply successfulReservations edge
      ⟨publicWord 0 1, before, after⟩ = .ok (.Err .NonPositiveDuration) := by
  cbv

theorem seeded_round_trip :
    CertifiedReturn (runLoop seededStep) seededBefore seededAfter
      (applyWriter rawDetailRow seededAfter) (literalReadings seededBefore seededAfter) literalBudget ∧
    CertifiedReturn (runHarmonic seededStep) seededBefore seededAfter
      (applyWriter harmonicDetailRow seededAfter) (harmonicReadings seededBefore seededAfter) amplitudeBudget := by
  exact ⟨certify seeded_literal_replay (by simpa only [submitted_budgets.1] using literal_laws seeded_midpoint),
    certify seeded_harmonic_replay (by simpa only [submitted_budgets.2] using harmonic_laws seeded_midpoint)⟩

theorem signed_round_trip :
    CertifiedReturn (runLoop signedStep) signedBefore signedAfter
      (applyWriter rawDetailRow signedAfter) (literalReadings signedBefore signedAfter) literalBudget ∧
    CertifiedReturn (runHarmonic signedStep) signedBefore signedAfter
      (applyWriter harmonicDetailRow signedAfter) (harmonicReadings signedBefore signedAfter) amplitudeBudget := by
  exact ⟨certify signed_literal_replay (by simpa only [submitted_budgets.1] using literal_laws signed_midpoint),
    certify signed_harmonic_replay (by simpa only [submitted_budgets.2] using harmonic_laws signed_midpoint)⟩

end Max.WhitneyAnnulusReplay

/-- info: 'Max.WhitneyAnnulusReplay.seeded_round_trip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplay.seeded_round_trip

/-- info: 'Max.WhitneyAnnulusReplay.signed_round_trip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplay.signed_round_trip
