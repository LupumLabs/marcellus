import Max.Whitney.WhitneyAnnulusFixture
import Max.Whitney.WhitneyAnnulusEval
import Lean.Meta.Reduce

/-! Closed inputs and full intermediate values for replaying the registered annulus.
The finite tables are reduced from the fixture and the assembled rational operators.
Every source checkpoint states equality of the complete extracted result. -/

namespace Max.WhitneyAnnulusReplayTables

open Aeneas Aeneas.Std Result Matrix
open MaxWhitneyAnnulusSource.whitney_remesh
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open WhitneyAnnulusFixture RemeshingWhitneyAnnulusPeriod RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyControls (Mat)
open CheckedRefinementVerdict (pointerBound)
open WhitneyAnnulusPrimitives (successfulReservations)
open scoped Max.WhitneyAnnulusEval

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 1500000

-- Normalize the data once. The original term and the resulting definition are
-- definitionally equal. Proofs of word and slice bounds retain their original types.
open Lean Elab Term Meta in
local elab "table% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  withTransparency .all <| reduce e (explicitOnly := true) (skipProofs := true) (skipTypes := true)

def geometryWords : geometry.Geometry := table% registeredGeometry
def remapWords : PlanarWhitneyRemap := ⟨geometryWords⟩
def literalWords : PlanarWriteWitness := table% literalWrite
def harmonicWords : PlanarWriteWitness := table% amplitudeWrite
def harmonicRepresentatives : annulus.PlanarHarmonicWitness := table% representatives
def seededWords : annulus.PlanarVacuumStep := table% seededStep
def signedWords : annulus.PlanarVacuumStep := table% signedStep

theorem geometry_eq : registeredGeometry = geometryWords := by rfl'
theorem remap_eq : remap = remapWords := by rfl'
theorem literal_eq : literalWrite = literalWords := by rfl'
theorem harmonic_eq : amplitudeWrite = harmonicWords := by rfl'
theorem representatives_eq : representatives = harmonicRepresentatives := by rfl'
theorem seeded_eq : seededStep = seededWords := by rfl'
theorem signed_eq : signedStep = signedWords := by rfl'

private def Fits (q : ℚ) : Prop :=
  (IScalar.cMin .I128 ≤ q.num ∧ q.num ≤ IScalar.cMax .I128) ∧
    IScalar.cMin .I128 ≤ (q.den : ℤ) ∧ (q.den : ℤ) ≤ IScalar.cMax .I128

private instance (q : ℚ) : Decidable (Fits q) := by unfold Fits; infer_instance

private def reducedWord (q : ℚ) (fits : Fits q) : Rational :=
  ⟨I128.ofInt q.num fits.1, I128.ofInt q.den fits.2⟩

private theorem value_word (q : ℚ) (fits : Fits q) : EllipsoidCurlWordReplay.value (reducedWord q fits) = q := by
  simpa [EllipsoidCurlWordReplay.value, reducedWord] using Rat.num_div_den q

private theorem normal_word (q : ℚ) (fits : Fits q) : CheckedRefinementWords.Normal (reducedWord q fits) := by
  simpa [CheckedRefinementWords.Normal, reducedWord, Nat.Coprime] using And.intro q.den_pos q.reduced

private def words {m : ℕ} (n : Usize) (a : Mat m n.val)
    (fits : ∀ i j, Fits (a i j)) (small : m ≤ 48 := by decide) :
    alloc.vec.Vec (Aeneas.Std.Array Rational n) :=
  ⟨List.ofFn fun i => ⟨List.ofFn (fun j => reducedWord (a i j) (fits i j)), by simp⟩,
    by rw [List.length_ofFn]; exact pointerBound m (small.trans (by decide))⟩

private def entry {n : Usize} (row : Aeneas.Std.Array Rational n) (j : Fin n.val) : Rational :=
  row.val[j.val]'(by rw [row.property]; exact j.isLt)

def TableBinding {m : ℕ} {n : Usize} (table : alloc.vec.Vec (Aeneas.Std.Array Rational n))
    (a : Mat m n.val) : Prop :=
  (∀ j, table.val.map (fun row => EllipsoidCurlWordReplay.value (entry row j)) = List.ofFn (fun i => a i j)) ∧
  ∀ row ∈ table.val, ∀ j, CheckedRefinementWords.Normal (entry row j)

private theorem words_binding {m : ℕ} (n : Usize) (a : Mat m n.val) (fits small) :
    TableBinding (words n a fits small) a := by
  constructor
  · intro j
    simp only [words, List.map_ofFn]
    congr 1
    funext i
    simp [entry, value_word]
  · intro row hr j
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simp [entry, normal_word]

private theorem packed_binding {m : ℕ} {n : Usize} (table : alloc.vec.Vec (Aeneas.Std.Array Rational n))
    (a : Mat m n.val) (fits : ∀ i j, Fits (a i j) := by decide +kernel) (small : m ≤ 48 := by decide)
    (packed : table = words n a fits small := by rfl') : TableBinding table a := by
  rw [packed]
  exact words_binding n a fits small

-- Both original mass identities expose their verified finite entries. Reuse
-- their right-hand sides for computing the images.
private def entries {α : Type} {a b : α} (_ : a = b) : α := b
private def coarseEntries : Mat 16 16 := entries coarse_mass_entries
private def fineEntries : Mat 18 18 := entries fine_mass_entries

private def change (h : ℚ) : Mat 18 1 := of fun e _ => h * fineWave e

def electricDifference (before after : State 18 9) : Mat 18 1 := of fun e _ => after.electric e - before.electric e

private theorem seeded_difference : electricDifference seededBefore seededAfter = change 1 := by
  ext e j
  change seededBefore.electric e + (1 : ℚ) * fineWave e - seededBefore.electric e = 1 * fineWave e
  ring

private theorem signed_difference : electricDifference signedBefore signedAfter = change 2 := by
  ext e j
  change signedBefore.electric e + (2 : ℚ) * fineWave e - signedBefore.electric e = 2 * fineWave e
  ring

def projectionTable := table% (words 2#usize projected (by decide +kernel))
def literalTable := table% (words 2#usize (submittedColumns rawDetailRow) (by decide +kernel))
def harmonicTable := table% (words 2#usize (submittedColumns harmonicDetailRow) (by decide +kernel))
def detailTable := table% (words 2#usize detail (by decide +kernel))
def projectedMassTable := table% (words 2#usize (coarseEntries * projected) (by decide +kernel))
def detailMassTable := table% (words 2#usize (fineEntries * detail) (by decide +kernel))
def seededChange := table% (words 1#usize (change 1) (by decide +kernel))
def signedChange := table% (words 1#usize (change 2) (by decide +kernel))
def seededChangeMass := table% (words 1#usize (fineEntries * change 1) (by decide +kernel))
def signedChangeMass := table% (words 1#usize (fineEntries * change 2) (by decide +kernel))

theorem submitted_tables : TableBinding projectionTable projected ∧
    TableBinding literalTable (submittedColumns rawDetailRow) ∧
    TableBinding harmonicTable (submittedColumns harmonicDetailRow) := by
  exact ⟨packed_binding projectionTable projected, packed_binding literalTable (submittedColumns rawDetailRow),
    packed_binding harmonicTable (submittedColumns harmonicDetailRow)⟩

theorem change_tables : TableBinding seededChange (electricDifference seededBefore seededAfter) ∧
    TableBinding signedChange (electricDifference signedBefore signedAfter) := by
  rw [seeded_difference, signed_difference]
  exact ⟨packed_binding seededChange (change 1), packed_binding signedChange (change 2)⟩

theorem mass_tables : TableBinding detailTable detail ∧
    TableBinding projectedMassTable (coarseMass * projected) ∧
    TableBinding detailMassTable (fineMass * detail) ∧
    TableBinding seededChangeMass (fineMass * electricDifference seededBefore seededAfter) ∧
    TableBinding signedChangeMass (fineMass * electricDifference signedBefore signedAfter) := by
  rw [show coarseMass = coarseEntries from coarse_mass_entries, show fineMass = fineEntries from fine_mass_entries,
    seeded_difference, signed_difference]
  exact ⟨packed_binding detailTable detail, packed_binding projectedMassTable (coarseEntries * projected),
    packed_binding detailMassTable (fineEntries * detail),
    packed_binding seededChangeMass (fineEntries * change 1), packed_binding signedChangeMass (fineEntries * change 2)⟩

theorem decode_projection : decode_columns successfulReservations literalWords.projected = ok (.Ok projectionTable) := by
  cbv

theorem decode_harmonic_projection : decode_columns successfulReservations harmonicWords.projected = ok (.Ok projectionTable) := by
  rw [show harmonicWords.projected = literalWords.projected from by rfl']
  exact decode_projection

theorem decode_literal : decode_columns successfulReservations literalWords.correction = ok (.Ok literalTable) := by
  cbv

theorem decode_harmonic : decode_columns successfulReservations harmonicWords.correction = ok (.Ok harmonicTable) := by
  cbv

theorem difference_seeded : vacuum.electric_difference successfulReservations seededWords.before seededWords.after
    (alloc.vec.Vec.len geometryWords.fine_edges) = ok (.Ok seededChange) := by cbv

theorem difference_signed : vacuum.electric_difference successfulReservations signedWords.before signedWords.after
    (alloc.vec.Vec.len geometryWords.fine_edges) = ok (.Ok signedChange) := by cbv

theorem mass_details : replay.mass_image successfulReservations (alloc.vec.Vec.deref geometryWords.fine)
    (alloc.vec.Vec.deref detailTable) = ok (.Ok detailMassTable) := by cbv

theorem mass_projection : replay.mass_image successfulReservations (alloc.vec.Vec.deref geometryWords.coarse)
    (alloc.vec.Vec.deref projectionTable) = ok (.Ok projectedMassTable) := by cbv

theorem mass_seeded_change : replay.mass_image successfulReservations (alloc.vec.Vec.deref geometryWords.fine)
    (alloc.vec.Vec.deref seededChange) = ok (.Ok seededChangeMass) := by cbv

theorem mass_signed_change : replay.mass_image successfulReservations (alloc.vec.Vec.deref geometryWords.fine)
    (alloc.vec.Vec.deref signedChange) = ok (.Ok signedChangeMass) := by cbv

private def rowWords {n : ℕ} (row : Mat 1 n) (fits : ∀ i, Fits (row 0 i)) (small : n ≤ 48 := by decide) :
    alloc.vec.Vec Rational :=
  ⟨List.ofFn (fun i => reducedWord (row 0 i) (fits i)),
    by rw [List.length_ofFn]; exact pointerBound n (small.trans (by decide))⟩

private theorem row_values {n : ℕ} (row : Mat 1 n) (fits small) :
    (rowWords row fits small).val.map EllipsoidCurlWordReplay.value = List.ofFn (row 0) := by
  simp only [rowWords, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact value_word _ _

private theorem packed_row {n : ℕ} (v : alloc.vec.Vec Rational) (row : Mat 1 n)
    (fits : ∀ i, Fits (row 0 i) := by decide +kernel) (small : n ≤ 48 := by decide)
    (packed : v = rowWords row fits small := by rfl') :
    v.val.map EllipsoidCurlWordReplay.value = List.ofFn (row 0) := by
  rw [packed]
  exact row_values row fits small

def loopRows : annulus.ObservationRows := table% (annulus.ObservationRows.mk
  (rowWords period (by decide +kernel)) (rowWords finePeriod (by decide +kernel)))

def amplitudeRows : annulus.ObservationRows := table% (annulus.ObservationRows.mk
  (rowWords coarseAmplitude (by decide +kernel)) (rowWords fineAmplitude (by decide +kernel)))

theorem observation_rows :
    loopRows.coarse.val.map EllipsoidCurlWordReplay.value = List.ofFn (period 0) ∧
    loopRows.fine.val.map EllipsoidCurlWordReplay.value = List.ofFn (finePeriod 0) ∧
    amplitudeRows.coarse.val.map EllipsoidCurlWordReplay.value = List.ofFn (coarseAmplitude 0) ∧
    amplitudeRows.fine.val.map EllipsoidCurlWordReplay.value = List.ofFn (fineAmplitude 0) := by
  exact ⟨packed_row loopRows.coarse period, packed_row loopRows.fine finePeriod,
    packed_row amplitudeRows.coarse coarseAmplitude, packed_row amplitudeRows.fine fineAmplitude⟩

def literalEdge : annulus.VerifiedPlanarLoopTimeEdge :=
  ⟨⟨geometryWords, fullRadius, literalBudget, literalTable⟩, loopRows⟩

def harmonicEdge : annulus.VerifiedPlanarHarmonicTimeEdge :=
  ⟨⟨geometryWords, fullRadius, amplitudeBudget, harmonicTable⟩, amplitudeRows⟩

set_option cbv.maxSteps 6000000 in
set_option maxHeartbeats 9000000 in
theorem admit_literal : remapWords.verify_loop_time_edge successfulReservations fullRadius literalBudget
    literalWords = ok (.Ok literalEdge) := by cbv

set_option cbv.maxSteps 6000000 in
set_option maxHeartbeats 9000000 in
private theorem harmonic_write : annulus.check_annulus_write successfulReservations remapWords fullRadius amplitudeBudget
    harmonicWords = ok (.Ok (harmonicEdge.writer, loopRows)) := by cbv

set_option cbv.maxSteps 3000000 in
theorem coarse_harmonic_row :
    annulus.harmonic_row successfulReservations .Coarse harmonicEdge.writer.geometry.coarse_vertex_count
      (alloc.vec.Vec.deref harmonicEdge.writer.geometry.coarse_edges)
      (alloc.vec.Vec.deref harmonicEdge.writer.geometry.coarse) (alloc.vec.Vec.deref loopRows.coarse)
      harmonicRepresentatives.coarse = ok (.Ok amplitudeRows.coarse) := by cbv

set_option cbv.maxSteps 3000000 in
theorem fine_harmonic_row :
    annulus.harmonic_row successfulReservations .Fine 9#usize
      (alloc.vec.Vec.deref harmonicEdge.writer.geometry.fine_edges)
      (alloc.vec.Vec.deref harmonicEdge.writer.geometry.fine) (alloc.vec.Vec.deref loopRows.fine)
      harmonicRepresentatives.fine = ok (.Ok amplitudeRows.fine) := by cbv

private theorem harmonic_observation : annulus.ObservationRows.verify successfulReservations
    ⟨amplitudeRows.coarse, amplitudeRows.fine⟩ harmonicEdge.writer = ok (.Ok ()) := by cbv

theorem admit_harmonic : remapWords.verify_harmonic_time_edge successfulReservations fullRadius amplitudeBudget
    harmonicWords harmonicRepresentatives = ok (.Ok harmonicEdge) := by
  have newCount : harmonicEdge.writer.geometry.coarse_vertex_count + 1#usize = ok 9#usize := by cbv
  unfold PlanarWhitneyRemap.verify_harmonic_time_edge annulus.verify_harmonic_time_edge
  simp only [harmonic_write, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  simp only [Aeneas.Std.uncurry, coarse_harmonic_row, newCount, fine_harmonic_row, harmonic_observation, bind_tc_ok]
  rfl'

set_option cbv.maxSteps 3000000 in
theorem verify_seeded : vacuum.verify successfulReservations geometryWords seededWords = ok (.Ok ()) := by cbv

set_option cbv.maxSteps 3000000 in
theorem verify_signed : vacuum.verify successfulReservations geometryWords signedWords = ok (.Ok ()) := by cbv

end Max.WhitneyAnnulusReplayTables

/-- info: 'Max.WhitneyAnnulusReplayTables.mass_tables' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplayTables.mass_tables

/-- info: 'Max.WhitneyAnnulusReplayTables.observation_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplayTables.observation_rows

/-- info: 'Max.WhitneyAnnulusReplayTables.admit_literal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplayTables.admit_literal

/-- info: 'Max.WhitneyAnnulusReplayTables.admit_harmonic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplayTables.admit_harmonic

/-- info: 'Max.WhitneyAnnulusReplayTables.verify_seeded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplayTables.verify_seeded

/-- info: 'Max.WhitneyAnnulusReplayTables.verify_signed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyAnnulusReplayTables.verify_signed
