import Max.Whitney.WhitneyPatchBipyramid
import Max.Whitney.WhitneyPatchChartReplay
import Max.Whitney.WhitneyPatchGeometryReplay
import Max.Fracture.FrozenWorkReplay

/-! The bipyramid's shared fixture through the captured geometry, chart, and budget arithmetic. -/

namespace Max.WhitneyPatchBipyramidReplay

open Aeneas Aeneas.Std Matrix WhitneyPatchBipyramidData
open WhitneyPatchChartReplay (Checked Inputs Selection check)
open WhitneyPatchGeometryReplay
  (word localEdge sourceGramWords patchWorkWords patchGramWords globalWorkWords globalGramWords)
open EllipsoidCurlReceiptSoundness (Mat Vec realMat)
open EllipsoidCurlReplay (ReplayMat ReplayVec actionEntries dotEntries)
open EllipsoidCurlVerifiedChecks (Exact checkAll)

set_option autoImplicit false
set_option maxRecDepth 8192

private def matWords {r c : ℕ} (A : Mat r c ℚ) : ReplayMat A := fun i j => word (A i j)
private def vecWords {n : ℕ} (v : Vec n ℚ) : ReplayVec v := fun i => word (v i)

def trace : Mat 3 4 ℚ := fun i j => if i.succ = j then 1 else 0
def localWork (p : Fin 2) : Mat 1 4 ℚ := fun _ j => patchWork p (localEdge p j)
def localGram (p : Fin 2) : Mat 4 4 ℚ := fun i j => patchEnergy p (localEdge p i) (localEdge p j)
def liftMatrix : Mat 4 3 ℚ := Matrix.of lift

private structure AssemblyWords where
  source : ReplayVec sourceGram
  globalWork : ReplayVec targetWork
  globalCurl : ReplayMat targetEnergy
  patchWork : ∀ p, ReplayMat (localWork p)
  patchCurl : ∀ p, ReplayMat (localGram p)

private def assemblyWords : AssemblyWords :=
  ⟨sourceGramWords, globalWorkWords, globalGramWords, patchWorkWords, patchGramWords⟩

private def calibrationWords : AssemblyWords :=
  ⟨vecWords sourceGram, vecWords targetWork, matWords targetEnergy,
    fun p => matWords (localWork p), fun p => matWords (localGram p)⟩

/-- Each successful assembly comparison returns the canonical word. Reuse the
proved table equality to check the fixture without recomputing its geometry. -/
private theorem assemblyWords_eq : assemblyWords = calibrationWords := by
  have source : sourceGramWords = vecWords sourceGram := funext fun e =>
    WhitneyPatchGeometryReplay.sourceGramWords_eq e
  have globalWork : globalWorkWords = vecWords targetWork := funext fun e =>
    WhitneyPatchGeometryReplay.globalWorkWords_eq e
  have globalCurl : globalGramWords = matWords targetEnergy := funext fun i => funext fun j =>
    WhitneyPatchGeometryReplay.globalGramWords_eq i j
  have work : (fun p => patchWorkWords p : ∀ p, ReplayMat (localWork p)) =
      (fun p => matWords (localWork p)) := by
    funext p i j
    exact WhitneyPatchGeometryReplay.patchWorkWords_eq p i j
  have curl : (fun p => patchGramWords p : ∀ p, ReplayMat (localGram p)) =
      (fun p => matWords (localGram p)) := by
    funext p i j
    exact WhitneyPatchGeometryReplay.patchGramWords_eq p i j
  simp only [assemblyWords, calibrationWords, source, globalWork, globalCurl, work, curl]

private def prepareChart (inputs : AssemblyWords) (p : Fin 2) :
    Option (Checked trace (localWork p) (localGram p) trace liftMatrix) :=
  check ⟨matWords trace, inputs.patchWork p, inputs.patchCurl p, matWords liftMatrix⟩
    ⟨fun i => .inl i, fun _ _ => rfl⟩

private def checkedChart := prepareChart assemblyWords

theorem both_charts_replay : ∀ p, (checkedChart p).isSome := by
  unfold checkedChart
  rw [assemblyWords_eq]
  decide +kernel

/-- The checked local block and lift give the real stationary chart in fixture order. -/
noncomputable def replayedChart (p : Fin 2) :
    PatchCurlChartSoundness.Chart (realMat (localGram p)).toBilin'
      (realMat trace).mulVecLin (realMat (localWork p)).mulVecLin (realMat trace).mulVecLin :=
  (((checkedChart p).get (both_charts_replay p)).identities.map (Rat.castHom ℝ)).toChart

@[simp] theorem replayedChart_lift (p : Fin 2) :
    (replayedChart p).lift = (realMat (Matrix.of lift)).mulVecLin := rfl

/-- The captured original receipt scan checks the same words as Rust. -/
theorem original_receipt_replays :
    MaxFrozenWorkSource.frozen_work.kernel.first_mismatch
      5#usize gramWords gramDenominator sourceWords 1#u32 momentWords momentDenominator = .ok none := by
  apply (FrozenWorkReplay.first_mismatch_eq_none_iff
    5#usize gramWords gramDenominator sourceWords 1#u32 momentWords momentDenominator
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
  unfold FrozenWorkReceipt.MomentsBound
  decide +kernel

private def registeredGram : Vec 5 ℚ :=
  FrozenWorkReplay.gramRat 5#usize gramWords gramDenominator 1 0

private def registeredSource : Vec 5 ℚ := FrozenWorkReplay.vector64 sourceWords 1#u32 5
private def registeredMoment : ℚ := FrozenWorkReplay.vector64 momentWords momentDenominator 1 0

/-- Bind every signed Gram entry and the moment before checking a target field. -/
private def verifiedMoment (gram : ReplayVec sourceGram) : Option (Exact originalWork) := do
  let _ ← checkAll fun e => do
    (← gram e).same (← word (registeredGram e))
  let assembled ← dotEntries gram (vecWords registeredSource)
  let claimed ← word registeredMoment
  let _ ← assembled.same claimed
  return claimed.reindex (by decide +kernel)

private structure Trial (n t : ℕ) where
  trace : Mat t n ℚ
  work : Vec n ℚ
  curl : Mat n n ℚ
  field : Vec n ℚ
  traceWords : ReplayMat trace
  workWords : ReplayVec work
  curlWords : ReplayMat curl

private def globalTrial (inputs : AssemblyWords) : Trial 5 0 where
  trace := Fin.elim0
  work := targetWork
  curl := targetEnergy
  field := adjoint
  traceWords := fun i => i.elim0
  workWords := inputs.globalWork
  curlWords := inputs.globalCurl

private def patchTrial (inputs : AssemblyWords) (p : Fin 2) : Trial 4 3 where
  trace := trace
  work := localWork p 0
  curl := localGram p
  field := fun j => adjoint (localEdge p j)
  traceWords := matWords trace
  workWords := inputs.patchWork p 0
  curlWords := inputs.patchCurl p

def reducedTrace (_ : Fin 2) : Mat 3 3 ℚ := trace * liftMatrix
def reducedWork (p : Fin 2) : Mat 1 3 ℚ := localWork p * liftMatrix
def reducedCurl (p : Fin 2) : Mat 3 3 ℚ := liftMatrixᵀ * localGram p * liftMatrix
def reducedCoordinates : Vec 3 ℚ := ![adjoint 2, adjoint 3, adjoint 4]

private def reducedTrial (inputs : AssemblyWords) (p : Fin 2) : Trial 3 3 :=
  let tables := prepareChart inputs p
  { trace := reducedTrace p
    work := reducedWork p 0
    curl := reducedCurl p
    field := reducedCoordinates
    traceWords := fun i j => tables.map (fun c => c.trace i j)
    workWords := fun j => tables.map (fun c => c.work 0 j)
    curlWords := fun i j => tables.map (fun c => c.curl i j) }

private def Trial.traceValues {n t : ℕ} (x : Trial n t) : ReplayVec (x.trace *ᵥ x.field) :=
  actionEntries x.traceWords (vecWords x.field)

private def Trial.workValue {n t : ℕ} (x : Trial n t) : Option (Exact (x.work ⬝ᵥ x.field)) :=
  dotEntries x.workWords (vecWords x.field)

private def Trial.action {n t : ℕ} (x : Trial n t) : ReplayVec (x.curl *ᵥ x.field) :=
  actionEntries x.curlWords (vecWords x.field)

private def Trial.energyTerms {n t : ℕ} (x : Trial n t) :
    ReplayVec (fun i => x.field i * (x.curl *ᵥ x.field) i) :=
  fun i => do (← word (x.field i)).mul (← x.action i)

private def appendWords {m n : ℕ} {x : Vec m ℚ} {y : Vec n ℚ}
    (left : ReplayVec x) (right : ReplayVec y) : ReplayVec (Fin.append x y) :=
  Fin.addCases (motive := fun i => Option (Exact (Fin.append x y i)))
    (fun i => (left i).map fun a => a.reindex (Fin.append_left x y i).symm)
    (fun i => (right i).map fun a => a.reindex (Fin.append_right x y i).symm)

/-- Sum the left rows followed by the right rows, as in the native loop. -/
private def patchEnergyReplay {n : ℕ} (x : Fin 2 → Trial n 3) :=
  Exact.sum (appendWords (x 0).energyTerms (x 1).energyTerms)

private def globalWorkMatches (moment : Option (Exact originalWork)) (trial : Trial 5 0) : Bool :=
  (do (← trial.workValue).same (← moment)).isSome

private def patchWorkMatches {n : ℕ} (moment : Option (Exact originalWork)) (x : Fin 2 → Trial n 3) : Bool :=
  (do
    let work ← (← (x 0).workValue).add (← (x 1).workValue)
    work.same (← moment)).isSome

private def tracesMatch {n : ℕ} (x : Fin 2 → Trial n 3) :
    Option (PLift (∀ i, ((x 0).trace *ᵥ (x 0).field) i = ((x 1).trace *ᵥ (x 1).field) i)) :=
  checkAll fun i => do (← (x 0).traceValues i).same (← (x 1).traceValues i)

private def rhs {n t : ℕ} (x : Trial n t) (reaction : Vec t ℚ) (right : Bool) (j : Fin n) : ℚ :=
  let force := (fun i => x.trace i j) ⬝ᵥ reaction
  if right then x.work j * covector - force else x.work j * covector + force

private def equilibrium {n t : ℕ} (x : Trial n t) (reaction : Vec t ℚ) (right : Bool) :
    Option (PLift (∀ j, (x.curl *ᵥ x.field) j = rhs x reaction right j)) :=
  checkAll fun j => do
    let lhs ← x.action j
    let work ← (← x.workWords j).mul (← word covector)
    let force ← dotEntries (fun i => x.traceWords i j) (vecWords reaction)
    let expected ← if h : right then
      (work.sub force).map fun q => q.reindex (by simp [rhs, h])
    else
      (work.add force).map fun q => q.reindex (by simp [rhs, h])
    lhs.same expected

def sharedReaction : Vec 3 ℚ := ![reaction 2, reaction 3, reaction 4]

private def primalAt {e : ℚ} (energy : Option (Exact e)) (limit : ℚ) :
    Option (Result (Option Bool)) := do
  return (← energy).atMostResult (← word limit)

private def strictOperands {e : ℚ} (moment : Option (Exact originalWork))
    (energy : Option (Exact e)) (limit : ℚ) : Option (Exact (covector * originalWork) × Exact (limit * e)) := do
  let pairing ← (← word covector).mul (← moment)
  return (pairing, ← (← word limit).mul (← energy))

private def strictAt {e : ℚ} (moment : Option (Exact originalWork)) (energy : Option (Exact e))
    (limit : ℚ) : Option (Result (Option Bool)) :=
  (strictOperands moment energy limit).map fun (pairing, threshold) => pairing.strictPointResult threshold

private theorem strictAt_sound {e : ℚ} (moment : Option (Exact originalWork))
    (energy : Option (Exact e)) (limit : ℚ) (h : strictAt moment energy limit = some (.ok (some true))) :
    limit * e < (covector * originalWork) ^ 2 := by
  unfold strictAt at h
  cases eq : strictOperands moment energy limit with
  | none => simp [eq] at h
  | some words =>
    obtain ⟨pairing, threshold⟩ := words
    rw [eq, Option.map_some, Option.some.injEq] at h
    change pairing.strictPointResult threshold = .ok (some true) at h
    rw [Exact.strictPointResult_eq] at h
    simpa only [pairing.exact, threshold.exact] using
      EllipsoidCurlVerifiedChecks.strict_point_sound threshold.valid h

private instance (result : Option (Result (Option Bool))) (flag : Bool) :
    Decidable (result = some (.ok (some flag))) := by
  cases result with
  | none => exact isFalse (by simp)
  | some result =>
    cases result with
    | fail _ => exact isFalse (by simp)
    | div => exact isFalse (by simp)
    | ok comparison =>
      cases comparison with
      | none => exact isFalse (by simp)
      | some got => exact decidable_of_iff (got = flag) (by simp)

private def budgetComparison {e : ℚ} (moment : Option (Exact originalWork)) (energy : Option (Exact e)) : Prop :=
    primalAt energy minimum = some (.ok (some true)) ∧
    primalAt energy (140624 / 11858) = some (.ok (some false)) ∧
    strictAt moment energy minimum = some (.ok (some false)) ∧
    strictAt moment energy (140624 / 11858) = some (.ok (some true))

private def patchChecks {n : ℕ} (moment : Option (Exact originalWork)) (trials : Fin 2 → Trial n 3) : Prop :=
  patchWorkMatches moment trials ∧ (tracesMatch trials).isSome ∧
  (equilibrium (trials 0) sharedReaction false).isSome ∧
  (equilibrium (trials 1) sharedReaction true).isSome ∧
  budgetComparison moment (patchEnergyReplay trials)

private def acceptsFixture (inputs : AssemblyWords) : Prop :=
  let moment := verifiedMoment inputs.source
  let global := globalTrial inputs
  let patches := patchTrial inputs
  let reduced := reducedTrial inputs
  globalWorkMatches moment global ∧ (equilibrium global Fin.elim0 false).isSome ∧
  budgetComparison moment (Exact.sum global.energyTerms) ∧
  patchChecks moment patches ∧ patchChecks moment reduced

/-- Compare all three energy paths at equality and one numerator below.
The strict comparison uses the original signed receipt moment. -/
theorem budgets_replay : acceptsFixture assemblyWords := by
  rw [assemblyWords_eq]
  unfold acceptsFixture patchChecks budgetComparison
  decide +kernel

private theorem reducedChecks :
    patchChecks (verifiedMoment assemblyWords.source) (reducedTrial assemblyWords) :=
  budgets_replay.2.2.2.2

theorem reduced_trace_replays : reducedTrace 0 *ᵥ reducedCoordinates = reducedTrace 1 *ᵥ reducedCoordinates :=
  funext ((tracesMatch _).get reducedChecks.2.1).down

theorem reduced_equilibrium_replays (p : Fin 2) (j : Fin 3) :
    (reducedCurl p *ᵥ reducedCoordinates) j =
      if p = 1 then reducedWork p 0 j * covector - ((fun i => reducedTrace p i j) ⬝ᵥ sharedReaction)
      else reducedWork p 0 j * covector + ((fun i => reducedTrace p i j) ⬝ᵥ sharedReaction) := by
  fin_cases p
  · exact ((equilibrium _ sharedReaction false).get reducedChecks.2.2.1).down j
  · exact ((equilibrium _ sharedReaction true).get reducedChecks.2.2.2.1).down j

theorem reduced_strict_replays : (140624 / 11858 : ℚ) * minimum < (covector * originalWork)^2 := by
  have checked := strictAt_sound _ _ _ reducedChecks.2.2.2.2.2.2.2
  have energy : (∑ i, Fin.append (fun j => reducedCoordinates j * (reducedCurl 0 *ᵥ reducedCoordinates) j)
      (fun j => reducedCoordinates j * (reducedCurl 1 *ᵥ reducedCoordinates) j) i) = minimum := by
    decide +kernel
  change (140624 / 11858 : ℚ) * (∑ i, Fin.append (fun j => reducedCoordinates j *
    (reducedCurl 0 *ᵥ reducedCoordinates) j) (fun j => reducedCoordinates j *
      (reducedCurl 1 *ᵥ reducedCoordinates) j) i) < _ at checked
  simpa only [energy] using checked

end Max.WhitneyPatchBipyramidReplay

/-- info: 'Max.WhitneyPatchBipyramidReplay.both_charts_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidReplay.both_charts_replay

/-- info: 'Max.WhitneyPatchBipyramidReplay.original_receipt_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidReplay.original_receipt_replays

/-- info: 'Max.WhitneyPatchBipyramidReplay.budgets_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidReplay.budgets_replay

/-- info: 'Max.WhitneyPatchBipyramidReplay.replayedChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidReplay.replayedChart

/-- info: 'Max.WhitneyPatchBipyramidReplay.replayedChart_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchBipyramidReplay.replayedChart_lift
