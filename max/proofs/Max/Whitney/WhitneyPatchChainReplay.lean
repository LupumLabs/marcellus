import Max.Whitney.WhitneyPatchChainAssembly
import Max.Whitney.WhitneyPatchChartReplay
import Max.Fracture.FrozenWorkReplay
import Max.Whitney.WhitneyChainWordReplay

/-! Signed receipt, full and stationary reduced budget replay in patch and seam order. -/

namespace Max.WhitneyPatchChainReplay

open Aeneas Aeneas.Std Matrix
open WhitneyPatchChainMesh (SourceEdge TargetEdge)
open WhitneyPatchChainAssembly (Column)
open WhitneyPatchChainData (localWidth localEdge traceWidth traceEdge reducedWidth seamWidth seamEdge
  seamReaction retained lift field reducedField sourceGram sourceCoefficients originalWork covector
  gramWords gramDenominator sourceWords sourceDenominator momentWords momentDenominator minimum belowMinimum)
open WhitneyPatchGeometryWords (word)
open WhitneyPatchChartReplay (Checked Identities Selection)
open EllipsoidCurlReplay (ReplayMat ReplayVec dotEntries)
open EllipsoidCurlVerifiedChecks (Exact checkAll)

set_option autoImplicit false
set_option maxRecDepth 32768

abbrev Port (p : Fin 4) := Fin (traceWidth p)
abbrev Kept (p : Fin 4) := Fin (reducedWidth p)
abbrev SeamColumn (s : Fin 3) := Fin (seamWidth s)

private def vectorWords {I : Type} (v : I → ℚ) : ReplayVec v := fun i => word (v i)
private def matrixWords {I J : Type} (M : Matrix I J ℚ) : ReplayMat M := fun i j => word (M i j)

def trace (p : Fin 4) : Matrix (Port p) (Column p) ℚ :=
  fun i j => if traceEdge p i = localEdge p j then 1 else 0

def projection (p : Fin 4) : Matrix (Kept p) (Column p) ℚ :=
  fun i j => (retained p i).elim (fun a => trace p a j) (fun b => WhitneyPatchChainAssembly.work p b j)

def liftMatrix (p : Fin 4) : Matrix (Column p) (Kept p) ℚ := Matrix.of (lift p)

def reducedTrace (p : Fin 4) := trace p * liftMatrix p
def reducedWork (p : Fin 4) := WhitneyPatchChainAssembly.work p * liftMatrix p
def reducedGram (p : Fin 4) := (liftMatrix p)ᵀ * WhitneyPatchChainAssembly.gram p * liftMatrix p

private structure Tables where
  source : ReplayVec sourceGram
  work : ∀ p, ReplayMat (WhitneyPatchChainAssembly.work p)
  gram : ∀ p, ReplayMat (WhitneyPatchChainAssembly.gram p)

private def assembled : Tables :=
  ⟨WhitneyPatchChainAssembly.sourceWords, WhitneyPatchChainAssembly.workWords,
    WhitneyPatchChainAssembly.gramWords⟩

private def canonical : Tables :=
  ⟨vectorWords sourceGram, fun p => matrixWords (WhitneyPatchChainAssembly.work p),
    fun p => matrixWords (WhitneyPatchChainAssembly.gram p)⟩

private theorem assembled_eq : assembled = canonical := by
  have source := funext WhitneyPatchChainAssembly.sourceWords_eq
  have work := funext fun p => funext fun i => funext fun j => WhitneyPatchChainAssembly.workWords_eq p i j
  have gram := funext fun p => funext fun i => funext fun j => WhitneyPatchChainAssembly.gramWords_eq p i j
  unfold assembled canonical
  rw [source, work, gram]
  rfl

private def prepare (tables : Tables) (p : Fin 4) :
    Option (Checked (trace p) (WhitneyPatchChainAssembly.work p) (WhitneyPatchChainAssembly.gram p)
      (projection p) (liftMatrix p)) :=
  WhitneyPatchChartReplay.check
    ⟨matrixWords (trace p), tables.work p, tables.gram p, matrixWords (liftMatrix p)⟩
    ⟨retained p, fun _ _ => rfl⟩

theorem charts_replay : ∀ p, (prepare assembled p).isSome := by
  rw [assembled_eq]
  decide +kernel

def chartIdentities (p : Fin 4) :
    Identities (trace p) (WhitneyPatchChainAssembly.work p) (WhitneyPatchChainAssembly.gram p)
      (projection p) (liftMatrix p) := ((prepare assembled p).get (charts_replay p)).identities

private abbrev sourceColumns : Usize := 8#usize

private def registeredGram : SourceEdge → ℚ :=
  FrozenWorkReplay.gramRat sourceColumns gramWords gramDenominator 1 0

private def registeredSource : SourceEdge → ℚ :=
  FrozenWorkReplay.vector64 sourceWords sourceDenominator WhitneyPatchChainData.sourceEdgeCount

private def registeredMoment : ℚ := FrozenWorkReplay.vector64 momentWords momentDenominator 1 0

theorem receipt_replays :
    MaxFrozenWorkSource.frozen_work.kernel.first_mismatch sourceColumns gramWords gramDenominator
      sourceWords sourceDenominator momentWords momentDenominator = .ok none := by
  apply (FrozenWorkReplay.first_mismatch_eq_none_iff sourceColumns gramWords gramDenominator
    sourceWords sourceDenominator momentWords momentDenominator
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
  unfold FrozenWorkReceipt.MomentsBound
  decide +kernel

/-- Every supplied word is tied to the assembled original source before a target trial. -/
private def moment (tables : Tables) : Option (Exact originalWork) := do
  let _ ← checkAll fun e => do (← tables.source e).same (← word (registeredGram e))
  let _ ← checkAll fun e => do (← word (registeredSource e)).same (← word (sourceCoefficients e))
  let actual ← dotEntries tables.source (vectorWords registeredSource)
  let declared ← word registeredMoment
  let _ ← actual.same declared
  return declared.reindex (by decide +kernel)

def traceIndex (p : Fin 4) (e : TargetEdge) : Option (Port p) :=
  (List.finRange (traceWidth p)).find? fun i => traceEdge p i == e

private def reactionAt (s : Fin 3) (e : TargetEdge) : ℚ :=
  ((List.finRange (seamWidth s)).find? fun i => seamEdge s i == e).elim 0 (seamReaction s)

def outgoing : Fin 4 → TargetEdge → ℚ := Fin.snoc reactionAt (fun _ => 0)
def incoming : Fin 4 → TargetEdge → ℚ := Fin.cons (fun _ => 0) reactionAt

def traceForce (p : Fin 4) (i : Port p) : ℚ := outgoing p (traceEdge p i) - incoming p (traceEdge p i)

private def traceForceWords (p : Fin 4) : ReplayVec (traceForce p) := fun i => do
  (← word (outgoing p (traceEdge p i))).sub (← word (incoming p (traceEdge p i)))

private structure Trial (p : Fin 4) (n : ℕ) where
  trace : Matrix (Port p) (Fin n) ℚ
  work : Fin n → ℚ
  gram : Matrix (Fin n) (Fin n) ℚ
  field : Fin n → ℚ
  traceWords : ReplayMat trace
  workWords : ReplayVec work
  gramWords : ReplayMat gram

private def fullTrial (tables : Tables) (p : Fin 4) : Trial p (localWidth p) :=
  ⟨trace p, WhitneyPatchChainAssembly.work p 0, WhitneyPatchChainAssembly.gram p, fun i => field (localEdge p i),
    matrixWords (trace p), tables.work p 0, tables.gram p⟩

private def reducedTrial (tables : Tables) (p : Fin 4) : Trial p (reducedWidth p) :=
  let checked := prepare tables p
  ⟨reducedTrace p, reducedWork p 0, reducedGram p, reducedField p,
    fun i j => checked.map fun c => c.trace i j,
    fun j => checked.map fun c => c.work 0 j,
    fun i j => checked.map fun c => c.curl i j⟩

private def Trial.workValue {p : Fin 4} {n : ℕ} (t : Trial p n) : Option (Exact (t.work ⬝ᵥ t.field)) :=
  WhitneyChainWordReplay.dot t.workWords (vectorWords t.field)

private def Trial.traceValue {p : Fin 4} {n : ℕ} (t : Trial p n) (e : TargetEdge) : ℚ :=
  (traceIndex p e).elim 0 fun i => (t.trace *ᵥ t.field) i

private def Trial.traceWord {p : Fin 4} {n : ℕ} (t : Trial p n) (e : TargetEdge) :
    Option (Exact (t.traceValue e)) :=
  match h : traceIndex p e with
  | none => none
  | some i =>
    (WhitneyChainWordReplay.dot (t.traceWords i) (vectorWords t.field)).map fun x =>
      x.reindex (by simp only [Trial.traceValue, h, Option.elim_some, Matrix.mulVec])

private def Trial.energyFrom {p : Fin 4} {n : ℕ} (t : Trial p n) {before : ℚ} (subtotal : Exact before) :
    Option (Exact (before + t.field ⬝ᵥ (t.gram *ᵥ t.field))) :=
  WhitneyChainWordReplay.energyFrom subtotal t.gramWords (vectorWords t.field)

private def Trial.equilibrium {p : Fin 4} {n : ℕ} (t : Trial p n)
    {reaction : Port p → ℚ} (force : ReplayVec reaction) :
    Option (PLift (∀ j, (t.gram *ᵥ t.field) j =
      t.work j * covector + ((fun i => t.trace i j) ⬝ᵥ reaction))) :=
  checkAll fun j => do
    let action ← WhitneyChainWordReplay.dot (t.gramWords j) (vectorWords t.field)
    let work ← WhitneyChainWordReplay.columnDot (fun (_ : Fin 1) => t.workWords) j
      (vectorWords (fun (_ : Fin 1) => covector))
    let reaction ← WhitneyChainWordReplay.columnDot t.traceWords j force
    let work := work.reindex
      (show ((fun (_ : Fin 1) => t.work j) ⬝ᵥ fun _ => covector) = t.work j * covector by
        simp [dotProduct])
    WhitneyChainWordReplay.balance action work reaction

private def totalWork {n : Fin 4 → ℕ} (trial : ∀ p, Trial p (n p)) :=
  Exact.sum fun p => (trial p).workValue

/-- Pass one accumulator through every row in patch order. -/
private def totalEnergy {n : Fin 4 → ℕ} (trial : ∀ p, Trial p (n p)) :
    Option (Exact (∑ p, (trial p).field ⬝ᵥ ((trial p).gram *ᵥ (trial p).field))) := do
  let a ← (trial 0).energyFrom Exact.zero
  let b ← (trial 1).energyFrom a
  let c ← (trial 2).energyFrom b
  let d ← (trial 3).energyFrom c
  return d.reindex (by rw [Fin.sum_univ_four]; ring)

private def overflowTrial (p : Fin 4) : Trial p 2 :=
  let gram : Matrix (Fin 2) (Fin 2) ℚ :=
    if p = 0 then !![1, 0; 0, 0] else if p = 1 then !![5, -3; -3, 2] else 0
  let field : Fin 2 → ℚ :=
    if p = 0 then ![1 / 2 ^ 63, 0] else if p = 1 then ![1, 1] else 0
  ⟨0, 0, gram, field, matrixWords 0, vectorWords 0, matrixWords gram⟩

/-- The first patch contributes `1/2^126`. The next adds rows `2` and `-1`.
The carried sum overflows at the first row. A separate subtotal hides that prefix. -/
theorem carried_energy_prefix_refused :
    (totalEnergy (n := fun _ => 2) overflowTrial).isSome = false ∧
    (Exact.sum (n := 4) fun p => (overflowTrial p).energyFrom Exact.zero).isSome = true := by
  decide +kernel

private def energyMatches {e : ℚ} (energy : Option (Exact e)) :
    Option (PLift (e = minimum)) := do
  (← energy).same (← word minimum)

private def matchingTrace {n : Fin 4 → ℕ} (trial : ∀ p, Trial p (n p)) :
    Option (PLift (∀ s i, (trial s.castSucc).traceValue (seamEdge s i) =
      (trial s.succ).traceValue (seamEdge s i))) :=
  checkAll fun s => checkAll fun i => do
    let e := seamEdge s i
    (← (trial s.castSucc).traceWord e).same (← (trial s.succ).traceWord e)

private def workMatches {b : ℚ} {n : Fin 4 → ℕ} (receipt : Option (Exact b)) (trial : ∀ p, Trial p (n p)) :
    Option (PLift ((∑ p, (trial p).work ⬝ᵥ (trial p).field) = b)) := do
  (← totalWork trial).same (← receipt)

private def pairingLimit {b e : ℚ} (receipt : Option (Exact b)) (energy : Option (Exact e)) (budget : ℚ) :
    Option (Exact (covector * b) × Exact (budget * e)) := do
  let pairing ← WhitneyChainWordReplay.dot (n := 1) (fun _ => receipt) (fun _ => word covector)
  return (pairing.reindex (by simp [dotProduct, mul_comm]), ← (← word budget).mul (← energy))

private def primalAt {e : ℚ} (energy : Option (Exact e)) (budget : ℚ) : Option (Result (Option Bool)) := do
  return (← energy).atMostResult (← word budget)

private def strictAt {b e : ℚ} (receipt : Option (Exact b)) (energy : Option (Exact e)) (budget : ℚ) :
    Option (Result (Option Bool)) :=
  (pairingLimit receipt energy budget).map fun (p, l) => p.strictPointResult l

private instance (result : Option (Result (Option Bool))) (flag : Bool) :
    Decidable (result = some (.ok (some flag))) := by
  cases result with
  | none => exact isFalse (by simp)
  | some result => cases result with
    | fail _ => exact isFalse (by simp)
    | div => exact isFalse (by simp)
    | ok result => cases result with
      | none => exact isFalse (by simp)
      | some got => exact decidable_of_iff (got = flag) (by simp)

private structure Acceptance {n : Fin 4 → ℕ} (receipt : Option (Exact originalWork))
    (trial : ∀ p, Trial p (n p)) : Prop where
  work : (workMatches receipt trial).isSome
  trace : (matchingTrace trial).isSome
  equilibrium : ∀ p, ((trial p).equilibrium (traceForceWords p)).isSome
  energy : (energyMatches (totalEnergy trial)).isSome
  primal : primalAt (totalEnergy trial) minimum = some (.ok (some true))
  primalBelow : primalAt (totalEnergy trial) belowMinimum = some (.ok (some false))
  strict : strictAt receipt (totalEnergy trial) minimum = some (.ok (some false))
  strictBelow : strictAt receipt (totalEnergy trial) belowMinimum = some (.ok (some true))

theorem full_replays : Acceptance (moment assembled) (fullTrial assembled) := by
  rw [assembled_eq]
  constructor <;> decide +kernel

theorem reduced_replays : Acceptance (moment assembled) (reducedTrial assembled) := by
  rw [assembled_eq]
  constructor <;> decide +kernel

theorem reduced_work_replays : (∑ p, reducedWork p 0 ⬝ᵥ reducedField p) = originalWork :=
  ((workMatches _ _).get reduced_replays.work).down

theorem reduced_trace_replays (s : Fin 3) (i : SeamColumn s) :
    (traceIndex s.castSucc (seamEdge s i)).elim 0 (reducedTrace s.castSucc *ᵥ reducedField s.castSucc) =
      (traceIndex s.succ (seamEdge s i)).elim 0 (reducedTrace s.succ *ᵥ reducedField s.succ) :=
  ((matchingTrace _).get reduced_replays.trace).down s i

theorem reduced_equilibrium_replays (p : Fin 4) (j : Kept p) :
    (reducedGram p *ᵥ reducedField p) j =
      reducedWork p 0 j * covector + ((fun i => reducedTrace p i j) ⬝ᵥ traceForce p) :=
  (((reducedTrial assembled p).equilibrium _).get (reduced_replays.equilibrium p)).down j

def reducedEnergy : ℚ := ∑ p, reducedField p ⬝ᵥ (reducedGram p *ᵥ reducedField p)

theorem energy_replays : reducedEnergy = minimum :=
  ((energyMatches _).get reduced_replays.energy).down

private theorem primalAt_sound {e : ℚ} (energy : Option (Exact e)) (budget : ℚ)
    (h : primalAt energy budget = some (.ok (some true))) : e ≤ budget := by
  unfold primalAt at h
  obtain _ | eWord := energy
  · simp at h
  cases b : word budget with
  | none => simp [b] at h
  | some bWord =>
    have run : eWord.word.at_most bWord.word = .ok (some true) := by
      simpa [b, Exact.atMostResult_eq] using h
    simpa only [eWord.exact, bWord.exact] using EllipsoidCurlVerifiedChecks.at_most_sound
      eWord.valid bWord.valid run

private theorem strictAt_sound {b e : ℚ} (receipt : Option (Exact b)) (energy : Option (Exact e))
    (budget : ℚ) (h : strictAt receipt energy budget = some (.ok (some true))) :
    budget * e < (covector * b)^2 := by
  unfold strictAt at h
  cases eq : pairingLimit receipt energy budget with
  | none => simp [eq] at h
  | some words =>
    obtain ⟨pairing, threshold⟩ := words
    rw [eq, Option.map_some, Option.some.injEq] at h
    change pairing.strictPointResult threshold = .ok (some true) at h
    rw [Exact.strictPointResult_eq] at h
    simpa only [pairing.exact, threshold.exact] using
      EllipsoidCurlVerifiedChecks.strict_point_sound threshold.valid h

theorem upper_replays : reducedEnergy ≤ minimum :=
  primalAt_sound _ _ reduced_replays.primal

theorem strict_replays : belowMinimum * reducedEnergy < (covector * originalWork)^2 :=
  strictAt_sound _ _ _ reduced_replays.strictBelow

/-- Retargeting the RHS or dropping an interior reaction cannot pass replay. -/
theorem altered_inputs_rejected :
    (workMatches (word (-originalWork)) (reducedTrial assembled)).isSome = false ∧
      ((reducedTrial assembled 1).equilibrium
        (vectorWords (fun i => -incoming 1 (traceEdge 1 i)))).isSome = false := by
  rw [assembled_eq]
  decide +kernel

private def copiedSourceTrial (tables : Tables) (p : Fin 4) : Trial p (localWidth p) :=
  { fullTrial tables p with field := fun i => sourceCoefficients (localEdge p i) }

/-- Evaluating copied source coefficients in the target frame gives a different signed work. -/
theorem copied_source_rejected :
    (workMatches (word (109 / 160)) (copiedSourceTrial assembled)).isSome = true ∧
    (workMatches (moment assembled) (copiedSourceTrial assembled)).isSome = false := by
  rw [assembled_eq]
  decide +kernel

private def traceOnly (tables : Tables) (p : Fin 4) (fits : traceWidth p ≤ reducedWidth p) : Bool :=
  let L : Matrix (Column p) (Port p) ℚ := fun i j => liftMatrix p i (j.castLE fits)
  (WhitneyPatchChartReplay.check
    ⟨matrixWords (trace p), tables.work p, tables.gram p, matrixWords L⟩
    ⟨fun i => .inl i, fun _ _ => rfl⟩).isSome

/-- Each endpoint has an independent signed work row beyond its trace. -/
theorem endpoint_trace_only_rejected :
    traceOnly assembled 0 (by decide) = false ∧ traceOnly assembled 3 (by decide) = false := by
  rw [assembled_eq]
  decide +kernel

end Max.WhitneyPatchChainReplay

/-- info: 'Max.WhitneyPatchChainReplay.charts_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.charts_replay

/-- info: 'Max.WhitneyPatchChainReplay.receipt_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.receipt_replays

/-- info: 'Max.WhitneyPatchChainReplay.full_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.full_replays

/-- info: 'Max.WhitneyPatchChainReplay.reduced_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.reduced_replays

/-- info: 'Max.WhitneyPatchChainReplay.carried_energy_prefix_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.carried_energy_prefix_refused

/-- info: 'Max.WhitneyPatchChainReplay.altered_inputs_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.altered_inputs_rejected

/-- info: 'Max.WhitneyPatchChainReplay.copied_source_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.copied_source_rejected

/-- info: 'Max.WhitneyPatchChainReplay.endpoint_trace_only_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChainReplay.endpoint_trace_only_rejected
