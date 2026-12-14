import Max.Whitney.WhitneyPatchTreeAssembly
import Max.Whitney.WhitneyPatchChartReplay
import Max.Fracture.FrozenWorkReplay
import Max.Whitney.WhitneyChainWordReplay

/-! Signed receipt, full and stationary reduced budget replay of the branching tree in seam and
patch order. Each patch balances its child reactions minus its parent reaction. -/

namespace Max.WhitneyPatchTreeReplay

open Aeneas Aeneas.Std Matrix
open WhitneyPatchTreeMesh (SourceEdge TargetEdge)
open WhitneyPatchTreeAssembly (Column)
open WhitneyPatchTreeData (parent localWidth localEdge traceWidth traceEdge reducedWidth seamWidth
  seamEdge seamReaction retained lift field reducedField sourceGram sourceCoefficients originalWork
  covector gramWords gramDenominator sourceWords sourceDenominator momentWords momentDenominator
  minimum belowMinimum)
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
  fun i j => (retained p i).elim (fun a => trace p a j) (fun b => WhitneyPatchTreeAssembly.work p b j)

def liftMatrix (p : Fin 4) : Matrix (Column p) (Kept p) ℚ := Matrix.of (lift p)

def reducedTrace (p : Fin 4) := trace p * liftMatrix p
def reducedWork (p : Fin 4) := WhitneyPatchTreeAssembly.work p * liftMatrix p
def reducedGram (p : Fin 4) := (liftMatrix p)ᵀ * WhitneyPatchTreeAssembly.gram p * liftMatrix p

private structure Tables where
  source : ReplayVec sourceGram
  work : ∀ p, ReplayMat (WhitneyPatchTreeAssembly.work p)
  gram : ∀ p, ReplayMat (WhitneyPatchTreeAssembly.gram p)

private def assembled : Tables :=
  ⟨WhitneyPatchTreeAssembly.sourceWords, WhitneyPatchTreeAssembly.workWords,
    WhitneyPatchTreeAssembly.gramWords⟩

private def canonical : Tables :=
  ⟨vectorWords sourceGram, fun p => matrixWords (WhitneyPatchTreeAssembly.work p),
    fun p => matrixWords (WhitneyPatchTreeAssembly.gram p)⟩

private theorem assembled_eq : assembled = canonical := by
  have source := funext WhitneyPatchTreeAssembly.sourceWords_eq
  have work := funext fun p => funext fun i => funext fun j => WhitneyPatchTreeAssembly.workWords_eq p i j
  have gram := funext fun p => funext fun i => funext fun j => WhitneyPatchTreeAssembly.gramWords_eq p i j
  unfold assembled canonical
  rw [source, work, gram]
  rfl

private def prepare (tables : Tables) (p : Fin 4) :
    Option (Checked (trace p) (WhitneyPatchTreeAssembly.work p) (WhitneyPatchTreeAssembly.gram p)
      (projection p) (liftMatrix p)) :=
  WhitneyPatchChartReplay.check
    ⟨matrixWords (trace p), tables.work p, tables.gram p, matrixWords (liftMatrix p)⟩
    ⟨retained p, fun _ _ => rfl⟩

theorem charts_replay : ∀ p, (prepare assembled p).isSome := by
  rw [assembled_eq]
  decide +kernel

def chartIdentities (p : Fin 4) :
    Identities (trace p) (WhitneyPatchTreeAssembly.work p) (WhitneyPatchTreeAssembly.gram p)
      (projection p) (liftMatrix p) := ((prepare assembled p).get (charts_replay p)).identities

private abbrev sourceColumns : Usize := 9#usize

private def registeredGram : SourceEdge → ℚ :=
  FrozenWorkReplay.gramRat sourceColumns gramWords gramDenominator 1 0

private def registeredSource : SourceEdge → ℚ :=
  FrozenWorkReplay.vector64 sourceWords sourceDenominator WhitneyPatchTreeData.sourceEdgeCount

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

/-- The signed reaction of seam `s` at a global edge, or zero off the seam. -/
def reactionAt (s : Fin 3) (e : TargetEdge) : ℚ :=
  ((List.finRange (seamWidth s)).find? fun i => seamEdge s i == e).elim 0 (seamReaction s)

/-- The child seams of each patch in increasing seam order, as indexed at admission. -/
def childSeams (p : Fin 4) : List (Fin 3) := (List.finRange 3).filter fun s => parent s == p

/-- The parent seam reaction of each patch, or zero at the root. -/
def incomingOf (r : Fin 3 → TargetEdge → ℚ) : Fin 4 → TargetEdge → ℚ := Fin.cons (fun _ => 0) r

def outgoing (p : Fin 4) (e : TargetEdge) : ℚ := ((childSeams p).map fun s => reactionAt s e).sum
def incoming : Fin 4 → TargetEdge → ℚ := incomingOf reactionAt

def traceForce (p : Fin 4) (i : Port p) : ℚ := outgoing p (traceEdge p i) - incoming p (traceEdge p i)

/-- Add the later child reactions to the running word in seam order. -/
private def addLater (r : Fin 3 → TargetEdge → ℚ) (e : TargetEdge) {a : ℚ} (total : Exact a) :
    (rest : List (Fin 3)) → Option (Exact (a + (rest.map fun s => r s e).sum))
  | [] => some (total.reindex (by simp))
  | s :: rest => do
    let next ← total.add (← word (r s e))
    let out ← addLater r e next rest
    return out.reindex (by simp [add_assoc])

/-- Start from the first child reaction, or from zero on a leaf. -/
private def outgoingWord (r : Fin 3 → TargetEdge → ℚ) (e : TargetEdge) :
    (seams : List (Fin 3)) → Option (Exact ((seams.map fun s => r s e).sum))
  | [] => some (Exact.zero.reindex (by simp))
  | first :: rest => do
    let out ← addLater r e (← word (r first e)) rest
    return out.reindex (by simp)

/-- The listed child reactions minus the parent reaction, with one final subtraction. -/
private def forceFrom (r : Fin 3 → TargetEdge → ℚ) (seams : List (Fin 3)) (p : Fin 4)
    (e : TargetEdge) :
    Option (Exact ((seams.map fun s => r s e).sum - incomingOf r p e)) := do
  (← outgoingWord r e seams).sub (← word (incomingOf r p e))

private def traceForceWords (p : Fin 4) : ReplayVec (traceForce p) :=
  fun i => forceFrom reactionAt (childSeams p) p (traceEdge p i)

private structure Trial (p : Fin 4) (n : ℕ) where
  trace : Matrix (Port p) (Fin n) ℚ
  work : Fin n → ℚ
  gram : Matrix (Fin n) (Fin n) ℚ
  field : Fin n → ℚ
  traceWords : ReplayMat trace
  workWords : ReplayVec work
  gramWords : ReplayMat gram

private def fullTrial (tables : Tables) (p : Fin 4) : Trial p (localWidth p) :=
  ⟨trace p, WhitneyPatchTreeAssembly.work p 0, WhitneyPatchTreeAssembly.gram p,
    fun i => field (localEdge p i), matrixWords (trace p), tables.work p 0, tables.gram p⟩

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

private def energyMatches {e : ℚ} (energy : Option (Exact e)) :
    Option (PLift (e = minimum)) := do
  (← energy).same (← word minimum)

/-- Seam `s` compares the parent trace with the trace of patch `s + 1`. -/
private def matchingTrace {n : Fin 4 → ℕ} (trial : ∀ p, Trial p (n p)) :
    Option (PLift (∀ s i, (trial (parent s)).traceValue (seamEdge s i) =
      (trial s.succ).traceValue (seamEdge s i))) :=
  checkAll fun s => checkAll fun i => do
    let e := seamEdge s i
    (← (trial (parent s)).traceWord e).same (← (trial s.succ).traceWord e)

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

set_option maxHeartbeats 1000000 in
theorem reduced_replays : Acceptance (moment assembled) (reducedTrial assembled) := by
  rw [assembled_eq]
  constructor <;> decide +kernel

theorem reduced_work_replays : (∑ p, reducedWork p 0 ⬝ᵥ reducedField p) = originalWork :=
  ((workMatches _ _).get reduced_replays.work).down

theorem reduced_trace_replays (s : Fin 3) (i : SeamColumn s) :
    (traceIndex (parent s) (seamEdge s i)).elim 0 (reducedTrace (parent s) *ᵥ reducedField (parent s)) =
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

/-- Retargeting the RHS or dropping the hub's child reactions cannot pass replay. -/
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
    (workMatches (word (-47 / 1080)) (copiedSourceTrial assembled)).isSome = true ∧
    (workMatches (moment assembled) (copiedSourceTrial assembled)).isSome = false := by
  rw [assembled_eq]
  decide +kernel

private def traceOnly (tables : Tables) (p : Fin 4) (fits : traceWidth p ≤ reducedWidth p) : Bool :=
  let L : Matrix (Column p) (Port p) ℚ := fun i j => liftMatrix p i (j.castLE fits)
  (WhitneyPatchChartReplay.check
    ⟨matrixWords (trace p), tables.work p, tables.gram p, matrixWords L⟩
    ⟨fun i => .inl i, fun _ _ => rfl⟩).isSome

/-- The root and both leaves have an independent signed work row beyond their traces. -/
theorem outer_trace_only_rejected :
    traceOnly assembled 0 (by decide) = false ∧ traceOnly assembled 2 (by decide) = false ∧
      traceOnly assembled 3 (by decide) = false := by
  rw [assembled_eq]
  decide +kernel

/-- At one hub edge, the parent reaction and the first child reaction are both `1/(2^64 - 1)`
and the second child reaction is `1/(2^64 - 2)`, as in the Rust regression. -/
private def cancelAt (s : Fin 3) (_ : TargetEdge) : ℚ :=
  if s = 2 then 1 / (2 ^ 64 - 2) else 1 / (2 ^ 64 - 1)

/-- The reversed order: subtract the parent reaction from zero, then add the children. -/
private def parentFirst (r : Fin 3 → TargetEdge → ℚ) (seams : List (Fin 3)) (p : Fin 4)
    (e : TargetEdge) : Option (Exact (-incomingOf r p e + (seams.map fun s => r s e).sum)) := do
  let start ← Exact.zero.sub (← word (incomingOf r p e))
  let out ← addLater r e start seams
  return out.reindex (by simp)

/-- The mirrored hub force sums both child reactions before the parent reaction, so their
checked sum is refused. Subtracting the parent first would cancel the first child and keep a
word. -/
theorem hub_children_before_parent :
    (forceFrom cancelAt (childSeams 1) 1 0).isSome = false ∧
      (parentFirst cancelAt (childSeams 1) 1 0).isSome = true := by
  decide +kernel

/-- Three child reactions `1/(2^64 - 2)`, `1/(2^64 - 1)` and `-1/(2^64 - 1)` in seam order,
as in the Rust regression. -/
private def siblingsAt (s : Fin 3) (_ : TargetEdge) : ℚ :=
  if s = 0 then 1 / (2 ^ 64 - 2) else if s = 1 then 1 / (2 ^ 64 - 1) else -1 / (2 ^ 64 - 1)

/-- The child index lists seams in increasing order, and the mirrored sum adds them in that
order, so the first two words overflow. In reverse order the last two cancel first and the
sum keeps a word. -/
theorem children_in_seam_order :
    childSeams 1 = [1, 2] ∧
      (forceFrom siblingsAt (List.finRange 3) 0 0).isSome = false ∧
      (forceFrom siblingsAt (List.finRange 3).reverse 0 0).isSome = true := by
  decide +kernel

end Max.WhitneyPatchTreeReplay

/-- info: 'Max.WhitneyPatchTreeReplay.charts_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.charts_replay

/-- info: 'Max.WhitneyPatchTreeReplay.receipt_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.receipt_replays

/-- info: 'Max.WhitneyPatchTreeReplay.full_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.full_replays

/-- info: 'Max.WhitneyPatchTreeReplay.reduced_replays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.reduced_replays

/-- info: 'Max.WhitneyPatchTreeReplay.altered_inputs_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.altered_inputs_rejected

/-- info: 'Max.WhitneyPatchTreeReplay.copied_source_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.copied_source_rejected

/-- info: 'Max.WhitneyPatchTreeReplay.outer_trace_only_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.outer_trace_only_rejected

/-- info: 'Max.WhitneyPatchTreeReplay.hub_children_before_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.hub_children_before_parent

/-- info: 'Max.WhitneyPatchTreeReplay.children_in_seam_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchTreeReplay.children_in_seam_order
