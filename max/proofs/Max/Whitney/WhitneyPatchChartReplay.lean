import Max.Whitney.EllipsoidCurlReplay
import Max.Heat.PatchCurlChartSoundness
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Replay of the retained-row chart checks. The full block entries and lift
are the leaves. Every product uses the captured rational operations in the
native index order. -/

namespace Max.WhitneyPatchChartReplay

open Matrix
open EllipsoidCurlReceiptSoundness (Mat)
open EllipsoidCurlReplay (ReplayMat dotEntries)
open EllipsoidCurlVerifiedChecks (Exact checkAll)

set_option autoImplicit false

variable {t w n k : ℕ}

/-- A projection row comes from the full trace or the original signed work map. -/
structure Selection (T : Mat t n ℚ) (W : Mat w n ℚ) (P : Mat k n ℚ) where
  ports : Fin k → Fin t ⊕ Fin w
  row : ∀ i j, (ports i).elim (fun a => T a j) (fun b => W b j) = P i j

/-- Exact input entries in the registered native row and column orders. -/
structure Inputs (T : Mat t n ℚ) (W : Mat w n ℚ) (A : Mat n n ℚ) (L : Mat n k ℚ) where
  trace : ReplayMat T
  work : ReplayMat W
  curl : ReplayMat A
  lift : ReplayMat L

variable {F : Type*} [CommRing F]

/-- Successful replay certifies the full identities, including the discarded
columns and every original work row. -/
structure Identities (T : Mat t n F) (W : Mat w n F) (A : Mat n n F)
    (P : Mat k n F) (L : Mat n k F) : Prop where
  rightInverse : P * L = 1
  traceFactor : T = T * L * P
  workFactor : W = W * L * P
  stationary : Lᵀ * A = Lᵀ * A * L * P

/-- The three reduced tables retain the exact words produced by replay. -/
structure Checked (T : Mat t n ℚ) (W : Mat w n ℚ) (A : Mat n n ℚ)
    (P : Mat k n ℚ) (L : Mat n k ℚ) where
  identities : Identities T W A P L
  trace : ∀ i j, Exact ((T * L) i j)
  work : ∀ i j, Exact ((W * L) i j)
  curl : ∀ i j, Exact ((Lᵀ * A * L) i j)

private def Selection.entries {T : Mat t n ℚ} {W : Mat w n ℚ} {P : Mat k n ℚ}
    (choice : Selection T W P) (trace : ReplayMat T) (work : ReplayMat W) : ReplayMat P :=
  fun i j =>
    let selected (port : Fin t ⊕ Fin w) :
        Option (Exact (port.elim (fun a => T a j) (fun b => W b j))) :=
      match port with
      | .inl a => trace a j
      | .inr b => work b j
    (selected (choice.ports i)).map fun x => x.reindex (choice.row i j)

private def product {r s d : ℕ} {A : Mat r s ℚ} {B : Mat s d ℚ}
    (left : ReplayMat A) (right : ReplayMat B) : ReplayMat (A * B) :=
  fun i j => dotEntries (left i) (fun q => right q j)

private def identity : ReplayMat (1 : Mat k k ℚ) :=
  fun i j => if h : i = j then
    some (Exact.one.reindex (by
      subst j
      exact (Matrix.one_apply_eq i).symm))
  else some (Exact.zero.reindex (Matrix.one_apply_ne h).symm)

/-- Materialize finite dependent entries in increasing index order. -/
def collect : {r : ℕ} → {X : Fin r → Type} →
    (∀ i, Option (X i)) → Option (∀ i, X i)
  | 0, _, _ => some fun i => i.elim0
  | r + 1, X, entry => do
    let earlier ← collect (X := fun i => X i.castSucc) (fun i => entry i.castSucc)
    let last ← entry (Fin.last r)
    return Fin.lastCases last earlier

/-- Freeze each computed table in row-major order before the next check. -/
private def materialize {r d : ℕ} {A : Mat r d ℚ} (data : ReplayMat A) :
    Option (∀ i j, Exact (A i j)) :=
  collect (X := fun i => ∀ j, Exact (A i j)) (fun i => collect (data i))

private def replayEntries {r d : ℕ} {A : Mat r d ℚ}
    (entries : ∀ i j, Exact (A i j)) : ReplayMat A :=
  fun i j => some (entries i j)

private def sameEntries {r d : ℕ} {A B : Mat r d ℚ}
    (left : ReplayMat A) (right : ReplayMat B) : Option (PLift (A = B)) := do
  let checks ← checkAll fun i => checkAll fun j => do (← left i j).same (← right i j)
  return ⟨Matrix.ext fun i j => checks.down i j⟩

/-- Replay PL = I and the completeness and stationarity checks in the native
phase order. Projection entries reuse the words of the selected full rows. -/
def check {T : Mat t n ℚ} {W : Mat w n ℚ} {A : Mat n n ℚ} {P : Mat k n ℚ}
    {L : Mat n k ℚ} (input : Inputs T W A L) (choice : Selection T W P) :
    Option (Checked T W A P L) := do
  if k > n then failure
  let projection ← materialize (choice.entries input.trace input.work)
  let lift ← materialize input.lift
  let projectionWords := replayEntries projection
  let liftWords := replayEntries lift
  let rightInverse ← sameEntries (product projectionWords liftWords) identity
  let trace ← materialize (product input.trace liftWords)
  let work ← materialize (product input.work liftWords)
  let traceFactor ← sameEntries (product (replayEntries trace) projectionWords) input.trace
  let workFactor ← sameEntries (product (replayEntries work) projectionWords) input.work
  let adjoint ← materialize (product (A := Lᵀ) (fun i j => some (lift j i)) input.curl)
  let adjointWords := replayEntries adjoint
  let curl ← materialize (product adjointWords liftWords)
  let stationary ← sameEntries (product (replayEntries curl) projectionWords) adjointWords
  return {
    identities := ⟨rightInverse.down, traceFactor.down.symm, workFactor.down.symm, stationary.down.symm⟩
    trace
    work
    curl
  }

/-- The identities also hold after embedding the checked coordinates in a field
such as the reals. -/
theorem Identities.map {G : Type*} [CommRing G] {T : Mat t n F} {W : Mat w n F}
    {A : Mat n n F} {P : Mat k n F} {L : Mat n k F} (h : Identities T W A P L)
    (f : F →+* G) : Identities (T.map f) (W.map f) (A.map f) (P.map f) (L.map f) := by
  constructor
  · simpa only [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] using
      congrArg (fun M => M.map f) h.rightInverse
  · simpa only [Matrix.map_mul] using congrArg (fun M => M.map f) h.traceFactor
  · simpa only [Matrix.map_mul] using congrArg (fun M => M.map f) h.workFactor
  · have transpose : Lᵀ.map f = (L.map f)ᵀ := Matrix.ext fun _ _ => rfl
    simpa only [Matrix.map_mul, transpose] using congrArg (fun M => M.map f) h.stationary

section Chart

variable {K : Type*} [Field K] {T : Mat t n K} {W : Mat w n K}
  {A : Mat n n K} {P : Mat k n K} {L : Mat n k K}

private theorem liftedForm (s : Fin k → K) (v : Fin n → K) :
    A.toBilin' (L *ᵥ s) v = s ⬝ᵥ ((Lᵀ * A) *ᵥ v) := by
  rw [Matrix.toBilin'_apply', ← mulVec_mulVec, dotProduct_mulVec s, vecMul_transpose]

/-- Interpret the checked matrices as linear and bilinear maps on coordinate
bases. The chart uses the submitted lift. -/
noncomputable def Identities.toChart (h : Identities T W A P L) :
    PatchCurlChartSoundness.Chart A.toBilin' T.mulVecLin W.mulVecLin P.mulVecLin := by
  refine PatchCurlChartSoundness.Chart.ofBasis (Pi.basisFun K (Fin n))
    (Pi.basisFun K (Fin k)) L.mulVecLin ?_ ?_ ?_ ?_
  · intro j
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, mulVec_mulVec, h.rightInverse, one_mulVec]
  · intro i
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc]
    exact congrArg (fun M => M *ᵥ Pi.basisFun K (Fin n) i) h.traceFactor
  · intro i
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc]
    exact congrArg (fun M => M *ᵥ Pi.basisFun K (Fin n) i) h.workFactor
  · intro j i
    simp only [Matrix.mulVecLin_apply, liftedForm, mulVec_mulVec, ← Matrix.mul_assoc]
    exact congrArg (fun M => Pi.basisFun K (Fin k) j ⬝ᵥ (M *ᵥ Pi.basisFun K (Fin n) i)) h.stationary

end Chart

private def rat {r d : ℕ} (A : Mat r d ℤ) : Mat r d ℚ := A.map (Int.castRingHom ℚ)

private def words {r d : ℕ} (A : Mat r d ℤ) : ReplayMat (rat A) :=
  fun i j => (Exact.decode (A i j, 1)).map fun x => x.reindex (by simp [rat])

private def testTrace : Mat 1 2 ℤ := !![1, 0]
private def testLift : Mat 2 1 ℤ := !![1; 0]

private def testChart (work : Mat 1 2 ℤ) : Bool :=
  (check (P := rat testTrace)
    ⟨words testTrace, words work, words (1 : Mat 2 2 ℤ), words testLift⟩
    ⟨fun i => .inl i, fun _ _ => rfl⟩).isSome

/-- The same stationary lift succeeds for a zero work row and fails when the
original work observes the discarded coordinate. -/
theorem omitted_work_rejected :
    testChart !![0, 0] = true ∧ testChart !![0, 1] = false := by decide +kernel

private def large : ℤ := 2 ^ 32

private def smallTrace : Mat 1 1 ℚ := fun _ _ => 1 / (large : ℚ)
private def largeLift : Mat 1 1 ℤ := fun _ _ => large

private def retainedCurlNumerator : Option ℤ := do
  let tables ← check (P := smallTrace)
    ⟨fun _ _ => Exact.decode (1, large), words (1 : Mat 1 1 ℤ),
      words (1 : Mat 1 1 ℤ), words largeLift⟩
    ⟨fun i => .inl i, fun _ _ => rfl⟩
  return (tables.curl 0 0).word.numerator.val

/-- The replay retains a computed numerator beyond the signed input word range. -/
theorem wide_reduced_word_retained :
    retainedCurlNumerator = some (2 ^ 64) := by decide +kernel

end Max.WhitneyPatchChartReplay

/-- info: 'Max.WhitneyPatchChartReplay.check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChartReplay.check

/-- info: 'Max.WhitneyPatchChartReplay.Identities.map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChartReplay.Identities.map

/-- info: 'Max.WhitneyPatchChartReplay.Identities.toChart' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChartReplay.Identities.toChart

/-- info: 'Max.WhitneyPatchChartReplay.omitted_work_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChartReplay.omitted_work_rejected

/-- info: 'Max.WhitneyPatchChartReplay.wide_reduced_word_retained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyPatchChartReplay.wide_reduced_word_retained
