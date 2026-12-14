import Max.Heat.BranchHeatBoundedReplay

/-! Executable controls for the bounded dense root-cover walk. -/

namespace Max.BranchHeatBoundedReplay

open BranchHeatRootCover
open BranchHeatProjection (Endpoints HeatScale)
open BranchHeatRealProjection (Reading Transcript)
open Polynomial
open private multiplyFloorSlope from Max.Heat.BranchHeatBoundedReplay

set_option autoImplicit false

private abbrev columns := RepeatedRootContact.columns
private abbrev known := RepeatedRootContact.cover

private theorem inKnownRecord {k : ℕ} (r : Isolator k) (lo : r.lo = -1) (hi : r.hi = 1) :
    (intervalRoots (columns 0) r).card = 1 := by
  have same : r.interval = (known.records 0).interval := by
    have knownLo : (known.records 0).lo = -1 := rfl
    have knownHi : (known.records 0).hi = 1 := rfl
    simp only [Isolator.interval, lo, hi, knownLo, knownHi]
  have equal : intervalRoots (columns 0) r = intervalRoots (columns 0) (known.records 0) := by
    ext x
    simp only [intervalRoots, Finset.mem_filter, same]
  exact (congrArg Finset.card equal).trans (known.local_correct 0 0).symm

/-- This small exact kernel recognizes only the repeated-root fixture. Its count values
are executable and their correctness comes from the existing algebraic control. -/
private def fixtureKernel : RootKernel where
  total stage p _ :=
    .step ⟨stage, 0, 4, 1⟩ fun () =>
      if same : p = columns 0 then .done ⟨1, by rw [same]; exact known.total_correct 0⟩
      else .invalid (.rejected stage)
  localCount stage p _ r :=
    .step ⟨stage, 0, 4, 1⟩ fun () =>
      if same : p = columns 0 ∧ r.lo = -1 ∧ r.hi = 1 then
        .done ⟨1, by rw [same.1, inKnownRecord r same.2.1 same.2.2]⟩
      else .invalid (.rejected stage)
  gcdCount stage p q _ _ r :=
    .step ⟨stage, 0, 4, 1⟩ fun () =>
      if same : p = columns 0 ∧ q = columns 0 ∧ r.lo = -1 ∧ r.hi = 1 then
        .done ⟨1, by rw [same.1, same.2.1, EuclideanDomain.gcd_self,
          inKnownRecord r same.2.2.1 same.2.2.2]⟩
      else .invalid (.rejected stage)
  sign stage p sample :=
    Plan.perform ⟨stage, 0, 4, 1⟩ fun () => ⟨SignType.sign (p.eval sample.value), rfl⟩

private def unitIsolator (seed : ℕ) : RawIsolator :=
  ⟨seed, -1, 1, ⟨1, rfl⟩, ⟨1, rfl⟩⟩

private def evidence : Evidence := ⟨1, fun _ => some (unitIsolator 0)⟩

private def smallRun (e : Evidence) (profile : Profile) (accept : (Fin 1 → SignType) → Bool) :
    Except Failure (Bool × ℕ) :=
  ((verifyPredicate columns known.nonzero fixtureKernel e accept { extraWork := 1 }).run profile).map
    fun (decision, left) => (decision.isFit, left)

private def resourceOrder : Plan Bool :=
  Plan.perform ⟨.total 0, 2, 5, 7⟩ (fun () => true)

example : resourceOrder.run ⟨0, 4, 6⟩ = .error (.arithmeticRange (.total 0) 5 4) := rfl
example : resourceOrder.run ⟨0, 5, 6⟩ = .error (.storage (.total 0) 7 6) := rfl
example : resourceOrder.run ⟨2, 5, 7⟩ = .error (.work (.total 0) 3 2) := rfl
example : resourceOrder.run ⟨3, 5, 7⟩ = .ok (true, 0) := rfl

/-- Function-backed inputs can report oversized dimensions without allocating any tables. -/
example :
    (verifyCover (k := 2 ^ 96) (fun _ => columns 0) (fun _ => known.nonzero 0)
      fixtureKernel ⟨2 ^ 96, fun _ => none⟩).run ⟨0, 0, 0⟩ =
      .error (.shapeAdmission .columns) := rfl

example :
    (verifyCover columns known.nonzero fixtureKernel ⟨denseDimensionLimit, fun _ => none⟩).run
      ⟨0, 0, 0⟩ = .error (.shapeAdmission .rows) := rfl

/-- An empty cover still has one open sector and needs its result slot. -/
example :
    (verifyPredicate (k := 0) Fin.elim0 (fun i => i.elim0) fixtureKernel
      ⟨0, Fin.elim0⟩ (fun _ => false) { extraWork := 1 }).run ⟨100, 10, 0⟩ =
      .error (.storage .shape 1 0) := rfl

/-- Insufficient evidence capacity is refused before the first row is decoded. -/
example : smallRun ⟨1, fun _ => none⟩ ⟨100, 10, 13⟩ RepeatedRootContact.acceptsZero =
    .error (.storage .shape 14 13) := rfl

example : smallRun ⟨1, fun _ => none⟩ ⟨100, 10, 100⟩ RepeatedRootContact.acceptsZero =
    .error (.invalid (.malformed (.isolator 0))) := rfl

private def wideNegativeIsolator : RawIsolator :=
  ⟨0, -340282366920938463463374607431768211456, 1, ⟨129, rfl⟩, ⟨1, rfl⟩⟩

-- The admitted width alone refuses the wide negative endpoint before comparing rationals.
#guard decide (smallRun ⟨1, fun _ => some wideNegativeIsolator⟩ ⟨100, 64, 100⟩
  RepeatedRootContact.acceptsZero = .error (.arithmeticRange (.isolator 0) 130 64))

private def wideAdjacentEndpoint : ℚ := { num := -1, den := 4294967296 }

private def wideAdjacentEvidence : Evidence :=
  let width : RationalWidth wideAdjacentEndpoint := ⟨33, rfl⟩
  ⟨2, fun i => if i.val = 0 then
    some ⟨0, -1, wideAdjacentEndpoint, ⟨1, rfl⟩, width⟩
  else some ⟨0, wideAdjacentEndpoint, 1, width, ⟨1, rfl⟩⟩⟩

-- Each row fits the width cap. Their neighboring endpoints require a wider comparison.
#guard decide (smallRun wideAdjacentEvidence ⟨10000, 34, 100⟩ RepeatedRootContact.acceptsZero =
  .error (.arithmeticRange (.adjacent 1) 66 34))

/-- Adjacent overlap is rejected before any root count can be requested. -/
example : smallRun ⟨2, fun _ => some (unitIsolator 0)⟩ ⟨100, 4, 100⟩
    RepeatedRootContact.acceptsZero = .error (.invalid (.rejected (.adjacent 1))) := rfl

-- Omitting the root defeats the global total before any decision is returned.
#guard decide (smallRun ⟨0, Fin.elim0⟩ ⟨100, 10, 100⟩ RepeatedRootContact.acceptsZero =
    .error (.invalid (.rejected (.coverage 0))))

-- Both rejecting sectors fit this budget. The omitted section is the only fit.
#guard decide (smallRun evidence ⟨67, 10, 100⟩ RepeatedRootContact.acceptsZero =
    .error (.work (.cell 1) 5 0))

-- The exact zero at the repeated root survives membership and accepts the tie.
#guard decide (smallRun evidence ⟨83, 10, 100⟩ RepeatedRootContact.acceptsZero = .ok (true, 0))

-- A verified false has the same completion boundary as a verified true.
#guard decide (smallRun evidence ⟨83, 10, 100⟩ (fun _ => false) = .ok (false, 0))

private def wideScratchKernel : RootKernel :=
  { fixtureKernel with
    sign := fun stage p sample =>
      Plan.perform ⟨stage, 0, 4, 2⟩ fun () => ⟨SignType.sign (p.eval sample.value), rfl⟩ }

private def twoColumnRun (slots : ℕ) : Except Failure Bool :=
  let p : Columns 2 := fun _ => columns 0
  let nonzero : ∀ j, p j ≠ 0 := fun _ => known.nonzero 0
  let replay := verifyPredicate p nonzero wideScratchKernel evidence (fun s => decide (s 1 = 0))
    { extraWork := 1 }
  (replay.run ⟨200, 10, slots⟩).map fun (decision, _) => decision.isFit

-- Two slots admit either the sign vector or the kernel scratch. The sign call needs both.
#guard decide (twoColumnRun (denseSlots 2 1 + 2) =
  .error (.storage (.cell 0) (denseSlots 2 1 + 4) (denseSlots 2 1 + 2)))
#guard decide (twoColumnRun (denseSlots 2 1 + 4) = .ok true)

private def bufferedTie (signs : Fin 1 → SignType) : Bool :=
  let offset : ℕ := if signs 0 = 0 then 64 else 65
  let value := 64 + offset
  let codes := #[value, value + 2, value + 4]
  codes.contains 128

private def callbackRun (bits slots : ℕ) : Except Failure Bool :=
  let replay := verifyPredicate columns known.nonzero fixtureKernel evidence bufferedTie
    { extraWork := 16, bits := 8, slots := 8 }
  (replay.run ⟨200, bits, slots⟩).map fun (decision, _) => decision.isFit

-- The cover and first cell's signs already fit. The predicate needs the extra resources.
#guard decide (callbackRun 7 (denseSlots 1 1 + 9) = .error (.arithmeticRange (.cell 0) 8 7))
#guard decide (callbackRun 8 (denseSlots 1 1 + 8) =
  .error (.storage (.cell 0) (denseSlots 1 1 + 9) (denseSlots 1 1 + 8)))
#guard decide (callbackRun 8 (denseSlots 1 1 + 9) = .ok true)

private def twoRootColumn : ℚ[X] := ⟨{
  support := {1, 2}
  toFun := fun i => if i = 1 then -2 else if i = 2 then 1 else 0
  mem_support_toFun := fun i => by
    by_cases first : i = 1 <;> by_cases second : i = 2 <;> simp [first, second] }⟩

private theorem twoRootColumn_eq : twoRootColumn = X * (X - C 2) := by
  rw [show (X : ℚ[X]) * (X - C 2) = X ^ 2 - C 2 * X by ring]
  ext i
  by_cases first : i = 1 <;> by_cases second : i = 2 <;>
    simp [twoRootColumn, coeff_X_pow, coeff_C_mul, coeff_X, first, second, eq_comm]

private theorem twoRootNonzero : twoRootColumn ≠ 0 := by
  rw [twoRootColumn_eq]
  exact mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)

private theorem twoRootLocations : realRoots twoRootColumn = ({0, 2} : Finset ℝ) := by
  classical
  ext x
  rw [mem_realRoots twoRootNonzero]
  simp [twoRootColumn_eq, realEval, sub_eq_zero]

private def IsCoverageRecord {k : ℕ} (record : Isolator k) : Prop :=
  (record.lo = -1 ∧ record.hi = 1) ∨ (record.lo = 1 ∧ record.hi = 3)

private instance {k : ℕ} (record : Isolator k) : Decidable (IsCoverageRecord record) :=
  inferInstanceAs (Decidable ((_ = _ ∧ _ = _) ∨ (_ = _ ∧ _ = _)))

private theorem oneRootInCoverageRecord {k : ℕ} (record : Isolator k) (ok : IsCoverageRecord record) :
    (intervalRoots twoRootColumn record).card = 1 := by
  classical
  rcases ok with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;>
    norm_num [intervalRoots, twoRootLocations, Finset.filter_insert,
      Finset.filter_singleton, Isolator.interval, lo, hi]

private def coverageKernel : RootKernel where
  total stage p _ := .step ⟨stage, 0, 4, 1⟩ fun () =>
    if ok : p = twoRootColumn then .done ⟨2, by rw [ok, twoRootLocations]; simp⟩
    else .invalid (.rejected stage)
  localCount stage p _ r := .step ⟨stage, 0, 4, 1⟩ fun () =>
    if ok : p = twoRootColumn ∧ IsCoverageRecord r then
      .done ⟨1, by rw [ok.1]; exact (oneRootInCoverageRecord r ok.2).symm⟩
    else .invalid (.rejected stage)
  gcdCount stage p q _ _ r := .step ⟨stage, 0, 4, 1⟩ fun () =>
    if ok : p = twoRootColumn ∧ q = twoRootColumn ∧ IsCoverageRecord r then
      .done ⟨1, by
        rw [ok.1, ok.2.1, EuclideanDomain.gcd_self]
        exact (oneRootInCoverageRecord r ok.2.2).symm⟩
    else .invalid (.rejected stage)
  sign := fixtureKernel.sign

private def coverageEvidence : Evidence :=
  ⟨2, fun i => if i.val = 0 then some (unitIsolator 0) else some ⟨1, 1, 3, ⟨1, rfl⟩, ⟨2, rfl⟩⟩⟩

private def coverageRun (work : ℕ) : Except Failure ℕ :=
  let p : Columns 2 := fun _ => twoRootColumn
  let checked := verifyCover p (fun _ => twoRootNonzero) coverageKernel coverageEvidence
  (checked.run ⟨work, 10, 100⟩).map Prod.snd

-- Three work units could visit two rows and compare, but the two indexed reads per row also cost work.
#guard decide (coverageRun 110 = .error (.work (.coverage 1) 8 3))
#guard decide (coverageRun 115 = .ok 0)

private def reading (change : ℚ) (admitted : -1 < change) : Reading :=
  ⟨change, admitted, 0, 0, .closed, .closed, le_rfl⟩

private def oversizedTranscript : Transcript (2 ^ 96) where
  scale := ⟨1, by norm_num⟩
  reading := Fin.cases (reading 0 (by norm_num)) (fun _ => reading 1 (by norm_num))
  baseline := rfl
  edited := by
    intro i
    rw [Fin.cases_succ]
    exact one_ne_zero

private def unusedCompiler : Compiler oversizedTranscript .commonFit where
  outputSlots := 0
  build _ := .invalid (.rejected .reconstruction)

private def oversizedWidths : TranscriptWidths oversizedTranscript where
  scale := ⟨1, rfl⟩
  change j := ⟨1, by
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · simpa only [oversizedTranscript, Fin.cases_succ, reading] using
        (show 1 = rationalBits (1 : ℚ) from rfl)⟩

/-- An oversized function-backed transcript is refused before slope or compiler replay. -/
example : (verifyHeat oversizedWidths unusedCompiler fixtureKernel evidence).run ⟨0, 0, 0⟩ =
    .error (.shapeAdmission .edits) := rfl

private def wideTranscript : Transcript 1 where
  scale := ⟨4294967296, by norm_num⟩
  reading := Fin.cases (reading 0 (by norm_num)) (fun _ => reading 4294967296 (by norm_num))
  baseline := rfl
  edited := by
    intro i
    rw [Fin.cases_succ]
    change (4294967296 : ℚ) ≠ 0
    norm_num

private def checkSlope : Compiler wideTranscript .commonFit where
  outputSlots := 40
  build slopes := .step ⟨.reconstruction, 0, 66, 15⟩ fun () =>
    if (slopes 1).val = 18446744073709551616 then .invalid (.rejected .shape)
    else .invalid (.malformed .reconstruction)

private def wideWidths : TranscriptWidths wideTranscript where
  scale := ⟨33, rfl⟩
  change j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨1, rfl⟩
    · exact ⟨33, by simpa only [wideTranscript, Fin.cases_succ, reading] using
        (show 33 = rationalBits (4294967296 : ℚ) from rfl)⟩

/-- The decoded row count is checked before reconstructing the query. -/
example : (verifyHeat wideWidths checkSlope fixtureKernel ⟨denseDimensionLimit, fun _ => none⟩).run
    ⟨0, 0, 0⟩ = .error (.shapeAdmission .rows) := rfl

private def wideRun (bits slots : ℕ) : Except Failure Bool :=
  let replay := verifyHeat wideWidths checkSlope fixtureKernel evidence
  (replay.run ⟨2000000, bits, slots⟩).map fun (complete, _) => complete.decision.isFit

-- The initial debit reserves all 40 output slots and four slope slots before the compiler runs.
#guard decide (wideRun 66 43 = .error (.storage .reconstruction 44 43))
-- Compiler scratch is live alongside both reservations.
#guard decide (wideRun 66 58 = .error (.storage .reconstruction 59 58))

-- The 33-bit operands fit, but the product for the second floor atom does not fit 48 bits.
#guard decide (wideRun 48 59 = .error (.arithmeticRange (.floorSlope 1) 66 48))
-- With adequate width the exact 65-bit coefficient reaches the compiler continuation.
#guard decide (wideRun 66 59 = .error (.invalid (.rejected .shape)))

private def fractionalScale : ℚ := { num := 13, den := 6 }
private def fractionalChange : ℚ := { num := -3, den := 13 }
private def cancelledProduct : ℚ := { num := -1, den := 2 }

private def crossCancel (work slots : ℕ) : Except Failure (ℚ × ℕ) :=
  let multiply := multiplyFloorSlope (scale := fractionalScale) (change := fractionalChange)
    (.floorSlope 1) ⟨4, rfl⟩ ⟨4, rfl⟩
  (multiply.run ⟨work, 8, slots⟩).map fun (product, left) => (product.val, left)

-- Both nonintegral operands cross-cancel before producing -1/2.
#guard decide (crossCancel 2689 9 = .error (.storage (.floorSlope 1) 10 9))
#guard decide (crossCancel 2688 10 = .error (.work (.floorSlope 1) 2689 2688))
#guard decide (crossCancel 2689 10 = .ok (cancelledProduct, 0))

private def fractionalTranscript : Transcript 1 where
  scale := ⟨fractionalScale, by decide⟩
  reading := Fin.cases (reading 0 (by norm_num)) (fun _ => reading fractionalChange (by decide))
  baseline := rfl
  edited := by
    intro i
    rw [Fin.cases_succ]
    exact (by decide : fractionalChange ≠ 0)

private def fractionalWidths : TranscriptWidths fractionalTranscript where
  scale := ⟨4, rfl⟩
  change j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨1, rfl⟩
    · exact ⟨4, by simpa only [fractionalTranscript, Fin.cases_succ, reading] using
        (show 4 = rationalBits fractionalChange from rfl)⟩

private def checkCancelledSlope : Compiler fractionalTranscript .commonFit where
  outputSlots := 0
  build slopes := .step { stage := .reconstruction, bits := 8 } fun () =>
    if (slopes 1).val = cancelledProduct then .invalid (.rejected .shape)
    else .invalid (.malformed .reconstruction)

private def crossCancelRun : Except Failure Bool :=
  let replay := verifyHeat fractionalWidths checkCancelledSlope fixtureKernel evidence
  (replay.run ⟨3447, 8, 14⟩).map fun (complete, _) => complete.decision.isFit

-- The funded transcript run reaches the compiler with the exact reduced fractional slope.
#guard decide (crossCancelRun = .error (.invalid (.rejected .shape)))

end Max.BranchHeatBoundedReplay
