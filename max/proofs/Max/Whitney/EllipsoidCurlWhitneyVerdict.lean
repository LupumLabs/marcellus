import Max.Whitney.EllipsoidCurlFixtureData
import Max.Whitney.EllipsoidCurlLowerReplay
import Max.Fracture.FrozenWorkReplay

/-! The near-neutral Whitney verdicts use successful checks of the extracted
rational arithmetic. The Cartesian assembly premises relate these exact
tables to the original and target fields. -/

namespace Max.EllipsoidCurlWhitneyVerdict

open Aeneas Aeneas.Std Matrix
open CurlBudgetScans (entry64)
open EllipsoidCurlFixtureData EllipsoidCurlReceiptSoundness EllipsoidCurlVerifiedChecks
open EllipsoidCurlReplay (ReplayVec ReplayMat Inputs)
open FrozenWorkReceipt (Assembles Pairing Receipt)
open FrozenWorkReplay (first_mismatch_eq_none_iff gramRat vector64)
open ReceiptCurlComposition (OriginalWork)
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel (Rational)

set_option autoImplicit false
set_option maxRecDepth 4096

private def rawValue (raw : Int × Int) : ℚ := (raw.1 : ℚ) / (raw.2 : ℚ)

private def entryValue (raw : ChunkWords) (i : Nat) : ℚ := rawValue (raw.words[i]?.getD (0, 1))

private def entry (raw : ChunkWords) (i : Nat) : Option (Exact (entryValue raw i)) :=
  match found : raw.words[i]? with
  | none => none
  | some word => (Exact.decode word).map fun q => q.reindex (by simp [entryValue, found, rawValue])

private def vector {n : Nat} (raw : ChunkWords) : Vec n ℚ := fun i => entryValue raw i

private def matrix {m n : Nat} (raw : ChunkWords) : Mat m n ℚ :=
  of fun i j => entryValue raw (i.val * n + j.val)

private def homMatrix {m : Nat} (raw : ChunkWords) : Matrix (Fin m) (Homogeneous 1) ℚ :=
  of fun i j => entryValue raw (i.val * 2 + (columnIndex 1 j).val)

private def vectorEntries {n : Nat} (raw : ChunkWords) : ReplayVec (vector (n := n) raw) :=
  fun i => entry raw i

private def matrixEntries {m n : Nat} (raw : ChunkWords) : ReplayMat (matrix (m := m) (n := n) raw) :=
  fun i j => entry raw (i.val * n + j.val)

private def homEntries {m : Nat} (raw : ChunkWords) : ReplayMat (homMatrix (m := m) raw) :=
  fun i j => entry raw (i.val * 2 + (columnIndex 1 j).val)

private theorem proved {p : Prop} (check : Option (PLift p)) (success : check.isSome) : p :=
  (check.get success).down

private def nearTarget (parameterFactor parameterWeights curlWeights : ChunkWords) :
    Tables 2 6 3 1 where
  T := matrix near.work
  C := matrix near.curl
  w := vector curlWeights
  L := of fun i j => entryValue near.frame (i.val * 2 + j.val)
  center := fun i => entryValue near.frame (i.val * 2 + 1)
  U := matrix parameterFactor
  metricWeights := vector parameterWeights

/-- Work and curl tables in the six coarse Whitney modes. The parameter is
shared by the two signed test rows. -/
def nearTables : Tables 2 6 3 1 := nearTarget near.upperMetric near.parameterWeights near.curlWeights

/-- The two-by-ten Cartesian cross Gram in the original oriented source edges. -/
def nearCrossGram : Mat 2 10 ℚ :=
  gramRat near.receipt.columns near.receipt.gram.1 near.receipt.gram.2 2

/-- The original frozen field, still in its ten oriented source edges. -/
def nearSource : Vec 10 ℚ := vector64 near.receipt.source.1 near.receipt.source.2 10

private abbrev P := nearTables
private def actual : Vec 1 ℚ := vector near.actualParameter
private def frozen : Vec 2 ℚ := vector64 near.receipt.moments.1 near.receipt.moments.2 2
private def X : Matrix (Fin 6) (Homogeneous 1) ℚ := homMatrix near.lift

private def frozenEntry (i : Fin 2) : Option (Exact (frozen i)) :=
  (Exact.decode (entry64 near.receipt.moments.1 i.val, near.receipt.moments.2.val)).map
    fun q => q.reindex (by simp [frozen, vector64])

private def nearScan : Result (Option Usize) :=
  let r := near.receipt
  MaxFrozenWorkSource.frozen_work.kernel.first_mismatch r.columns
    r.gram.1 r.gram.2 r.source.1 r.source.2 r.moments.1 r.moments.2

private theorem nearScan_iff : nearScan = .ok none ↔
    FrozenWorkReceipt.MomentsBound nearCrossGram nearSource frozen := by
  let r := near.receipt
  exact first_mismatch_eq_none_iff r.columns r.gram.1 r.gram.2
    r.source.1 r.source.2 r.moments.1 r.moments.2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem acceptedReceipt : nearScan = .ok none := by
  apply nearScan_iff.mpr
  unfold FrozenWorkReceipt.MomentsBound
  decide +kernel

private def receipt : Receipt nearCrossGram nearSource where
  moments := frozen
  bound := nearScan_iff.mp acceptedReceipt

private def replayInputs (parameterFactor parameterWeights curlWeights : ChunkWords) :
    Inputs (nearTarget parameterFactor parameterWeights curlWeights) where
  work := matrixEntries near.work
  frame := fun i j => match j with
    | .inl k => entry near.frame (i.val * 2 + k.val)
    | .inr _ => entry near.frame (i.val * 2 + 1)
  curl := matrixEntries near.curl
  curlWeights := vectorEntries curlWeights
  parameter := matrixEntries parameterFactor
  parameterWeights := vectorEntries parameterWeights

private def nearInputs : Inputs P := replayInputs near.upperMetric near.parameterWeights near.curlWeights

private def positive {q : ℚ} (w : Exact q) : Option (PLift (0 < q)) :=
  match hn : w.word.is_negative, hz : w.word.is_zero with
  | .ok false, .ok false => some ⟨by
    have notNegative : ¬ w.word.numerator < 0#i128 := by
      simpa [Rational.is_negative] using hn
    have notZero : w.word.numerator ≠ 0#i128 := by simpa [Rational.is_zero] using hz
    have ne : w.word.numerator.val ≠ 0 := fun eq => notZero (IScalar.eq_of_val_eq eq)
    have nonnegative : 0 ≤ w.word.numerator.val := le_of_not_gt notNegative
    have pos : 0 < w.word.numerator.val := by omega
    rw [← w.exact, EllipsoidCurlWordReplay.value]
    exact div_pos (by exact_mod_cast pos)
      (by exact_mod_cast (show 0 < w.word.denominator.val from w.valid))⟩
  | _, _ => none

private def sourceReplay (parameterFactor parameterWeights curlWeights : ChunkWords) :
    Option (PLift ((nearTarget parameterFactor parameterWeights curlWeights).Valid ∧
      (nearTarget parameterFactor parameterWeights curlWeights).SourceBound receipt actual)) := do
  if near.parameters != 1 || near.columns != 6 || !near.work.hasShape 12 ||
      !near.frame.hasShape 4 || !near.lift.hasShape 12 || !near.actualParameter.hasShape 1 ||
      !parameterFactor.hasShape 1 || !parameterWeights.hasShape 1 ||
      !near.curl.hasShape 18 || !curlWeights.hasShape 3 then failure
  let input := replayInputs parameterFactor parameterWeights curlWeights
  let unit ← (← entry parameterFactor 0).same Exact.one
  let curl ← checkAll fun i => do positive (← input.curlWeights i)
  let param ← checkAll fun i => do positive (← input.parameterWeights i)
  let source ← EllipsoidCurlReplay.checkSource input (vectorEntries near.actualParameter) frozenEntry
  return ⟨⟨⟨curl.down, param.down, (by
    intro i j h
    change j < i at h
    rw [Subsingleton.elim j i] at h
    exact (lt_irrefl _ h).elim), (by
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact unit.down)⟩, source.down⟩⟩

-- This factor has the same Gram as the unit factor.
example : (sourceReplay #[⟨#[-1], 1⟩] near.parameterWeights near.curlWeights).isNone :=
  by decide +kernel

example : (sourceReplay #[⟨#[2], 2⟩] near.parameterWeights near.curlWeights).isSome :=
  by decide +kernel

example : (sourceReplay near.upperMetric #[⟨#[0], 1⟩] near.curlWeights).isNone :=
  by decide +kernel

example : (sourceReplay near.upperMetric near.parameterWeights #[⟨#[0, 2, 2], 3⟩]).isNone :=
  by decide +kernel

private theorem registration : P.Valid ∧ P.SourceBound receipt actual :=
  proved (sourceReplay near.upperMetric near.parameterWeights near.curlWeights) (by decide +kernel)

private def reachableReplay : Option (PLift (P.T * X = P.frame)) :=
  EllipsoidCurlReplay.checkReachability nearInputs (homEntries near.lift)

private theorem reachable : P.T * X = P.frame := proved reachableReplay (by decide +kernel)

private def upperReplay (evidence : Upper) : Option (PLift (P.Upper
    (k := evidence.weights.words.size) X
    (rawValue evidence.budget) (rawValue evidence.multiplier)
    (homMatrix evidence.coefficients) (vector evidence.weights))) := do
  let rows := evidence.weights.words.size
  if !evidence.weights.hasShape rows || !evidence.coefficients.hasShape (rows * 2)
    then failure
  let budget ← Exact.decodeBudget evidence.budget
  let multiplier ← Exact.decode evidence.multiplier
  EllipsoidCurlReplay.checkUpper nearInputs (homEntries near.lift) budget multiplier
    (homEntries evidence.coefficients) (vectorEntries evidence.weights)

private def paddedNear : Upper := {
  nearEquality with
  weights := #[⟨#[1, 0, 0], 15⟩]
  coefficients := nearEquality.coefficients.push ⟨#[0, 0], 1⟩
}

example : paddedNear.weights.size = 1 ∧ paddedNear.weights.hasShape 3 ∧
    paddedNear.coefficients.hasShape 6 ∧ (upperReplay paddedNear).isNone := by decide +kernel

example : (upperReplay { nearEquality with
    coefficients := nearEquality.coefficients.push ⟨#[0], 1⟩ }).isNone := by decide +kernel

-- The same budget is encoded with a denominator wider than u32.
example : (upperReplay { nearEquality with budget := (3630000000, 4500000000) }).isNone :=
  by decide +kernel

private def supportReplay (budget : Int × Int) (evidence : Support) :
    Option (PLift (P.StrictSupport (vector evidence.curlDirection) (vector evidence.workMultipliers)
      (vector evidence.solve) (rawValue budget))) := do
  if !evidence.curlDirection.hasShape 3 || !evidence.workMultipliers.hasShape 2 ||
    !evidence.solve.hasShape 1 then failure
  EllipsoidCurlLowerReplay.checkSupport nearInputs registration.1 (Exact.decodeBudget budget)
    (vectorEntries evidence.curlDirection) (vectorEntries evidence.workMultipliers)
    (vectorEntries evidence.solve)

private def mixedReplay (budget : Int × Int) (lo hi : ChunkWords) :
    Option (PLift (P.Mixed X (vector lo) (vector hi) (vector nearSupport.curlDirection)
      (vector nearSupport.workMultipliers) (rawValue budget))) := do
  if !lo.hasShape 1 || !hi.hasShape 1 || !nearSupport.curlDirection.hasShape 3 ||
    !nearSupport.workMultipliers.hasShape 2 then failure
  EllipsoidCurlLowerReplay.checkMixed nearInputs registration.1 (homEntries near.lift)
    (Exact.decodeBudget budget) (vectorEntries lo) (vectorEntries hi)
    (vectorEntries nearSupport.curlDirection) (vectorEntries nearSupport.workMultipliers)

example : (supportReplay nearMinimum nearSupport).isNone := by decide +kernel

example : (supportReplay nearUpper.budget nearSupport).isNone := by decide +kernel

example : (mixedReplay nearMinimum low low).isNone := by decide +kernel

/-- The extracted checks give an affordable target field over the whole
near-neutral enclosure, including the original oriented source. -/
theorem near_upper_original {W : Mat 2 6 ℝ} {E : LinearMap.BilinForm ℝ (Vec 6 ℝ)}
    (targetAssembly : nearTables.Physical W E) :
    (∀ z, quad (realMat nearTables.D) z ≤ 1 →
      ∃ v, W *ᵥ v = nearTables.datum z ∧ E v v ≤ 121 / 150) ∧
    ∃ v, OriginalWork nearCrossGram nearSource W v ∧ E v v ≤ 121 / 150 := by
  have budget : rawValue nearEquality.budget = (121 / 150 : ℚ) := by decide +kernel
  simpa only [budget, Rat.cast_div, Rat.cast_ofNat] using
    Tables.upper_original registration.2 targetAssembly reachable
      (proved (upperReplay nearEquality) (by decide +kernel))

/-- The assembled enclosure is reachable and strictly above budget one half
at every point, including the original source datum. -/
theorem near_support_original {W : Mat 2 6 ℝ} {E : LinearMap.BilinForm ℝ (Vec 6 ℝ)}
    (targetAssembly : nearTables.Physical W E) :
    (∀ z, quad (realMat nearTables.D) z ≤ 1 →
      (∃ v, W *ᵥ v = nearTables.datum z) ∧
      ∀ v, W *ᵥ v = nearTables.datum z → 1 / 2 < E v v) ∧
    (∃ v, OriginalWork nearCrossGram nearSource W v) ∧
      (∀ v, OriginalWork nearCrossGram nearSource W v → 1 / 2 < E v v) := by
  have budget : rawValue supportBudget = (1 / 2 : ℚ) := by decide +kernel
  simpa only [budget, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    Tables.support_original registration.2 targetAssembly registration.1 reachable
      (proved (supportReplay supportBudget nearSupport) (by decide +kernel))

/-- The submitted low parameter is affordable, and every field at the
submitted high parameter exceeds it. The original source still has a lift. -/
theorem near_mixed_points {W : Mat 2 6 ℝ} {E : LinearMap.BilinForm ℝ (Vec 6 ℝ)}
    (targetAssembly : nearTables.Physical W E) :
    (∃ v, OriginalWork nearCrossGram nearSource W v) ∧
    (quad (realMat nearTables.D) (realVec (vector low)) ≤ 1 ∧
      ∃ v, W *ᵥ v = nearTables.datum (realVec (vector low)) ∧ E v v ≤ 27 / 50) ∧
    (quad (realMat nearTables.D) (realVec (vector high)) ≤ 1 ∧
      (∃ v, W *ᵥ v = nearTables.datum (realVec (vector high))) ∧
      ∀ v, W *ᵥ v = nearTables.datum (realVec (vector high)) → 27 / 50 < E v v) := by
  have budget : rawValue nearMinimum = (27 / 50 : ℚ) := by decide +kernel
  simpa only [budget, Rat.cast_div, Rat.cast_ofNat] using
    Tables.mixed_points registration.2 targetAssembly registration.1 reachable
      (proved (mixedReplay nearMinimum low high) (by decide +kernel))

/-- Given the Cartesian assembly of both meshes, the same target preserves
every signed combination of the original physical test work. -/
theorem near_whitney_signed_work {W : Mat 2 6 ℝ} {E : LinearMap.BilinForm ℝ (Vec 6 ℝ)}
    {sourcePairing : Pairing (Fin 2) (Fin 10)}
    (targetAssembly : nearTables.Physical W E)
    (sourceAssembly : Assembles nearCrossGram sourcePairing) :
    ∃ v, (∀ e : Vec 2 ℝ, e ⬝ᵥ (W *ᵥ v) =
      ∑ i, e i * (sourcePairing (Pi.single i 1) nearSource : ℝ)) ∧ E v v ≤ 121 / 150 := by
  obtain ⟨v, work, bound⟩ := (near_upper_original targetAssembly).2
  refine ⟨v, fun e => ?_, bound⟩
  change W *ᵥ v = realVec (nearCrossGram *ᵥ nearSource) at work
  have eachRow (i : Fin 2) :
      (sourcePairing (Pi.single i 1) nearSource : ℝ) = realVec (nearCrossGram *ᵥ nearSource) i := by
    rw [sourceAssembly.work_eq, single_dotProduct, one_mul]
    rfl
  simp only [work, eachRow, dotProduct]

end Max.EllipsoidCurlWhitneyVerdict

/-- info: 'Max.EllipsoidCurlWhitneyVerdict.near_upper_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlWhitneyVerdict.near_upper_original

/-- info: 'Max.EllipsoidCurlWhitneyVerdict.near_support_original' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlWhitneyVerdict.near_support_original

/-- info: 'Max.EllipsoidCurlWhitneyVerdict.near_mixed_points' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlWhitneyVerdict.near_mixed_points

/-- info: 'Max.EllipsoidCurlWhitneyVerdict.near_whitney_signed_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.EllipsoidCurlWhitneyVerdict.near_whitney_signed_work
