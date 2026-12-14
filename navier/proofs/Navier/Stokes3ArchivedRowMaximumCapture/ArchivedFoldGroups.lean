import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedDirectedFold
import Mathlib.Data.List.Forall2

/-! Exact Q48 endpoint words for contiguous groups of the archived reference fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier Lattice
open ArchivedCorrection (RawIndex)
open ArchivedResidual (positiveKeys)
open ArchivedPressure (pressureAmplitude)
open ArchivedSignedFold (velocityAmplitude)
open DirectedTurnTrig (piLower piUpper)
open DirectedPatchWeight (Interval rawTurn weight)
open ArchivedDirectedFold (dynamicRow prescribedRow bounds)
open PrescribedCosines (fixtureModes)

set_option autoImplicit false

/-- The exact recurrent computation may verify pressure separately from the
Q48 patch, viscous and signed endpoint arithmetic of this same row. -/
def rowFromPressure (n : Mode) (p : ℚ) : Interval :=
  let correction := (Interval.point ((frequency fixtureK n 0 : ℚ) * velocityAmplitude n 0 / 10)).mul
    ⟨piLower, piUpper⟩
  ((weight (frequency fixtureK n) (rawTurn n)).mul ⟨correction.lo - p, correction.hi - p⟩).roundQ48

theorem dynamicRow_eq_of_pressure {n : Mode} {p : ℚ} (exactPressure : pressureAmplitude n = p) :
    dynamicRow n = rowFromPressure n p := by
  rw [← exactPressure]
  rfl

def q48 (word : ℤ) : ℚ := (word : ℚ) / 281474976710656

def RowMatches (key : RawIndex) (words : ℤ × ℤ) : Prop :=
  (dynamicRow key.mode).lo = q48 words.1 ∧ (dynamicRow key.mode).hi = q48 words.2

/-- A pressure proof and a separate signed row proof establish the exact
Q48 words of an actual archive position. -/
theorem matches_of_pressure {key : RawIndex} {p : ℚ} {words : ℤ × ℤ}
    (exactPressure : pressureAmplitude key.mode = p)
    (lower : (rowFromPressure key.mode p).lo = q48 words.1)
    (upper : (rowFromPressure key.mode p).hi = q48 words.2) :
    RowMatches key words := by
  unfold RowMatches
  rw [dynamicRow_eq_of_pressure exactPressure]
  exact ⟨lower, upper⟩

private def groups {α : Type} (width : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | count + 1, keys => keys.take width :: groups width count (keys.drop width)

private theorem groups_cover {α : Type} (width count : ℕ) (keys : List α)
    (capacity : keys.length ≤ count * width) : (groups width count keys).flatten = keys := by
  induction count generalizing keys with
  | zero =>
    have empty : keys = [] := List.length_eq_zero_iff.mp (by simpa using capacity)
    simp [groups, empty]
  | succ count ih =>
    have tail : (keys.drop width).length ≤ count * width := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at capacity
      omega
    simp only [groups, List.flatten_cons, ih _ tail, List.take_append_drop]

/-- Consecutive prefix groups account for the original ordered ranks. A short
last group and trailing empty groups keep their exact length. -/
def rankGroups (width count : ℕ) : List (List RawIndex) := groups width count (positiveKeys 6)

theorem rankGroups_cover {width count : ℕ} (capacity : (positiveKeys 6).length ≤ count * width) :
    (rankGroups width count).flatten = positiveKeys 6 :=
  groups_cover width count _ capacity

private theorem q48_add (a b : ℤ) : q48 (a + b) = q48 a + q48 b := by
  simp only [q48, Int.cast_add, add_div]

/-- Convert each contiguous group's rational endpoints into integer subtotal
words. The relation pins the catalogue order and number of positions. -/
theorem group_totals {keys : List RawIndex} {words : List (ℤ × ℤ)}
    (checked : List.Forall₂ RowMatches keys words) :
    ((keys.map fun key => (dynamicRow key.mode).lo).sum = q48 (words.map Prod.fst).sum) ∧
    ((keys.map fun key => (dynamicRow key.mode).hi).sum = q48 (words.map Prod.snd).sum) := by
  induction checked with
  | nil => norm_num [q48]
  | cons head _ ih =>
    simp only [List.map_cons, List.sum_cons, head.1, head.2, ih.1, ih.2, q48_add, and_self]

/-- The prescribed pressure subtotals retain their independent six signed terms. -/
def prescribedTotals : ℚ × ℚ :=
  ((fixtureModes.map fun h => (prescribedRow h).lo).sum, (fixtureModes.map fun h => (prescribedRow h).hi).sum)

set_option maxRecDepth 4096 in
/-- The exact contained interval is determined by the two original ordered
Q48 totals and the two independent prescribed subtotals. -/
theorem bounds_of_groups {width count : ℕ} {words : List (List (ℤ × ℤ))}
    (capacity : (positiveKeys 6).length ≤ count * width)
    (checked : List.Forall₂ (List.Forall₂ RowMatches) (rankGroups width count) words) :
    bounds.lo = (24 / 25) * (2 * q48 (words.flatten.map Prod.fst).sum - prescribedTotals.2) ∧
    bounds.hi = (24 / 25) * (2 * q48 (words.flatten.map Prod.snd).sum - prescribedTotals.1) := by
  have full : List.Forall₂ RowMatches (rankGroups width count).flatten words.flatten :=
    List.rel_flatten checked
  rw [rankGroups_cover capacity] at full
  have exact := group_totals full
  have lower := congrArg (fun x : ℚ => (24 / 25) * (2 * x - prescribedTotals.2)) exact.1
  have upper := congrArg (fun x : ℚ => (24 / 25) * (2 * x - prescribedTotals.1)) exact.2
  unfold bounds prescribedTotals
  exact ⟨lower, upper⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups.matches_of_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups.matches_of_pressure

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups.group_totals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups.group_totals

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups.bounds_of_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedFoldGroups.bounds_of_groups
