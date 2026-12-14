import Max.Remeshing.MovingPlanarEventCover
import Max.Remeshing.MovingPlanarRootCount
import Max.Remeshing.MovingPlanarRootCoincidence

/-! Exact replay of rational isolators for degree-two event columns. -/

namespace Max.MovingPlanar

open Polynomial BranchHeatRootCover
open scoped BigOperators

set_option autoImplicit false

private def orderedWithNext {k n : ℕ} (records : Fin n → Isolator k) (i : Fin n) : Prop :=
  if h : i.val + 1 < n then (records i).hi ≤ (records ⟨i.val + 1, h⟩).lo else True

private instance {k n : ℕ} (records : Fin n → Isolator k) (i : Fin n) :
    Decidable (orderedWithNext records i) := by
  unfold orderedWithNext
  split <;> infer_instance

private theorem ordered_of_neighbors {k n : ℕ} (records : Fin n → Isolator k)
    (h : ∀ i, orderedWithNext records i) :
    ∀ ⦃i j⦄, i < j → (records i).hi ≤ (records j).lo := by
  apply ordered_of_adjacent
  intro i j hij
  have hnext : i.val + 1 < n := hij ▸ j.isLt
  simpa only [orderedWithNext, dif_pos hnext, show (⟨i.val + 1, hnext⟩ : Fin n) = j from Fin.ext hij]
    using h i

/-- Recompute the distinct-root counts of nonzero columns through degree two.
Each record must isolate one seed and any other column root there must coincide
with it. The count totals account for the whole real line. -/
def checkDegreeTwoCover {k n : ℕ} (p : Columns k) (records : Fin n → Isolator k) :
    Option (VerifiedCover p n) :=
  if hcolumns : ∀ j, (p j).support.Nonempty ∧ (p j).natDegree ≤ 2 then
    let total j := QuadraticRootCount.total (p j)
    let localCount i j := QuadraticRootCount.inOpen (p j) (records i).lo (records i).hi
    let common i j :=
      QuadraticRootCoincidence.check (p j) (p (records i).seed) (records i).lo (records i).hi
    if hrecords : (∀ i, orderedWithNext records i ∧ localCount i (records i).seed = 1) ∧
        (∀ j, (∑ i, localCount i j) = total j) then
      if hintervals : ∀ i j, (evalDegreeTwo (p j) (records i).lo ≠ 0 ∧
          evalDegreeTwo (p j) (records i).hi ≠ 0) ∧
          localCount i j ≤ 1 then
        if hcommon : ∀ i j, localCount i j = 1 → common i j = true then
          let nonzero j := support_nonempty.mp (hcolumns j).1
          let local_correct i j :=
            QuadraticRootCount.inOpen_correct (nonzero j) (hcolumns j).2 (records i)
          some {
            records := records
            nonzero := nonzero
            ordered := ordered_of_neighbors records (fun i => (hrecords.1 i).1)
            endpoints := fun i j => by
              simpa only [evalDegreeTwo_eq_eval (hcolumns j).2] using (hintervals i j).1
            total := total
            localCount := localCount
            gcdCount := localCount
            total_correct := fun j => QuadraticRootCount.total_correct (nonzero j) (hcolumns j).2
            local_correct := local_correct
            gcd_correct := fun i j h => by
              let seed := (records i).seed
              have one := (local_correct i j).symm.trans h
              have gcd_one := (QuadraticRootCoincidence.check_eq_true_iff (records i)
                (nonzero j) (nonzero seed) (hcolumns j).2 (hcolumns seed).2 one).mp (hcommon i j h)
              exact h.trans gcd_one.symm
            seed_count := fun i => (hrecords.1 i).2
            local_le_one := fun i j => (hintervals i j).2
            gcd_count := fun _ _ h => h
            count_sum := hrecords.2
          }
        else none
      else none
    else none
  else none

/-- Replay the cover before evaluating a predicate on the closed step.
`none` rejects the cover input. `some false` refutes the predicate. -/
def checkCountedUnitStep {k n : ℕ} (p : Columns k) (records : Fin n → Isolator (k + 2))
    (accept : (Fin k → SignType) → Bool) : Option Bool :=
  (checkDegreeTwoCover (unitStepColumns p) records).map (fun cover => checkUnitStep cover accept)

theorem checkCountedUnitStep_correct {k n : ℕ} (p : Columns k) (records : Fin n → Isolator (k + 2))
    (accept : (Fin k → SignType) → Bool) {result : Bool}
    (checked : checkCountedUnitStep p records accept = some result) :
    result = true ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → accept (signsAt p t) = true := by
  unfold checkCountedUnitStep at checked
  cases hcover : checkDegreeTwoCover (unitStepColumns p) records with
  | none => simp [hcover] at checked
  | some cover =>
    simp only [hcover, Option.map_some, Option.some.injEq] at checked
    rw [← checked, checkUnitStep_eq_true_iff]

end Max.MovingPlanar
