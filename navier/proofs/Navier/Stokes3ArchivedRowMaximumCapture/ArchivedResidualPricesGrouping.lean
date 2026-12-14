import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualBounds

/-! Exact sparse grouping of the original ordered signed pairs by raw output. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.EnergyBasis (dotQ toQ)
open ArchivedCorrection (ArchiveRow RawIndex RationalVector)
open ArchivedCaps (amplitude)

set_option autoImplicit false

/-- Add raw integer indices before the fixture's common physical frequency map. -/
def addIndex (a b : RawIndex) : RawIndex := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private theorem mode_add (a b : RawIndex) : (addIndex a b).mode = a.mode + b.mode := by
  funext i
  fin_cases i <;> rfl

private theorem index_injective : Function.Injective RawIndex.mode := by
  rintro ⟨x, y, z⟩ ⟨a, b, c⟩ same
  exact Prod.ext (congrFun same 0) (Prod.ext (congrFun same 1) (congrFun same 2))

private theorem addIndex_eq_iff (a b m : RawIndex) :
    addIndex a b = m ↔ a.mode = m.mode - b.mode := by
  rw [← index_injective.eq_iff, mode_add, eq_sub_iff_add_eq]

/-- An exact rational vector using the archive's three stored coordinates. -/
def vector (v : RationalVector) : Fin 3 → ℚ := ![v.1, v.2.1, v.2.2]

private theorem vector_zero : vector 0 = 0 := by funext i; fin_cases i <;> rfl

private theorem vector_add (a b : RationalVector) : vector (a + b) = vector a + vector b := by
  funext i
  fin_cases i <;> rfl

private def coords (a : Fin 3 → ℚ) : RationalVector := (a 0, a 1, a 2)

private theorem vector_coords (a : Fin 3 → ℚ) : vector (coords a) = a := by
  funext i
  fin_cases i <;> rfl

/-- Drop only the coefficients whose three original rational amplitudes vanish. -/
def activeRows (rows : List ArchiveRow) (q : Fin 4) : List ArchiveRow :=
  rows.filter fun row => decide (coords (amplitude row q) ≠ 0)

private theorem inactive_zero {row : ArchiveRow} {q : Fin 4}
    (inactive : ¬ coords (amplitude row q) ≠ 0) : amplitude row q = 0 := by
  rw [← vector_coords (amplitude row q), not_ne_iff.mp inactive, vector_zero]

private def advector (left right : ArchiveRow) (p : Fin 4) : ℚ :=
  dotQ (toQ (integerWave right.index.mode)) (amplitude left p)

private def contribution (left right : ArchiveRow) (p q : Fin 4) : RationalVector :=
  coords fun i => advector left right p * amplitude right q i

abbrev Tagged := RawIndex × RationalVector

/-- Both signed spatial inputs retain their original order. Each item is keyed only by the sum. -/
def orderedPairs (rows : List ArchiveRow) (p q : Fin 4) : List Tagged :=
  (activeRows rows q).flatMap fun right => (activeRows rows p).map fun left =>
    (addIndex left.index right.index, contribution left right p q)

/-- Add an ordered contribution to its existing exact raw output bucket. -/
def insertContribution (item : Tagged) : List Tagged → List Tagged
  | [] => [item]
  | (key, value) :: rest =>
    if key = item.1 then (key, value + item.2) :: rest
    else (key, value) :: insertContribution item rest

/-- A chunk selector depends solely on the output key. The fold never reorders a time pair. -/
def grouped (rows : List ArchiveRow) (p q : Fin 4) (keep : RawIndex → Bool) : List Tagged :=
  ((orderedPairs rows p q).filter fun item => keep item.1).foldl
    (fun buckets item => insertContribution item buckets) []

/-- Raw buckets with no contribution read as exact zero. -/
def readBucket (table : List Tagged) (m : RawIndex) : RationalVector :=
  ((table.find? fun item => decide (item.1 = m)).map Prod.snd).getD 0

private theorem read_insert (item : Tagged) (old : List Tagged) (m : RawIndex) :
    readBucket (insertContribution item old) m =
      readBucket old m + (if item.1 = m then item.2 else 0) := by
  induction old with
  | nil => by_cases h : item.1 = m <;> simp [insertContribution, readBucket, List.find?, h]
  | cons head rest ih =>
    rcases head with ⟨key, value⟩
    by_cases equal : key = item.1
    · by_cases hit : key = m
      · have same : item.1 = m := equal.symm.trans hit
        simp [insertContribution, readBucket, List.find?, equal, same]
      · have different : item.1 ≠ m := fun same => hit (equal.trans same)
        simp [insertContribution, readBucket, List.find?, equal, different]
    · by_cases hit : key = m
      · have different : item.1 ≠ m := fun same => equal (hit.trans same.symm)
        subst key
        simp [insertContribution, readBucket, List.find?, equal, different]
      · simpa [insertContribution, readBucket, List.find?, equal, hit] using ih

private theorem read_fold (terms old : List Tagged) (m : RawIndex) :
    readBucket (terms.foldl (fun buckets item => insertContribution item buckets) old) m =
      readBucket old m + (terms.map fun item => if item.1 = m then item.2 else 0).sum := by
  induction terms generalizing old with
  | nil => simp
  | cons item rest ih => simp [List.foldl_cons, ih, read_insert, add_assoc]

private theorem sum_filter_key (terms : List Tagged) (keep : RawIndex → Bool) {m : RawIndex}
    (includes : keep m = true) :
    ((terms.filter fun item => keep item.1).map fun item => if item.1 = m then item.2 else 0).sum =
      (terms.map fun item => if item.1 = m then item.2 else 0).sum := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    by_cases h : keep head.1 = true
    · simp [h, ih]
    · have different : head.1 ≠ m := by intro same; rw [same, includes] at h; exact h rfl
      simp [h, different, ih]

/-- The computed bucket contains the complete ordered input contributions for its selected key. -/
theorem read_grouped {rows : List ArchiveRow} (p q : Fin 4) (keep : RawIndex → Bool)
    {m : RawIndex} (includes : keep m = true) :
    readBucket (grouped rows p q keep) m =
      ((orderedPairs rows p q).map fun item => if item.1 = m then item.2 else 0).sum := by
  rw [grouped, read_fold, sum_filter_key _ _ includes]
  simp [readBucket]

private theorem right_sum {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (right : ArchiveRow) (p q : Fin 4) (m : RawIndex) (i : Fin 3) :
    dotQ (toQ (integerWave right.index.mode)) (lookup rows p (m.mode - right.index.mode)) *
      amplitude right q i =
      ∑ left ∈ rows.toFinset,
        if addIndex left.index right.index = m then advector left right p * amplitude right q i else 0 := by
  classical
  let n := m.mode - right.index.mode
  cases found : rows.find? (fun left => decide (left.index.mode = n)) with
  | none =>
    change dotQ (toQ (integerWave right.index.mode)) (lookup rows p n) * amplitude right q i = _
    simp only [lookup, found, Option.map_none, Option.getD_none]
    simp [dotQ]
    symm
    apply Finset.sum_eq_zero
    intro left inside
    have different : left.index.mode ≠ n := fun same =>
      List.find?_eq_none.mp found left (List.mem_toFinset.mp inside) (decide_eq_true same)
    exact if_neg fun sum => different ((addIndex_eq_iff _ _ _).mp sum)
  | some left =>
    have inside := List.mem_toFinset.mpr (List.mem_of_find?_eq_some found)
    have same : left.index.mode = n := of_decide_eq_true
      (List.find?_some (p := fun r : ArchiveRow => decide (r.index.mode = n)) found)
    have sum := (addIndex_eq_iff left.index right.index m).mpr same
    change dotQ (toQ (integerWave right.index.mode)) (lookup rows p n) * amplitude right q i = _
    simp only [lookup, found, Option.map_some, Option.getD_some]
    rw [Finset.sum_eq_single left, if_pos sum]
    · rfl
    · intro other member different
      apply if_neg
      intro output
      apply different
      have equal : other.index = left.index := index_injective
        (((addIndex_eq_iff _ _ _).mp output).trans same.symm)
      exact (List.nodup_map_iff_inj_on (List.Nodup.of_map ArchiveRow.index keys)).mp keys
        other (List.mem_toFinset.mp member) left (List.mem_toFinset.mp inside) equal
    · exact fun missing => (missing inside).elim

private theorem vector_sum (terms : List RationalVector) (i : Fin 3) :
    vector terms.sum i = (terms.map fun v => vector v i).sum := by
  induction terms with
  | nil => simp [vector_zero]
  | cons term rest ih => simp [vector_add, ih]

private theorem active_unique {rows : List ArchiveRow} (unique : rows.Nodup) (q : Fin 4) :
    (activeRows rows q).Nodup := unique.filter _

private theorem active_finset (rows : List ArchiveRow) (q : Fin 4) :
    (activeRows rows q).toFinset = rows.toFinset.filter fun row => coords (amplitude row q) ≠ 0 := by
  classical
  ext row
  simp [activeRows]

private theorem flatMap_sum_map {α β : Type} (rows : List α) (terms : α → List β) (f : β → ℚ) :
    ((rows.flatMap terms).map f).sum = (rows.map fun row => ((terms row).map f).sum).sum := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simp [ih]

private theorem ordered_sum {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (p q : Fin 4) (m : RawIndex) (i : Fin 3) :
    vector (((orderedPairs rows p q).map fun item => if item.1 = m then item.2 else 0).sum) i =
      ∑ right ∈ rows.toFinset, ∑ left ∈ rows.toFinset,
        if addIndex left.index right.index = m then advector left right p * amplitude right q i else 0 := by
  classical
  have unique : rows.Nodup := List.Nodup.of_map ArchiveRow.index keys
  rw [vector_sum, List.map_map]
  simp only [orderedPairs, flatMap_sum_map, List.map_map]
  rw [← List.sum_toFinset _ (active_unique unique q), active_finset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun right _ => ?_
  by_cases active : coords (amplitude right q) ≠ 0
  · rw [if_pos active, ← List.sum_toFinset _ (active_unique unique p), active_finset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun left _ => ?_
    by_cases leftActive : coords (amplitude left p) ≠ 0
    · rw [if_pos leftActive]
      by_cases matched : addIndex left.index right.index = m
      · simp [matched, contribution, vector_coords]
      · simp [matched, vector_zero]
    · have zero := inactive_zero leftActive
      rw [if_neg leftActive]
      simp [zero, advector, dotQ]
  · have zero := inactive_zero active
    rw [if_neg active]
    simp [zero]

/-- Lower-level grouped computation agrees coordinatewise with the actual complete `gather`. -/
theorem grouped_eq_gather {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (p q : Fin 4) (keep : RawIndex → Bool) {m : RawIndex} (includes : keep m = true) :
    vector (readBucket (grouped rows p q keep) m) = gather rows p q m.mode := by
  funext i
  rw [read_grouped p q keep includes, ordered_sum keys]
  unfold gather
  exact Finset.sum_congr rfl fun right _ => (right_sum keys right p q m i).symm

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.grouped_eq_gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.grouped_eq_gather
