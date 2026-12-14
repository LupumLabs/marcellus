import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesKernel
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoArithmetic

/-! Complete raw-preimage sums check buckets without intermediate output tables. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic
open Navier.Stokes3Analytic.EnergyBasis (dotQ toQ)
open Navier.Stokes3Analytic.Reference
open ArchivedCorrection (ArchiveRow RawIndex RationalVector)
open ArchivedCaps (amplitude)

private def subIndex (a b : RawIndex) : RawIndex :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

private theorem mode_sub (a b : RawIndex) : (subIndex a b).mode = a.mode - b.mode := by
  funext i
  fin_cases i <;> rfl

private theorem mode_injective : Function.Injective RawIndex.mode := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ eq
  exact Prod.ext (congrFun eq 0) (Prod.ext (congrFun eq 1) (congrFun eq 2))

private def findIndex (rows : List ArchiveRow) (m : RawIndex) : Option ArchiveRow :=
  rows.find? fun row => decide (row.index = m)

private def lookupIndex (rows : List ArchiveRow) (p : Fin 4) (m : RawIndex) : Fin 3 → ℚ :=
  ((findIndex rows m).map (fun row => amplitude row p)).getD 0

private theorem lookupIndex_eq (rows : List ArchiveRow) (p : Fin 4) (m : RawIndex) :
    lookupIndex rows p m = lookup rows p m.mode := by
  have predicate : (fun row : ArchiveRow => decide (row.index = m)) =
      fun row => decide (row.index.mode = m.mode) := by
    funext row
    by_cases equal : row.index = m
    · simp [equal]
    · have unequal : row.index.mode ≠ m.mode := fun h => equal (mode_injective h)
      simp [equal, unequal]
  rw [lookupIndex, findIndex, lookup, predicate]

private def joinedTerm (find : RawIndex → Option ArchiveRow) (p q : Fin 4) (m : RawIndex)
    (right : ArchiveRow) : RationalVector :=
  match find (subIndex m right.index) with
  | none => 0
  | some left =>
    let scale := dotQ (toQ (integerWave right.index.mode)) (amplitude left p)
    (scale * amplitude right q 0, scale * amplitude right q 1, scale * amplitude right q 2)

/-- Each original signed right row looks up its exact left preimage at one output. -/
def gatherIndexWith (find : RawIndex → Option ArchiveRow) (rows : List ArchiveRow)
    (p q : Fin 4) (m : RawIndex) : RationalVector :=
  (rows.map (joinedTerm find p q m)).sum

def gatherIndex (rows : List ArchiveRow) (p q : Fin 4) (m : RawIndex) : RationalVector :=
  gatherIndexWith (findIndex rows) rows p q m

theorem gatherIndexWith_eq {rows : List ArchiveRow} {find : RawIndex → Option ArchiveRow}
    (correct : ∀ n, find n = rows.find? (fun r => decide (r.index = n)))
    (p q : Fin 4) (m : RawIndex) :
    gatherIndexWith find rows p q m = gatherIndex rows p q m := by
  have eq : find = findIndex rows := funext correct
  rw [eq, gatherIndex]

private theorem vector_injective : Function.Injective vector := by
  rintro ⟨a, b, c⟩ ⟨d, e, f⟩ eq
  exact Prod.ext (congrFun eq 0) (Prod.ext (congrFun eq 1) (congrFun eq 2))

private theorem vector_list_sum (terms : List RationalVector) (i : Fin 3) :
    vector terms.sum i = (terms.map fun v => vector v i).sum := by
  induction terms with
  | nil => fin_cases i <;> rfl
  | cons term rest ih =>
    have add_components : vector (term + rest.sum) i = vector term i + vector rest.sum i := by
      fin_cases i <;> rfl
    simp only [List.sum_cons, List.map_cons, add_components, ih]

private theorem joinedTerm_eq (rows : List ArchiveRow) (p q : Fin 4) (m : RawIndex)
    (right : ArchiveRow) (i : Fin 3) :
    vector (joinedTerm (findIndex rows) p q m right) i =
      dotQ (toQ (integerWave right.index.mode)) (lookup rows p (m.mode - right.index.mode)) *
        amplitude right q i := by
  rw [← mode_sub, ← lookupIndex_eq]
  unfold joinedTerm lookupIndex
  cases findIndex rows (subIndex m right.index) with
  | none => fin_cases i <;> simp [vector, dotQ]
  | some _ => fin_cases i <;> rfl

theorem gatherIndex_eq {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (p q : Fin 4) (m : RawIndex) : vector (gatherIndex rows p q m) = gather rows p q m.mode := by
  funext i
  rw [gatherIndex, gatherIndexWith, vector_list_sum, List.map_map, gather,
    List.sum_toFinset _ (List.Nodup.of_map ArchiveRow.index keys)]
  congr 1
  exact List.map_congr_left fun right _ => joinedTerm_eq rows p q m right i

theorem gatherIndex_eq_bucket {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    (p q : Fin 4) (keep : RawIndex → Bool) {m : RawIndex} (inside : keep m = true) :
    gatherIndex rows p q m = readBucket (grouped rows p q keep) m := by
  apply vector_injective
  rw [gatherIndex_eq keys, grouped_eq_gather keys p q keep inside]

/-- The same exact projection only needs agreement at the output being priced. -/
theorem checked_price_of_reads {rows : List ArchiveRow} (keys : (rows.map ArchiveRow.index).Nodup)
    {tables : Fin 4 → Fin 4 → List Tagged} (keep : RawIndex → Bool)
    {d : Fin 7} {entry : PriceWord} (inside : keep entry.1 = true)
    (agree : ∀ p q, readBucket (tables p q) entry.1 = readBucket (grouped rows p q keep) entry.1)
    (checked : priceChecks rows tables d entry = true) :
    ‖Residual.complexVector (evaluate rows d entry.1.mode).value‖ ≤ (q80 entry.2 : ℝ) := by
  have sameProjection :
      (fun p q : Fin 4 => project entry.1.mode (vector (readBucket (tables p q) entry.1))) =
        fun p q => project entry.1.mode (vector (readBucket (grouped rows p q keep) entry.1)) := by
    funext p q
    rw [agree]
  have sameEvaluation : cachedEvaluate rows tables d entry.1 =
      cachedEvaluate rows (fun p q => grouped rows p q keep) d entry.1 := by
    unfold cachedEvaluate
    rw [sameProjection]
  exact checked_price keys keep (fun _ _ => rfl) inside
    (by simpa only [priceChecks, sameEvaluation] using checked)

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.checked_price_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.checked_price_of_reads

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.gatherIndex_eq_bucket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.gatherIndex_eq_bucket

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open Navier.Stokes3Analytic.EnergyBasis (dotQ toQ)
open ArchivedCorrection (ArchiveRow RawIndex RationalVector)
open ArchivedCaps (amplitude)

/-- Only exact integer/rational fields enter the closed arithmetic computation. -/
def lowerRow (r : ArchiveRow) : Arithmetic.Row :=
  ⟨r.index, (integerWave r.index.mode 0, integerWave r.index.mode 1, integerWave r.index.mode 2),
    r.c0, r.c1, r.c2⟩

private theorem lower_amplitude (r : ArchiveRow) (p : Fin 4) :
    vector (Arithmetic.amplitude (lowerRow r) p) = amplitude r p := by
  fin_cases p <;> rfl

private theorem lower_contribution (l r : ArchiveRow) (p q : Fin 4) :
    Arithmetic.contribution (lowerRow l) (lowerRow r) p q =
      let scale := dotQ (toQ (integerWave r.index.mode)) (amplitude l p)
      (scale * amplitude r q 0, scale * amplitude r q 1, scale * amplitude r q 2) := by
  have dot_eq : Arithmetic.dot (lowerRow r).wave (Arithmetic.amplitude (lowerRow l) p) =
      dotQ (toQ (integerWave r.index.mode)) (amplitude l p) := by
    rw [← lower_amplitude l p]
    simp [Arithmetic.dot, lowerRow, dotQ, toQ, Fin.sum_univ_three, vector]
  unfold Arithmetic.contribution
  rw [dot_eq, ← lower_amplitude r q]
  rfl

theorem gather_arithmetic_eq (find : RawIndex → Option ArchiveRow)
    (rows : List ArchiveRow) (p q : Fin 4) (m : RawIndex) :
    Arithmetic.gather (fun n => (find n).map lowerRow) (rows.map lowerRow) p q m =
      gatherIndexWith find rows p q m := by
  induction rows with
  | nil => rfl
  | cons right tail ih =>
    unfold Arithmetic.gather gatherIndexWith at ih ⊢
    simp only [List.map_cons, List.filterMap_cons, List.sum_cons]
    have same : Arithmetic.subIndex m (lowerRow right).index = subIndex m right.index := rfl
    rw [same]
    unfold joinedTerm
    cases matched : find (subIndex m right.index) with
    | none =>
      simp only [Option.map_none, zero_add]
      exact ih
    | some left =>
      simp only [Option.map_some, Arithmetic.sum]
      rw [lower_contribution, ih]
      rfl

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
