import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeData

/-! The degree-three tables group every original signed ordered pair at positive outputs. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Supplier
open ArchivedCorrection (RawIndex firstRows)

def firstThreeKeep (m : RawIndex) : Bool := decide (Positive m.mode)

def firstThreeTables (p q : Fin 4) : List Tagged :=
  if p = 1 ∧ q = 2 then firstThreeBuckets12
  else if p = 2 ∧ q = 1 then firstThreeBuckets21
  else grouped firstRows p q firstThreeKeep

set_option maxRecDepth 2048 in
private theorem first_three_buckets12 : grouped firstRows 1 2 firstThreeKeep = firstThreeBuckets12 := by
  with_unfolding_all decide

set_option maxRecDepth 2048 in
private theorem first_three_buckets21 : grouped firstRows 2 1 firstThreeKeep = firstThreeBuckets21 := by
  with_unfolding_all decide

theorem first_three_tables_sound (p q : Fin 4) :
    firstThreeTables p q = grouped firstRows p q firstThreeKeep := by
  by_cases a : p = 1 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := a
    simp [firstThreeTables, first_three_buckets12]
  by_cases b : p = 2 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := b
    simp [firstThreeTables, first_three_buckets21]
  simp [firstThreeTables, a, b]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
