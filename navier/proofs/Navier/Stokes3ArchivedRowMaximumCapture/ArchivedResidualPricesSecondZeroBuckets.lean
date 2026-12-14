import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep0
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep20
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep30
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep35
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep40
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep45
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondZeroStep47

/-! The complete ordered input partition is checked before composing the exact buckets. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero

open ArchivedCorrection (ArchiveRow secondRows)

private def blocks : List (List ArchiveRow) :=
  [rightBlock 0 10, rightBlock 10 10, rightBlock 20 10, rightBlock 30 5,
    rightBlock 35 5, rightBlock 40 5, rightBlock 45 2, rightBlock 47 3]

private theorem complete : blocks.flatten = activeRows secondRows 0 := by
  with_unfolding_all decide

theorem buckets_complete : grouped secondRows 0 0 firstThreeKeep = buckets50 := by
  rw [OrderedBuckets.grouped_eq_blocks secondRows 0 0 firstThreeKeep blocks complete]
  change blocks.foldl (fun seed rights => foldBlock rights seed) [] = buckets50
  simp only [blocks, List.foldl_cons, step0, step10, step20, step30, step35, step40, step45, step47,
    List.foldl_nil]

def tables (p q : Fin 4) : List Tagged :=
  if p = 0 ∧ q = 0 then buckets50 else grouped secondRows p q firstThreeKeep

theorem tables_sound (p q : Fin 4) : tables p q = grouped secondRows p q firstThreeKeep := by
  by_cases pair : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := pair
    simp [tables, buckets_complete]
  · simp [tables, pair]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondZero
