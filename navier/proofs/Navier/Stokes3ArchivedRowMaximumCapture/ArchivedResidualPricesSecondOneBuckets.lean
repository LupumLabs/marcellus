import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOnePair01
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOnePair10
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondOneTable

/-! Both ordered convolutions keep their own exact signed input traversal. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne

open ArchivedCorrection (secondRows)

theorem tables_sound (p q : Fin 4) : tables p q = grouped secondRows p q firstThreeKeep := by
  by_cases firstPair : p = 0 ∧ q = 1
  · obtain ⟨rfl, rfl⟩ := firstPair
    simp [tables, Pair01.buckets_complete]
  by_cases secondPair : p = 1 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := secondPair
    simp [tables, Pair10.buckets_complete]
  simp [tables, firstPair, secondPair]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondOne
