import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair12
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreePair21
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondThreeTable

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree

open ArchivedCorrection (RawIndex secondRows)

theorem reads_sound {m : RawIndex} (inside : m ∈ SecondTwo.outputKeys) (p q : Fin 4) :
    readBucket (tables p q) m = readBucket (grouped secondRows p q firstThreeKeep) m := by
  by_cases h12 : p = 1 ∧ q = 2
  · rw [tables, if_pos h12, h12.1, h12.2]
    exact pair12_complete inside
  by_cases h21 : p = 2 ∧ q = 1
  · rw [tables, if_neg h12, if_pos h21, h21.1, h21.2]
    exact pair21_complete inside
  rw [tables, if_neg h12, if_neg h21]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondThree
