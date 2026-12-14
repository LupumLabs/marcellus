import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair02
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair11
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoPair20
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoTable

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (RawIndex secondRows)

theorem reads_sound {m : RawIndex} (inside : m ∈ outputKeys) (p q : Fin 4) :
    readBucket (tables p q) m = readBucket (grouped secondRows p q firstThreeKeep) m := by
  by_cases h02 : p = 0 ∧ q = 2
  · rw [tables, if_pos h02, h02.1, h02.2]
    exact pair02_complete inside
  by_cases h11 : p = 1 ∧ q = 1
  · rw [tables, if_neg h02, if_pos h11, h11.1, h11.2]
    exact pair11_complete inside
  by_cases h20 : p = 2 ∧ q = 0
  · rw [tables, if_neg h02, if_neg h11, if_pos h20, h20.1, h20.2]
    exact pair20_complete inside
  rw [tables, if_neg h02, if_neg h11, if_neg h20]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
