import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBatch2Head
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesSecondTwoBatch2Tail

/-! The two exact 24-price comparisons reassemble the original batch. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo

open ArchivedCorrection (secondRows)

theorem batch2_checked :
    ((priceWords.drop 96).take 48).all (priceChecks secondRows tables 2) = true := by
  have same : (priceWords.drop 96).take 48 =
      (priceWords.drop 96).take 24 ++ (priceWords.drop 120).take 24 := by decide +kernel
  rw [same, List.all_append, batch2_head_checked, batch2_tail_checked]
  rfl

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.SecondTwo
