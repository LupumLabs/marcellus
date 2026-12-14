import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourFold

/-! These checks start the exact positive bucket fold at the empty accumulator. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
namespace FirstFour

set_option maxRecDepth 2048 in
private theorem step0 : foldRows (rightBlock 0) [] = firstFourBuckets10 := by
  with_unfolding_all decide

set_option maxRecDepth 2048 in
private theorem step10 : foldRows (rightBlock 10) firstFourBuckets10 = firstFourBuckets20 := by
  with_unfolding_all decide

theorem fold_first_twenty :
    foldRows (rightBlock 0 ++ rightBlock 10) [] = firstFourBuckets20 := by
  rw [fold_append, step0, step10]

end FirstFour
end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
