import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourPrefix
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourStep20
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourStep30
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourStep40
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourStep45

/-! All five checkpoints compose into the complete original pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
namespace FirstFour

open ArchivedCorrection (firstRows)

private theorem right_partition : activeRows firstRows 2 =
    ((rightBlock 0 ++ rightBlock 10) ++ rightBlock 20) ++ rightBlock 30 ++ rightBlock 40 := by
  with_unfolding_all decide

theorem bucket_complete : grouped firstRows 2 2 firstThreeKeep = firstFourBuckets50 := by
  rw [original_eq_fold, right_partition]
  calc
    _ = foldRows (rightBlock 40)
          (foldRows (rightBlock 30)
            (foldRows (rightBlock 20) (foldRows (rightBlock 0 ++ rightBlock 10) []))) := by
      rw [fold_append, fold_append, fold_append]
    _ = firstFourBuckets50 := by
      rw [fold_first_twenty, step20, step30, split_last_block, fold_append, step40, step45]

def tables (p q : Fin 4) : List Tagged :=
  if p = 2 ∧ q = 2 then firstFourBuckets50 else grouped firstRows p q firstThreeKeep

theorem tables_sound (p q : Fin 4) : tables p q = grouped firstRows p q firstThreeKeep := by
  by_cases low : p = 2 ∧ q = 2
  · obtain ⟨rfl, rfl⟩ := low
    simp [tables, bucket_complete]
  · simp [tables, low]

end FirstFour
end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
