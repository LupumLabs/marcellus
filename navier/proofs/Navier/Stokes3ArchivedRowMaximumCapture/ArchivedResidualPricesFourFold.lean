import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesThreeBuckets
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesFourData

/-! Checkpoints preserve the original right-major order of the degree-four pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
namespace FirstFour

open Navier.Stokes3Analytic.EnergyBasis (dotQ toQ)
open ArchivedCorrection (ArchiveRow firstRows)
open ArchivedCaps (amplitude)

private def termsFor (right : ArchiveRow) : List Tagged :=
  (activeRows firstRows 2).map fun left =>
    let scale := dotQ (toQ (integerWave right.index.mode)) (amplitude left 2)
    (addIndex left.index right.index,
      (scale * amplitude right 2 0, scale * amplitude right 2 1, scale * amplitude right 2 2))

def rightBlock (start : ℕ) : List ArchiveRow :=
  ((activeRows firstRows 2).drop start).take 10

def foldRows (rights : List ArchiveRow) (seed : List Tagged) : List Tagged :=
  ((rights.flatMap termsFor).filter fun item => firstThreeKeep item.1).foldl
    (fun buckets item => insertContribution item buckets) seed

theorem original_eq_fold :
    grouped firstRows 2 2 firstThreeKeep = foldRows (activeRows firstRows 2) [] := rfl

theorem fold_append (left right : List ArchiveRow) (seed : List Tagged) :
    foldRows (left ++ right) seed = foldRows right (foldRows left seed) := by
  simp only [foldRows, List.flatMap_append, List.filter_append, List.foldl_append]

end FirstFour
end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual
