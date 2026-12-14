import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualPricesGrouping

/-! The compiled right-row blocks retain the original ordered signed pair fold. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.OrderedBuckets

open Navier.Stokes3Analytic.EnergyBasis (dotQ toQ)
open ArchivedCorrection (ArchiveRow RawIndex)
open ArchivedCaps (amplitude)

private def pairsFor (rows : List ArchiveRow) (p q : Fin 4) (right : ArchiveRow) : List Tagged :=
  (activeRows rows p).map fun left =>
    let scale := dotQ (toQ (integerWave right.index.mode)) (amplitude left p)
    (addIndex left.index right.index,
      (scale * amplitude right q 0, scale * amplitude right q 1, scale * amplitude right q 2))

def foldRows (rows : List ArchiveRow) (p q : Fin 4) (keep : RawIndex → Bool)
    (rights : List ArchiveRow) (seed : List Tagged) : List Tagged :=
  ((rights.flatMap (pairsFor rows p q)).filter fun item => keep item.1).foldl
    (fun buckets item => insertContribution item buckets) seed

theorem grouped_eq_foldRows (rows : List ArchiveRow) (p q : Fin 4) (keep : RawIndex → Bool) :
    grouped rows p q keep = foldRows rows p q keep (activeRows rows q) [] := rfl

theorem fold_append (rows : List ArchiveRow) (p q : Fin 4) (keep : RawIndex → Bool)
    (left right : List ArchiveRow) (seed : List Tagged) :
    foldRows rows p q keep (left ++ right) seed =
      foldRows rows p q keep right (foldRows rows p q keep left seed) := by
  simp only [foldRows, List.flatMap_append, List.filter_append, List.foldl_append]

private theorem fold_blocks (rows : List ArchiveRow) (p q : Fin 4) (keep : RawIndex → Bool)
    (blocks : List (List ArchiveRow)) (seed : List Tagged) :
    foldRows rows p q keep blocks.flatten seed =
      blocks.foldl (fun acc rights => foldRows rows p q keep rights acc) seed := by
  induction blocks generalizing seed with
  | nil => rfl
  | cons block rest ih =>
    rw [List.flatten_cons, fold_append, ih, List.foldl_cons]

/-- Checkpoints can be elaborated separately and composed once after the full ordered partition. -/
theorem grouped_eq_blocks (rows : List ArchiveRow) (p q : Fin 4) (keep : RawIndex → Bool)
    (blocks : List (List ArchiveRow)) (complete : blocks.flatten = activeRows rows q) :
    grouped rows p q keep =
      blocks.foldl (fun acc rights => foldRows rows p q keep rights acc) [] := by
  rw [grouped_eq_foldRows, ← complete, fold_blocks]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedResidual.OrderedBuckets
