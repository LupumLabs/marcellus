import Max.Whitney.WorkCurlBipyramidData
import Max.Whitney.WorkCurlCertificate

/-! The exact Cartesian bipyramid fixtures replay on the extracted verdict paths. -/

namespace Max.WorkCurlBipyramid

open Aeneas Aeneas.Std Result
open MaxWorkCurlSource.work_curl
open Max.WorkCurlBipyramidData Max.WorkCurlCertificate

set_option autoImplicit false

private theorem rows_from_finite (rows : WorkCurlRows) (v : Slice I64) (d : U64)
    (checks : ∀ r : Fin rows.rhs.length,
      ∑ j ∈ Finset.range columns.val, coefficient columns rows r.val j * representedTarget v d j =
        rhs rows r.val) :
    SolvesRows columns rows (representedTarget v d) :=
  fun r bound => checks ⟨r, bound⟩

private theorem dual_from_finite (rows : WorkCurlRows) (y z : Slice I64)
    (checks : ∀ j : Fin columns.val,
      columnPairing columns rows y j.val + columnPairing columns curl z j.val = 0)
    (separates : rhsPairing rows y + rhsPairing curl z ≠ 0) :
    SignedDual columns rows curl y z :=
  ⟨fun j bound => checks ⟨j, bound⟩, separates⟩

private theorem curl_valid : RowsValid columns curl := ⟨by decide, by decide⟩

theorem nonmatching_dual_replays :
    kernel.dual_failure columns genericWork curl genericY genericZ = ok none := by
  apply (dual_accepts_iff columns genericWork curl genericY genericZ
    ⟨by decide, by decide⟩ curl_valid (by decide) (by decide)).mpr
  apply dual_from_finite <;> decide +kernel

theorem coincident_primal_replays :
    kernel.primal_failure columns coincidentWork curl coincidentV coincidentDenominator = ok none := by
  apply (primal_accepts_iff columns coincidentWork curl coincidentV coincidentDenominator
    (by decide) ⟨by decide, by decide⟩ curl_valid (by decide) (by decide)).mpr
  constructor <;> apply rows_from_finite <;> decide +kernel

theorem blind_axial_primal_replays :
    kernel.primal_failure columns blindAxialWork curl blindAxialV blindAxialDenominator = ok none := by
  apply (primal_accepts_iff columns blindAxialWork curl blindAxialV blindAxialDenominator
    (by decide) ⟨by decide, by decide⟩ curl_valid (by decide) (by decide)).mpr
  constructor <;> apply rows_from_finite <;> decide +kernel

theorem blind_fixed_dual_replays :
    kernel.dual_failure columns blindFixedWork curl blindFixedY blindFixedZ = ok none := by
  apply (dual_accepts_iff columns blindFixedWork curl blindFixedY blindFixedZ
    ⟨by decide, by decide⟩ curl_valid (by decide) (by decide)).mpr
  apply dual_from_finite <;> decide +kernel

/-- The fixed probes rule out every closed target on the very split where
the two axial probes accept the one-third target gradient. -/
theorem blind_spot :
    (kernel.primal_failure columns blindAxialWork curl blindAxialV blindAxialDenominator =
      ok none) ∧
      ¬ ∃ x, JointSolution columns blindFixedWork curl x :=
  ⟨blind_axial_primal_replays, dual_excludes columns blindFixedWork curl blindFixedY blindFixedZ
    ⟨by decide, by decide⟩ curl_valid (by decide) (by decide) blind_fixed_dual_replays⟩

end Max.WorkCurlBipyramid
