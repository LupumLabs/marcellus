import Max.Arithmetic.CheckedRefinementRefusal
import Max.Whitney.WhitneyIncidence

/-! An incidence mutation on the registered hub preserves CSR lengths and index bounds
while changing the seam IDs supplied to the adjoint force calculation. -/

namespace Max.WhitneyIncidenceRegressions

open Aeneas Aeneas.Std Result
open CheckedRefinementVerdict
open CheckedRefinementRefusal (hub)
open WhitneyIncidence (incident)

set_option autoImplicit false

/-- Move seam `1` to patch `0` and seam `3` to patch `1`. Both rows remain sorted. -/
def misplacedLowerRows : List (List ℕ) := [[0, 1], [2, 3], [], [], []]

/-- The wrong lower rows use the same offsets and every seam ID once. Every patch's
CSR read succeeds, but patch `0` reads seam `1` in place of its seam `3`. -/
theorem misplaced_lower_seams :
    offsetsOf misplacedLowerRows = offsetsOf (incidenceRows hub (incident .Lower)) ∧
    List.Perm misplacedLowerRows.flatten (List.range hub.seams.length) ∧
    (∀ p : Usize, p.val < hub.patches.length → ∃ row,
      incidentAt (offsetsOf misplacedLowerRows) (idsOf misplacedLowerRows) p = ok row) ∧
    incidentAt (offsetsOf misplacedLowerRows) (idsOf misplacedLowerRows) 0#usize =
      ok (edgesOf [0, 1]) ∧
    incidentAt (offsetsOf misplacedLowerRows) (idsOf misplacedLowerRows) 0#usize ≠
      ok (edgesOf (incident .Lower hub 0)) := by
  have goodRows : incidenceRows hub (incident .Lower) = [[0, 3], [1, 2], [], [], []] := by
    decide +kernel
  have offsetBound : misplacedLowerRows.length + 1 ≤ UScalar.cMax .Usize := by decide
  have idBound : misplacedLowerRows.flatten.length ≤ UScalar.cMax .Usize := by decide
  have readWrong : incidentAt (offsetsOf misplacedLowerRows) (idsOf misplacedLowerRows) 0#usize =
      ok (edgesOf [0, 1]) := incidentAt_eq misplacedLowerRows 0#usize (by decide) offsetBound idBound
  refine ⟨?_, List.Perm.rfl, ?_, readWrong, ?_⟩
  · rw [goodRows]
    rfl
  · intro p hp
    have inside : p.val < misplacedLowerRows.length := hp
    exact ⟨_, incidentAt_eq misplacedLowerRows p inside offsetBound idBound⟩
  · rw [readWrong, show incident .Lower hub 0 = [0, 3] from by decide +kernel]
    intro same
    have words := congrArg (fun row : Slice Usize => row.val[1]?.map UScalar.val) (Result.ok.inj same)
    have fit : 2 ≤ Usize.max := pointerBound _ (by decide)
    change ((edgesOf [0, 1]).val[1]?).map UScalar.val =
      ((edgesOf [0, 3]).val[1]?).map UScalar.val at words
    simp [edgesOf_val (xs := [0, 1]) fit, edgesOf_val (xs := [0, 3]) fit,
      indexWord_val (n := 1) (by decide), indexWord_val (n := 3) (by decide)] at words

end Max.WhitneyIncidenceRegressions
