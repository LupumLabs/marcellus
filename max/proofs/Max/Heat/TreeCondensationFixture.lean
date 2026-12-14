import Max.Heat.TreeCondensationBridge
import Max.Whitney.WhitneyPatchTreePhysicalReplay

/-! # The branching four-patch fixture, condensed

The bridged tree is built from the fixture's own patch curl forms, work maps, parent array
and admission certificate. Its condensed root value at the frozen source moment is the
replayed minimum `70127/1736656`.

Ledger:
* B4 proved: `condensed_threshold`, `condensed_value`. The route is
  `Physical.feasible_iff_condensed` followed by the replayed `physical_threshold`, so the
  check shares the replay's span restriction and does not recompute the minimum by
  elimination.
-/

namespace Max.TreeCondensation.Bridge.Fixture

open WhitneyPatchPhysicalCurl (localCurl_isPosSemidef)
open WhitneyPatchChainSoundness.Physical (active curl work)
open WhitneyPatchTreeData (parent owner tick minimum)
open WhitneyPatchTreeMesh (targetFrame targetMesh tests sourceMoment)

set_option autoImplicit false

/-- The fixture tree with the physical patch forms and works. -/
noncomputable abbrev tree : PatchTree ℝ (Unit → ℝ) 0 :=
  rootTree (active targetFrame owner) parent (curl targetFrame owner (tick : ℝ))
    (fun _ => localCurl_isPosSemidef targetFrame _ (tick : ℝ) targetMesh.facets.positive)
    (work targetFrame tests owner (tick : ℝ)) WhitneyPatchTreePorts.admitted.rooted

/-- The condensed root verdict at the frozen work is the replayed threshold. -/
theorem condensed_threshold (β : ℝ) :
    (summary tree).val (0, sourceMoment) ≤ β ↔ (minimum : ℝ) ≤ β :=
  (Physical.feasible_iff_condensed targetFrame tests owner parent (tick : ℝ) targetMesh
    WhitneyPatchTreePorts.admitted sourceMoment β).symm.trans
    (WhitneyPatchTreePhysicalReplay.physical_threshold β)

/-- B4 proved. The condensed root value at the frozen work is `70127/1736656`. -/
theorem condensed_value :
    (summary tree).val (0, sourceMoment) = ((70127 / 1736656 : ℝ) : WithTop ℝ) := by
  have hm : ((minimum : ℚ) : ℝ) = 70127 / 1736656 := by
    rw [WhitneyPatchTreePhysicalReplay.budgets.1]
    norm_num
  have down := (condensed_threshold (minimum : ℝ)).mpr le_rfl
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top down)
  have up := (condensed_threshold a).mp (by rw [← ha])
  rw [← ha] at down
  rw [← ha, ← hm, le_antisymm (WithTop.coe_le_coe.mp down) up]

end Max.TreeCondensation.Bridge.Fixture

/-- info: 'Max.TreeCondensation.Bridge.Fixture.condensed_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Bridge.Fixture.condensed_value
