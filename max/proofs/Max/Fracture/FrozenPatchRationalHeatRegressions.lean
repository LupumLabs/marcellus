import Max.Fracture.FrozenPatchTwoAnchorHeat
import Max.Fracture.FrozenPatchMeanAnchor
import Max.Fracture.FrozenPatchRationalFourAtoms

/-! # Exact rational heat controls -/

namespace Max.FrozenPatchRationalHeatRegressions

open Max.FrozenPatchRationalHeatWitness
set_option autoImplicit false

def offAnchor : Fin 3 → Atom :=
  ![⟨-11 / 16, 32 / 1309⟩, ⟨11 / 24, 4248 / 803⟩, ⟨139 / 144, 23328 / 8687⟩]

def offMean : Fin 3 → Atom := ![⟨1 / 3, 216 / 65⟩, ⟨3 / 4, 8 / 5⟩, ⟨7 / 8, 40 / 13⟩]

theorem off_anchor_checked : check offAnchor (599 / 256) = true := by decide +kernel

theorem off_mean_checked : check offMean (7525 / 3072) = true := by decide +kernel

theorem same_target_without_mean_anchor :
    check offMean (7525 / 3072) = true ∧ ¬ FrozenPatchMeanAnchor.MeanAnchoredFit (7525 / 3072) :=
  ⟨off_mean_checked, FrozenPatchMeanAnchor.no_mean_anchor_7525⟩

/-- One exact target lies outside both the two-atom and two-anchor families. -/
theorem fragment_exclusions :
    (¬ ∃ atoms : Fin 2 → Atom, Fits atoms (599 / 256)) ∧
    ¬ FrozenPatchTwoAnchorHeat.Possible (599 / 256) := by
  refine ⟨no_two_atoms_of_nonsquare (by decide +kernel), ?_⟩
  intro anchored
  have accepted := (FrozenPatchTwoAnchorHeat.checkTarget_iff (599 / 256)).mpr anchored
  rw [show FrozenPatchTwoAnchorHeat.checkTarget (599 / 256) = false by decide +kernel] at accepted
  contradiction

theorem two_anchor_controls :
    FrozenPatchTwoAnchorHeat.checkTarget (589 / 256) = true ∧
    FrozenPatchTwoAnchorHeat.checkTarget (639 / 256) = true ∧
    FrozenPatchTwoAnchorHeat.checkTarget (20939 / 9216) = false ∧
    FrozenPatchTwoAnchorHeat.checkTarget (23339 / 9216) = false := by
  decide +kernel

private def exactMoments {n : ℕ} (atoms : Fin n → Atom) (target : ℚ) : Bool :=
  decide (moment atoms 0 = 8 ∧ moment atoms 1 = 5 ∧ moment atoms 2 = 29 / 8 ∧
    moment atoms 4 = 29 / 4 - 2 * target)

theorem rejects_reordered_rows :
    let atoms : Fin 3 → Atom := ![offAnchor 1, offAnchor 0, offAnchor 2]
    exactMoments atoms (599 / 256) = true ∧ check atoms (599 / 256) = false := by
  decide +kernel

theorem rejects_split_duplicate_drive :
    let half : Atom := ⟨(offAnchor 0).drive, (offAnchor 0).weight / 2⟩
    let atoms : Fin 4 → Atom := ![half, half, offAnchor 1, offAnchor 2]
    exactMoments atoms (599 / 256) = true ∧ check atoms (599 / 256) = false := by
  decide +kernel

theorem rejects_zero_weight :
    let atoms : Fin 4 → Atom := ![offAnchor 0, ⟨0, 0⟩, offAnchor 1, offAnchor 2]
    exactMoments atoms (599 / 256) = true ∧ check atoms (599 / 256) = false := by
  decide +kernel

theorem rejects_drive_outside_support :
    let atoms : Fin 2 → Atom := ![⟨-11 / 8, 8 / 65⟩, ⟨21 / 32, 512 / 65⟩]
    exactMoments atoms (10955 / 4096) = true ∧ check atoms (10955 / 4096) = false := by
  decide +kernel

theorem rejects_wrong_target : check offAnchor (600 / 256) = false := by decide +kernel

theorem four_atom_near_upper_contact :
    let upper := FrozenPatchRationalFourAtoms.upperHeat
    let lower := FrozenPatchRationalFourAtoms.lowerHeat
    let target := upper - (upper - lower) / 10^12
    check (FrozenPatchRationalFourAtoms.produceAtoms target) target = true := by
  decide +kernel

end Max.FrozenPatchRationalHeatRegressions
