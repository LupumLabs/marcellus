import Max.Fracture.FrozenPatchUnknownDriveRank

/-! # Two unknown positive drives

The two fits share all initial terminal readings. Their first update splits the
zero-drop heat by `15/128` and their third signed moments already distinguish them.
-/

namespace Max.FrozenPatchUnknownDriveRankRegressions

open FrozenPatchReachableSummary FrozenPatchUnknownDriveRank
set_option autoImplicit false

def quarterDrives : Fin 2 → ℚ := ![1/4, 3/4]
def quarterWeights : Fin 2 → ℚ := ![1, 3]
def halfDrives : Fin 2 → ℚ := ![1/2, 1]
def halfWeights : Fin 2 → ℚ := ![3, 1]

theorem both_admissible : Admissible quarterDrives quarterWeights ∧ Admissible halfDrives halfWeights := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [quarterDrives, quarterWeights, halfDrives, halfWeights, Set.mem_Icc]

theorem observed_moments :
    [0,1,2,3,4].map (moment quarterDrives quarterWeights) = [4, 5/2, 7/4, 41/32, 61/64] ∧
    [0,1,2,3,4].map (moment halfDrives halfWeights) = [4, 5/2, 7/4, 11/8, 19/16] := by
  norm_num [moment, Fin.sum_univ_two, quarterDrives, quarterWeights, halfDrives, halfWeights]

theorem all_initial_readings : Through quarterDrives quarterWeights halfDrives halfWeights 0 := by
  apply (through_iff_moments ..).mpr
  intro k hk
  have bounds : k ≤ 2 := by omega
  interval_cases k <;>
    norm_num [moment, Fin.sum_univ_two, quarterDrives, quarterWeights, halfDrives, halfWeights]

theorem supplied_next_heat :
    (read quarterDrives (evolve quarterDrives quarterWeights 1) 0).heat = 163/128 ∧
    (read halfDrives (evolve halfDrives halfWeights 1) 0).heat = 37/32 ∧
    (read quarterDrives (evolve quarterDrives quarterWeights 1) 0).heat -
      (read halfDrives (evolve halfDrives halfWeights 1) 0).heat = 15/128 := by
  norm_num [FrozenPatchReachableSummary.read, evolve, step, moment, Fin.sum_univ_two,
    quarterDrives, quarterWeights, halfDrives, halfWeights]

end Max.FrozenPatchUnknownDriveRankRegressions
