import Max.Remeshing.MovingPlanarIsolatedContact
import Max.Remeshing.MovingPlanarPairEvents

namespace Max.MovingPlanar.PairEventControls

open BranchHeatRootCover
open IsolatedContact (Vertex motion ab cd)

set_option autoImplicit false

private theorem result_of_verified_cover {n : ℕ} (paths : Vertex → Trajectory)
    (records : Fin n → Isolator 14) (result : Bool)
    (present : (checkNonincidentPairEvents paths ab cd records).isSome = true)
    (expected : result = true ↔ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → PairGood paths ab cd t) :
    checkNonincidentPairEvents paths ab cd records = some result := by
  obtain ⟨actual, checked⟩ := Option.isSome_iff_exists.mp present
  have same := Bool.eq_iff_iff.mpr ((checkNonincidentPairEvents_correct _ _ _ _ checked).trans
    expected.symm)
  rwa [same] at checked

private def irrationalRecords : Fin 7 → Isolator 14 :=
  ![⟨4, -9 / 8, -7 / 8, by norm_num⟩,
    ⟨0, -3 / 4, -7 / 10, by norm_num⟩,
    ⟨5, -5 / 8, -3 / 8, by norm_num⟩,
    ⟨12, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨2, 3 / 8, 5 / 8, by norm_num⟩,
    ⟨0, 7 / 10, 3 / 4, by norm_num⟩,
    ⟨13, 7 / 8, 9 / 8, by norm_num⟩]

theorem isolated_irrational_contact_detected :
    checkNonincidentPairEvents (motion (1 / 2)) ab cd irrationalRecords = some false := by
  apply result_of_verified_cover _ _ _ (by decide +kernel)
  simpa using IsolatedContact.rational_replay_counterexample.2.2

private def missingSection : Fin 6 → Isolator 14 :=
  ![irrationalRecords 0, irrationalRecords 1, irrationalRecords 2, irrationalRecords 3,
    irrationalRecords 4, irrationalRecords 6]

theorem missing_contact_section_refused :
    checkNonincidentPairEvents (motion (1 / 2)) ab cd missingSection = none := by
  decide +kernel

private def endpointRecords : Fin 3 → Isolator 14 :=
  ![⟨0, -9 / 8, -7 / 8, by norm_num⟩,
    ⟨12, -1 / 8, 1 / 8, by norm_num⟩,
    ⟨13, 7 / 8, 9 / 8, by norm_num⟩]

theorem final_time_contact_detected :
    checkNonincidentPairEvents (motion 1) ab cd endpointRecords = some false := by
  apply result_of_verified_cover _ _ _ (by decide +kernel)
  simp only [Bool.false_eq_true, false_iff]
  intro good
  have different := (IsolatedContact.pairGood_iff 1 zero_le_one 1 zero_le_one le_rfl).mp
    (good 1 zero_le_one le_rfl)
  exact different (by simp [IsolatedContact.sectionTime])

private def stationary (p : Point ℚ) : Trajectory := ⟨p, p⟩

private def separated : Vertex → Trajectory
  | .a => stationary (0, 0)
  | .b => stationary (1, 0)
  | .c => stationary (2, 0)
  | .d => stationary (3, 0)

private def guardRecords : Fin 2 → Isolator 14 :=
  ![endpointRecords 1, endpointRecords 2]

theorem collinear_separated_pair_verified :
    checkNonincidentPairEvents separated ab cd guardRecords = some true := by
  apply result_of_verified_cover _ _ _ (by decide +kernel)
  simp only [true_iff]
  intro t _ _
  rw [IsolatedContact.nonincident.pairGood_iff]
  rintro ⟨p, ⟨u, _, upper, first⟩, ⟨v, lower, _, second⟩⟩
  have same := congrArg Prod.fst (first.trans second.symm)
  norm_num [separated, ab, cd, stationary, Trajectory.position, segmentPoint] at same
  linarith

theorem incident_pair_refused :
    checkNonincidentPairEvents separated ab (.b, .d) guardRecords = none := by
  decide +kernel

end Max.MovingPlanar.PairEventControls
