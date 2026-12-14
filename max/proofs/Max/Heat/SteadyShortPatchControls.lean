import Max.Heat.SteadyShortPatch

/-! Exact controls for simultaneous ideal shorts on parallel faces. -/

namespace Max.SteadyShortPatchControls

open CurrentCertificate (Circuit)
open IdealShortLimit (IdealSteady idealResistance)
open SteadyResistanceUpdate (resistance unitDrive unitResponse)
open SteadyShortPatch (ShortPatch)
open Matrix
open scoped BigOperators

set_option autoImplicit false

private def parallel (drive : Fin 3 → ℚ) : Circuit 1 1 3 where
  tail _ := .cell 0
  head _ := .electrode 0
  conductance _ := 1
  conductance_pos _ := by norm_num
  electrodePotential := 0
  motionalVoltage := drive
  portInflow _ := 1

private def compatible : Circuit 1 1 3 := parallel ![0, 0, 2]
private def powered : Circuit 1 1 3 := parallel ![1, -1, 2]

private def pairIndex : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

private def base : Fin 1 → ℚ := fun _ => -(1 / 3)
private def column : Fin 1 → ℚ := fun _ => -(2 / 3)

private theorem compatible_base : compatible.Steady base :=
  (compatible.checkFeasible_iff _).mp (by decide +kernel)

private theorem powered_base : powered.Steady base :=
  (powered.checkFeasible_iff _).mp (by decide +kernel)

private theorem compatible_column (f : Fin 3) : (unitDrive compatible f).Steady column := by
  apply ((unitDrive compatible f).checkFeasible_iff _).mp
  revert f
  decide +kernel

private theorem powered_column (f : Fin 3) : (unitDrive powered f).Steady column := by
  apply ((unitDrive powered f).checkFeasible_iff _).mp
  revert f
  decide +kernel

private theorem compatible_replay : compatible.replay base = ![-(1 / 3), -(1 / 3), 5 / 3] := by
  decide +kernel

private theorem compatible_response (f g : Fin 3) :
    unitResponse compatible f base column g = if f = g then 2 / 3 else -(1 / 3) := by
  revert f g
  decide +kernel

private theorem powered_response (f g : Fin 3) :
    unitResponse powered f base column g = if f = g then 2 / 3 else -(1 / 3) := by
  revert f g
  decide +kernel

private theorem pairIndex_apply (i : Fin 2) :
    pairIndex i = ![(0 : Fin 3), 1] i := by
  revert i
  decide +kernel

private def pair (c : Circuit 1 1 3) : ShortPatch c 2 := ⟨pairIndex⟩

private def single (c : Circuit 1 1 3) (f : Fin 3) : ShortPatch c 1 :=
  ⟨⟨fun _ => f, fun a b _ => Subsingleton.elim a b⟩⟩

private def columns (k : ℕ) : Fin k → Fin 1 → ℚ := fun _ => column

private theorem pair_action (c : Circuit 1 1 3)
    (hr : ∀ f, resistance c f = 1)
    (hu : ∀ f g, unitResponse c f base column g = if f = g then 2 / 3 else -(1 / 3))
    (x : Fin 2 → ℚ) (j : Fin 2) :
    (pair c).systemAction base (columns 2) x j = (x 0 + x 1) / 3 := by
  rw [ShortPatch.systemAction_apply, Fin.sum_univ_two]
  fin_cases j <;>
    norm_num [pair, pairIndex_apply, columns, hr, hu] <;>
    ring

private theorem compatible_pair_action (x : Fin 2 → ℚ) (j : Fin 2) :
    (pair compatible).systemAction base (columns 2) x j = (x 0 + x 1) / 3 :=
  pair_action compatible (by decide +kernel) compatible_response x j

private theorem powered_pair_action (x : Fin 2 → ℚ) (j : Fin 2) :
    (pair powered).systemAction base (columns 2) x j = (x 0 + x 1) / 3 :=
  pair_action powered (by decide +kernel) powered_response x j

private def chooseFirst : Fin 2 → ℚ := ![-1, 0]
private def chooseSecond : Fin 2 → ℚ := ![0, -1]

private theorem compatible_rhs :
    (pair compatible).systemRhs base = ![-(1 / 3), -(1 / 3)] := by
  decide +kernel

private theorem first_solves :
    (pair compatible).systemAction base (columns 2) chooseFirst =
      (pair compatible).systemRhs base := by
  funext j
  rw [compatible_pair_action, compatible_rhs]
  revert j
  decide +kernel

private theorem second_solves :
    (pair compatible).systemAction base (columns 2) chooseSecond =
      (pair compatible).systemRhs base := by
  funext j
  rw [compatible_pair_action, compatible_rhs]
  revert j
  decide +kernel

private theorem first_current :
    (pair compatible).current base (columns 2) chooseFirst = ![-1, 0, 2] := by
  decide +kernel

private theorem second_current :
    (pair compatible).current base (columns 2) chooseSecond = ![0, -1, 2] := by
  decide +kernel

/-- The same two-short replay has two different branch splits with the same retained current. -/
theorem simultaneous_short_has_distinct_replays :
    let patch := pair compatible
    patch.systemAction base (columns 2) chooseFirst = patch.systemRhs base ∧
    patch.systemAction base (columns 2) chooseSecond = patch.systemRhs base ∧
    ∃ (i j : Fin 3 → ℚ),
      i = ![-1, 0, 2] ∧ j = ![0, -1, 2] ∧ i ≠ j ∧
      IdealSteady compatible patch.shorted i ∧ IdealSteady compatible patch.shorted j ∧
      (∀ f, idealResistance compatible patch.shorted f * i f =
        compatible.gradient (patch.potential base (columns 2) chooseFirst) f + compatible.offset f) ∧
      (∀ f, idealResistance compatible patch.shorted f * j f =
        compatible.gradient (patch.potential base (columns 2) chooseSecond) f + compatible.offset f) := by
  have hc (i : Fin 2) :
      ((pair compatible).columnCircuit i).Steady (columns 2 i) :=
    compatible_column (pairIndex i)
  obtain ⟨steadyFirst, facesFirst⟩ :=
    (pair compatible).replay_from_system compatible_base hc first_solves
  obtain ⟨steadySecond, facesSecond⟩ :=
    (pair compatible).replay_from_system compatible_base hc second_solves
  refine ⟨first_solves, second_solves, _, _, first_current, second_current, ?_,
    steadyFirst, steadySecond, facesFirst, facesSecond⟩
  · rw [first_current, second_current]
    decide +kernel

private def retained : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 2
private def retainedRow : Module.Dual ℚ (Fin 2 → ℚ) := -(LinearMap.proj (0 : Fin 2))

private theorem retained_response (x : Fin 2 → ℚ) :
    retained ((pair compatible).responseMap base (columns 2) x) = -(x 0 + x 1) / 3 := by
  change ((pair compatible).responseMap base (columns 2) x) 2 = _
  rw [ShortPatch.responseMap_apply, Fin.sum_univ_two]
  have hr : ∀ f, resistance compatible f = 1 := by decide +kernel
  have h₀ : (0 : Fin 3) ≠ 2 := by decide
  have h₁ : (1 : Fin 3) ≠ 2 := by decide
  norm_num [pair, pairIndex_apply, columns, hr, compatible_response, h₀, h₁]
  ring

/-- One reduced dual row certifies the same retained current for every ideal replay. -/
theorem retained_target_has_reduced_certificate :
    let patch := pair compatible
    retainedRow.comp (patch.systemAction base (columns 2)) =
      retained.comp (patch.responseMap base (columns 2)) ∧
    ∀ i, IdealSteady compatible patch.shorted i → retained i = 2 := by
  dsimp only
  have hrow : retainedRow.comp ((pair compatible).systemAction base (columns 2)) =
      retained.comp ((pair compatible).responseMap base (columns 2)) := by
    apply LinearMap.ext
    intro x
    simp only [retainedRow, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.proj_apply,
      compatible_pair_action, retained_response, neg_div]
  refine ⟨hrow, fun i hi => ?_⟩
  rw [(pair compatible).target_eq_of_row compatible_base
    (fun j => compatible_column (pairIndex j)) retained retainedRow hrow hi]
  simp only [compatible_replay, compatible_rhs, retained, retainedRow, LinearMap.neg_apply,
    LinearMap.proj_apply]
  decide +kernel

private def shortedBranch : Module.Dual ℚ (Fin 3 → ℚ) := LinearMap.proj 0

/-- The change in the first shorted-face current rules out a reduced row certificate for it. -/
theorem shorted_branch_has_no_reduced_certificate :
    let patch := pair compatible
    ¬ ∃ row : Module.Dual ℚ (Fin 2 → ℚ),
      row.comp (patch.systemAction base (columns 2)) =
        shortedBranch.comp (patch.responseMap base (columns 2)) := by
  dsimp only
  intro witness
  let patch := pair compatible
  have hc (i : Fin 2) : (patch.columnCircuit i).Steady (columns 2 i) :=
    compatible_column (pairIndex i)
  have hUnique := (patch.target_unique_iff_row compatible_base hc first_solves shortedBranch).mpr
    witness
  have hSecond := patch.idealSteady_of_system compatible_base hc second_solves
  have hBranch := hUnique _ hSecond
  norm_num [patch, first_current, second_current, shortedBranch] at hBranch

private def opposedRow : Module.Dual ℚ (Fin 2 → ℚ) :=
  LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 0 -
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1

private theorem powered_rhs :
    (pair powered).systemRhs base = ![2 / 3, -(4 / 3)] := by
  decide +kernel

private theorem opposed_left_null :
    opposedRow.comp ((pair powered).systemAction base (columns 2)) = 0 := by
  apply LinearMap.ext
  intro x
  simp [opposedRow, powered_pair_action]

private theorem opposed_rhs : opposedRow ((pair powered).systemRhs base) = 2 := by
  simp only [powered_rhs, opposedRow, LinearMap.sub_apply, LinearMap.proj_apply]
  decide +kernel

private theorem powered_single_action (f : Fin 3) (x : Fin 1 → ℚ) :
    (single powered f).systemAction base (columns 1) x 0 = x 0 / 3 := by
  rw [ShortPatch.systemAction_apply, Fin.sum_univ_one]
  have hr : ∀ g, resistance powered g = 1 := by decide +kernel
  simp [single, columns, hr, powered_response]
  ring

private theorem powered_single_unique (f : Fin 3) :
    ∃! i, IdealSteady powered (single powered f).shorted i := by
  let patch := single powered f
  let x : Fin 1 → ℚ := fun _ => 3 * powered.replay base f
  have hc (i : Fin 1) : (patch.columnCircuit i).Steady (columns 1 i) := powered_column f
  have hs : patch.systemAction base (columns 1) x = patch.systemRhs base := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [powered_single_action]
    change (3 * powered.replay base f) / 3 = powered.replay base f
    ring
  refine ⟨patch.current base (columns 1) x, patch.idealSteady_of_system powered_base hc hs, ?_⟩
  intro i hi
  obtain ⟨hiSystem, hiCurrent⟩ := patch.system_of_idealSteady powered_base hc hi
  have hiRow := congrFun (hiSystem.trans hs.symm) 0
  change (single powered f).systemAction base (columns 1) (patch.restrict i) 0 =
    (single powered f).systemAction base (columns 1) x 0 at hiRow
  simp only [powered_single_action] at hiRow
  have hEq : patch.restrict i = x := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    linarith only [hiRow]
  rw [hEq] at hiCurrent
  exact hiCurrent.symm

/-- Each isolated short is solvable. Together their powered cycle has a left-null obstruction. -/
theorem powered_pair_obstructed_despite_unique_isolated_replays :
    let patch := pair powered
    (∀ k : Fin 2, ∃! i, IdealSteady powered (single powered (patch.index k)).shorted i) ∧
    opposedRow.comp (patch.systemAction base (columns 2)) = 0 ∧
    opposedRow (patch.systemRhs base) = 2 ∧
    ¬ ∃ i, IdealSteady powered patch.shorted i := by
  refine ⟨fun k => powered_single_unique ((pair powered).index k),
    opposed_left_null, opposed_rhs, ?_⟩
  exact (pair powered).no_idealSteady_of_leftNull powered_base
    (fun j => powered_column (pairIndex j)) opposedRow opposed_left_null
    (by rw [opposed_rhs]; norm_num)

private def flat : Circuit 1 1 3 := parallel 0
private def allFaces : ShortPatch flat 3 := ⟨Function.Embedding.refl _⟩
private def flatBase : Fin 1 → ℚ := fun _ => 1 / 3
private def flatColumns : Fin 3 → Fin 1 → ℚ := 0

/-- An ideal reconstructed current can come from an inconsistent proposed short-face vector. -/
theorem ideal_current_can_have_inconsistent_proposed_coordinates :
    flat.Steady flatBase ∧
    (∀ i, (allFaces.columnCircuit i).Steady (flatColumns i)) ∧
    allFaces.current flatBase flatColumns 0 = ![1 / 3, 1 / 3, 1 / 3] ∧
    IdealSteady flat allFaces.shorted (allFaces.current flatBase flatColumns 0) ∧
    allFaces.systemAction flatBase flatColumns 0 ≠ allFaces.systemRhs flatBase ∧
    allFaces.restrict (allFaces.current flatBase flatColumns 0) ≠ 0 := by
  have hbase : flat.Steady flatBase :=
    (flat.checkFeasible_iff _).mp (by decide +kernel)
  have hcolumns (i : Fin 3) : (allFaces.columnCircuit i).Steady (flatColumns i) := by
    apply ((allFaces.columnCircuit i).checkFeasible_iff _).mp
    revert i
    decide +kernel
  have hcurrent : allFaces.current flatBase flatColumns 0 = flat.replay flatBase := by
    simp [ShortPatch.current]
  have hsystem : allFaces.systemAction flatBase flatColumns 0 ≠ allFaces.systemRhs flatBase := by
    intro h
    have hrow := congrFun h 0
    simp only [map_zero, Pi.zero_apply, ShortPatch.systemRhs_apply] at hrow
    exact (show 0 ≠ flat.replay flatBase 0 from by decide +kernel) hrow
  refine ⟨hbase, hcolumns, hcurrent.trans (by decide +kernel), ?_, hsystem,
    fun h => hsystem (allFaces.system_iff_restrict_current.mpr h)⟩
  rw [hcurrent]
  apply IdealShortLimit.idealSteady_iff_replay.mpr
  refine ⟨hbase, 0, fun f => ?_⟩
  have hshorted : f ∈ allFaces.shorted := allFaces.index_mem_shorted f
  have hvoltage : flat.gradient 0 f + flat.offset f = 0 := by
    revert f
    decide +kernel
  simp [idealResistance, hshorted, hvoltage]

end Max.SteadyShortPatchControls

/-- info: 'Max.SteadyShortPatchControls.simultaneous_short_has_distinct_replays' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatchControls.simultaneous_short_has_distinct_replays

/-- info: 'Max.SteadyShortPatchControls.retained_target_has_reduced_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatchControls.retained_target_has_reduced_certificate

/-- info: 'Max.SteadyShortPatchControls.shorted_branch_has_no_reduced_certificate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatchControls.shorted_branch_has_no_reduced_certificate

/-- info: 'Max.SteadyShortPatchControls.powered_pair_obstructed_despite_unique_isolated_replays' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatchControls.powered_pair_obstructed_despite_unique_isolated_replays

/-- info: 'Max.SteadyShortPatchControls.ideal_current_can_have_inconsistent_proposed_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyShortPatchControls.ideal_current_can_have_inconsistent_proposed_coordinates
