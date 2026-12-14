import Max.Heat.SteadyResistanceUpdate

/-!
# Face heat after a finite resistance change

Both replays use the same ordered faces, orientations, voltage offsets, and prescribed
port inflows. The difference of the steady currents is balanced. In the metric of the
midpoint resistances, adding twice that difference to the resistance forcing preserves
its squared norm. This gives a bound on any signed row of corrected face heat changes.
The replacement metric also bounds the current change and the uncorrected signed heat
change using the old replay and the edited resistances.
-/

namespace Max.SteadyHeatReflection

open CurrentCertificate (Circuit finiteSum)
open SteadyDriveResponse (Balanced)
open SteadyResistanceUpdate (resistance resistance_pos withResistance resistance_withResistance
  weightedInner_replay_of_balanced weightedInner_self_eq_heat)
open scoped BigOperators

set_option autoImplicit false

variable {cells electrodes faces : Nat} {c : Circuit cells electrodes faces}

private theorem finiteSum_eq_sum {n : Nat} (f : Fin n → Rat) :
    finiteSum f = ∑ i, f i := List.sum_ofFn

/-- The resistance change times the old current, expressed in the replacement metric. -/
def oldForcing (c : Circuit cells electrodes faces) (r : Fin faces → Rat)
    (p : Fin cells → Rat) (e : Fin faces) : Rat :=
  (r e - resistance c e) * c.replay p e / r e

/-- Energy of the old-replay forcing in the replacement metric. -/
def oldForcingEnergy (c : Circuit cells electrodes faces) (r : Fin faces → Rat)
    (h : ∀ e, 0 < r e) (p : Fin cells → Rat) : Rat :=
  (withResistance c r h).heat (oldForcing c r p)

/-- Signed heat cap from the old replay and rational row and pairing bounds `L` and `K`. -/
def oldSignedHeatCap (c : Circuit cells electrodes faces) (r : Fin faces → Rat)
    (h : ∀ e, 0 < r e) (p : Fin cells → Rat) (z : Fin faces → Rat) (L K : Rat) : Rat :=
  finiteSum (fun e => z e * (r e - resistance c e) * (c.replay p e) ^ 2) +
    2 * K + L * oldForcingEnergy c r h p

/-- Two potential replays on one circuit with a positive replacement resistance on each face. -/
structure ReplayPair (c : Circuit cells electrodes faces) where
  newResistance : Fin faces → Rat
  positive : ∀ e, 0 < newResistance e
  oldPotential : Fin cells → Rat
  newPotential : Fin cells → Rat

namespace ReplayPair

variable (pair : ReplayPair c)

def newCircuit : Circuit cells electrodes faces :=
  withResistance c pair.newResistance pair.positive

def oldCurrent : Fin faces → Rat := c.replay pair.oldPotential

def newCurrent : Fin faces → Rat := pair.newCircuit.replay pair.newPotential

def currentDifference : Fin faces → Rat := pair.newCurrent - pair.oldCurrent

def midpointCurrent (e : Fin faces) : Rat := (pair.oldCurrent e + pair.newCurrent e) / 2

def midpointResistance (e : Fin faces) : Rat := (resistance c e + pair.newResistance e) / 2

theorem midpointResistance_pos (e : Fin faces) : 0 < pair.midpointResistance e :=
  div_pos (add_pos (resistance_pos c e) (pair.positive e)) (by norm_num)

def midpointCircuit : Circuit cells electrodes faces :=
  withResistance c pair.midpointResistance pair.midpointResistance_pos

def resistanceDifference (e : Fin faces) : Rat := pair.newResistance e - resistance c e

/-- The changed resistance times the midpoint current, expressed in the midpoint metric. -/
def forcing (e : Fin faces) : Rat :=
  pair.resistanceDifference e * pair.midpointCurrent e / pair.midpointResistance e

def reflectedCurrent (e : Fin faces) : Rat := pair.forcing e + 2 * pair.currentDifference e

/-- The physical new Ohmic heat minus the old Ohmic heat on the same face. -/
def faceHeatChange (e : Fin faces) : Rat :=
  pair.newCircuit.faceHeat pair.newCurrent e - c.faceHeat pair.oldCurrent e

/-- The quadratic term in the local heat identity. -/
def correction (e : Fin faces) : Rat := pair.resistanceDifference e * pair.currentDifference e ^ 2 / 4

private theorem newCircuit_resistance (e : Fin faces) :
    resistance pair.newCircuit e = pair.newResistance e :=
  resistance_withResistance c pair.newResistance pair.positive e

private theorem weightedInner_eq_sum (c : Circuit cells electrodes faces) (i j : Fin faces → Rat) :
    c.weightedInner i j = ∑ e, resistance c e * i e * j e := by
  simp only [Circuit.weightedInner, finiteSum_eq_sum, div_eq_mul_inv, resistance]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem faceHeat_eq_resistance (c : Circuit cells electrodes faces) (i : Fin faces → Rat)
    (e : Fin faces) : c.faceHeat i e = resistance c e * i e ^ 2 := by
  rw [Circuit.faceHeat, div_eq_mul_inv, resistance, mul_comm]

private theorem midpoint_inner (i j : Fin faces → Rat) :
    pair.midpointCircuit.weightedInner i j = ∑ e, pair.midpointResistance e * i e * j e := by
  rw [weightedInner_eq_sum]
  simp only [midpointCircuit, resistance_withResistance]

private theorem midpoint_heat (i : Fin faces → Rat) :
    pair.midpointCircuit.heat i = ∑ e, pair.midpointResistance e * i e ^ 2 := by
  rw [← weightedInner_self_eq_heat, pair.midpoint_inner]
  simp only [pow_two, mul_assoc]

private theorem midpoint_mul_forcing (e : Fin faces) :
    pair.midpointResistance e * pair.forcing e =
      pair.resistanceDifference e * pair.midpointCurrent e := by
  rw [mul_comm, forcing, div_mul_cancel₀ _ (ne_of_gt (pair.midpointResistance_pos e))]

private theorem midpoint_mul_change_add_forcing (e : Fin faces) :
    pair.midpointResistance e * (pair.currentDifference + pair.forcing) e =
      pair.newResistance e * pair.newCurrent e - resistance c e * pair.oldCurrent e := by
  rw [Pi.add_apply, mul_add, pair.midpoint_mul_forcing]
  simp only [currentDifference, Pi.sub_apply, midpointResistance, resistanceDifference,
    midpointCurrent]
  ring

/-- The prescribed port inflows cancel on every free cell row. -/
theorem currentDifference_balanced (hOld : c.Steady pair.oldPotential)
    (hNew : pair.newCircuit.Steady pair.newPotential) : Balanced c pair.currentDifference := by
  intro v
  have hOldRow : c.outflow pair.oldCurrent v = c.portInflow v := hOld v
  have hNewRow : c.outflow pair.newCurrent v = c.portInflow v := hNew v
  rw [currentDifference, c.outflow_sub_current, Pi.sub_apply, hNewRow, hOldRow, sub_self]

private theorem pair_eq_zero_of_drop_difference (metric : Circuit cells electrodes faces)
    (i : Fin faces → Rat) {j : Fin faces → Rat} (hj : Balanced c j)
    (hDrop : ∀ e, resistance metric e * i e =
      pair.newResistance e * pair.newCurrent e - resistance c e * pair.oldCurrent e) :
    metric.weightedInner i j = 0 := by
  have hjNew : Balanced pair.newCircuit j := hj
  have sameOffsetWork : pair.newCircuit.weightedInner pair.newCurrent j =
      c.weightedInner pair.oldCurrent j :=
    (weightedInner_replay_of_balanced pair.newCircuit pair.newPotential hjNew).trans
      (weightedInner_replay_of_balanced c pair.oldPotential hj).symm
  calc
    _ = pair.newCircuit.weightedInner pair.newCurrent j -
        c.weightedInner pair.oldCurrent j := by
      rw [weightedInner_eq_sum, weightedInner_eq_sum, weightedInner_eq_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [hDrop e, pair.newCircuit_resistance, sub_mul]
    _ = 0 := sub_eq_zero.mpr sameOffsetWork

/-- In the midpoint metric the difference of constitutive drops is orthogonal to balanced tests. -/
theorem midpoint_pair_eq_zero_of_balanced {j : Fin faces → Rat} (hj : Balanced c j) :
    pair.midpointCircuit.weightedInner (pair.currentDifference + pair.forcing) j = 0 := by
  refine pair.pair_eq_zero_of_drop_difference pair.midpointCircuit _ hj (fun e => ?_)
  rw [midpointCircuit, resistance_withResistance]
  exact pair.midpoint_mul_change_add_forcing e

/-- The reflected current and the resistance forcing have the same midpoint squared norm. -/
theorem reflection_heat (hOld : c.Steady pair.oldPotential)
    (hNew : pair.newCircuit.Steady pair.newPotential) :
    pair.midpointCircuit.heat pair.reflectedCurrent = pair.midpointCircuit.heat pair.forcing := by
  calc
    _ = pair.midpointCircuit.heat pair.forcing + 4 *
        pair.midpointCircuit.weightedInner (pair.currentDifference + pair.forcing)
          pair.currentDifference := by
      rw [pair.midpoint_heat, pair.midpoint_heat, pair.midpoint_inner, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [reflectedCurrent, Pi.add_apply]
      ring
    _ = _ := by
      rw [pair.midpoint_pair_eq_zero_of_balanced (pair.currentDifference_balanced hOld hNew),
        mul_zero, add_zero]

/-- The face heat change is the reflected term plus the quadratic correction. -/
theorem faceHeatChange_eq (e : Fin faces) :
    pair.faceHeatChange e = pair.midpointResistance e * pair.midpointCurrent e *
      pair.reflectedCurrent e + pair.correction e := by
  rw [faceHeatChange, faceHeat_eq_resistance, faceHeat_eq_resistance, pair.newCircuit_resistance,
    reflectedCurrent, mul_add, mul_right_comm (pair.midpointResistance e)
      (pair.midpointCurrent e) (pair.forcing e), pair.midpoint_mul_forcing]
  simp only [midpointResistance, midpointCurrent, correction, resistanceDifference,
    currentDifference, Pi.sub_apply]
  ring

/-- Bound the corrected change in any signed heat observation using exact rational sums. -/
theorem correctedHeat_sq_le (hOld : c.Steady pair.oldPotential)
    (hNew : pair.newCircuit.Steady pair.newPotential) (z : Fin faces → Rat) :
    (finiteSum (fun e => z e * (pair.faceHeatChange e - pair.correction e))) ^ 2 ≤
      finiteSum (fun e => pair.midpointResistance e * (z e * pair.midpointCurrent e) ^ 2) *
      finiteSum (fun e => pair.resistanceDifference e ^ 2 * pair.midpointCurrent e ^ 2 /
        pair.midpointResistance e) := by
  let probe : Fin faces → Rat := fun e => z e * pair.midpointCurrent e
  have hObserved : finiteSum (fun e => z e * (pair.faceHeatChange e - pair.correction e)) =
      pair.midpointCircuit.weightedInner probe pair.reflectedCurrent := by
    rw [finiteSum_eq_sum, pair.midpoint_inner]
    apply Finset.sum_congr rfl
    intro e _
    rw [pair.faceHeatChange_eq, add_sub_cancel_right]
    dsimp only [probe]
    ring
  have hProbe : pair.midpointCircuit.heat probe =
      finiteSum (fun e => pair.midpointResistance e * (z e * pair.midpointCurrent e) ^ 2) := by
    rw [pair.midpoint_heat, finiteSum_eq_sum]
  have hForcing : pair.midpointCircuit.heat pair.forcing =
      finiteSum (fun e => pair.resistanceDifference e ^ 2 * pair.midpointCurrent e ^ 2 /
        pair.midpointResistance e) := by
    rw [pair.midpoint_heat, finiteSum_eq_sum]
    apply Finset.sum_congr rfl
    intro e _
    unfold forcing
    field_simp [ne_of_gt (pair.midpointResistance_pos e)]
  rw [hObserved]
  calc
    _ ≤ pair.midpointCircuit.heat probe * pair.midpointCircuit.heat pair.reflectedCurrent :=
      pair.midpointCircuit.weightedInner_sq_le_heat_mul _ _
    _ = _ := by rw [hProbe, pair.reflection_heat hOld hNew, hForcing]

/-- In the replacement metric the current change plus old forcing is orthogonal to balanced tests. -/
theorem newMetric_pair_eq_zero_of_balanced {j : Fin faces → Rat} (hj : Balanced c j) :
    pair.newCircuit.weightedInner
      (pair.currentDifference + oldForcing c pair.newResistance pair.oldPotential) j = 0 := by
  refine pair.pair_eq_zero_of_drop_difference pair.newCircuit _ hj (fun e => ?_)
  rw [pair.newCircuit_resistance, Pi.add_apply, mul_add,
    mul_comm (pair.newResistance e) (oldForcing c pair.newResistance pair.oldPotential e),
    oldForcing, div_mul_cancel₀ _ (ne_of_gt (pair.positive e))]
  simp only [currentDifference, Pi.sub_apply, oldCurrent]
  ring

/-- The old-replay forcing energy bounds the squared current change in the replacement metric. -/
theorem currentDifference_heat_le_oldForcingEnergy (hOld : c.Steady pair.oldPotential)
    (hNew : pair.newCircuit.Steady pair.newPotential) :
    pair.newCircuit.heat pair.currentDifference ≤
      oldForcingEnergy c pair.newResistance pair.positive pair.oldPotential := by
  let u := oldForcing c pair.newResistance pair.oldPotential
  have hPair := pair.newMetric_pair_eq_zero_of_balanced (pair.currentDifference_balanced hOld hNew)
  rw [pair.newCircuit.weightedInner_comm, pair.newCircuit.weightedInner_add_right,
    weightedInner_self_eq_heat] at hPair
  change pair.newCircuit.heat pair.currentDifference ≤ pair.newCircuit.heat u
  linarith only [hPair, pair.newCircuit.heat_add_current pair.currentDifference u,
    pair.newCircuit.heat_nonneg (pair.currentDifference + u)]

/-- The signed heat change expands into the old-current edit term, a pairing, and a quadratic. -/
theorem signedHeatChange_eq_oldExpansion (z : Fin faces → Rat) :
    finiteSum (fun e => z e * pair.faceHeatChange e) =
      finiteSum (fun e => z e * pair.resistanceDifference e * pair.oldCurrent e ^ 2) +
      2 * pair.newCircuit.weightedInner (fun e => z e * pair.oldCurrent e) pair.currentDifference +
      finiteSum (fun e => z e * pair.newCircuit.faceHeat pair.currentDifference e) := by
  simp only [finiteSum_eq_sum, weightedInner_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [faceHeatChange, faceHeat_eq_resistance, faceHeat_eq_resistance, faceHeat_eq_resistance,
    pair.newCircuit_resistance]
  simp only [resistanceDifference, currentDifference, Pi.sub_apply]
  ring

/-- The old-replay cap bounds the new signed heat change for any steady replacement replay. -/
theorem signedHeatChange_le_oldCap (hOld : c.Steady pair.oldPotential)
    (hNew : pair.newCircuit.Steady pair.newPotential) (z : Fin faces → Rat) {L K : Rat}
    (hL : 0 ≤ L) (hz : ∀ e, |z e| ≤ L) (hK : 0 ≤ K)
    (hRadius : (withResistance c pair.newResistance pair.positive).heat
      (fun e => z e * c.replay pair.oldPotential e) *
      oldForcingEnergy c pair.newResistance pair.positive pair.oldPotential ≤ K ^ 2) :
    finiteSum (fun e => z e * pair.faceHeatChange e) ≤
      oldSignedHeatCap c pair.newResistance pair.positive pair.oldPotential z L K := by
  let probe : Fin faces → Rat := fun e => z e * pair.oldCurrent e
  let editHeat := finiteSum (fun e => z e * pair.resistanceDifference e * pair.oldCurrent e ^ 2)
  have hDifference := pair.currentDifference_heat_le_oldForcingEnergy hOld hNew
  have hPairSq : (pair.newCircuit.weightedInner probe pair.currentDifference) ^ 2 ≤ K ^ 2 := by
    calc
      _ ≤ pair.newCircuit.heat probe * pair.newCircuit.heat pair.currentDifference :=
        pair.newCircuit.weightedInner_sq_le_heat_mul probe pair.currentDifference
      _ ≤ pair.newCircuit.heat probe *
          oldForcingEnergy c pair.newResistance pair.positive pair.oldPotential :=
        mul_le_mul_of_nonneg_left hDifference (pair.newCircuit.heat_nonneg probe)
      _ ≤ K ^ 2 := hRadius
  have hPair : 2 * pair.newCircuit.weightedInner probe pair.currentDifference ≤ 2 * K :=
    mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' hPairSq hK).2 (by norm_num)
  have hQuadratic : finiteSum (fun e => z e * pair.newCircuit.faceHeat pair.currentDifference e) ≤
      L * pair.newCircuit.heat pair.currentDifference := by
    simp only [Circuit.heat, finiteSum_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right
      ((le_abs_self (z e)).trans (hz e)) (pair.newCircuit.faceHeat_nonneg _ e))
  have hQuadraticCap := hQuadratic.trans (mul_le_mul_of_nonneg_left hDifference hL)
  calc
    _ = editHeat + 2 * pair.newCircuit.weightedInner probe pair.currentDifference +
        finiteSum (fun e => z e * pair.newCircuit.faceHeat pair.currentDifference e) :=
      pair.signedHeatChange_eq_oldExpansion z
    _ ≤ editHeat + 2 * K + L *
        oldForcingEnergy c pair.newResistance pair.positive pair.oldPotential :=
      add_le_add (add_le_add le_rfl hPair) hQuadraticCap
    _ = _ := rfl

end ReplayPair

end Max.SteadyHeatReflection

/-- info: 'Max.SteadyHeatReflection.ReplayPair.currentDifference_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.currentDifference_balanced

/-- info: 'Max.SteadyHeatReflection.ReplayPair.midpoint_pair_eq_zero_of_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.midpoint_pair_eq_zero_of_balanced

/-- info: 'Max.SteadyHeatReflection.ReplayPair.reflection_heat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.reflection_heat

/-- info: 'Max.SteadyHeatReflection.ReplayPair.faceHeatChange_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.faceHeatChange_eq

/-- info: 'Max.SteadyHeatReflection.ReplayPair.correctedHeat_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.correctedHeat_sq_le

/-- info: 'Max.SteadyHeatReflection.ReplayPair.newMetric_pair_eq_zero_of_balanced' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.newMetric_pair_eq_zero_of_balanced

/-- info: 'Max.SteadyHeatReflection.ReplayPair.currentDifference_heat_le_oldForcingEnergy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.currentDifference_heat_le_oldForcingEnergy

/-- info: 'Max.SteadyHeatReflection.ReplayPair.signedHeatChange_eq_oldExpansion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.signedHeatChange_eq_oldExpansion

/-- info: 'Max.SteadyHeatReflection.ReplayPair.signedHeatChange_le_oldCap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SteadyHeatReflection.ReplayPair.signedHeatChange_le_oldCap
