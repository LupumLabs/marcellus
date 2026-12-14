import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Layer currents and wall interface power

A flat strip uses integrated tangential currents and integrated conductances, with a
common orientation and geometric measure. The sheet term uses the current of that
same strip, component by component. In the finite-volume ledger, edge currents are total signed
currents and each series resistance part has one declared heat owner. The exact
rational identities apply to the supplied conductances, resistances, and currents. -/

namespace Mhd.WallCurrentPartition

open scoped BigOperators

section Layers

variable {Layer : Type*} [Fintype Layer]

def totalConductance (g : Layer → ℚ) : ℚ := ∑ i, g i

def integratedCurrent (j : Layer → ℚ) : ℚ := ∑ i, j i

def tangentialHeat (g j : Layer → ℚ) : ℚ := ∑ i, j i ^ 2 / g i

def sheetHeat (g : Layer → ℚ) (K : ℚ) : ℚ := K ^ 2 / totalConductance g

def proportionalCurrent (g : Layer → ℚ) (K : ℚ) (i : Layer) : ℚ :=
  g i * (K / totalConductance g)

def tangentialDefect (g j : Layer → ℚ) : ℚ :=
  tangentialHeat g (fun i => j i - proportionalCurrent g (integratedCurrent j) i)

theorem totalConductance_pos [Nonempty Layer] {g : Layer → ℚ} (positive : ∀ i, 0 < g i) :
    0 < totalConductance g :=
  Finset.sum_pos (fun i _ => positive i) Finset.univ_nonempty

theorem proportionalCurrent_sum {g : Layer → ℚ} (totalPositive : 0 < totalConductance g)
    (K : ℚ) : integratedCurrent (proportionalCurrent g K) = K := by
  change (∑ i, g i * (K / totalConductance g)) = K
  rw [← Finset.sum_mul]
  change totalConductance g * (K / totalConductance g) = K
  field_simp [totalPositive.ne']

/-- Heat at a fixed integrated current splits into the sheet heat and the
conductance-weighted squared fluctuations through the thickness. -/
theorem tangential_heat_decomposition {g : Layer → ℚ} (positive : ∀ i, 0 < g i)
    (totalPositive : 0 < totalConductance g) (j : Layer → ℚ) :
    tangentialHeat g j = sheetHeat g (integratedCurrent j) + tangentialDefect g j := by
  let K := integratedCurrent j
  let v := K / totalConductance g
  have expand (i : Layer) : (j i - g i * v) ^ 2 / g i =
      j i ^ 2 / g i - (2 * v) * j i + v ^ 2 * g i := by
    field_simp [(positive i).ne']
    ring
  have defect : tangentialDefect g j = tangentialHeat g j - (2 * v) * K +
      v ^ 2 * totalConductance g := by
    change (∑ i, (j i - g i * v) ^ 2 / g i) = _
    simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      tangentialHeat, integratedCurrent, totalConductance, K]
  rw [defect]
  change tangentialHeat g j = K ^ 2 / totalConductance g +
    (tangentialHeat g j - (2 * v) * K + v ^ 2 * totalConductance g)
  dsimp only [v]
  field_simp [totalPositive.ne']
  ring

theorem tangential_defect_nonneg {g : Layer → ℚ} (positive : ∀ i, 0 < g i) (j : Layer → ℚ) :
    0 ≤ tangentialDefect g j :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (positive i).le

theorem tangential_defect_eq_zero_iff {g : Layer → ℚ} (positive : ∀ i, 0 < g i)
    (j : Layer → ℚ) :
    tangentialDefect g j = 0 ↔ j = proportionalCurrent g (integratedCurrent j) := by
  unfold tangentialDefect tangentialHeat
  constructor
  · intro zero
    funext i
    have term := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => div_nonneg (sq_nonneg (j k - proportionalCurrent g (integratedCurrent j) k))
        (positive k).le)).mp zero i (Finset.mem_univ i)
    simpa [(positive i).ne', sub_eq_zero] using term
  · intro same
    refine Finset.sum_eq_zero fun i _ => ?_
    change (j i - proportionalCurrent g (integratedCurrent j) i) ^ 2 / g i = 0
    rw [sub_eq_zero.mpr (congrFun same i), zero_pow (by decide), zero_div]

/-- Every layer current on the prescribed-current slice has at least the sheet heat.
Equality requires the conductance-proportional current. -/
theorem tangential_heat_minimum {g : Layer → ℚ} (positive : ∀ i, 0 < g i)
    (totalPositive : 0 < totalConductance g) {K : ℚ} {j : Layer → ℚ}
    (total : integratedCurrent j = K) :
    sheetHeat g K ≤ tangentialHeat g j ∧
      (tangentialHeat g j = sheetHeat g K ↔ j = proportionalCurrent g K) := by
  have split := tangential_heat_decomposition positive totalPositive j
  rw [total] at split
  constructor
  · rw [split]
    exact le_add_of_nonneg_right (tangential_defect_nonneg positive j)
  · simp [split, tangential_defect_eq_zero_iff positive j, total]

theorem proportionalCurrent_attains_minimum {g : Layer → ℚ} (positive : ∀ i, 0 < g i)
    (totalPositive : 0 < totalConductance g) (K : ℚ) :
    integratedCurrent (proportionalCurrent g K) = K ∧
      tangentialHeat g (proportionalCurrent g K) = sheetHeat g K := by
  have feasible := proportionalCurrent_sum totalPositive K
  exact ⟨feasible, (tangential_heat_minimum positive totalPositive feasible).2.mpr rfl⟩

end Layers

section SeriesLedger

variable {Vertex Edge Owner : Type*}

/-- Parts in series carry the same edge current. The owner index may include
material halves, a contact, or a joint. Each part is entered once. -/
def seriesResistance [Fintype Owner] (resistance : Edge → Owner → ℚ) (e : Edge) : ℚ :=
  ∑ owner, resistance e owner

def ownerHeat [Fintype Edge] (resistance : Edge → Owner → ℚ) (j : Edge → ℚ)
    (owner : Owner) : ℚ := ∑ e, resistance e owner * j e ^ 2

theorem owner_heat_nonneg [Fintype Edge] {resistance : Edge → Owner → ℚ} (j : Edge → ℚ)
    {owner : Owner} (passive : ∀ e, 0 ≤ resistance e owner) :
    0 ≤ ownerHeat resistance j owner :=
  Finset.sum_nonneg fun e _ => mul_nonneg (passive e) (sq_nonneg _)

theorem sum_owner_heat [Fintype Edge] [Fintype Owner]
    (resistance : Edge → Owner → ℚ) (j : Edge → ℚ) :
    (∑ owner, ownerHeat resistance j owner) = ∑ e, seriesResistance resistance e * j e ^ 2 := by
  unfold ownerHeat seriesResistance
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]

/-- Outward current on an oriented edge is positive at the tail and negative at
the head. At a vertex it balances the externally injected current. -/
def outflow [Fintype Edge] [DecidableEq Vertex] (tail head : Edge → Vertex) (j : Edge → ℚ)
    (v : Vertex) : ℚ :=
  ∑ e, ((if v = tail e then j e else 0) - (if v = head e then j e else 0))

def terminalPower [Fintype Vertex] (potential injection : Vertex → ℚ) : ℚ :=
  ∑ v, potential v * injection v

theorem potential_outflow_work [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex]
    (tail head : Edge → Vertex) (j : Edge → ℚ) (potential : Vertex → ℚ) :
    terminalPower potential (outflow tail head j) =
      ∑ e, (potential (tail e) - potential (head e)) * j e := by
  simp only [terminalPower, outflow, Finset.mul_sum, mul_sub, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_mul]

/-- Pair the oriented Ohm law with its current and use charge closure at every
vertex. An ideal source-free join contributes zero net potential work. -/
theorem series_work_balance [Fintype Vertex] [Fintype Edge] [Fintype Owner] [DecidableEq Vertex]
    (tail head : Edge → Vertex) (resistance : Edge → Owner → ℚ) (j emf : Edge → ℚ)
    (potential injection : Vertex → ℚ)
    (ohm : ∀ e, seriesResistance resistance e * j e =
      emf e + (potential (tail e) - potential (head e)))
    (charge : outflow tail head j = injection) :
    (∑ owner, ownerHeat resistance j owner) = (∑ e, emf e * j e) +
      terminalPower potential injection := by
  rw [sum_owner_heat, ← charge, potential_outflow_work, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [pow_two, ← mul_assoc, ohm, add_mul]

end SeriesLedger

section TerminalGauge

variable {Vertex Component : Type*} [Fintype Vertex] [DecidableEq Component]

def componentNetInjection (component : Vertex → Component) (injection : Vertex → ℚ)
    (c : Component) : ℚ := ∑ v, if component v = c then injection v else 0

/-- Local charge closure implies zero net injection in every component whose label
is constant along conducting edges. -/
theorem component_balance_of_charge {Edge : Type*} [Fintype Edge] [DecidableEq Vertex]
    (component : Vertex → Component) (tail head : Edge → Vertex) (j : Edge → ℚ)
    (injection : Vertex → ℚ) (sameComponent : ∀ e, component (tail e) = component (head e))
    (charge : outflow tail head j = injection) (c : Component) :
    componentNetInjection component injection c = 0 := by
  let indicator (v : Vertex) : ℚ := if component v = c then 1 else 0
  have asPower : terminalPower indicator injection = componentNetInjection component injection c := by
    simp [terminalPower, indicator, componentNetInjection, ite_mul]
  rw [← asPower, ← charge, potential_outflow_work]
  simp [indicator, sameComponent]

theorem terminal_power_gauge_change [Fintype Component] (component : Vertex → Component)
    (potential injection : Vertex → ℚ) (shift : Component → ℚ) :
    terminalPower (fun v => potential v + shift (component v)) injection =
      terminalPower potential injection + ∑ c, shift c * componentNetInjection component injection c := by
  simp only [terminalPower, add_mul, Finset.sum_add_distrib, componentNetInjection, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [mul_ite]

/-- Independent constant voltage shifts preserve terminal power precisely when each
conducting component has zero net injection. -/
theorem terminal_power_gauge_iff [Fintype Component] (component : Vertex → Component)
    (potential injection : Vertex → ℚ) :
    (∀ shift : Component → ℚ, terminalPower (fun v => potential v + shift (component v)) injection =
      terminalPower potential injection) ↔ ∀ c, componentNetInjection component injection c = 0 := by
  simp only [terminal_power_gauge_change, add_eq_left]
  constructor
  · intro invariant c
    simpa [ite_mul] using invariant (fun k => if k = c then 1 else 0)
  · intro balanced shift
    simp [balanced]

end TerminalGauge

namespace LayerControls

def conductance : Fin 2 → ℚ := ![1, 3]

/-- Equal layer currents give a strict excess when the conductances differ. -/
theorem equal_current_excess :
    let j : Fin 2 → ℚ := fun _ => -2
    integratedCurrent j = -4 ∧
      tangentialHeat conductance j = 16 / 3 ∧
      sheetHeat conductance (integratedCurrent j) = 4 ∧
      tangentialDefect conductance j = 4 / 3 ∧
      proportionalCurrent conductance (-4) = ![-1, -3] := by
  have allocation : proportionalCurrent conductance (-4) = ![-1, -3] := by
    funext i
    fin_cases i <;> norm_num [conductance, proportionalCurrent, totalConductance, Fin.sum_univ_two]
  dsimp only
  rw [allocation]
  norm_num [conductance, integratedCurrent, tangentialHeat, sheetHeat, totalConductance,
    tangentialDefect, proportionalCurrent, Fin.sum_univ_two]

/-- Nonzero layer currents can cancel in the integrated current and still dissipate heat. -/
theorem zero_integrated_current_positive_heat :
    let j : Fin 2 → ℚ := ![1, -1]
    integratedCurrent j = 0 ∧ sheetHeat conductance (integratedCurrent j) = 0 ∧
      tangentialHeat conductance j = 4 / 3 := by
  norm_num [conductance, integratedCurrent, sheetHeat, tangentialHeat, totalConductance,
    Fin.sum_univ_two]

end LayerControls

namespace JointControl

/-- Two parallel branches, each with unit fluid and wall resistances. The second
branch also has a joint with resistance `R`. -/
def resistance (R : ℚ) (e : Fin 2) : Fin 3 → ℚ := ![1, 1, if e = 0 then 0 else R]

def current (R : ℚ) : Fin 2 → ℚ := ![1, 2 / (2 + R)]

def potential : Fin 2 → ℚ := ![2, 0]

def injection (R : ℚ) : Fin 2 → ℚ := ![1 + 2 / (2 + R), -(1 + 2 / (2 + R))]

theorem branch_law {R : ℚ} (passive : 0 ≤ R) (e : Fin 2) :
    seriesResistance (resistance R) e * current R e = potential 0 - potential 1 := by
  have denominator : (2 : ℚ) + R ≠ 0 := (add_pos_of_pos_of_nonneg (by norm_num) passive).ne'
  fin_cases e <;>
    norm_num [seriesResistance, resistance, current, potential, Fin.sum_univ_three, Matrix.cons_val_two]
  field_simp [denominator]

theorem charge_balance (R : ℚ) : outflow (fun _ => 0) (fun _ => 1) (current R) = injection R := by
  funext v
  fin_cases v <;> norm_num [outflow, current, injection, Fin.sum_univ_two]

theorem work_balance {R : ℚ} (passive : 0 ≤ R) :
    (∑ owner, ownerHeat (resistance R) (current R) owner) =
      terminalPower potential (injection R) := by
  simpa using series_work_balance (fun _ => 0) (fun _ => 1) (resistance R) (current R)
    (fun _ => 0) potential (injection R) (fun e => by simpa using branch_law passive e)
    (charge_balance R)

/-- At the same two-volt drive the resistive joint accounts for less than one
percent of total heat. Idealizing it almost doubles the heat of each material. -/
theorem small_joint_heat_large_material_change :
    let ideal := ownerHeat (resistance 0) (current 0)
    let resolved := ownerHeat (resistance 198) (current 198)
    (ideal 0, ideal 1, ideal 2) = (2, 2, 0) ∧
      (resolved 0, resolved 1, resolved 2) = (10001 / 10000, 10001 / 10000, 99 / 5000) ∧
      0 < resolved 2 ∧ resolved 2 < (resolved 0 + resolved 1 + resolved 2) / 100 ∧
      resolved 0 < 3 * ideal 0 / 4 ∧ resolved 1 < 3 * ideal 1 / 4 := by
  norm_num [ownerHeat, resistance, current, Fin.sum_univ_two, Matrix.cons_val_two]

end JointControl

namespace TerminalGaugeControl

/-- Two disconnected conductors with opposing net injections have a zero global total.
Shifting the first conductor's potential still changes the terminal power by one. -/
theorem global_balance_insufficient :
    let injection : Fin 2 → ℚ := ![1, -1]
    let component : Fin 2 → Fin 2 := id
    let shift : Fin 2 → ℚ := ![1, 0]
    (∑ v, injection v) = 0 ∧
      (componentNetInjection component injection 0, componentNetInjection component injection 1) =
        (1, -1) ∧
      terminalPower (fun _ => 0) injection = 0 ∧
      terminalPower (fun v => shift (component v)) injection = 1 := by
  norm_num [componentNetInjection, terminalPower, Fin.sum_univ_two]

end TerminalGaugeControl

/-- info: 'Mhd.WallCurrentPartition.tangential_heat_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangential_heat_decomposition

/-- info: 'Mhd.WallCurrentPartition.tangential_defect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangential_defect_nonneg

/-- info: 'Mhd.WallCurrentPartition.tangential_defect_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangential_defect_eq_zero_iff

/-- info: 'Mhd.WallCurrentPartition.tangential_heat_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tangential_heat_minimum

/-- info: 'Mhd.WallCurrentPartition.proportionalCurrent_attains_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proportionalCurrent_attains_minimum

/-- info: 'Mhd.WallCurrentPartition.sum_owner_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_owner_heat

/-- info: 'Mhd.WallCurrentPartition.series_work_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms series_work_balance

/-- info: 'Mhd.WallCurrentPartition.component_balance_of_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms component_balance_of_charge

/-- info: 'Mhd.WallCurrentPartition.terminal_power_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminal_power_gauge_iff

/-- info: 'Mhd.WallCurrentPartition.LayerControls.equal_current_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayerControls.equal_current_excess

/-- info: 'Mhd.WallCurrentPartition.LayerControls.zero_integrated_current_positive_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LayerControls.zero_integrated_current_positive_heat

/-- info: 'Mhd.WallCurrentPartition.JointControl.work_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointControl.work_balance

/-- info: 'Mhd.WallCurrentPartition.JointControl.small_joint_heat_large_material_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JointControl.small_joint_heat_large_material_change

/-- info: 'Mhd.WallCurrentPartition.TerminalGaugeControl.global_balance_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TerminalGaugeControl.global_balance_insufficient

end Mhd.WallCurrentPartition
