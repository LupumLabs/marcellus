import Max.Heat.CurrentCertificate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Heat and mass of registered Cartesian box fluxes

Each coordinate component is affine along its box axis and constant across
the transverse face. Face currents are integrated fluxes. Both endpoint
values of an interpolant use the positive coordinate orientation.
The registration records circuit incidence and face slots. Physical face
coincidence is a separate geometric premise when assembling a conforming field.
-/

namespace Max.BoxFluxHeat

open Max.CurrentCertificate (Circuit finiteSum)
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

abbrev Axis := Fin 3

/-- A Cartesian box with a positive, constant conductivity. -/
structure Box where
  length : Axis → ℚ
  length_pos : ∀ axis, 0 < length axis
  conductivity : ℚ
  conductivity_pos : 0 < conductivity

/-- The transverse area of a face normal to the given axis. -/
def Box.area (box : Box) (axis : Axis) : ℚ :=
  ∏ other ∈ Finset.univ.erase axis, box.length other

theorem Box.area_pos (box : Box) (axis : Axis) : 0 < box.area axis :=
  Finset.prod_pos (fun other _ => box.length_pos other)

/-- Ordinary squared volume mass uses unit conductivity. -/
def Box.unitConductivity (box : Box) : Box :=
  { box with conductivity := 1, conductivity_pos := by norm_num }

def Box.directionResistance (box : Box) (axis : Axis) : ℚ :=
  box.length axis / (box.area axis * box.conductivity)

/-- The resistance contributed by a half-link from the box centre to its face. -/
def Box.halfResistance (box : Box) (axis : Axis) : ℚ := box.directionResistance axis / 2

def Box.weight (box : Box) (axis : Axis) : ℚ := box.directionResistance axis / 6

theorem Box.weight_formula (box : Box) (axis : Axis) :
    box.weight axis = box.length axis / (6 * box.area axis * box.conductivity) := by
  rw [Box.weight, Box.directionResistance, div_div]
  congr 1
  ring

theorem Box.weight_pos (box : Box) (axis : Axis) : 0 < box.weight axis := by
  rw [Box.weight_formula]
  exact div_pos (box.length_pos axis) (mul_pos (mul_pos (by norm_num) (box.area_pos axis)) box.conductivity_pos)

theorem Box.halfResistance_pos (box : Box) (axis : Axis) : 0 < box.halfResistance axis := by
  exact div_pos (div_pos (box.length_pos axis) (mul_pos (box.area_pos axis) box.conductivity_pos)) (by norm_num)

/-- The oriented face flux interpolated in the reference coordinate `t`. -/
def linearFlux {K : Type*} [Ring K] (a b t : K) : K := (1 - t) * a + t * b

private theorem integral_quadratic (a b c : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1, a + b * t + c * t ^ 2) = a + b / 2 + c / 3 := by
  have ha : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun t : ℝ => b * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t : ℝ => c * t ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have linear : (∫ t : ℝ in (0 : ℝ)..1, b * t) = b * (1 / 2) := by
    rw [intervalIntegral.integral_const_mul b (fun t : ℝ => t)]
    have moment : (∫ t : ℝ in (0 : ℝ)..1, t) = 1 / 2 := by simp
    rw [moment]
  rw [intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb]
  simp [linear, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  ring

/-- Integrating the square of the affine profile gives its exact second moment. -/
theorem integral_linearFlux_sq (a b : ℝ) :
    (∫ t : ℝ in (0 : ℝ)..1, (linearFlux a b t) ^ 2) = (a ^ 2 + a * b + b ^ 2) / 3 := by
  have square : (fun t : ℝ => (linearFlux a b t) ^ 2) =
      fun t => a ^ 2 + (2 * a * (b - a)) * t + (b - a) ^ 2 * t ^ 2 := by
    funext t
    unfold linearFlux
    ring
  rw [square, integral_quadratic]
  ring

/-- Rational Simpson quadrature of the square of the affine flux profile. -/
def fluxQuadrature (a b : ℚ) : ℚ :=
  ((linearFlux a b 0) ^ 2 + 4 * (linearFlux a b (1 / 2)) ^ 2 + (linearFlux a b 1) ^ 2) / 6

theorem fluxQuadrature_formula (a b : ℚ) :
    fluxQuadrature a b = (a ^ 2 + a * b + b ^ 2) / 3 := by
  unfold fluxQuadrature linearFlux
  ring

theorem fluxQuadrature_sound (a b : ℚ) :
    (fluxQuadrature a b : ℝ) = ∫ t : ℝ in (0 : ℝ)..1, (linearFlux (a : ℝ) (b : ℝ) t) ^ 2 := by
  rw [fluxQuadrature_formula, integral_linearFlux_sq]
  push_cast
  rfl

/-- The volume heat for one coordinate direction, evaluated by exact quadrature. -/
def directionHeat (box : Box) (axis : Axis) (a b : ℚ) : ℚ :=
  box.directionResistance axis * fluxQuadrature a b

/-- The two geometric half-link heat contributions in one coordinate direction. -/
def directionNetwork (box : Box) (axis : Axis) (a b : ℚ) : ℚ :=
  box.halfResistance axis * (a ^ 2 + b ^ 2)

/-- The volume integral in reference coordinates uses flux density `flux / area`
and Jacobian `length * area`. -/
noncomputable def integratedDirectionHeat (box : Box) (axis : Axis) (a b : ℚ) : ℝ :=
  ((box.length axis : ℝ) * (box.area axis : ℝ) / (box.conductivity : ℝ)) *
    ∫ t : ℝ in (0 : ℝ)..1, (linearFlux (a : ℝ) (b : ℝ) t / (box.area axis : ℝ)) ^ 2

theorem integratedDirectionHeat_eq (box : Box) (axis : Axis) (a b : ℚ) :
    integratedDirectionHeat box axis a b = (directionHeat box axis a b : ℝ) := by
  have area : (box.area axis : ℝ) ≠ 0 := by exact_mod_cast (box.area_pos axis).ne'
  have conductivity : (box.conductivity : ℝ) ≠ 0 := by exact_mod_cast box.conductivity_pos.ne'
  have densitySquare :
      (fun t : ℝ => (linearFlux (a : ℝ) (b : ℝ) t / (box.area axis : ℝ)) ^ 2) =
        fun t => (1 / (box.area axis : ℝ) ^ 2) * (linearFlux (a : ℝ) (b : ℝ) t) ^ 2 := by
    funext t
    field_simp
  unfold integratedDirectionHeat directionHeat Box.directionResistance
  push_cast
  rw [densitySquare, intervalIntegral.integral_const_mul, fluxQuadrature_sound]
  field_simp

theorem directionHeat_formula (box : Box) (axis : Axis) (a b : ℚ) :
    directionHeat box axis a b = 2 * box.weight axis * (a ^ 2 + a * b + b ^ 2) := by
  rw [directionHeat, fluxQuadrature_formula, Box.weight]
  ring

theorem directionNetwork_formula (box : Box) (axis : Axis) (a b : ℚ) :
    directionNetwork box axis a b = 3 * box.weight axis * (a ^ 2 + b ^ 2) := by
  unfold directionNetwork Box.halfResistance Box.weight
  ring

theorem direction_network_sub_heat (box : Box) (axis : Axis) (a b : ℚ) :
    directionNetwork box axis a b - directionHeat box axis a b = box.weight axis * (a - b) ^ 2 := by
  rw [directionNetwork_formula, directionHeat_formula]
  ring

theorem direction_heat_sub_third (box : Box) (axis : Axis) (a b : ℚ) :
    directionHeat box axis a b - directionNetwork box axis a b / 3 = box.weight axis * (a + b) ^ 2 := by
  rw [directionNetwork_formula, directionHeat_formula]
  ring

theorem direction_flip_axis (box : Box) (axis : Axis) (a b : ℚ) :
    directionHeat box axis (-b) (-a) = directionHeat box axis a b ∧
      directionNetwork box axis (-b) (-a) = directionNetwork box axis a b := by
  constructor
  · simp only [directionHeat_formula]; ring
  · simp only [directionNetwork_formula]; ring

/-- A box face is the lower or upper endpoint of a coordinate direction. -/
inductive Side where
  | lower
  | upper
  deriving DecidableEq

instance : Fintype Side := ⟨{.lower, .upper}, by intro side; cases side <;> simp⟩

/-- Multiply an outward flux by this sign to express it in the positive axis direction. -/
def Side.axisSign : Side → ℚ
  | .lower => -1
  | .upper => 1

private theorem axisSign_sq (side : Side) : side.axisSign ^ 2 = 1 := by
  cases side <;> norm_num [Side.axisSign]

private theorem sum_side (f : Side → ℚ) : (∑ side, f side) = f .lower + f .upper := by
  change (∑ side ∈ ({.lower, .upper} : Finset Side), f side) = f .lower + f .upper
  simp

abbrev Slot (cells : ℕ) := Fin cells × Axis × Side

/-- The face slots of boxes registered to a circuit. An absent index is an
insulating slot with zero flux. Represented faces occur once at each of their
cell endpoints, and two cells sharing a face occupy opposite sides of the same axis. -/
structure Registration {cells electrodes faces : ℕ} (circuit : Circuit cells electrodes faces) where
  box : Fin cells → Box
  faceAt : Slot cells → Option (Fin faces)
  distinct : ∀ e, circuit.tail e ≠ circuit.head e
  incident : ∀ slot e, faceAt slot = some e →
    circuit.tail e = .cell slot.1 ∨ circuit.head e = .cell slot.1
  occursOnce : ∀ v e, circuit.tail e = .cell v ∨ circuit.head e = .cell v →
    ∃! place : Axis × Side, faceAt (v, place) = some e
  represented : ∀ e, ∃ slot, faceAt slot = some e
  opposite : ∀ e (left right : Slot cells), left.1 ≠ right.1 →
    faceAt left = some e → faceAt right = some e →
    left.2.1 = right.2.1 ∧ left.2.2 ≠ right.2.2

namespace Registration

variable {cells electrodes faces : ℕ} {circuit : Circuit cells electrodes faces}
variable (grid : Registration circuit)

/-- The circuit's tail-positive outward current, converted to an axis-positive flux. -/
def axisFlux (current : Fin faces → ℚ) (slot : Slot cells) : ℚ :=
  match grid.faceAt slot with
  | none => 0
  | some e => slot.2.2.axisSign * circuit.incidence slot.1 e * current e

theorem axisFlux_insulating (current : Fin faces → ℚ) (slot : Slot cells) (absent : grid.faceAt slot = none) :
    grid.axisFlux current slot = 0 := by simp [axisFlux, absent]

private theorem tail_incidence (v : Fin cells) (e : Fin faces) (tail : circuit.tail e = .cell v)
    (head : circuit.head e ≠ .cell v) : circuit.incidence v e = 1 := by
  change (if circuit.tail e = .cell v then (1 : ℚ) else 0) - (if circuit.head e = .cell v then 1 else 0) = 1
  simp [tail, head]

private theorem head_incidence (v : Fin cells) (e : Fin faces) (tail : circuit.tail e ≠ .cell v)
    (head : circuit.head e = .cell v) : circuit.incidence v e = -1 := by
  change (if circuit.tail e = .cell v then (1 : ℚ) else 0) - (if circuit.head e = .cell v then 1 else 0) = -1
  simp [tail, head]

private theorem incident_sq (slot : Slot cells) (e : Fin faces) (there : grid.faceAt slot = some e) :
    circuit.incidence slot.1 e ^ 2 = 1 := by
  rcases grid.incident slot e there with atTail | atHead
  · have notHead := fun h : circuit.head e = .cell slot.1 => grid.distinct e (atTail.trans h.symm)
    rw [tail_incidence slot.1 e atTail notHead]
    norm_num
  · have notTail := fun h : circuit.tail e = .cell slot.1 => grid.distinct e (h.trans atHead.symm)
    rw [head_incidence slot.1 e notTail atHead]
    norm_num

theorem axisFlux_sq (current : Fin faces → ℚ) (slot : Slot cells) (e : Fin faces)
    (there : grid.faceAt slot = some e) : (grid.axisFlux current slot) ^ 2 = (current e) ^ 2 := by
  rw [axisFlux, there, mul_pow, mul_pow, axisSign_sq, grid.incident_sq slot e there, one_mul, one_mul]

/-- Shared faces have one axis-positive trace even though the two outward normals are opposite. -/
theorem shared_axisFlux (current : Fin faces → ℚ) (e : Fin faces) (left right : Slot cells)
    (distinctCells : left.1 ≠ right.1) (leftFace : grid.faceAt left = some e)
    (rightFace : grid.faceAt right = some e) : grid.axisFlux current left = grid.axisFlux current right := by
  have side := (grid.opposite e left right distinctCells leftFace rightFace).2
  have reversed : right.2.2.axisSign = -left.2.2.axisSign := by
    cases hl : left.2.2 <;> cases hr : right.2.2 <;> simp [hl, hr, Side.axisSign] at side ⊢
  rw [axisFlux, axisFlux, leftFace, rightFace, reversed]
  change left.2.2.axisSign * circuit.incidence left.1 e * current e =
    -left.2.2.axisSign * circuit.incidence right.1 e * current e
  rcases grid.incident left e leftFace with leftTail | leftHead <;>
    rcases grid.incident right e rightFace with rightTail | rightHead
  · exact False.elim (distinctCells (Max.CurrentCertificate.Node.cell.inj (leftTail.symm.trans rightTail)))
  · have noLeftHead := fun h : circuit.head e = .cell left.1 => grid.distinct e (leftTail.trans h.symm)
    have noRightTail := fun h : circuit.tail e = .cell right.1 => grid.distinct e (h.trans rightHead.symm)
    rw [tail_incidence left.1 e leftTail noLeftHead, head_incidence right.1 e noRightTail rightHead]
    ring
  · have noLeftTail := fun h : circuit.tail e = .cell left.1 => grid.distinct e (h.trans leftHead.symm)
    have noRightHead := fun h : circuit.head e = .cell right.1 => grid.distinct e (rightTail.trans h.symm)
    rw [head_incidence left.1 e noLeftTail leftHead, tail_incidence right.1 e rightTail noRightHead]
    ring
  · exact False.elim (distinctCells (Max.CurrentCertificate.Node.cell.inj (leftHead.symm.trans rightHead)))

def volumeHeat (current : Fin faces → ℚ) : ℚ :=
  ∑ v, ∑ axis, directionHeat (grid.box v) axis
    (grid.axisFlux current (v, axis, .lower)) (grid.axisFlux current (v, axis, .upper))

def networkMetric (current : Fin faces → ℚ) : ℚ :=
  ∑ v, ∑ axis, directionNetwork (grid.box v) axis
    (grid.axisFlux current (v, axis, .lower)) (grid.axisFlux current (v, axis, .upper))

/-- Each face resistance is the sum of its occupied geometric half-links. -/
def faceResistance (e : Fin faces) : ℚ :=
  ∑ slot, if grid.faceAt slot = some e then (grid.box slot.1).halfResistance slot.2.1 else 0

theorem faceResistance_pos (e : Fin faces) : 0 < grid.faceResistance e := by
  obtain ⟨slot, present⟩ := grid.represented e
  have nonnegative (s : Slot cells) :
      0 ≤ if grid.faceAt s = some e then (grid.box s.1).halfResistance s.2.1 else 0 := by
    split
    · exact (Box.halfResistance_pos _ _).le
    · exact le_rfl
  have positive : 0 < if grid.faceAt slot = some e then (grid.box slot.1).halfResistance slot.2.1 else 0 := by
    rw [if_pos present]
    exact Box.halfResistance_pos _ _
  exact positive.trans_le (Finset.single_le_sum (fun s _ => nonnegative s) (Finset.mem_univ slot))

/-- For a represented face, weighting its half-links by their squared circuit incidences
counts each occupied cell endpoint exactly once. -/
theorem faceResistance_eq_incidence_sum (e : Fin faces) :
    grid.faceResistance e = ∑ slot, if grid.faceAt slot = some e then
      (grid.box slot.1).halfResistance slot.2.1 * circuit.incidence slot.1 e ^ 2 else 0 := by
  unfold faceResistance
  apply Finset.sum_congr rfl
  intro slot _
  by_cases there : grid.faceAt slot = some e
  · simp [there, grid.incident_sq slot e there]
  · simp [there]

private theorem network_as_slots (current : Fin faces → ℚ) :
    grid.networkMetric current = ∑ slot : Slot cells,
      (grid.box slot.1).halfResistance slot.2.1 * (grid.axisFlux current slot) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, networkMetric, sum_side, directionNetwork, mul_add]

private theorem slot_partition (current : Fin faces → ℚ) (slot : Slot cells) :
    (grid.box slot.1).halfResistance slot.2.1 * (grid.axisFlux current slot) ^ 2 =
    ∑ e, if grid.faceAt slot = some e then (grid.box slot.1).halfResistance slot.2.1 * (current e) ^ 2 else 0 := by
  cases declared : grid.faceAt slot with
  | none => simp [grid.axisFlux_insulating current slot declared]
  | some e =>
    rw [grid.axisFlux_sq current slot e declared]
    simp

/-- Regroup the two half-link energies of each axis by represented circuit face. -/
theorem network_as_faces (current : Fin faces → ℚ) :
    grid.networkMetric current = ∑ e, grid.faceResistance e * (current e) ^ 2 := by
  rw [grid.network_as_slots current]
  simp_rw [grid.slot_partition current]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [faceResistance, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro slot _
  split <;> simp

/-- The circuit conductances are the reciprocals of the registered geometric resistances. -/
def PhysicalConductances : Prop := ∀ e, (circuit.conductance e)⁻¹ = grid.faceResistance e

theorem network_eq_circuit_heat (physical : grid.PhysicalConductances) (current : Fin faces → ℚ) :
    grid.networkMetric current = circuit.heat current := by
  rw [grid.network_as_faces current, Circuit.heat]
  have sum_eq (f : Fin faces → ℚ) : finiteSum f = ∑ e, f e := List.sum_ofFn
  rw [sum_eq]
  apply Finset.sum_congr rfl
  intro e _
  rw [Circuit.faceHeat, ← physical e, div_eq_mul_inv, mul_comm]

theorem network_sub_volume (current : Fin faces → ℚ) :
    grid.networkMetric current - grid.volumeHeat current =
    ∑ v, ∑ axis, (grid.box v).weight axis *
      (grid.axisFlux current (v, axis, .lower) - grid.axisFlux current (v, axis, .upper)) ^ 2 := by
  simp only [networkMetric, volumeHeat, ← Finset.sum_sub_distrib, direction_network_sub_heat]

theorem volume_sub_third (current : Fin faces → ℚ) :
    grid.volumeHeat current - grid.networkMetric current / 3 =
    ∑ v, ∑ axis, (grid.box v).weight axis *
      (grid.axisFlux current (v, axis, .lower) + grid.axisFlux current (v, axis, .upper)) ^ 2 := by
  have distribute {ι : Type} [Fintype ι] (f : ι → ℚ) : (∑ i, f i) / 3 = ∑ i, f i / 3 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [networkMetric, volumeHeat, distribute, ← Finset.sum_sub_distrib, direction_heat_sub_third]

private theorem square_sum_zero {α β : Type*} [Fintype α] [Fintype β]
    (weight value : α → β → ℚ) (positive : ∀ a b, 0 < weight a b) :
    (∑ a, ∑ b, weight a b * (value a b) ^ 2) = 0 ↔ ∀ a b, value a b = 0 := by
  have entry (a : α) (b : β) : 0 ≤ weight a b * (value a b) ^ 2 :=
    mul_nonneg (positive a b).le (sq_nonneg _)
  constructor
  · intro zero a b
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => entry a b))).mp
      zero a (Finset.mem_univ a)
    have cell := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => entry a b)).mp row b (Finset.mem_univ b)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp cell).resolve_left (positive a b).ne')
  · intro zero
    simp [zero]

/-- The upper factor is attained exactly when the two aligned face fluxes agree in every direction. -/
theorem volume_eq_network_iff (current : Fin faces → ℚ) :
    grid.volumeHeat current = grid.networkMetric current ↔
      ∀ v axis, grid.axisFlux current (v, axis, .lower) = grid.axisFlux current (v, axis, .upper) := by
  rw [eq_comm, ← sub_eq_zero, grid.network_sub_volume current,
    square_sum_zero _ _ (fun v axis => Box.weight_pos (grid.box v) axis)]
  simp only [sub_eq_zero]

/-- The lower factor is attained exactly when the two aligned face fluxes are opposite in every direction. -/
theorem volume_eq_third_iff (current : Fin faces → ℚ) :
    grid.volumeHeat current = grid.networkMetric current / 3 ↔
      ∀ v axis, grid.axisFlux current (v, axis, .lower) = -grid.axisFlux current (v, axis, .upper) := by
  rw [← sub_eq_zero, grid.volume_sub_third current,
    square_sum_zero _ _ (fun v axis => Box.weight_pos (grid.box v) axis)]
  simp only [add_eq_zero_iff_eq_neg]

theorem volume_comparison (current : Fin faces → ℚ) :
    grid.networkMetric current / 3 ≤ grid.volumeHeat current ∧
      grid.volumeHeat current ≤ grid.networkMetric current := by
  constructor
  · rw [← sub_nonneg, grid.volume_sub_third]
    exact Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun axis _ =>
      mul_nonneg (Box.weight_pos (grid.box v) axis).le (sq_nonneg _)))
  · rw [← sub_nonneg, grid.network_sub_volume]
    exact Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun axis _ =>
      mul_nonneg (Box.weight_pos (grid.box v) axis).le (sq_nonneg _)))

/-- The box volume heat lies between one third and all of the exact circuit heat
when its conductances come from the registered box geometry. -/
theorem circuit_heat_comparison (physical : grid.PhysicalConductances) (current : Fin faces → ℚ) :
    circuit.heat current / 3 ≤ grid.volumeHeat current ∧ grid.volumeHeat current ≤ circuit.heat current := by
  simpa only [grid.network_eq_circuit_heat physical] using grid.volume_comparison current

theorem circuit_heat_equality_controls (physical : grid.PhysicalConductances) (current : Fin faces → ℚ) :
    (grid.volumeHeat current = circuit.heat current ↔
      ∀ v axis, grid.axisFlux current (v, axis, .lower) = grid.axisFlux current (v, axis, .upper)) ∧
    (grid.volumeHeat current = circuit.heat current / 3 ↔
      ∀ v axis, grid.axisFlux current (v, axis, .lower) = -grid.axisFlux current (v, axis, .upper)) := by
  simpa only [grid.network_eq_circuit_heat physical] using
    And.intro (grid.volume_eq_network_iff current) (grid.volume_eq_third_iff current)

/-- Removing the conductivity weighting gives the corresponding ordinary mass. -/
def unitConductivity : Registration circuit :=
  { grid with box := fun v => (grid.box v).unitConductivity }

theorem mass_comparison (current : Fin faces → ℚ) :
    grid.unitConductivity.networkMetric current / 3 ≤ grid.unitConductivity.volumeHeat current ∧
      grid.unitConductivity.volumeHeat current ≤ grid.unitConductivity.networkMetric current :=
  grid.unitConductivity.volume_comparison current

end Registration

section Sharpness

private def unitBox : Box :=
  ⟨fun _ => 1, fun _ => by norm_num, 1, by norm_num⟩

private def terminalCircuit (g : ℚ) (positive : 0 < g) : Circuit 1 2 2 where
  tail e := if e = 0 then .electrode 0 else .cell 0
  head e := if e = 0 then .cell 0 else .electrode 1
  conductance := fun _ => g
  conductance_pos := fun _ => positive
  electrodePotential := fun _ => 0
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

private def terminalFace (slot : Slot 1) : Option (Fin 2) :=
  if slot.2.1 = 0 then some (if slot.2.2 = .lower then 0 else 1) else none

private def terminalBox (g : ℚ) (positive : 0 < g) : Registration (terminalCircuit g positive) where
  box := fun _ => unitBox
  faceAt := terminalFace
  distinct := by
    intro e
    fin_cases e <;> simp [terminalCircuit]
  incident := by
    rintro ⟨v, axis, side⟩ e selected
    fin_cases v
    fin_cases axis <;> cases side <;> fin_cases e <;>
      simp [terminalFace, terminalCircuit] at selected ⊢
  occursOnce := by
    intro v e _
    fin_cases v
    fin_cases e
    · refine ⟨(0, .lower), rfl, ?_⟩
      rintro ⟨axis, side⟩ occupied
      fin_cases axis <;> cases side <;> simp [terminalFace] at occupied ⊢
    · refine ⟨(0, .upper), rfl, ?_⟩
      rintro ⟨axis, side⟩ occupied
      fin_cases axis <;> cases side <;> simp [terminalFace] at occupied ⊢
  represented := by
    intro e
    fin_cases e
    · exact ⟨(0, 0, .lower), rfl⟩
    · exact ⟨(0, 0, .upper), rfl⟩
  opposite := by
    intro _ left right different _ _
    exact False.elim (different (Subsingleton.elim left.1 right.1))

private theorem unit_half (axis : Axis) : unitBox.halfResistance axis = 1 / 2 := by
  simp [unitBox, Box.halfResistance, Box.directionResistance, Box.area]

private theorem unit_weight (axis : Axis) : unitBox.weight axis = 1 / 6 := by
  simp [unitBox, Box.weight, Box.directionResistance, Box.area]

private theorem terminal_flux (g : ℚ) (positive : 0 < g) (current : Fin 2 → ℚ) (axis : Axis) (side : Side) :
    (terminalBox g positive).axisFlux current (0, axis, side) =
      if axis = 0 then current (if side = .lower then 0 else 1) else 0 := by
  have lower : (terminalCircuit g positive).incidence 0 0 = -1 := by
    apply Registration.head_incidence <;> simp [terminalCircuit]
  have upper : (terminalCircuit g positive).incidence 0 1 = 1 := by
    apply Registration.tail_incidence <;> simp [terminalCircuit]
  by_cases onAxis : axis = 0
  · cases side <;> simp [Registration.axisFlux, terminalBox, terminalFace, Side.axisSign, onAxis, lower, upper]
  · simp [Registration.axisFlux, terminalBox, terminalFace, onAxis]

private theorem terminal_resistance (g : ℚ) (positive : 0 < g) (e : Fin 2) :
    (terminalBox g positive).faceResistance e = 1 / 2 := by
  fin_cases e <;> simp [Registration.faceResistance, Fintype.sum_prod_type, sum_side, terminalBox,
    terminalFace, unit_half]

private theorem terminal_physical : (terminalBox 2 (by norm_num)).PhysicalConductances := by
  intro e
  rw [terminal_resistance]
  norm_num [terminalCircuit]

private theorem terminal_volume (g : ℚ) (positive : 0 < g) (current : Fin 2 → ℚ) :
    (terminalBox g positive).volumeHeat current = (current 0 ^ 2 + current 0 * current 1 + current 1 ^ 2) / 3 := by
  simp only [Registration.volumeHeat, Fin.sum_univ_one, Fin.sum_univ_three, directionHeat_formula, terminal_flux]
  simp [terminalBox, unit_weight]
  ring

private theorem terminal_heat (g : ℚ) (positive : 0 < g) (current : Fin 2 → ℚ) :
    (terminalCircuit g positive).heat current = (current 0 ^ 2 + current 1 ^ 2) / g := by
  simp [Circuit.heat, Circuit.faceHeat, finiteSum, terminalCircuit, add_div]

/-- A uniformly directed nonzero flux reaches the upper factor on a registered box. -/
theorem sharp_upper : ∃ (circuit : Circuit 1 2 2) (grid : Registration circuit) (current : Fin 2 → ℚ),
    grid.PhysicalConductances ∧ circuit.heat current = 1 ∧ grid.volumeHeat current = 1 := by
  refine ⟨terminalCircuit 2 (by norm_num), terminalBox 2 (by norm_num), fun _ => 1, terminal_physical, ?_, ?_⟩
  · norm_num [terminal_heat]
  · norm_num [terminal_volume]

/-- Opposite aligned face fluxes reach the lower factor on a registered box. -/
theorem sharp_lower : ∃ (circuit : Circuit 1 2 2) (grid : Registration circuit) (current : Fin 2 → ℚ),
    grid.PhysicalConductances ∧ circuit.heat current = 1 ∧ grid.volumeHeat current = 1 / 3 := by
  refine ⟨terminalCircuit 2 (by norm_num), terminalBox 2 (by norm_num),
    fun e => if e = 0 then 1 else -1, terminal_physical, ?_, ?_⟩
  · norm_num [terminal_heat]
  · norm_num [terminal_volume]

/-- Increasing a positive conductance independently of the geometry can violate the upper bound. -/
theorem arbitrary_conductance_upper_failure :
    ∃ (circuit : Circuit 1 2 2) (grid : Registration circuit) (current : Fin 2 → ℚ),
      circuit.heat current = 1 / 2 ∧ grid.volumeHeat current = 1 ∧
      circuit.heat current < grid.volumeHeat current := by
  refine ⟨terminalCircuit 4 (by norm_num), terminalBox 4 (by norm_num), fun _ => 1, ?_, ?_, ?_⟩
  · norm_num [terminal_heat]
  · norm_num [terminal_volume]
  · norm_num [terminal_heat, terminal_volume]

/-- Decreasing a positive conductance independently of the geometry can violate the lower bound. -/
theorem arbitrary_conductance_lower_failure :
    ∃ (circuit : Circuit 1 2 2) (grid : Registration circuit) (current : Fin 2 → ℚ),
      circuit.heat current = 8 ∧ grid.volumeHeat current = 1 ∧
      grid.volumeHeat current < circuit.heat current / 3 := by
  refine ⟨terminalCircuit (1 / 4) (by norm_num), terminalBox (1 / 4) (by norm_num), fun _ => 1, ?_, ?_, ?_⟩
  · norm_num [terminal_heat]
  · norm_num [terminal_volume]
  · norm_num [terminal_heat, terminal_volume]

end Sharpness

end Max.BoxFluxHeat

/-- info: 'Max.BoxFluxHeat.integratedDirectionHeat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxFluxHeat.integratedDirectionHeat_eq

/-- info: 'Max.BoxFluxHeat.Registration.network_eq_circuit_heat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxFluxHeat.Registration.network_eq_circuit_heat

/-- info: 'Max.BoxFluxHeat.Registration.circuit_heat_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxFluxHeat.Registration.circuit_heat_comparison

/-- info: 'Max.BoxFluxHeat.Registration.circuit_heat_equality_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxFluxHeat.Registration.circuit_heat_equality_controls

/-- info: 'Max.BoxFluxHeat.sharp_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxFluxHeat.sharp_upper

/-- info: 'Max.BoxFluxHeat.sharp_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxFluxHeat.sharp_lower

/-- info: 'Max.BoxFluxHeat.arbitrary_conductance_upper_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxFluxHeat.arbitrary_conductance_upper_failure

/-- info: 'Max.BoxFluxHeat.arbitrary_conductance_lower_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.BoxFluxHeat.arbitrary_conductance_lower_failure
