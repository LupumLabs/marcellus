import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Fixed distributed windings on a common refinement

A transverse profile and two independently partitioned cell fields may be
represented on finite atoms of a common refinement. Each atom has a positive
physical measure. A cell field is pulled back by the corresponding atom-to-cell
map. If the profile values are exact atom averages, the weighted pairing
integrates the voltage against such cell fields exactly.

The results concern this finite pairing and the energy of its represented
profile. The mesh geometry supplies the common atoms, exact measures,
periodic orientation, and physical normalization. A continuum approximation
estimate requires a separate bound on the geometric profile and the field.
-/

namespace Max.WindingProjection

open scoped BigOperators

/-- Positive measures of the atoms used for both integrations. -/
structure Refinement (Atom : Type*) where
  measure : Atom → ℚ
  positive : ∀ a, 0 < measure a

namespace Refinement

variable {Atom C M : Type*} [Fintype Atom]

/-- Volume-weighted pairing of represented densities, in volts for a normalized
winding profile and longitudinal field, or in watts for current and field. -/
def pair (r : Refinement Atom) (x y : Atom → ℚ) : ℚ :=
  ∑ a, r.measure a * x a * y a

def energy (r : Refinement Atom) (x : Atom → ℚ) : ℚ := r.pair x x

variable (r : Refinement Atom)

theorem pair_comm (x y : Atom → ℚ) : r.pair x y = r.pair y x := by
  exact Finset.sum_congr rfl (fun a _ => by ring)

private theorem pair_add_left (x y z : Atom → ℚ) :
    r.pair (x + y) z = r.pair x z + r.pair y z := by
  rw [pair, pair, pair, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => by simp only [Pi.add_apply]; ring)

private theorem pair_add_right (x y z : Atom → ℚ) :
    r.pair x (y + z) = r.pair x y + r.pair x z := by
  rw [r.pair_comm x, r.pair_add_left, r.pair_comm y x, r.pair_comm z x]

private theorem pair_sub_left (x y z : Atom → ℚ) :
    r.pair (x - y) z = r.pair x z - r.pair y z := by
  rw [pair, pair, pair, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun a _ => by simp only [Pi.sub_apply]; ring)

private theorem pair_sub_right (x y z : Atom → ℚ) :
    r.pair x (y - z) = r.pair x y - r.pair x z := by
  rw [r.pair_comm x, r.pair_sub_left, r.pair_comm y x, r.pair_comm z x]

private theorem pair_mul_right (x y : Atom → ℚ) (s : ℚ) :
    r.pair x (fun a => s * y a) = s * r.pair x y := by
  rw [pair, pair, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

private theorem pair_mul_left (x y : Atom → ℚ) (s : ℚ) :
    r.pair (fun a => s * x a) y = s * r.pair x y := by
  rw [r.pair_comm, r.pair_mul_right, r.pair_comm y x]

theorem energy_nonneg (x : Atom → ℚ) : 0 ≤ r.energy x :=
  Finset.sum_nonneg (fun a _ => by
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (r.positive a).le (sq_nonneg _))

private theorem energy_mul (x : Atom → ℚ) (s : ℚ) :
    r.energy (fun a => s * x a) = s ^ 2 * r.energy x := by
  unfold energy
  rw [r.pair_mul_left, r.pair_mul_right]
  ring

/-- Weighted Cauchy–Schwarz entirely over the rationals. -/
theorem pair_sq_le (x y : Atom → ℚ) :
    r.pair x y ^ 2 ≤ r.energy x * r.energy y := by
  unfold energy pair
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun a _ => ?_) (fun a _ => ?_) (fun a _ => ?_)
  · rw [mul_assoc, ← pow_two]
    exact mul_nonneg (r.positive a).le (sq_nonneg _)
  · rw [mul_assoc, ← pow_two]
    exact mul_nonneg (r.positive a).le (sq_nonneg _)
  · exact (by ring :
      (r.measure a * x a * y a) ^ 2 =
        (r.measure a * x a * x a) * (r.measure a * y a * y a)).le

section Cells

variable [DecidableEq C] (cell : Atom → C)

private def atomsIn (c : C) : Finset Atom :=
  Finset.univ.filter (fun a => cell a = c)

/-- The coefficient paired with one cell degree of freedom. -/
def blockIntegral (x : Atom → ℚ) (c : C) : ℚ :=
  ∑ a ∈ atomsIn cell c, r.measure a * x a

private def blockMeasure (c : C) : ℚ :=
  ∑ a ∈ atomsIn cell c, r.measure a

/-- Empty labels have zero numerator and denominator in Lean's total division.
Every block actually used by an atom has positive measure. -/
def blockMean (x : Atom → ℚ) (c : C) : ℚ :=
  r.blockIntegral cell x c / r.blockMeasure cell c

def project (x : Atom → ℚ) : Atom → ℚ := r.blockMean cell x ∘ cell

def residual (x : Atom → ℚ) : Atom → ℚ := x - r.project cell x

private theorem blockMeasure_pos (a : Atom) :
    0 < r.blockMeasure cell (cell a) :=
  (r.positive a).trans_le
    (Finset.single_le_sum (fun b _ => (r.positive b).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩))

private theorem blockIntegral_of_cell (y : C → ℚ) (c : C) :
    r.blockIntegral cell (y ∘ cell) c = r.blockMeasure cell c * y c := by
  unfold blockIntegral blockMeasure
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a ha => by
    rw [Function.comp_apply, (Finset.mem_filter.mp ha).2])

/-- The projection preserves the exact integral on every conductor cell. -/
theorem blockIntegral_project (x : Atom → ℚ) (c : C) :
    r.blockIntegral cell (r.project cell x) c = r.blockIntegral cell x c := by
  by_cases h : (atomsIn cell c).Nonempty
  · obtain ⟨a, ha⟩ := h
    have hab : cell a = c := (Finset.mem_filter.mp ha).2
    have hMeasure := r.blockMeasure_pos cell a
    rw [hab] at hMeasure
    rw [project, r.blockIntegral_of_cell, blockMean, mul_comm]
    exact div_mul_cancel₀ _ hMeasure.ne'
  · simp [blockIntegral, Finset.not_nonempty_iff_eq_empty.mp h]

/-- A pulled-back cell field is already fixed. -/
theorem project_of_cell (y : C → ℚ) : r.project cell (y ∘ cell) = y ∘ cell := by
  funext a
  change r.blockMean cell (y ∘ cell) (cell a) = y (cell a)
  rw [blockMean, r.blockIntegral_of_cell]
  exact mul_div_cancel_left₀ _ (r.blockMeasure_pos cell a).ne'

theorem project_idempotent (x : Atom → ℚ) :
    r.project cell (r.project cell x) = r.project cell x :=
  r.project_of_cell cell (r.blockMean cell x)

variable [Fintype C]

/-- Grouping the volume pairing by the cells gives the exact weak coefficients. -/
theorem pair_cells (x : Atom → ℚ) (e : C → ℚ) :
    r.pair x (e ∘ cell) = ∑ c, r.blockIntegral cell x c * e c := by
  unfold pair
  rw [← Finset.sum_fiberwise Finset.univ cell]
  apply Finset.sum_congr rfl
  intro c _
  rw [blockIntegral, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a ha => by
    rw [Function.comp_apply, (Finset.mem_filter.mp ha).2])

private theorem pair_project_cells (x : Atom → ℚ) (e : C → ℚ) :
    r.pair (r.project cell x) (e ∘ cell) = r.pair x (e ∘ cell) := by
  simp only [r.pair_cells, r.blockIntegral_project]

/-- The discarded component is orthogonal to every field on the cells. -/
theorem residual_orthogonal (x : Atom → ℚ) (e : C → ℚ) :
    r.pair (r.residual cell x) (e ∘ cell) = 0 := by
  rw [residual, r.pair_sub_left, r.pair_project_cells, sub_self]

theorem project_self_adjoint (x y : Atom → ℚ) :
    r.pair (r.project cell x) y = r.pair x (r.project cell y) := by
  calc
    _ = r.pair y (r.project cell x) := r.pair_comm _ _
    _ = r.pair (r.project cell y) (r.project cell x) :=
      (r.pair_project_cells cell y (r.blockMean cell x)).symm
    _ = r.pair (r.project cell x) (r.project cell y) := r.pair_comm _ _
    _ = _ := r.pair_project_cells cell x (r.blockMean cell y)

private theorem projected_pair (x y : Atom → ℚ) :
    r.pair (r.project cell x) (r.project cell y) = r.pair (r.project cell x) y := by
  rw [← r.project_self_adjoint, r.project_idempotent]

theorem energy_split (x : Atom → ℚ) :
    r.energy x = r.energy (r.project cell x) + r.energy (r.residual cell x) := by
  have hOrth : r.pair (r.residual cell x) (r.project cell x) = 0 :=
    r.residual_orthogonal cell x (r.blockMean cell x)
  have hOrth' : r.pair (r.project cell x) (r.residual cell x) = 0 :=
    (r.pair_comm _ _).trans hOrth
  have hSplit : r.project cell x + r.residual cell x = x := by
    funext a
    simp only [residual, Pi.add_apply, Pi.sub_apply]
    ring
  calc
    r.energy x = r.energy (r.project cell x + r.residual cell x) := by rw [hSplit]
    _ = _ := by
      rw [energy, r.pair_add_left, r.pair_add_right, r.pair_add_right, hOrth, hOrth']
      simp [energy]

/-- Physical winding voltage minus the conduction projection's voltage. -/
def defect (profile e : Atom → ℚ) : ℚ := r.pair (r.residual cell profile) e

/-- Baseline voltage of an independent cell field uses the same projection
as the profile; their difference has the exact weighted residual row. -/
theorem voltage_defect (profile : Atom → ℚ) (fieldCell : Atom → M) (e : M → ℚ) :
    r.pair profile (e ∘ fieldCell) -
      r.pair (r.project cell profile) (r.project cell (e ∘ fieldCell)) =
        r.defect cell profile (e ∘ fieldCell) := by
  rw [defect, residual, r.pair_sub_left, r.projected_pair]

/-- An actual weighted defect-energy bound, valid for all field partitions
of the same refinement. The projected part of the field contributes zero. -/
theorem defect_sq_le (profile e : Atom → ℚ) :
    r.defect cell profile e ^ 2 ≤
      r.energy (r.residual cell profile) * r.energy (r.residual cell e) := by
  have h : r.pair (r.residual cell profile) (r.project cell e) = 0 :=
    r.residual_orthogonal cell profile (r.blockMean cell e)
  unfold defect
  have hPair : r.pair (r.residual cell profile) e =
      r.pair (r.residual cell profile) (r.residual cell e) := by
    change _ = r.pair (r.residual cell profile) (e - r.project cell e)
    rw [r.pair_sub_right, h, sub_zero]
  rw [hPair]
  exact r.pair_sq_le _ _

/-- Rank-one correction in the direction of a registered voltage lift. -/
def correctedVoltage (profile lift e : Atom → ℚ) : Atom → ℚ :=
  r.project cell e + fun a => r.defect cell profile e * lift a

omit [Fintype C] in
/-- Conductor output values for a cellwise lift. -/
theorem corrected_voltage_cells (profile e : Atom → ℚ) (lift : C → ℚ) :
    r.correctedVoltage cell profile (lift ∘ cell) e =
      (fun c => r.blockMean cell e c + r.defect cell profile e * lift c) ∘ cell := rfl

/-- Returned density before deposition onto the independent field cells. -/
def returnedDensity (profile lift i : Atom → ℚ) : Atom → ℚ :=
  r.project cell i + fun a => r.pair i lift * r.residual cell profile a

omit [Fintype C] in
/-- The explicit rank-one lift solves the scalar period equation for every
defect. This is the feasibility witness on the admitted, one-period space. -/
theorem correction_period (profile : Atom → ℚ) (lift : C → ℚ)
    (normalized : r.pair (r.project cell profile) (lift ∘ cell) = 1) (e : Atom → ℚ) :
    r.pair (r.project cell profile) (fun a => r.defect cell profile e * (lift ∘ cell) a) =
      r.defect cell profile e := by
  rw [r.pair_mul_right, normalized, mul_one]

/-- Normalization refers to the projected physical profile and the positive
orientation. The lift is constant within each conductor cell. -/
theorem corrected_period (profile : Atom → ℚ) (lift : C → ℚ)
    (normalized : r.pair (r.project cell profile) (lift ∘ cell) = 1)
    (e : Atom → ℚ) :
    r.pair (r.project cell profile) (r.correctedVoltage cell profile (lift ∘ cell) e) =
      r.pair profile e := by
  rw [correctedVoltage, r.pair_add_right, r.correction_period cell profile lift normalized e,
    r.projected_pair, defect, residual, r.pair_sub_left]
  ring

theorem return_work (profile lift i e : Atom → ℚ) :
    r.pair i (r.correctedVoltage cell profile lift e) =
      r.pair (r.returnedDensity cell profile lift i) e := by
  rw [correctedVoltage, returnedDensity, r.pair_add_right, r.pair_mul_right,
    r.pair_add_left, r.pair_mul_left, r.project_self_adjoint, defect]
  ring

/-- The field-cell weak load is the transpose of the corrected voltage action
under the current/voltage pairing. The load on a cell is its exact integral. -/
theorem field_load_transpose [Fintype M] [DecidableEq M]
    (fieldCell : Atom → M) (profile lift i : Atom → ℚ) (e : M → ℚ) :
    r.pair i (r.correctedVoltage cell profile lift (e ∘ fieldCell)) =
      ∑ b, r.blockIntegral fieldCell (r.returnedDensity cell profile lift i) b * e b := by
  rw [r.return_work, r.pair_cells]

omit [Fintype C] in
/-- With the normalized orientation, a device current of amplitude I returns
the original physical profile at amplitude I, including its sign. -/
theorem winding_current_return (profile : Atom → ℚ) (lift : C → ℚ)
    (normalized : r.pair (r.project cell profile) (lift ∘ cell) = 1) (I : ℚ) :
    r.returnedDensity cell profile (lift ∘ cell) (fun a => I * r.project cell profile a) =
      fun a => I * profile a := by
  rw [returnedDensity, r.pair_mul_left, normalized, mul_one]
  have hKeep :
      r.project cell (fun a => I * r.project cell profile a) =
        fun a => I * r.project cell profile a :=
    r.project_of_cell cell (fun c => I * r.blockMean cell profile c)
  rw [hKeep]
  funext a
  simp only [Pi.add_apply, residual, Pi.sub_apply]
  ring

/-- The correction energy is controlled by the physical residual and lift
energies with exact integration on the common atoms. -/
theorem correction_energy_le (profile lift e : Atom → ℚ) :
    r.energy (fun a => r.defect cell profile e * lift a) ≤
      (r.energy lift * r.energy (r.residual cell profile)) * r.energy (r.residual cell e) := by
  rw [r.energy_mul, mul_comm (r.defect cell profile e ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.defect_sq_le cell profile e) (r.energy_nonneg lift)

/-- Orthogonality makes the projection and returned defect energies add. -/
theorem returned_density_energy (profile lift i : Atom → ℚ) :
    r.energy (r.returnedDensity cell profile lift i) =
      r.energy (r.project cell i) +
        r.pair i lift ^ 2 * r.energy (r.residual cell profile) := by
  let projected := r.project cell i
  let discarded := r.residual cell profile
  let s := r.pair i lift
  have hOrth : r.pair discarded projected = 0 :=
    r.residual_orthogonal cell profile (r.blockMean cell i)
  change r.energy (projected + fun a => s * discarded a) = _
  rw [energy, r.pair_add_left, r.pair_add_right, r.pair_add_right]
  change r.energy projected + r.pair projected (fun a => s * discarded a) +
    (r.pair (fun a => s * discarded a) projected +
      r.energy (fun a => s * discarded a)) = _
  rw [r.pair_mul_right, r.pair_mul_left, r.pair_comm projected, hOrth, r.energy_mul]
  ring

theorem returned_density_energy_le (profile lift i : Atom → ℚ) :
    r.energy (r.returnedDensity cell profile lift i) ≤
      (1 + r.energy lift * r.energy (r.residual cell profile)) * r.energy i := by
  have hProjected : r.energy (r.project cell i) ≤ r.energy i := by
    rw [r.energy_split cell i]
    exact le_add_of_nonneg_right (r.energy_nonneg _)
  rw [r.returned_density_energy]
  calc
    _ ≤ r.energy i + (r.energy i * r.energy lift) * r.energy (r.residual cell profile) :=
      add_le_add hProjected (mul_le_mul_of_nonneg_right (r.pair_sq_le i lift) (r.energy_nonneg _))
    _ = _ := by ring

/-- The adjoint bound is attained by using the cellwise lift itself as a
current probe. A nonzero lift gives the squared gain on this probe. -/
theorem returned_density_lift_equality (profile : Atom → ℚ) (lift : C → ℚ) :
    r.energy (r.returnedDensity cell profile (lift ∘ cell) (lift ∘ cell)) =
      (1 + r.energy (lift ∘ cell) * r.energy (r.residual cell profile)) *
        r.energy (lift ∘ cell) := by
  rw [r.returned_density_energy, r.project_of_cell]
  change r.energy (lift ∘ cell) + r.energy (lift ∘ cell) ^ 2 * _ = _
  ring

/-- Squared size bound for the complete corrected voltage operator.
The constant uses the represented defect energy and the registered lift energy. -/
theorem corrected_voltage_energy_le (profile lift e : Atom → ℚ) :
    r.energy (r.correctedVoltage cell profile lift e) ≤
      (1 + r.energy lift * r.energy (r.residual cell profile)) * r.energy e := by
  let output := r.correctedVoltage cell profile lift e
  change r.energy output ≤ _
  have hCauchy := r.pair_sq_le (r.returnedDensity cell profile lift output) e
  rw [← r.return_work] at hCauchy
  change r.energy output ^ 2 ≤
    r.energy (r.returnedDensity cell profile lift output) * r.energy e at hCauchy
  have hBound := hCauchy.trans (mul_le_mul_of_nonneg_right
    (r.returned_density_energy_le cell profile lift output) (r.energy_nonneg e))
  by_cases hZero : r.energy output = 0
  · rw [hZero]
    exact mul_nonneg
      (add_nonneg zero_le_one (mul_nonneg (r.energy_nonneg _) (r.energy_nonneg _)))
      (r.energy_nonneg _)
  · have hPos := lt_of_le_of_ne (r.energy_nonneg output) (fun h => hZero h.symm)
    apply (mul_le_mul_iff_right₀ hPos).mp
    calc
      r.energy output * r.energy output = r.energy output ^ 2 := (pow_two _).symm
      _ ≤ (1 + r.energy lift * r.energy (r.residual cell profile)) * r.energy output *
        r.energy e := hBound
      _ = _ := by ring

end Cells

/-- For volume weights on a longitudinal period L, a unit section flux
means the profile's volume integral is L. The constant lift is 1/L. -/
theorem constant_lift_normalized [Fintype C] [DecidableEq C] (cell : Atom → C)
    (profile : Atom → ℚ) {length : ℚ} (hLength : 0 < length)
    (unitFlux : r.pair profile (fun _ => 1) = length) :
    r.pair (r.project cell profile) (fun _ => length⁻¹) = 1 := by
  change r.pair (r.project cell profile) ((fun _ : C => length⁻¹) ∘ cell) = _
  rw [r.pair_project_cells]
  change r.pair profile (fun _ => length⁻¹) = _
  calc
    _ = r.pair profile (fun _ => length⁻¹ * 1) := by simp
    _ = 1 := by
      rw [r.pair_mul_right, unitFlux, inv_mul_cancel₀ hLength.ne']

/-- On a prism of length L and transverse area A, the constant lift has
weighted energy A/L. The exact total volume is a geometry premise. -/
theorem constant_lift_energy {length area : ℚ} (hLength : 0 < length)
    (hVolume : ∑ a, r.measure a = length * area) :
    r.energy (fun _ => length⁻¹) = area / length := by
  unfold energy pair
  simp only [mul_assoc]
  rw [← Finset.sum_mul, hVolume, div_eq_mul_inv]
  calc
    _ = (length * length⁻¹) * (area * length⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hLength.ne', one_mul]

end Refinement

section PeriodicLift

variable {X T : Type*}

/-- Positive-coordinate link drop of the constant longitudinal density.
The registered lengths include the seam link, with the same orientation. -/
def longitudinalDrop (length : ℚ) (span : X → ℚ) (x : X) (_ : T) : ℚ :=
  span x * length⁻¹

/-- On each transverse plaquette the two transverse drops are zero, and the
two longitudinal drops with opposite orientations cancel. -/
theorem lift_plaquette_closed (length : ℚ) (span : X → ℚ) (x : X) (y z : T) :
    longitudinalDrop length span x y + 0 - longitudinalDrop length span x z - 0 = 0 := by
  simp [longitudinalDrop]

/-- The sum in registered cyclic order includes the positive seam drop. -/
theorem lift_cycle_period [Fintype X] {length : ℚ} (hLength : 0 < length) (span : X → ℚ)
    (hSpans : ∑ x, span x = length) (y : T) :
    ∑ x, longitudinalDrop length span x y = 1 := by
  simp only [longitudinalDrop]
  rw [← Finset.sum_mul, hSpans, mul_inv_cancel₀ hLength.ne']

end PeriodicLift

end Max.WindingProjection

/-- info: 'Max.WindingProjection.Refinement.project_self_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Refinement.project_self_adjoint

/-- info: 'Max.WindingProjection.Refinement.voltage_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Refinement.voltage_defect

/-- info: 'Max.WindingProjection.Refinement.corrected_voltage_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Refinement.corrected_voltage_energy_le

/-- info: 'Max.WindingProjection.Refinement.field_load_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Refinement.field_load_transpose

/-- info: 'Max.WindingProjection.Refinement.winding_current_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Refinement.winding_current_return

/-- info: 'Max.WindingProjection.Refinement.returned_density_lift_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingProjection.Refinement.returned_density_lift_equality
