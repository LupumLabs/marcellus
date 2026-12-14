import Navier.Grid3.Viscosity
import Navier.Grid3.PressureKernel

/-!
Exact periodic stencils obtained by reindexing the source-backed finite face and
viscous-link tables. Inverse spacings and viscous rates are independent exact
inputs. These identities do not claim correspondence with native floating
operator assembly.
-/

open Aeneas Aeneas.Std Result Finset
open scoped NNReal
open NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.Stencils

noncomputable section

open FaceTable

/-- Exact reindexing of every source-backed face into its component and cell. -/
theorem face_sum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (f : Faces grid → ℝ) :
    (∑ face, f face) = ∑ axis : Fin 3, ∑ cell : Cells grid,
      f (FaceTable.encode grid admitted (axis, cell)) := by
  rw [Fintype.sum_equiv (equivalence grid admitted) f
    (fun entry => f (FaceTable.encode grid admitted entry))
    (by
      intro face
      change f face = f (FaceTable.encode grid admitted (decode grid admitted face))
      rw [encode_decode])]
  exact Fintype.sum_prod_type _

/-- The incoming face in each axis is the actual backward source neighbor. -/
theorem cell_eq_neighbor_iff (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (cell before : Cells grid) :
    cell = neighbor grid admitted axis true before ↔
      neighbor grid admitted axis false cell = before := by
  constructor
  · intro same
    rw [same]
    simpa only [Bool.not_true] using neighbor_reverse grid admitted axis true before
  · intro same
    have reversed := neighbor_reverse grid admitted axis false cell
    simp only [Bool.not_false] at reversed
    rw [same] at reversed
    exact reversed.symm

theorem outgoing_sum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (f : Faces grid → ℝ) (cell : Cells grid) :
    (∑ face, if cell = FaceTable.tail grid admitted face then f face else 0) =
      ∑ axis : Fin 3, f (FaceTable.encode grid admitted (axis, cell)) := by
  rw [face_sum grid admitted]
  simp only [FaceTable.tail, decode_encode, sum_ite_eq, mem_univ, ite_true]

theorem incoming_sum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (f : Faces grid → ℝ) (cell : Cells grid) :
    (∑ face, if cell = FaceTable.head grid admitted face then f face else 0) =
      ∑ axis : Fin 3, f (FaceTable.encode grid admitted
        (axis, neighbor grid admitted (axisOf axis) false cell)) := by
  rw [face_sum grid admitted]
  simp only [FaceTable.head, FaceTable.axis, FaceTable.tail, decode_encode,
    cell_eq_neighbor_iff, sum_ite_eq, mem_univ, ite_true]

theorem gradient_encode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    (FaceTable.model grid admitted c).gradient p
        (FaceTable.encode grid admitted (component, cell)) =
      (c (axisOf component) : ℝ) *
        (p (neighbor grid admitted (axisOf component) true cell) - p cell) := by
  simp only [Semantics.CartesianProjection.Model.gradient, FaceTable.model,
    FaceTable.head, FaceTable.tail, FaceTable.axis, decode_encode]

/-- The exact divergence has one forward face and one backward face per axis. -/
theorem divergence_stencil (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (cell : Cells grid) :
    (FaceTable.model grid admitted c).divergence u cell =
      ∑ axis : Fin 3, (c (axisOf axis) : ℝ) *
        (u (FaceTable.encode grid admitted (axis, cell)) -
          u (FaceTable.encode grid admitted
            (axis, neighbor grid admitted (axisOf axis) false cell))) := by
  change (∑ face, ((if cell = FaceTable.tail grid admitted face then
      (c (FaceTable.axis grid admitted face) : ℝ) * u face else 0) -
    (if cell = FaceTable.head grid admitted face then
      (c (FaceTable.axis grid admitted face) : ℝ) * u face else 0))) = _
  rw [sum_sub_distrib, outgoing_sum, incoming_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro axis _
  simp only [FaceTable.axis, decode_encode]
  ring

private theorem encode_eq_iff (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (component other : Fin 3) (cell before : Cells grid) :
    FaceTable.encode grid admitted (component, cell) =
        FaceTable.encode grid admitted (other, before) ↔
      component = other ∧ cell = before := by
  change (equivalence grid admitted).symm (component, cell) =
    (equivalence grid admitted).symm (other, before) ↔ _
  rw [(equivalence grid admitted).symm.injective.eq_iff]
  simp only [Prod.mk.injEq]

private theorem viscosity_face_sum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    (Viscosity.model grid admitted rate).rhs u
        (FaceTable.encode grid admitted (component, cell)) =
      ∑ face : Faces grid,
        ((if cell = FaceTable.tail grid admitted face then
          (rate (FaceTable.axis grid admitted face) : ℝ) *
            (u (FaceTable.encode grid admitted (component, FaceTable.head grid admitted face)) -
              u (FaceTable.encode grid admitted (component, FaceTable.tail grid admitted face))) else 0) -
        (if cell = FaceTable.head grid admitted face then
          (rate (FaceTable.axis grid admitted face) : ℝ) *
            (u (FaceTable.encode grid admitted (component, FaceTable.head grid admitted face)) -
              u (FaceTable.encode grid admitted (component, FaceTable.tail grid admitted face))) else 0)) := by
  simp only [Semantics.ChannelViscosity.Model.rhs, Viscosity.model,
    Finset.univ_eq_empty, sum_empty, sub_zero]
  rw [Fintype.sum_equiv (Viscosity.linkEquivalence grid)
    (fun link => ((if FaceTable.encode grid admitted (component, cell) =
          Viscosity.tail grid admitted link then
        (rate (Viscosity.direction grid admitted link) : ℝ) *
          (u (Viscosity.head grid admitted link) - u (Viscosity.tail grid admitted link)) else 0) -
      (if FaceTable.encode grid admitted (component, cell) =
          Viscosity.head grid admitted link then
        (rate (Viscosity.direction grid admitted link) : ℝ) *
          (u (Viscosity.head grid admitted link) - u (Viscosity.tail grid admitted link)) else 0)))
    (fun entry : Fin 3 × Faces grid =>
      ((if component = entry.1 ∧ cell = FaceTable.tail grid admitted entry.2 then
        (rate (FaceTable.axis grid admitted entry.2) : ℝ) *
          (u (FaceTable.encode grid admitted (entry.1, FaceTable.head grid admitted entry.2)) -
            u (FaceTable.encode grid admitted (entry.1, FaceTable.tail grid admitted entry.2))) else 0) -
      (if component = entry.1 ∧ cell = FaceTable.head grid admitted entry.2 then
        (rate (FaceTable.axis grid admitted entry.2) : ℝ) *
          (u (FaceTable.encode grid admitted (entry.1, FaceTable.head grid admitted entry.2)) -
            u (FaceTable.encode grid admitted (entry.1, FaceTable.tail grid admitted entry.2))) else 0)))
    (by intro link; simp only [Viscosity.tail, Viscosity.head, Viscosity.direction,
      encode_eq_iff])]
  rw [Fintype.sum_prod_type]
  simp only [ite_and]
  rw [sum_comm]
  apply sum_congr rfl
  intro face _
  rw [sum_sub_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true]

/-- Source-backed velocity links give the centered periodic stencil separately
on every velocity component, with independent directional rates. -/
theorem viscosity_rhs_encode (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    (Viscosity.model grid admitted rate).rhs u
        (FaceTable.encode grid admitted (component, cell)) =
      ∑ axis : Fin 3, (rate (axisOf axis) : ℝ) *
        (u (FaceTable.encode grid admitted
            (component, neighbor grid admitted (axisOf axis) true cell)) -
          u (FaceTable.encode grid admitted (component, cell)) +
          u (FaceTable.encode grid admitted
            (component, neighbor grid admitted (axisOf axis) false cell)) -
          u (FaceTable.encode grid admitted (component, cell))) := by
  rw [viscosity_face_sum, sum_sub_distrib, outgoing_sum, incoming_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro axis _
  simp only [FaceTable.head, FaceTable.tail, FaceTable.axis, decode_encode]
  have reversed := neighbor_reverse grid admitted (axisOf axis) false cell
  simp only [Bool.not_false] at reversed
  rw [reversed]
  ring

/-- Scalar periodic viscosity, using the same exact centered stencil. -/
def scalarViscosity (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) : (Cells grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) where
  toFun p cell := ∑ axis : Fin 3, (rate (axisOf axis) : ℝ) *
    (p (neighbor grid admitted (axisOf axis) true cell) - p cell +
      p (neighbor grid admitted (axisOf axis) false cell) - p cell)
  map_add' p q := by
    funext cell
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro axis _
    ring
  map_smul' value p := by
    funext cell
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro axis _
    ring

theorem scalarViscosity_apply (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (p : Cells grid → ℝ) (cell : Cells grid) :
    scalarViscosity grid admitted rate p cell =
      ∑ axis : Fin 3, (rate (axisOf axis) : ℝ) *
        (p (neighbor grid admitted (axisOf axis) true cell) - p cell +
          p (neighbor grid admitted (axisOf axis) false cell) - p cell) := rfl

/-- Restricting the finite velocity generator to a component is scalar viscosity. -/
theorem viscosity_component (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    (fun cell => (Viscosity.model grid admitted rate).rhs u
      (FaceTable.encode grid admitted (component, cell))) =
      scalarViscosity grid admitted rate
        (fun cell => u (FaceTable.encode grid admitted (component, cell))) := by
  funext cell
  exact viscosity_rhs_encode grid admitted rate u component cell

/-- The Minerva linear generator has the same component restriction. -/
theorem viscosity_generator_component (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0)
    (u : Faces grid → ℝ) (component : Fin 3) :
    (fun cell => (Viscosity.model grid admitted rate).generator u
      (FaceTable.encode grid admitted (component, cell))) =
      scalarViscosity grid admitted rate
        (fun cell => u (FaceTable.encode grid admitted (component, cell))) := by
  simpa only [← Semantics.ChannelViscosity.Model.rhs_eq_generator] using
    viscosity_component grid admitted rate u component

theorem neighbor_sum (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (p : Cells grid → ℝ) :
    (∑ cell, p (neighbor grid admitted axis forward cell)) = ∑ cell, p cell := by
  cases forward
  · exact Fintype.sum_equiv (neighborEquivalence grid admitted axis).symm
      (fun cell => p (neighbor grid admitted axis false cell)) p (by intro cell; rfl)
  · exact Fintype.sum_equiv (neighborEquivalence grid admitted axis)
      (fun cell => p (neighbor grid admitted axis true cell)) p (by intro cell; rfl)

theorem scalarViscosity_constant (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (value : ℝ) :
    scalarViscosity grid admitted rate (fun _ => value) = 0 := by
  funext cell
  simp only [scalarViscosity_apply, sub_self, zero_add, mul_zero, sum_const_zero,
    Pi.zero_apply]

/-- Exact scalar viscosity preserves the mean on every admitted periodic layout. -/
theorem scalarViscosity_total (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (p : Cells grid → ℝ) :
    ∑ cell, scalarViscosity grid admitted rate p cell = 0 := by
  simp only [scalarViscosity_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro axis _
  rw [← mul_sum]
  simp only [sum_sub_distrib, sum_add_distrib, neighbor_sum, sub_self, zero_add,
    mul_zero]

end
end Navier.Grid3.Stencils

/-- info: 'Navier.Grid3.Stencils.face_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.face_sum

/-- info: 'Navier.Grid3.Stencils.cell_eq_neighbor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.cell_eq_neighbor_iff

/-- info: 'Navier.Grid3.Stencils.outgoing_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.outgoing_sum

/-- info: 'Navier.Grid3.Stencils.incoming_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.incoming_sum

/-- info: 'Navier.Grid3.Stencils.gradient_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.gradient_encode

/-- info: 'Navier.Grid3.Stencils.divergence_stencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.divergence_stencil

/-- info: 'Navier.Grid3.Stencils.viscosity_rhs_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.viscosity_rhs_encode

/-- info: 'Navier.Grid3.Stencils.scalarViscosity_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.scalarViscosity_apply

/-- info: 'Navier.Grid3.Stencils.viscosity_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.viscosity_component

/-- info: 'Navier.Grid3.Stencils.viscosity_generator_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.viscosity_generator_component

/-- info: 'Navier.Grid3.Stencils.neighbor_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.neighbor_sum

/-- info: 'Navier.Grid3.Stencils.scalarViscosity_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.scalarViscosity_constant

/-- info: 'Navier.Grid3.Stencils.scalarViscosity_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stencils.scalarViscosity_total
