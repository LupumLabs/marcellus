import Navier.Grid3.FaceTable
import Navier.Semantics.TransientStokes

/-!
Periodic component viscosity on the source-backed finite layout. Rates are
explicit nonnegative exact inputs, independent of the projection coefficients.
The finite link interpretation does not assert native table assembly or floating
arithmetic correspondence.
-/

open Aeneas Aeneas.Std Result Finset
open scoped NNReal
open NavierGrid3Source.cartesian.grid3.layout
open NavierGrid3Source.cartesian.grid3

namespace Navier.Grid3.Viscosity

noncomputable section

open FaceTable

abbrev Links (grid : Layout3) := Fin (3 * grid.faces.val)

/-- One link for each velocity component and each source-backed spatial face. -/
def linkEquivalence (grid : Layout3) : Links grid ≃ Fin 3 × Faces grid :=
  finProdFinEquiv.symm

def tail (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (link : Links grid) : Faces grid :=
  let entry := linkEquivalence grid link
  FaceTable.encode grid admitted (entry.1, FaceTable.tail grid admitted entry.2)

def head (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (link : Links grid) : Faces grid :=
  let entry := linkEquivalence grid link
  FaceTable.encode grid admitted (entry.1, FaceTable.head grid admitted entry.2)

def direction (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (link : Links grid) : Axis3 :=
  FaceTable.axis grid admitted (linkEquivalence grid link).2

def model (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) :
    Semantics.ChannelViscosity.Model grid.faces.val (3 * grid.faces.val) 0 where
  tail := tail grid admitted
  head := head grid admitted
  rate := fun link => rate (direction grid admitted link)
  wallNode := Fin.elim0
  wallRate := Fin.elim0

theorem endpoint_components (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (link : Links grid) :
    (FaceTable.decode grid admitted (tail grid admitted link)).1 =
        (linkEquivalence grid link).1 ∧
      (FaceTable.decode grid admitted (head grid admitted link)).1 =
        (linkEquivalence grid link).1 := by
  simp only [tail, head, FaceTable.decode_encode, and_self]

theorem head_ne_tail (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (link : Links grid) : head grid admitted link ≠ tail grid admitted link := by
  intro same
  have cells := congrArg (fun node => (FaceTable.decode grid admitted node).2) same
  simp only [head, tail, FaceTable.decode_encode] at cells
  exact FaceTable.head_ne_tail grid admitted (linkEquivalence grid link).2 cells

/-- Both velocity endpoint words are obtained by actual component face calls. -/
theorem endpoint_source (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (link : Links grid) :
    Layout3.face_index grid
        (wordOfFin grid.cells (FaceTable.tail grid admitted (linkEquivalence grid link).2))
        (axisOf (linkEquivalence grid link).1) =
      ok (some (wordOfFin grid.faces (tail grid admitted link))) ∧
    Layout3.face_index grid
        (wordOfFin grid.cells (FaceTable.head grid admitted (linkEquivalence grid link).2))
        (axisOf (linkEquivalence grid link).1) =
      ok (some (wordOfFin grid.faces (head grid admitted link))) := by
  constructor
  · simpa only [FaceTable.tail, FaceTable.axis, tail, FaceTable.decode_encode] using
      FaceTable.face_index_source grid admitted (tail grid admitted link)
  · simpa only [FaceTable.tail, FaceTable.axis, head, FaceTable.decode_encode] using
      FaceTable.face_index_source grid admitted (head grid admitted link)

theorem wall_dissipation_zero (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    (model grid admitted rate).wallDissipation u = 0 := by
  simp [Semantics.ChannelViscosity.Model.wallDissipation]

theorem dissipation_nonnegative (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    0 ≤ (model grid admitted rate).dissipation u :=
  (model grid admitted rate).dissipation_nonnegative u

theorem dissipation_components (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    (model grid admitted rate).dissipation u =
      ∑ component : Fin 3, ∑ face : Faces grid,
        (rate (FaceTable.axis grid admitted face) : ℝ) *
          (u (FaceTable.encode grid admitted (component, FaceTable.head grid admitted face)) -
            u (FaceTable.encode grid admitted (component, FaceTable.tail grid admitted face))) ^ 2 := by
  rw [Semantics.ChannelViscosity.Model.dissipation, wall_dissipation_zero, add_zero]
  change (∑ link : Links grid, _) = _
  simp only [model]
  rw [Fintype.sum_equiv (linkEquivalence grid)
    (fun link => (rate (direction grid admitted link) : ℝ) *
      (u (head grid admitted link) - u (tail grid admitted link)) ^ 2)
    (fun entry => (rate (FaceTable.axis grid admitted entry.2) : ℝ) *
      (u (FaceTable.encode grid admitted (entry.1, FaceTable.head grid admitted entry.2)) -
        u (FaceTable.encode grid admitted (entry.1, FaceTable.tail grid admitted entry.2))) ^ 2)
    (by intro link; rfl)]
  exact Fintype.sum_prod_type _

theorem work (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    ∑ i, u i * (model grid admitted rate).rhs u i =
      -(model grid admitted rate).dissipation u :=
  (model grid admitted rate).work u

theorem momentum_total (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    ∑ i, (model grid admitted rate).rhs u i = 0 := by
  simpa using (model grid admitted rate).momentum u

/-- Viscosity preserves each component's mean separately. -/
theorem momentum_component (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Fin 3) :
    (∑ node, if (FaceTable.decode grid admitted node).1 = component then
        (model grid admitted rate).rhs u node else 0) = 0 := by
  let indicator : Faces grid → ℝ := fun node =>
    if (FaceTable.decode grid admitted node).1 = component then 1 else 0
  have edge_zero : ∀ link, indicator (head grid admitted link) -
      indicator (tail grid admitted link) = 0 := by
    intro link
    simp only [indicator, (endpoint_components grid admitted link).1,
      (endpoint_components grid admitted link).2, sub_self]
  have balance := Semantics.TransientStokes.viscous_pairing
    (model grid admitted rate) indicator u
  have zero : Semantics.TransientStokes.dot indicator
      ((model grid admitted rate).rhs u) = 0 := by
    simpa only [model, edge_zero, mul_zero, zero_mul, sum_const_zero, neg_zero,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero] using balance
  simpa only [Semantics.TransientStokes.dot, indicator, ite_mul, one_mul, zero_mul] using zero

theorem helmholtz_injective (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (alpha : ℝ) (positive : 0 < alpha) :
    Function.Injective (Semantics.TransientStokes.helmholtz (model grid admitted rate) alpha) :=
  Semantics.TransientStokes.helmholtz_injective (model grid admitted rate) alpha positive

end
end Navier.Grid3.Viscosity

/-- info: 'Navier.Grid3.Viscosity.endpoint_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.endpoint_components

/-- info: 'Navier.Grid3.Viscosity.head_ne_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.head_ne_tail

/-- info: 'Navier.Grid3.Viscosity.endpoint_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.endpoint_source

/-- info: 'Navier.Grid3.Viscosity.wall_dissipation_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.wall_dissipation_zero

/-- info: 'Navier.Grid3.Viscosity.dissipation_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.dissipation_nonnegative

/-- info: 'Navier.Grid3.Viscosity.dissipation_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.dissipation_components

/-- info: 'Navier.Grid3.Viscosity.work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.work

/-- info: 'Navier.Grid3.Viscosity.momentum_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.momentum_total

/-- info: 'Navier.Grid3.Viscosity.momentum_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.momentum_component

/-- info: 'Navier.Grid3.Viscosity.helmholtz_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Viscosity.helmholtz_injective
