import Navier.Grid3.PressureKernel
import Navier.Grid3.Viscosity
import Navier.Semantics.StokesWellPosed

/-!
Complete backward-Euler pairs for the source-backed periodic finite model.
The exact inverse spacings and viscous rates are independent inputs. Existence
and uniqueness do not certify a floating candidate, FFT, or installed step.
-/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open scoped NNReal

namespace Navier.Grid3.Stokes

noncomputable section

open FaceTable
open Semantics.TransientStokes

abbrev Pair (grid : Layout3) := (Faces grid → ℝ) × (Cells grid → ℝ)

/-- A complete pair satisfies every momentum row, every constraint, and its gauge. -/
def Solved (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (k : ℝ) (old force : Faces grid → ℝ) (pair : Pair grid) : Prop :=
  momentumResidual (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
      k old pair.1 force pair.2 = 0 ∧
    (FaceTable.model grid admitted c).divergence pair.1 = 0 ∧
    pair.2 (PressureKernel.cell0 grid admitted) = 0

/-- The old velocity need not already satisfy the discrete divergence constraint. -/
theorem backwardEuler_exists_unique (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (hk : 0 < k) (old force : Faces grid → ℝ) :
    ∃! pair : Pair grid, Solved grid admitted c rate k old force pair :=
  Semantics.StokesWellPosed.backwardEuler_exists_unique
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    (PressureKernel.gradient_constants_only grid admitted c positive)
    k hk (PressureKernel.cell0 grid admitted) old force

theorem backwardEuler_pair_unique (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (hk : 0 < k) (old force : Faces grid → ℝ) (left right : Pair grid)
    (left_solved : Solved grid admitted c rate k old force left)
    (right_solved : Solved grid admitted c rate k old force right) : left = right := by
  obtain ⟨pair, _, unique⟩ := backwardEuler_exists_unique grid admitted c rate positive k hk old force
  exact (unique left left_solved).trans (unique right right_solved).symm

theorem solved_energy_work (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (k : ℝ) (hk : k ≠ 0)
    (old force : Faces grid → ℝ) (pair : Pair grid)
    (solved : Solved grid admitted c rate k old force pair) :
    energy pair.1 - energy old + energy (pair.1 - old) +
        k * (Viscosity.model grid admitted rate).dissipation pair.1 =
      k * dot pair.1 force := by
  have balance := Semantics.TransientStokes.backwardEuler_energy
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    k hk old pair.1 force pair.2
  simpa only [solved.1, solved.2.1, dot, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero] using balance

theorem unforced_energy_decay (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (k : ℝ) (hk : 0 < k)
    (old : Faces grid → ℝ) (pair : Pair grid)
    (solved : Solved grid admitted c rate k old 0 pair) : energy pair.1 ≤ energy old :=
  Semantics.TransientStokes.backwardEuler_unforced_decay
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    k hk old pair.1 pair.2 solved.1 solved.2.1

/-- Actual successful construction supplies the topology used by well-posedness. -/
theorem constructor_to_step (shape : Triple) (shape_admitted : ShapeAdmitted shape)
    (c rate : Axis3 → ℝ≥0) (positive : PressureKernel.PositiveCoefficients c)
    (k : ℝ) (hk : 0 < k) :
    ∃ grid : Layout3, ∃ admitted : AdmittedIntegerLayout grid,
      Layout3.new shape = ok (some grid) ∧ grid.shape = shape ∧
      ∀ old force : Faces grid → ℝ,
        ∃! pair : Pair grid, Solved grid admitted c rate k old force pair := by
  obtain ⟨grid, called, shape_same, admitted⟩ := layout_new_spec shape shape_admitted
  exact ⟨grid, admitted, called, shape_same,
    backwardEuler_exists_unique grid admitted c rate positive k hk⟩

end
end Navier.Grid3.Stokes

/-- info: 'Navier.Grid3.Stokes.backwardEuler_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stokes.backwardEuler_exists_unique

/-- info: 'Navier.Grid3.Stokes.backwardEuler_pair_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stokes.backwardEuler_pair_unique

/-- info: 'Navier.Grid3.Stokes.solved_energy_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stokes.solved_energy_work

/-- info: 'Navier.Grid3.Stokes.unforced_energy_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stokes.unforced_energy_decay

/-- info: 'Navier.Grid3.Stokes.constructor_to_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.Stokes.constructor_to_step
