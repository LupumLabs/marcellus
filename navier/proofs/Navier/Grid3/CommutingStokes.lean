import Navier.Grid3.Stencils
import Navier.Grid3.Translations
import Navier.Grid3.Stokes
import Navier.Semantics.PeriodicStokesResidual

/-!
Constant-coefficient periodic viscosity commutes with the source-backed discrete
divergence. This discharges the direct pressure-residual model's premise.
Coefficients remain exact inputs; native row evaluation is outside these claims.
-/

open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open Finset
open scoped NNReal

namespace Navier.Grid3.CommutingStokes

noncomputable section

open FaceTable

def translate (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (forward : Bool) (p : Cells grid → ℝ) : Cells grid → ℝ :=
  fun cell => p (neighbor grid admitted axis forward cell)

def velocityComponent (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (component : Fin 3) : Cells grid → ℝ :=
  fun cell => u (FaceTable.encode grid admitted (component, cell))

theorem scalarViscosity_translate (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (axis : Axis3) (forward : Bool) (p : Cells grid → ℝ) :
    Stencils.scalarViscosity grid admitted rate (translate grid admitted axis forward p) =
      translate grid admitted axis forward (Stencils.scalarViscosity grid admitted rate p) := by
  funext cell
  simp only [Stencils.scalarViscosity_apply, translate]
  apply sum_congr rfl
  intro direction _
  rw [Translations.neighbor_commute grid admitted axis forward (axisOf direction) true cell,
    Translations.neighbor_commute grid admitted axis forward (axisOf direction) false cell]

theorem divergence_components (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    (FaceTable.model grid admitted c).divergence u =
      ∑ component : Fin 3, (c (axisOf component) : ℝ) •
        (velocityComponent grid admitted u component -
          translate grid admitted (axisOf component) false
            (velocityComponent grid admitted u component)) := by
  funext cell
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    velocityComponent, translate]
  exact Stencils.divergence_stencil grid admitted c u cell

theorem divergence_viscosity_commute (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    (FaceTable.model grid admitted c).divergence ((Viscosity.model grid admitted rate).generator u) =
      Stencils.scalarViscosity grid admitted rate ((FaceTable.model grid admitted c).divergence u) := by
  have component_generator (component : Fin 3) :
      velocityComponent grid admitted ((Viscosity.model grid admitted rate).generator u) component =
        Stencils.scalarViscosity grid admitted rate (velocityComponent grid admitted u component) :=
    Stencils.viscosity_generator_component grid admitted rate u component
  rw [divergence_components, divergence_components, map_sum]
  apply sum_congr rfl
  intro component _
  rw [map_smul, map_sub, component_generator, scalarViscosity_translate]

theorem directPressureResidual_identity (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (k : ℝ) (old u force : Faces grid → ℝ) (q : Cells grid → ℝ) :
    Semantics.PeriodicStokesResidual.directPressureResidual (FaceTable.model grid admitted c)
        k old force q =
      Semantics.PeriodicStokesResidual.scalarHelmholtz (Stencils.scalarViscosity grid admitted rate)
          k ((FaceTable.model grid admitted c).divergence u) -
        (FaceTable.model grid admitted c).divergence
          (Semantics.PeriodicStokesResidual.scaledMomentum (Viscosity.model grid admitted rate)
            (FaceTable.model grid admitted c) k old u force q) :=
  Semantics.PeriodicStokesResidual.directPressureResidual_identity
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    (Stencils.scalarViscosity grid admitted rate) (divergence_viscosity_commute grid admitted c rate)
    k old u force q

theorem directPressureResidual_error (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (k : ℝ) (hk : k ≠ 0) (old force : Faces grid → ℝ)
    (exact : Stokes.Pair grid) (solved : Stokes.Solved grid admitted c rate k old force exact)
    (q : Cells grid → ℝ) :
    Semantics.PeriodicStokesResidual.directPressureResidual (FaceTable.model grid admitted c)
        k old force q =
      k • Semantics.PeriodicStokesResidual.laplacianMap (FaceTable.model grid admitted c)
        (q - exact.2) :=
  Semantics.PeriodicStokesResidual.directPressureResidual_error
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    (Stencils.scalarViscosity grid admitted rate) (divergence_viscosity_commute grid admitted c rate)
    k hk old exact.1 force q exact.2 solved.1 solved.2.1

/-- With the declared gauge, zero direct residual identifies the unique endpoint pressure. -/
theorem directPressureResidual_zero_iff_pressure_exact
    (grid : Layout3) (admitted : AdmittedIntegerLayout grid) (c rate : Axis3 → ℝ≥0)
    (positive : PressureKernel.PositiveCoefficients c) (k : ℝ) (hk : k ≠ 0)
    (old force : Faces grid → ℝ) (exact : Stokes.Pair grid)
    (solved : Stokes.Solved grid admitted c rate k old force exact)
    (q : Cells grid → ℝ) (anchored : q (PressureKernel.cell0 grid admitted) = 0) :
    Semantics.PeriodicStokesResidual.directPressureResidual (FaceTable.model grid admitted c)
      k old force q = 0 ↔ q = exact.2 :=
  Semantics.PeriodicStokesResidual.directPressureResidual_zero_iff_pressure_exact
    (Viscosity.model grid admitted rate) (FaceTable.model grid admitted c)
    (PressureKernel.gradient_constants_only grid admitted c positive) (PressureKernel.cell0 grid admitted)
    (Stencils.scalarViscosity grid admitted rate) (divergence_viscosity_commute grid admitted c rate)
    k hk old exact.1 force q exact.2 solved.1 solved.2.1 anchored solved.2.2

end
end Navier.Grid3.CommutingStokes

/-- info: 'Navier.Grid3.CommutingStokes.scalarViscosity_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CommutingStokes.scalarViscosity_translate

/-- info: 'Navier.Grid3.CommutingStokes.divergence_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CommutingStokes.divergence_components

/-- info: 'Navier.Grid3.CommutingStokes.divergence_viscosity_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CommutingStokes.divergence_viscosity_commute

/-- info: 'Navier.Grid3.CommutingStokes.directPressureResidual_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CommutingStokes.directPressureResidual_identity

/-- info: 'Navier.Grid3.CommutingStokes.directPressureResidual_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CommutingStokes.directPressureResidual_error

/-- info: 'Navier.Grid3.CommutingStokes.directPressureResidual_zero_iff_pressure_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.CommutingStokes.directPressureResidual_zero_iff_pressure_exact
