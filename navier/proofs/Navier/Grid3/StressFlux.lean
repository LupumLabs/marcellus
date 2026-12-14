import Navier.Grid3.PeriodicCurlHodge

/-!
Located exact-real stress on the existing source-backed periodic `Layout3`.
The fields use its actual finite face order and its proved neighbor translations.
Inverse spacings and stored viscous rates remain independent inputs. Neither
binary64 stress evaluation nor a newly extracted stress-provider call is asserted.
-/

namespace Navier.Grid3.StressFlux

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3 NavierGrid3Source.cartesian.grid3.layout
open FaceTable MomentumTransport PeriodicCurlHodge
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

variable (grid : Layout3) (admitted : AdmittedIntegerLayout grid)

/-- The unscaled centered second difference on the actual periodic cell table. -/
def centeredJump (direction : Fin 3) (f : Cells grid → ℝ) (cell : Cells grid) : ℝ :=
  f (shift grid admitted direction true cell) - 2 * f cell +
    f (shift grid admitted direction false cell)

/-- Signed discrepancy of independently supplied stored coefficients. -/
def coefficient (s rate : Axis3 → ℝ≥0) (nu : ℝ) (direction : Fin 3) : ℝ :=
  nu * (s (axisOf direction) : ℝ) * (s (axisOf direction) : ℝ) -
    (rate (axisOf direction) : ℝ)

/-- Cell normal strain; the corresponding velocity lives on a positive face. -/
def normalStrain (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (component : Fin 3) : Cells grid → ℝ :=
  backward grid admitted s component (faceValue grid admitted u component)

/-- Positive pair-edge strain. Both incident faces share this one value. -/
def shearStrain (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ)
    (first second : Fin 3) (cell : Cells grid) : ℝ :=
  forward grid admitted s second (faceValue grid admitted u first) cell +
    forward grid admitted s first (faceValue grid admitted u second) cell

def normal (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) : ℝ :=
  2 * nu * normalStrain grid admitted s u component cell - p cell

def shear (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (first second : Fin 3) (cell : Cells grid) : ℝ :=
  nu * shearStrain grid admitted s u first second cell

theorem shear_symmetric (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (first second : Fin 3) (cell : Cells grid) :
    shear grid admitted s nu u first second cell =
      shear grid admitted s nu u second first cell := by
  unfold shear shearStrain
  ring

/-- A normal forward difference and the two transverse backward differences. -/
def forceComponent (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) : ℝ :=
  ∑ direction : Fin 3, if direction = component then
    forward grid admitted s component (normal grid admitted s nu u p component) cell
  else backward grid admitted s direction (shear grid admitted s nu u component direction) cell

def force (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (face : Faces grid) : ℝ :=
  forceComponent grid admitted s nu u p (decode grid admitted face).1
    (decode grid admitted face).2

@[simp] theorem force_encode (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    force grid admitted s nu u p (FaceTable.encode grid admitted (component, cell)) =
      forceComponent grid admitted s nu u p component cell := by
  simp only [force, decode_encode]

def correctionComponent (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) : ℝ :=
  ∑ direction : Fin 3, coefficient s rate nu direction *
    centeredJump grid admitted direction (faceValue grid admitted u component) cell

def correction (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (face : Faces grid) : ℝ :=
  correctionComponent grid admitted s rate nu u (decode grid admitted face).1
    (decode grid admitted face).2

@[simp] theorem correction_encode (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (component : Fin 3) (cell : Cells grid) :
    correction grid admitted s rate nu u (FaceTable.encode grid admitted (component, cell)) =
      correctionComponent grid admitted s rate nu u component cell := by
  simp only [correction, decode_encode]

theorem centered_difference (s : Axis3 → ℝ≥0) (direction : Fin 3)
    (f : Cells grid → ℝ) (cell : Cells grid) :
    backward grid admitted s direction (forward grid admitted s direction f) cell =
      (s (axisOf direction) : ℝ) ^ 2 * centeredJump grid admitted direction f cell := by
  simp only [backward, forward, centeredJump, shift_forward_backward]
  ring

theorem forward_sum (s : Axis3 → ℝ≥0) (direction : Fin 3)
    (f : Fin 3 → Cells grid → ℝ) (cell : Cells grid) :
    forward grid admitted s direction (fun cell => ∑ index : Fin 3, f index cell) cell =
      ∑ index : Fin 3, forward grid admitted s direction (f index) cell := by
  simp only [forward]
  rw [← sum_sub_distrib, mul_sum]

theorem divergence_strains (s : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    divergence grid admitted s u =
      fun cell => ∑ component : Fin 3, normalStrain grid admitted s u component cell := by
  funext cell
  rw [divergence_apply]
  rfl

private theorem forward_normal (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    forward grid admitted s component (normal grid admitted s nu u p component) cell =
      2 * nu * backward grid admitted s component
        (forward grid admitted s component (faceValue grid admitted u component)) cell -
      forward grid admitted s component p cell := by
  calc
    _ = 2 * nu * forward grid admitted s component
        (backward grid admitted s component (faceValue grid admitted u component)) cell -
        forward grid admitted s component p cell := by
      simp only [normal, normalStrain, forward]
      ring
    _ = _ := by rw [← mixed_commute grid admitted s component component]

private theorem backward_shear (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (component direction : Fin 3) (cell : Cells grid) :
    backward grid admitted s direction (shear grid admitted s nu u component direction) cell =
      nu * (backward grid admitted s direction
        (forward grid admitted s direction (faceValue grid admitted u component)) cell +
      forward grid admitted s component
        (backward grid admitted s direction (faceValue grid admitted u direction)) cell) := by
  calc
    _ = nu * (backward grid admitted s direction
        (forward grid admitted s direction (faceValue grid admitted u component)) cell +
      backward grid admitted s direction
        (forward grid admitted s component (faceValue grid admitted u direction)) cell) := by
      simp only [shear, shearStrain, backward]
      ring
    _ = _ := by
      rw [mixed_commute grid admitted s direction component (faceValue grid admitted u direction)]

private theorem force_direction (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component direction : Fin 3) (cell : Cells grid) :
    (if direction = component then
      forward grid admitted s component (normal grid admitted s nu u p component) cell
    else backward grid admitted s direction (shear grid admitted s nu u component direction) cell) =
      nu * backward grid admitted s direction
        (forward grid admitted s direction (faceValue grid admitted u component)) cell +
      nu * forward grid admitted s component
        (backward grid admitted s direction (faceValue grid admitted u direction)) cell -
      (if direction = component then forward grid admitted s component p cell else 0) := by
  by_cases same : direction = component
  · subst direction
    simp only [ite_true, forward_normal]
    rw [← mixed_commute grid admitted s component component]
    ring
  · simp only [if_neg same, backward_shear]
    ring

/-- Arbitrary fields retain the complete gradient of their discrete divergence. -/
theorem force_compatible_component (s : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    forceComponent grid admitted s nu u p component cell =
      nu * (∑ direction : Fin 3, backward grid admitted s direction
        (forward grid admitted s direction (faceValue grid admitted u component)) cell) +
      nu * forward grid admitted s component (divergence grid admitted s u) cell -
      forward grid admitted s component p cell := by
  calc
    _ = nu * (∑ direction : Fin 3, backward grid admitted s direction
        (forward grid admitted s direction (faceValue grid admitted u component)) cell) +
        nu * (∑ direction : Fin 3, forward grid admitted s component
          (backward grid admitted s direction (faceValue grid admitted u direction)) cell) -
        forward grid admitted s component p cell := by
      simp only [forceComponent, force_direction, sum_sub_distrib, sum_add_distrib,
        ← mul_sum, sum_ite_eq', mem_univ, ite_true]
    _ = _ := by
      rw [divergence_strains]
      unfold normalStrain
      rw [forward_sum]

/-- Physical stress and stored-rate solver force differ by grad-div and the
signed coefficient correction. No solenoidality or coefficient equality premise. -/
theorem force_closure_component (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    forceComponent grid admitted s nu u p component cell =
      ((Viscosity.model grid admitted rate).rhs u
        (FaceTable.encode grid admitted (component, cell)) -
      (FaceTable.model grid admitted s).gradient p
        (FaceTable.encode grid admitted (component, cell))) +
      nu * (FaceTable.model grid admitted s).gradient (divergence grid admitted s u)
        (FaceTable.encode grid admitted (component, cell)) +
      correctionComponent grid admitted s rate nu u component cell := by
  rw [force_compatible_component, Stencils.viscosity_rhs_encode,
    Stencils.gradient_encode, Stencils.gradient_encode]
  simp_rw [centered_difference]
  unfold correctionComponent coefficient centeredJump forward faceValue shift
  simp only [mul_sum]
  have centered :
      (∑ direction : Fin 3, (rate (axisOf direction) : ℝ) *
        (u (FaceTable.encode grid admitted (component,
          neighbor grid admitted (axisOf direction) true cell)) -
        u (FaceTable.encode grid admitted (component, cell)) +
        u (FaceTable.encode grid admitted (component,
          neighbor grid admitted (axisOf direction) false cell)) -
        u (FaceTable.encode grid admitted (component, cell)))) +
      (∑ direction : Fin 3, (nu * (s (axisOf direction) : ℝ) *
        (s (axisOf direction) : ℝ) - (rate (axisOf direction) : ℝ)) *
        (u (FaceTable.encode grid admitted (component,
          neighbor grid admitted (axisOf direction) true cell)) -
        2 * u (FaceTable.encode grid admitted (component, cell)) +
        u (FaceTable.encode grid admitted (component,
          neighbor grid admitted (axisOf direction) false cell)))) =
      ∑ direction : Fin 3, nu * ((s (axisOf direction) : ℝ) ^ 2 *
        (u (FaceTable.encode grid admitted (component,
          neighbor grid admitted (axisOf direction) true cell)) -
        2 * u (FaceTable.encode grid admitted (component, cell)) +
        u (FaceTable.encode grid admitted (component,
          neighbor grid admitted (axisOf direction) false cell)))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro direction _
    ring
  linarith

theorem force_closure (s rate : Axis3 → ℝ≥0) (nu : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (face : Faces grid) :
    force grid admitted s nu u p face =
      ((Viscosity.model grid admitted rate).rhs u face -
        (FaceTable.model grid admitted s).gradient p face) +
      nu * (FaceTable.model grid admitted s).gradient (divergence grid admitted s u) face +
      correction grid admitted s rate nu u face := by
  have identity := force_closure_component grid admitted s rate nu u p
    (decode grid admitted face).1 (decode grid admitted face).2
  have encoded : FaceTable.encode grid admitted
      ((decode grid admitted face).1, (decode grid admitted face).2) = face :=
    encode_decode grid admitted face
  rw [encoded] at identity
  exact identity

theorem normal_gauge (s : Axis3 → ℝ≥0) (nu value : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) (component : Fin 3) (cell : Cells grid) :
    normal grid admitted s nu u (fun cell => p cell + value) component cell =
      normal grid admitted s nu u p component cell - value := by
  unfold normal
  ring

/-- Constant pressure shifts change normal stress but leave periodic force fixed. -/
theorem force_gauge (s : Axis3 → ℝ≥0) (nu value : ℝ) (u : Faces grid → ℝ)
    (p : Cells grid → ℝ) :
    force grid admitted s nu u (fun cell => p cell + value) =
      force grid admitted s nu u p := by
  funext face
  simp only [force, force_compatible_component, forward]
  ring

end
end Navier.Grid3.StressFlux

/-- info: 'Navier.Grid3.StressFlux.force_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressFlux.force_closure

/-- info: 'Navier.Grid3.StressFlux.force_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Grid3.StressFlux.force_gauge
