import Navier.Channel3.Certificate.PressureFinite

/-! Closed rational wall rows on actual admitted source-codec fixtures. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.WallFinite

open FaceTable SourceRegressions CenteredRegressionEvaluation PressureEvaluation
open CenteredSelectors CenteredCoordinates CenteredIncidence
noncomputable section

def rate : Axis3 → ℝ≥0 | .X => 1 | .Y => 7 | .Z => 2
def qRate : Axis3 → ℚ | .X => 1 | .Y => 7 | .Z => 2
def qVertical : Axis3 → ℚ | .Y => 7 | _ => 0
def qUnit : Axis3 → ℚ := fun _ => 1

theorem rate_exact (direction : Axis3) : (rate direction : ℝ) = (qRate direction : ℝ) := by
  cases direction <;> norm_num [rate, qRate]

def qPositive (grid : ChannelLayout3) (r : Axis3 → ℚ) (u : Nat → ℚ) (face : Nat) : ℚ := -qViscous grid r u face

def qPressure (grid : ChannelLayout3) (r : Axis3 → ℚ) (q : Nat → ℚ) (cell : Nat) : ℚ :=
  -qDivergence grid qUnit (fun face => r (componentAt grid face) * qGradient grid qUnit q face) cell

def counter (face : Nat) : ℚ :=
  let cell := tailAt PressureFinite.grid face
  let x := cell % 3
  let y := cell / 3 % 2
  match componentAt PressureFinite.grid face with
  | .X => if x = 0 then if y = 0 then 3 else -3 else 0
  | .Y => if x = 0 then -2 else if x = 1 then 2 else 0
  | .Z => 0

def counterB (face : Nat) : ℚ :=
  let cell := tailAt PressureFinite.grid face
  let x := cell % 3
  let y := cell / 3 % 2
  match componentAt PressureFinite.grid face with
  | .X => (if x = 0 then 90 else -3) * (if y = 0 then 1 else -1)
  | .Y => if x = 0 then -34 else if x = 1 then 34 else 0
  | .Z => 0

def counterHorizontal (face : Nat) : ℚ :=
  match componentAt PressureFinite.grid face with | .Y => 0 | _ => counter face

theorem counter_rows :
    (∀ face : Faces PressureFinite.grid, qPositive PressureFinite.grid qRate counter face.val = counterB face.val) ∧
    (∀ cell : Cells PressureFinite.grid, qDivergence PressureFinite.grid coefficients counter cell.val = 0) := by
  decide +kernel

theorem counter_numbers :
    qDivergence PressureFinite.grid coefficients counterB 0 = 84 ∧
    qDivergence PressureFinite.grid coefficients counterHorizontal 0 = 6 ∧
    qFaceSquared PressureFinite.grid counter = 78 ∧
    qWork PressureFinite.grid counter counterB = 2028 ∧
    qFaceSquared PressureFinite.grid counterB = 55644 := by
  decide +kernel

def normalOne (grid : ChannelLayout3) (face : Nat) : ℚ :=
  match componentAt grid face with | .Y => 1 | _ => 0

def normalB (grid : ChannelLayout3) (face : Nat) : ℚ := 14 * normalOne grid face
def normalD (grid : ChannelLayout3) (cell : Nat) : ℚ := if cell / nx grid % ny grid = 0 then 3 else -3

theorem thin_two_rows :
    (∀ face : Faces thinTwo, qPositive thinTwo qVertical (normalOne thinTwo) face.val = normalB thinTwo face.val) ∧
    (∀ cell : Cells thinTwo, qDivergence thinTwo coefficients (normalOne thinTwo) cell.val = normalD thinTwo cell.val) ∧
    qDivergence thinTwo coefficients (normalB thinTwo) 0 = 42 ∧
    qDivergence thinTwo coefficients (normalB thinTwo) 3 = -42 ∧
    qPressure thinTwo qRate (normalD thinTwo) 0 = 42 ∧
    qPressure thinTwo (fun direction => qRate direction ^ 2) (normalD thinTwo) 0 = 294 := by
  decide +kernel

def firstRow (grid : ChannelLayout3) (face : Nat) : ℚ :=
  match componentAt grid face with
  | .X => if tailAt grid face / nx grid % ny grid = 0 then 1 else 0
  | _ => 0

theorem thin_two_blocks :
    qPositive thinTwo qVertical (firstRow thinTwo) 0 = 21 ∧
    qPositive thinTwo qVertical (firstRow thinTwo) 3 = -7 ∧
    wallNumber thinTwo thinTwo.cells.val true = 1 ∧
    wallNumber thinTwo thinTwo.cells.val false = 1 ∧
    wallNumber thinTwo 0 true = 2 ∧ wallNumber thinTwo 3 false = 2 := by
  decide +kernel

def thinField (face : Nat) : ℚ :=
  match componentAt thinOne face with | .X => ((tailAt thinOne face % nx thinOne : Nat) : ℚ) | _ => 0

def thinB (face : Nat) : ℚ :=
  match componentAt thinOne face with
  | .X =>
      let x := tailAt thinOne face % nx thinOne
      if x = 0 then -3 else if x = 1 then 28 else 59
  | _ => 0

def thinD (cell : Nat) : ℚ := if cell % nx thinOne = 0 then -4 else 2

theorem thin_one_rows :
    (∀ face : Faces thinOne, qPositive thinOne qRate thinField face.val = thinB face.val) ∧
    (∀ cell : Cells thinOne, qDivergence thinOne coefficients thinField cell.val = thinD cell.val) ∧
    qDivergence thinOne coefficients thinB 0 = -124 ∧
    qPressure thinOne qRate thinD 0 = -12 ∧
    wallNumber thinOne 0 true = 2 ∧ wallNumber thinOne 0 false = 2 ∧
    thinOne.normal_faces.val = 0 := by
  decide +kernel

def uniformX (grid : ChannelLayout3) (face : Nat) : ℚ := match componentAt grid face with | .X => 1 | _ => 0
def zeroY : Axis3 → ℚ | .X => 1 | .Y => 0 | .Z => 2

theorem zero_rate_rows :
    (∀ face : Faces noncubicLayout, qPositive noncubicLayout zeroY (uniformX noncubicLayout) face.val = 0) ∧
    qFaceSquared noncubicLayout (uniformX noncubicLayout) = 60 ∧
    (∀ face : Faces thinOne, qPositive thinOne qVertical (uniformX thinOne) face.val = 28 * uniformX thinOne face.val) := by
  decide +kernel

def quadratic (face : Nat) : ℚ := ((face : ℚ) + 1) ^ 2

def manualRow (grid : ChannelLayout3) (r : Axis3 → ℚ) (u : Nat → ℚ) (face : Nat) : ℚ :=
  let component := componentAt grid face
  let point := pointAt grid (tailAt grid face)
  let rows := if isNormal component then ny grid - 1 else ny grid
  let offset := match component with | .X => 0 | .Y => grid.cells.val | .Z => grid.cells.val + grid.normal_faces.val
  let sample := fun x y z => u (offset + x + nx grid * (y + rows * z))
  let left := if point.x = 0 then nx grid - 1 else point.x - 1
  let right := if point.x + 1 < nx grid then point.x + 1 else 0
  let back := if point.z = 0 then nz grid - 1 else point.z - 1
  let front := if point.z + 1 < nz grid then point.z + 1 else 0
  r .X * (2 * u face - sample left point.y point.z - sample right point.y point.z) +
    r .Y * (2 * u face - (if point.y = 0 then 0 else sample point.x (point.y - 1) point.z) -
      (if point.y + 1 < rows then sample point.x (point.y + 1) point.z else 0) +
      (if !isNormal component && point.y = 0 then u face else 0) +
      (if !isNormal component && point.y + 1 = rows then u face else 0)) +
    r .Z * (2 * u face - sample point.x point.y back - sample point.x point.y front)

theorem complete_rows :
    (∀ face : Faces noncubicLayout, qPositive noncubicLayout qRate quadratic face.val =
      manualRow noncubicLayout qRate quadratic face.val) ∧
    (∀ face : Faces thinOne, qPositive thinOne qRate quadratic face.val = manualRow thinOne qRate quadratic face.val) ∧
    (∀ face : Faces thinTwo, qPositive thinTwo qRate quadratic face.val = manualRow thinTwo qRate quadratic face.val) := by
  decide +kernel

def alternating (grid : ChannelLayout3) (face : Nat) : ℚ :=
  match componentAt grid face with
  | .X => if tailAt grid face / nx grid % ny grid = 0 then 1 else -1
  | _ => 0

theorem centered_numbers :
    (∀ face : Faces thinTwo, qPositive thinTwo qVertical (alternating thinTwo) face.val = 28 * alternating thinTwo face.val) ∧
    qFaceSquared thinTwo (alternating thinTwo) = 30 ∧
    qFaceSquared thinTwo (fun face => (28 - 35 / 2) * alternating thinTwo face) = 6615 / 2 ∧
    (6615 / 2 : ℚ) = (21 / 2) ^ 2 * 30 := by
  decide +kernel
def origin (component : Fin 3) : Faces noncubicLayout :=
  ⟨match component.val with | 0 => 3 | 1 => 63 | _ => 108, by fin_cases component <;> decide⟩

def forwardNumber (component direction : Fin 3) : ℚ :=
  match component.val, direction.val with
  | 0, 0 => 9 | 0, 1 => 33 | 0, _ => 240
  | 1, 0 => 129 | 1, 1 => 393 | 1, _ => 1233
  | _, 0 => 219 | _, 1 => 663 | _, _ => 2760

def backwardNumber (component direction : Fin 3) : ℚ :=
  match component.val, direction.val with
  | 0, 0 => 20 | 0, 1 => -15 | 0, _ => 2688
  | 1, 0 => 260 | 1, 1 => -375 | 1, _ => 5904
  | _, 0 => 440 | _, 1 => -645 | _, _ => 12768

theorem all_nine_numbers : ∀ component direction : Fin 3,
    jumpValue quadratic true (description noncubicLayout (origin component).val (SourceBridge.axisOf direction) true) =
      forwardNumber component direction ∧
    jumpValue quadratic false (description noncubicLayout (origin component).val (SourceBridge.axisOf direction) false) =
      backwardNumber component direction := by
  decide +kernel

theorem noncubic_numbers :
    qPositive noncubicLayout qRate quadratic 3 = -6011 ∧
    qPositive noncubicLayout qRate quadratic 63 = -14789 ∧
    qPositive noncubicLayout qRate quadratic 108 = -31841 ∧
    jumpValue quadratic true (description noncubicLayout 5 .X true) = -20 ∧
    jumpValue quadratic true (description noncubicLayout 99 .Z true) = -5904 ∧
    jumpValue quadratic true (description noncubicLayout 156 .Z true) = -12768 ∧
    wallNumber noncubicLayout 60 true = 1 ∧ wallNumber noncubicLayout 66 false = 1 ∧
    wallNumber noncubicLayout 60 false = 0 ∧ wallNumber noncubicLayout 66 true = 0 := by
  decide +kernel

end
end Navier.Channel3.Certificate.WallFinite
