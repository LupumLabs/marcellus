import Navier.Channel3.Certificate.Projection
import Navier.Channel3.CenteredRegressionEvaluation

/-! Positive viscosity from the actual source-selected compact generator. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.WallOperators

open FaceTable PressureCoordinates CenteredCoordinates CenteredSelectors
noncomputable section

def viscousMap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0) :
    (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) := -(Viscosity.model grid admitted rate).generator

theorem viscous_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) :
    viscousMap grid admitted rate u face = -Gather.gather grid admitted rate u face := by
  rw [Gather.gather_eq_scatter, Semantics.ChannelViscosity.Model.rhs_eq_generator]
  rfl

theorem viscous_rhs (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (face : Faces grid) :
    viscousMap grid admitted rate u face = -(Viscosity.model grid admitted rate).rhs u face := by
  rw [Semantics.ChannelViscosity.Model.rhs_eq_generator]
  rfl

theorem viscous_symmetric (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u v : Faces grid → ℝ) :
    pair grid u (viscousMap grid admitted rate v) = pair grid (viscousMap grid admitted rate u) v := by
  have symmetry := Semantics.TransientStokes.metric_symm (Viscosity.model grid admitted rate) 0 u v
  rw [Projection.pair_comm grid (viscousMap grid admitted rate u) v]
  simpa only [Semantics.TransientStokes.metric, Semantics.TransientStokes.dot,
    Semantics.TransientStokes.helmholtz_apply, zero_mul, zero_sub, pair, viscous_rhs] using symmetry

theorem viscous_energy (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    pair grid u (viscousMap grid admitted rate u) = (Viscosity.model grid admitted rate).dissipation u := by
  have energy := Semantics.TransientStokes.metric_self (Viscosity.model grid admitted rate) 0 u
  simpa only [Semantics.TransientStokes.metric, Semantics.TransientStokes.dot,
    Semantics.TransientStokes.helmholtz_apply, zero_mul, zero_sub, zero_add, pair, viscous_rhs] using energy

def verticalRate (rate : Axis3 → ℝ≥0) : Axis3 → ℝ≥0 | .X => 0 | .Y => rate .Y | .Z => 0
def horizontalRate (rate : Axis3 → ℝ≥0) : Axis3 → ℝ≥0 | .X => rate .X | .Y => 0 | .Z => rate .Z

def liftRaw (grid : ChannelLayout3) (u : Nat → ℝ) : Faces grid → ℝ := fun face => u face.val

def extend (grid : ChannelLayout3) (u : Faces grid → ℝ) (index : Nat) : ℝ :=
  if h : index < grid.faces.val then u ⟨index, h⟩ else 0

@[simp] theorem extend_face (grid : ChannelLayout3) (u : Faces grid → ℝ) (face : Faces grid) :
    extend grid u face.val = u face := by simp only [extend, face.isLt, ↓reduceDIte]

theorem lift_extend (grid : ChannelLayout3) (u : Faces grid → ℝ) : liftRaw grid (extend grid u) = u := by
  funext face
  exact extend_face grid u face

def realJump (u : Nat → ℝ) (forward : Bool) : Datum → ℝ
  | .interior minus plus _ _ => if forward then u plus - u minus else u minus - u plus
  | _ => 0

theorem forward_jump (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Nat → ℝ) (face : Faces grid) (direction : Axis3) :
    Gather.jump grid (liftRaw grid u) face (Viscosity.neighbor grid admitted face direction) =
      realJump u true (description grid face.val direction true) := by
  rw [← selected_description grid admitted face direction true]
  cases chosen : selected grid admitted face direction true with
  | interior minus plus first second =>
    have position := selected_position grid admitted face minus plus first second direction true chosen
    simp only [↓reduceIte] at position
    have meaning := selected_interior_meaning grid admitted face minus plus first second direction true chosen
    have next := Gather.forward_eq_of_source grid admitted minus plus direction meaning.positive_neighbor
    rw [position, next]
    rfl
  | normalCut tag stored =>
    cases next : Viscosity.neighbor grid admitted face direction with
    | none => simp only [Gather.jump, realJump, datum]
    | some target =>
      have called := Viscosity.neighbor_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction true called
      rw [chosen] at impossible
      cases impossible
  | closedWall tag =>
    cases next : Viscosity.neighbor grid admitted face direction with
    | none => simp only [Gather.jump, realJump, datum]
    | some target =>
      have called := Viscosity.neighbor_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction true called
      rw [chosen] at impossible
      cases impossible

theorem backward_jump (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Nat → ℝ) (face : Faces grid) (direction : Axis3) :
    Gather.jump grid (liftRaw grid u) face (Gather.backward grid admitted face direction) =
      realJump u false (description grid face.val direction false) := by
  rw [← selected_description grid admitted face direction false]
  cases chosen : selected grid admitted face direction false with
  | interior minus plus first second =>
    have position := selected_position grid admitted face minus plus first second direction false chosen
    simp only [Bool.false_eq_true, ↓reduceIte] at position
    have meaning := selected_interior_meaning grid admitted face minus plus first second direction false chosen
    have called : ChannelLayout3.component_neighbor grid (wordOfFin grid.faces face) direction false =
        ok (some (wordOfFin grid.faces minus)) := by simpa only [Bool.false_eq_true, ↓reduceIte] using meaning.input_neighbor
    have next := Gather.backward_eq_of_source grid admitted face minus direction called
    rw [next, position]
    rfl
  | normalCut tag stored =>
    cases next : Gather.backward grid admitted face direction with
    | none => simp only [Gather.jump, realJump, datum]
    | some target =>
      have called := Gather.backward_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction false called
      rw [chosen] at impossible
      cases impossible
  | closedWall tag =>
    cases next : Gather.backward grid admitted face direction with
    | none => simp only [Gather.jump, realJump, datum]
    | some target =>
      have called := Gather.backward_source grid admitted face direction
      rw [next, Option.map_some] at called
      obtain ⟨first, second, impossible⟩ := selected_of_neighbor grid admitted face target direction false called
      rw [chosen] at impossible
      cases impossible

def wallFactor (grid : ChannelLayout3) (face : Nat) (lower : Bool) : ℝ :=
  if terminal grid (componentAt grid face) .Y (!lower) (CenteredIncidence.pointAt grid (tailAt grid face)) then
    if isNormal (componentAt grid face) then 1 else 2
  else 0

theorem wall_factor_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (face : Faces grid) (lower : Bool) :
    (Viscosity.wallRate grid admitted rate face lower : ℝ) = wallFactor grid face.val lower * (rate .Y : ℝ) := by
  simp only [Viscosity.wallRate, Viscosity.wallOption_description, wallFactor, terminal,
    CenteredIncidence.pointAt, isNormal, true_and, NNReal.coe_mul]
  cases lower <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  all_goals split_ifs <;> norm_num [Viscosity.wallMultiplier]

def rawPositive (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) (u : Nat → ℝ) (face : Nat) : ℝ :=
  -(∑ direction : Fin 3, (rate (SourceBridge.axisOf direction) : ℝ) *
    (realJump u true (description grid face (SourceBridge.axisOf direction) true) +
      realJump u false (description grid face (SourceBridge.axisOf direction) false))) +
    (wallFactor grid face true + wallFactor grid face false) * (rate .Y : ℝ) * u face

theorem raw_source (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Nat → ℝ) (face : Faces grid) :
    viscousMap grid admitted rate (liftRaw grid u) face = rawPositive grid rate u face.val := by
  rw [viscous_row]
  simp only [Gather.gather, forward_jump, backward_jump, wall_factor_source, liftRaw, rawPositive]
  ring

theorem viscous_split (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    viscousMap grid admitted rate u = viscousMap grid admitted (horizontalRate rate) u + viscousMap grid admitted (verticalRate rate) u := by
  rw [← lift_extend grid u]
  funext face
  simp only [Pi.add_apply, raw_source, rawPositive, Fin.sum_univ_three, SourceBridge.axisOf_number,
    Fin.val_zero, Fin.val_one, horizontalRate, verticalRate, NNReal.coe_zero, zero_mul, zero_add, add_zero]
  ring

abbrev ComponentProduct (grid : ChannelLayout3) (component : Axis3) :=
  Fin (nx grid) × (Fin (rowCount grid component) × Fin (nz grid))

def componentFace (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) : ComponentProduct grid component → Faces grid :=
  match component with
  | .X => fun p => faceX grid admitted (flatten grid admitted p)
  | .Y => normalFace grid admitted
  | .Z => fun p => faceZ grid admitted (flatten grid admitted p)

def point (grid : ChannelLayout3) (component : Axis3) (p : ComponentProduct grid component) : CenteredIncidence.Point :=
  ⟨p.1.val, p.2.1.val, p.2.2.val⟩

theorem component_face_axis (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) (p : ComponentProduct grid component) :
    axis grid admitted (componentFace grid admitted component p) = component := by
  cases component with
  | X => exact (faceX_axis_tail grid admitted _).1
  | Y => exact (normal_axis_tail grid admitted _).1
  | Z => exact (faceZ_axis_tail grid admitted _).1

theorem component_face_point (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) (p : ComponentProduct grid component) :
    CenteredIncidence.pointAt grid (tail grid admitted (componentFace grid admitted component p)).val = point grid component p := by
  cases component with
  | X => rw [show componentFace grid admitted .X p = faceX grid admitted (flatten grid admitted p) from rfl,
      (faceX_axis_tail grid admitted _).2]; exact flatten_point grid admitted p
  | Y => rw [show componentFace grid admitted .Y p = normalFace grid admitted p from rfl,
      (normal_axis_tail grid admitted _).2]; exact flatten_point grid admitted _
  | Z => rw [show componentFace grid admitted .Z p = faceZ grid admitted (flatten grid admitted p) from rfl,
      (faceZ_axis_tail grid admitted _).2]; exact flatten_point grid admitted p

@[simp] theorem component_face_val (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) (p : ComponentProduct grid component) :
    (componentFace grid admitted component p).val = pack grid component (point grid component p) := by
  cases component with
  | X => rfl
  | Y =>
    change grid.cells.val + (p.1.val + nx grid * (p.2.1.val + (ny grid - 1) * p.2.2.val)) =
      grid.cells.val + p.1.val + nx grid * (p.2.1.val + (ny grid - 1) * p.2.2.val)
    omega
  | Z => rfl

theorem description_at (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component direction : Axis3) (p : ComponentProduct grid component) (forward : Bool) :
    description grid (componentFace grid admitted component p).val direction forward =
      if terminal grid component direction forward (point grid component p) then
        if isNormal component then .normalCut forward (componentFace grid admitted component p).val else .closedWall forward
      else
        let minus := if forward then point grid component p else retreat grid direction (point grid component p)
        let plus := if forward then CenteredIncidence.advance grid direction (point grid component p) else point grid component p
        .interior (pack grid component minus) (pack grid component plus)
          (pack grid direction minus) (pack grid direction (CenteredIncidence.advance grid component minus)) := by
  have block := block_description grid admitted (componentFace grid admitted component p)
  unfold description
  rw [← block.1, ← block.2, component_face_axis, component_face_point]

def before {n : Nat} (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : 0 < i.val then q ⟨i.val - 1, by omega⟩ else 0

def after {n : Nat} (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then q ⟨i.val + 1, h⟩ else 0

def lineSecond {n : Nat} (tangent : Bool) (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * q i - before q i - after q i +
    (if tangent ∧ i.val = 0 then q i else 0) + (if tangent ∧ i.val + 1 = n then q i else 0)

def cycleSecond {n : Nat} (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * q i - q (finRotate n i) - q ((finRotate n).symm i)

def lineD (n : Nat) (v : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  (if h : i.val < n - 1 then v ⟨i.val, h⟩ else 0) -
    (if h : 0 < i.val then v ⟨i.val - 1, by have := i.isLt; omega⟩ else 0)

def lineG (n : Nat) (q : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  q ⟨j.val + 1, by have := j.isLt; omega⟩ - q ⟨j.val, by have := j.isLt; omega⟩

def wallRow (n : Nat) (q : Fin n → ℝ) (j : Fin n) : ℝ :=
  (if j.val = 0 then q j else 0) + (if j.val + 1 = n then q j else 0)

def faceRateMap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0) :
    (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) where
  toFun u face := (rate (axis grid admitted face) : ℝ) * u face
  map_add' u v := by
    funext face
    change (rate (axis grid admitted face) : ℝ) * (u face + v face) =
      (rate (axis grid admitted face) : ℝ) * u face + (rate (axis grid admitted face) : ℝ) * v face
    ring
  map_smul' t u := by
    funext face
    change (rate (axis grid admitted face) : ℝ) * (t * u face) = t * ((rate (axis grid admitted face) : ℝ) * u face)
    ring

def unit : Axis3 → ℝ≥0 := fun _ => 1

def pressureRateMap (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (rate : Axis3 → ℝ≥0) :
    (Cells grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) :=
  -(PressureGraph.divergenceMap grid admitted unit).comp
    ((faceRateMap grid admitted rate).comp (PressureGraph.gradientMap grid admitted unit))

def horizontalMask (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) :
    (Faces grid → ℝ) →ₗ[ℝ] (Faces grid → ℝ) where
  toFun u face := if isNormal (axis grid admitted face) then 0 else u face
  map_add' u v := by
    funext face
    change (if isNormal (axis grid admitted face) then 0 else u face + v face) =
      (if isNormal (axis grid admitted face) then 0 else u face) + (if isNormal (axis grid admitted face) then 0 else v face)
    split_ifs <;> ring
  map_smul' t u := by
    funext face
    change (if isNormal (axis grid admitted face) then 0 else t * u face) =
      t * (if isNormal (axis grid admitted face) then 0 else u face)
    split_ifs <;> ring

def horizontalD (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) :
    (Faces grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) :=
  (PressureGraph.divergenceMap grid admitted c).comp (horizontalMask grid admitted)

def wallSelector (grid : ChannelLayout3) : (Cells grid → ℝ) →ₗ[ℝ] (Cells grid → ℝ) where
  toFun q cell := (if cell.val / nx grid % ny grid = 0 then q cell else 0) +
    (if cell.val / nx grid % ny grid + 1 = ny grid then q cell else 0)
  map_add' q r := by
    funext cell
    change ((if cell.val / nx grid % ny grid = 0 then q cell + r cell else 0) +
      (if cell.val / nx grid % ny grid + 1 = ny grid then q cell + r cell else 0)) =
      ((if cell.val / nx grid % ny grid = 0 then q cell else 0) +
        (if cell.val / nx grid % ny grid + 1 = ny grid then q cell else 0)) +
      ((if cell.val / nx grid % ny grid = 0 then r cell else 0) +
        (if cell.val / nx grid % ny grid + 1 = ny grid then r cell else 0))
    split_ifs <;> ring

  map_smul' t q := by
    funext cell
    change ((if cell.val / nx grid % ny grid = 0 then t * q cell else 0) +
      (if cell.val / nx grid % ny grid + 1 = ny grid then t * q cell else 0)) =
      t * ((if cell.val / nx grid % ny grid = 0 then q cell else 0) +
        (if cell.val / nx grid % ny grid + 1 = ny grid then q cell else 0))
    split_ifs <;> ring


theorem rotate_symm_val {n : Nat} (i : Fin n) :
    ((finRotate n).symm i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  have forward := congrArg Fin.val ((finRotate n).apply_symm_apply i)
  rw [rotate_val] at forward
  simp only [periodicDigit, ↓reduceIte] at forward
  have bound := ((finRotate n).symm i).isLt
  have original := i.isLt
  split_ifs at forward <;> split_ifs <;> omega

def xLine (grid : ChannelLayout3) (component : Axis3) (u : Nat → ℝ)
    (p : ComponentProduct grid component) (x : Fin (nx grid)) : ℝ :=
  u (pack grid component ⟨x.val, p.2.1.val, p.2.2.val⟩)

def yLine (grid : ChannelLayout3) (component : Axis3) (u : Nat → ℝ)
    (p : ComponentProduct grid component) (y : Fin (rowCount grid component)) : ℝ :=
  u (pack grid component ⟨p.1.val, y.val, p.2.2.val⟩)

def zLine (grid : ChannelLayout3) (component : Axis3) (u : Nat → ℝ)
    (p : ComponentProduct grid component) (z : Fin (nz grid)) : ℝ :=
  u (pack grid component ⟨p.1.val, p.2.1.val, z.val⟩)

theorem wall_factor_at (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (component : Axis3) (p : ComponentProduct grid component) (lower : Bool) :
    wallFactor grid (componentFace grid admitted component p).val lower =
      if (if lower then p.2.1.val = 0 else p.2.1.val + 1 = rowCount grid component) then
        (if isNormal component then 1 else 2) else 0 := by
  have block := block_description grid admitted (componentFace grid admitted component p)
  unfold wallFactor
  rw [← block.1, ← block.2, component_face_axis, component_face_point]
  cases lower <;> simp only [terminal, point, Bool.not_false, Bool.not_true, isNormal,
    ↓reduceIte, true_and, Bool.false_eq_true]

theorem raw_component (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Nat → ℝ) (component : Axis3) (p : ComponentProduct grid component) :
    rawPositive grid rate u (componentFace grid admitted component p).val =
      (rate .X : ℝ) * cycleSecond (xLine grid component u p) p.1 +
      (rate .Y : ℝ) * lineSecond (!isNormal component) (yLine grid component u p) p.2.1 +
      (rate .Z : ℝ) * cycleSecond (zLine grid component u p) p.2.2 := by
  unfold rawPositive
  simp only [Fin.sum_univ_three, SourceBridge.axisOf_number, Fin.val_zero, Fin.val_one]
  simp_rw [description_at, wall_factor_at]
  have bound := p.2.1.isLt
  have left : p.2.1.val = 0 ↔ ¬0 < p.2.1.val := by omega
  have right : p.2.1.val + 1 = rowCount grid component ↔ ¬p.2.1.val + 1 < rowCount grid component := by omega
  simp only [cycleSecond, xLine, zLine, rotate_val, rotate_symm_val,
    lineSecond, before, after, yLine, terminal, point, isNormal, Bool.false_eq_true,
    false_and, true_and, ↓reduceIte]
  by_cases back : 0 < p.2.1.val <;> by_cases front : p.2.1.val + 1 < rowCount grid component
  all_goals simp only [left, right, back, front, not_true_eq_false, not_false_eq_true, ↓reduceIte, ↓reduceDIte]
  all_goals cases component
  all_goals simp only [isNormal, rowCount, point, CenteredIncidence.advance, retreat, realJump,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, false_and, true_and, ↓reduceIte,
    component_face_val, periodicDigit]
  all_goals ring

def value (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (component : Axis3) (p : ComponentProduct grid component) : ℝ :=
  u (componentFace grid admitted component p)

theorem value_raw (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (component : Axis3) (p : ComponentProduct grid component) :
    extend grid u (pack grid component (point grid component p)) = value grid admitted u component p := by
  rw [← component_face_val]
  exact extend_face grid u _

theorem component_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3) (p : ComponentProduct grid component) :
    viscousMap grid admitted rate u (componentFace grid admitted component p) =
      (rate .X : ℝ) * cycleSecond (fun x => value grid admitted u component (x, p.2)) p.1 +
      (rate .Y : ℝ) * lineSecond (!isNormal component) (fun y => value grid admitted u component (p.1, y, p.2.2)) p.2.1 +
      (rate .Z : ℝ) * cycleSecond (fun z => value grid admitted u component (p.1, p.2.1, z)) p.2.2 := by
  have source := raw_source grid admitted rate (extend grid u) (componentFace grid admitted component p)
  rw [lift_extend, raw_component] at source
  have xline : xLine grid component (extend grid u) p = fun x => value grid admitted u component (x, p.2) :=
    funext (fun x => value_raw grid admitted u component (x, p.2))
  have yline : yLine grid component (extend grid u) p = fun y => value grid admitted u component (p.1, y, p.2.2) :=
    funext (fun y => value_raw grid admitted u component (p.1, y, p.2.2))
  have zline : zLine grid component (extend grid u) p = fun z => value grid admitted u component (p.1, p.2.1, z) :=
    funext (fun z => value_raw grid admitted u component (p.1, p.2.1, z))
  simpa only [xline, yline, zline] using source

def coordinateSum (grid : ChannelLayout3) (f : (component : Axis3) → ComponentProduct grid component → ℝ) : ℝ :=
  ∑ direction : Fin 3, ∑ x : Fin (nx grid), ∑ y : Fin (rowCount grid (SourceBridge.axisOf direction)),
    ∑ z : Fin (nz grid), f (SourceBridge.axisOf direction) (x, y, z)

theorem sum_components (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (f : Faces grid → ℝ) :
    (∑ face, f face) = coordinateSum grid (fun component p => f (componentFace grid admitted component p)) := by
  rw [face_sum grid admitted, cell_sum grid admitted, cell_sum grid admitted]
  simp only [coordinateSum, Fin.sum_univ_three]
  rfl

theorem vertical_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3) (p : ComponentProduct grid component) :
    viscousMap grid admitted (verticalRate rate) u (componentFace grid admitted component p) =
      (rate .Y : ℝ) * lineSecond (!isNormal component) (fun y => value grid admitted u component (p.1, y, p.2.2)) p.2.1 := by
  rw [component_row]
  simp only [verticalRate, NNReal.coe_zero, zero_mul, zero_add, add_zero]

theorem wall_contact (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (face : Faces grid) (lower : Bool) :
    ChannelLayout3.wall grid (wordOfFin grid.faces face) lower =
      Aeneas.Std.Result.ok (Viscosity.wallOption grid admitted face lower) ∧
    (Viscosity.wallRate grid admitted rate face lower : ℝ) =
      wallFactor grid face.val lower * (rate .Y : ℝ) :=
  ⟨Viscosity.wall_source grid admitted face lower, wall_factor_source grid admitted rate face lower⟩

end
end Navier.Channel3.Certificate.WallOperators
