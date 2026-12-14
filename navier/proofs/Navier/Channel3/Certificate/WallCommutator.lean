import Navier.Channel3.Certificate.WallGap

/-! Wall defect of the actual compact-cell divergence and viscous operator. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.WallCommutator

open FaceTable PressureCoordinates PressureGraph WallOperators
open CenteredCoordinates CenteredDivergence
noncomputable section

def previousX (grid : ChannelLayout3) (p : Product grid) : Product grid := ((finRotate (nx grid)).symm p.1, p.2)
def previousZ (grid : ChannelLayout3) (p : Product grid) : Product grid := (p.1, p.2.1, (finRotate (nz grid)).symm p.2.2)

theorem cell_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (p : Product grid) :
    (flatten grid admitted p).val / nx grid % ny grid = p.2.1.val := by
  have point := congrArg CenteredIncidence.Point.y (flatten_point grid admitted p)
  exact point

theorem outgoingX (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) (p : Product grid) :
    outgoing grid admitted u (flatten grid admitted p) .X = value grid admitted u .X p := by
  have source := outgoing_at_face grid admitted u (faceX grid admitted (flatten grid admitted p))
  rw [(faceX_axis_tail grid admitted _).1, (faceX_axis_tail grid admitted _).2] at source
  exact source

theorem outgoingZ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) (p : Product grid) :
    outgoing grid admitted u (flatten grid admitted p) .Z = value grid admitted u .Z p := by
  have source := outgoing_at_face grid admitted u (faceZ grid admitted (flatten grid admitted p))
  rw [(faceZ_axis_tail grid admitted _).1, (faceZ_axis_tail grid admitted _).2] at source
  exact source

theorem incomingX (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) (p : Product grid) :
    incoming grid admitted u (flatten grid admitted p) .X = value grid admitted u .X (previousX grid p) := by
  have source := incoming_at_face grid admitted u (faceX grid admitted (flatten grid admitted (previousX grid p)))
  rw [(faceX_axis_tail grid admitted _).1, faceX_head] at source
  simpa only [previousX, nextX, Equiv.apply_symm_apply, value, componentFace, Prod.eta] using source

theorem incomingZ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) (p : Product grid) :
    incoming grid admitted u (flatten grid admitted p) .Z = value grid admitted u .Z (previousZ grid p) := by
  have source := incoming_at_face grid admitted u (faceZ grid admitted (flatten grid admitted (previousZ grid p)))
  rw [(faceZ_axis_tail grid admitted _).1, faceZ_head] at source
  simpa only [previousZ, nextZ, Equiv.apply_symm_apply, value, componentFace, Prod.eta] using source

theorem outgoingY (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) (p : Product grid) :
    outgoing grid admitted u (flatten grid admitted p) .Y =
      if h : p.2.1.val < ny grid - 1 then value grid admitted u .Y (p.1, ⟨p.2.1.val, h⟩, p.2.2) else 0 := by
  split_ifs with present
  · have source := outgoing_at_face grid admitted u (normalFace grid admitted (p.1, ⟨p.2.1.val, present⟩, p.2.2))
    rw [(normal_axis_tail grid admitted _).1, (normal_axis_tail grid admitted _).2] at source
    exact source
  · exact outgoing_top_zero grid admitted u _ (by rw [cell_row]; have := p.2.1.isLt; omega)

theorem incomingY (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) (p : Product grid) :
    incoming grid admitted u (flatten grid admitted p) .Y =
      if h : 0 < p.2.1.val then value grid admitted u .Y (p.1, ⟨p.2.1.val - 1, by change _ < ny grid - 1; have := p.2.1.isLt; omega⟩, p.2.2) else 0 := by
  split_ifs with present
  · let previous : Fin (ny grid - 1) := ⟨p.2.1.val - 1, by have := p.2.1.isLt; omega⟩
    have source := incoming_at_face grid admitted u (normalFace grid admitted (p.1, previous, p.2.2))
    rw [(normal_axis_tail grid admitted _).1, normal_head] at source
    have head : normalHead grid admitted (p.1, previous, p.2.2) = flatten grid admitted p := by
      apply congrArg (flatten grid admitted)
      apply Prod.ext
      · rfl
      apply Prod.ext
      · apply Fin.ext
        change p.2.1.val - 1 + 1 = p.2.1.val
        omega
      · rfl
    rw [head] at source
    exact source
  · exact incoming_bottom_zero grid admitted u _ (by rw [cell_row]; omega)

theorem divergence_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (p : Product grid) :
    divergenceMap grid admitted c u (flatten grid admitted p) =
      (c .X : ℝ) * (value grid admitted u .X p - value grid admitted u .X (previousX grid p)) +
      (c .Y : ℝ) * lineD (ny grid) (fun y => value grid admitted u .Y (p.1, y, p.2.2)) p.2.1 +
      (c .Z : ℝ) * (value grid admitted u .Z p - value grid admitted u .Z (previousZ grid p)) := by
  change (FaceTable.model grid admitted c).divergence u _ = _
  rw [primal_components]
  simp only [Fin.sum_univ_three]
  change (c .X : ℝ) * (outgoing grid admitted u _ .X - incoming grid admitted u _ .X) +
    (c .Y : ℝ) * (outgoing grid admitted u _ .Y - incoming grid admitted u _ .Y) +
    (c .Z : ℝ) * (outgoing grid admitted u _ .Z - incoming grid admitted u _ .Z) = _
  rw [outgoingX, incomingX, outgoingY, incomingY, outgoingZ, incomingZ]
  rfl

def pathSecond {n : Nat} (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * q i - q (PathPoincare.next i) - q (PathPoincare.previous i)

theorem path_from_incidence {n : Nat} (q : Fin n → ℝ) (i : Fin n) :
    -lineD n (lineG n q) i = pathSecond q i := by
  have front : (i.val < n - 1) = (i.val + 1 < n) := propext (by omega)
  simp only [lineD, lineG, pathSecond, PathPoincare.next, PathPoincare.previous]
  simp only [front]
  by_cases left : 0 < i.val
  · have recover : i.val - 1 + 1 = i.val := by omega
    by_cases right : i.val + 1 < n
    all_goals simp only [left, right, ↓reduceDIte, recover]
    all_goals ring
  · by_cases right : i.val + 1 < n
    all_goals simp only [left, right, ↓reduceDIte]
    all_goals ring

theorem tangent_from_path {n : Nat} (q : Fin n → ℝ) (i : Fin n) :
    lineSecond true q i = pathSecond q i + 2 * wallRow n q i := by
  have bound := i.isLt
  simp only [lineSecond, pathSecond, before, after, wallRow, PathPoincare.next, PathPoincare.previous,
    true_and]
  by_cases left : 0 < i.val <;> by_cases right : i.val + 1 < n
  all_goals have first : i.val = 0 ↔ ¬0 < i.val := by omega
  all_goals have last : i.val + 1 = n ↔ ¬i.val + 1 < n := by omega
  all_goals simp only [first, last, left, right, not_true_eq_false, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
  all_goals ring

theorem normal_from_incidence (n : Nat) (q : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    lineSecond false q j = -lineG n (lineD n q) j := by
  simp only [lineSecond, lineG, lineD, before, after, Bool.false_eq_true, false_and,
    ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
  simp only [j.isLt, ↓reduceDIte]
  ring

theorem lineD_add (n : Nat) (v w : Fin (n - 1) → ℝ) (i : Fin n) :
    lineD n (v + w) i = lineD n v i + lineD n w i := by
  simp only [lineD, Pi.add_apply]
  split_ifs <;> ring

theorem lineD_smul (n : Nat) (t : ℝ) (v : Fin (n - 1) → ℝ) (i : Fin n) :
    lineD n (t • v) i = t * lineD n v i := by
  simp only [lineD, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem value_rate (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (component : Axis3) (p : ComponentProduct grid component) :
    value grid admitted (faceRateMap grid admitted rate u) component p =
      (rate component : ℝ) * value grid admitted u component p := by
  simp only [value, faceRateMap, LinearMap.coe_mk, AddHom.coe_mk, component_face_axis]

theorem gradient_valueX (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : Product grid) :
    value grid admitted (gradientMap grid admitted c q) .X p =
      (c .X : ℝ) * (q (flatten grid admitted (nextX grid p)) - q (flatten grid admitted p)) :=
  PressureGap.gradientX grid admitted c q p

theorem gradient_valueZ (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : Product grid) :
    value grid admitted (gradientMap grid admitted c q) .Z p =
      (c .Z : ℝ) * (q (flatten grid admitted (nextZ grid p)) - q (flatten grid admitted p)) :=
  PressureGap.gradientZ grid admitted c q p

theorem gradient_valueY (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : NormalProduct grid) :
    value grid admitted (gradientMap grid admitted c q) .Y p =
      (c .Y : ℝ) * lineG (ny grid) (fun y => q (flatten grid admitted (p.1, y, p.2.2))) p.2.1 :=
  PressureGap.gradientY grid admitted c q p

theorem pressure_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (q : Cells grid → ℝ) (p : Product grid) :
    pressureRateMap grid admitted rate q (flatten grid admitted p) =
      (rate .X : ℝ) * cycleSecond (fun x => q (flatten grid admitted (x, p.2))) p.1 +
      (rate .Y : ℝ) * pathSecond (fun y => q (flatten grid admitted (p.1, y, p.2.2))) p.2.1 +
      (rate .Z : ℝ) * cycleSecond (fun z => q (flatten grid admitted (p.1, p.2.1, z))) p.2.2 := by
  change -(divergenceMap grid admitted unit (faceRateMap grid admitted rate (gradientMap grid admitted unit q))
    (flatten grid admitted p)) = _
  rw [divergence_row]
  simp only [value_rate, gradient_valueX, gradient_valueY, gradient_valueZ, unit, NNReal.coe_one,
    one_mul, previousX, previousZ, nextX, nextZ, Equiv.apply_symm_apply]
  have scalar : (fun y => (rate .Y : ℝ) * lineG (ny grid)
      (fun y => q (flatten grid admitted (p.1, y, p.2.2))) y) =
      (rate .Y : ℝ) • lineG (ny grid) (fun y => q (flatten grid admitted (p.1, y, p.2.2))) := rfl
  rw [scalar, lineD_smul]
  have path := neg_eq_iff_eq_neg.mp (path_from_incidence (fun y => q (flatten grid admitted (p.1, y, p.2.2))) p.2.1)
  rw [path]
  simp only [cycleSecond]
  ring

structure Fields (grid : ChannelLayout3) where
  x : Product grid → ℝ
  y : NormalProduct grid → ℝ
  z : Product grid → ℝ

theorem Fields.ext {grid : ChannelLayout3} {u v : Fields grid}
    (x : u.x = v.x) (y : u.y = v.y) (z : u.z = v.z) : u = v := by
  cases u
  cases v
  cases x
  cases y
  cases z
  rfl

def fields (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid) (u : Faces grid → ℝ) : Fields grid where
  x p := value grid admitted u .X p
  y p := value grid admitted u .Y p
  z p := value grid admitted u .Z p

def rawD (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) : ℝ :=
  (c .X : ℝ) * (u.x p - u.x (previousX grid p)) +
  (c .Y : ℝ) * lineD (ny grid) (fun y => u.y (p.1, y, p.2.2)) p.2.1 +
  (c .Z : ℝ) * (u.z p - u.z (previousZ grid p))

def rawX (grid : ChannelLayout3) (u : Fields grid) : Fields grid where
  x p := cycleSecond (fun x => u.x (x, p.2)) p.1
  y p := cycleSecond (fun x => u.y (x, p.2)) p.1
  z p := cycleSecond (fun x => u.z (x, p.2)) p.1

def rawZ (grid : ChannelLayout3) (u : Fields grid) : Fields grid where
  x p := cycleSecond (fun z => u.x (p.1, p.2.1, z)) p.2.2
  y p := cycleSecond (fun z => u.y (p.1, p.2.1, z)) p.2.2
  z p := cycleSecond (fun z => u.z (p.1, p.2.1, z)) p.2.2

def rawY (grid : ChannelLayout3) (u : Fields grid) : Fields grid where
  x p := lineSecond true (fun y => u.x (p.1, y, p.2.2)) p.2.1
  y p := lineSecond false (fun y => u.y (p.1, y, p.2.2)) p.2.1
  z p := lineSecond true (fun y => u.z (p.1, y, p.2.2)) p.2.1

def pressureX (grid : ChannelLayout3) (q : Product grid → ℝ) (p : Product grid) : ℝ :=
  cycleSecond (fun x => q (x, p.2)) p.1

def pressureZ (grid : ChannelLayout3) (q : Product grid → ℝ) (p : Product grid) : ℝ :=
  cycleSecond (fun z => q (p.1, p.2.1, z)) p.2.2

def pressureY (grid : ChannelLayout3) (q : Product grid → ℝ) (p : Product grid) : ℝ :=
  pathSecond (fun y => q (p.1, y, p.2.2)) p.2.1

def rawHorizontalD (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) : ℝ :=
  (c .X : ℝ) * (u.x p - u.x (previousX grid p)) +
  (c .Z : ℝ) * (u.z p - u.z (previousZ grid p))

theorem rawD_X (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) :
    rawD grid c (rawX grid u) p = pressureX grid (rawD grid c u) p := by
  rcases p with ⟨x, y, z⟩
  simp only [rawD, rawX, pressureX, cycleSecond, previousX, previousZ,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, lineD]
  split_ifs <;> ring

theorem rawD_Z (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) :
    rawD grid c (rawZ grid u) p = pressureZ grid (rawD grid c u) p := by
  rcases p with ⟨x, y, z⟩
  simp only [rawD, rawZ, pressureZ, cycleSecond, previousX, previousZ,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, lineD]
  split_ifs <;> ring

theorem lineD_neg (n : Nat) (v : Fin (n - 1) → ℝ) (i : Fin n) :
    lineD n (-v) i = -lineD n v i := by
  simp only [lineD, Pi.neg_apply]
  split_ifs <;> ring

theorem normal_intertwining (n : Nat) (v : Fin (n - 1) → ℝ) (i : Fin n) :
    lineD n (fun j => lineSecond false v j) i = pathSecond (lineD n v) i := by
  have normal : (fun j => lineSecond false v j) = -lineG n (lineD n v) :=
    funext (normal_from_incidence n v)
  rw [normal, lineD_neg, path_from_incidence]

theorem rawD_Y (grid : ChannelLayout3) (c : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) :
    rawD grid c (rawY grid u) p = pressureY grid (rawD grid c u) p +
      2 * wallRow (ny grid) (fun y => rawHorizontalD grid c u (p.1, y, p.2.2)) p.2.1 := by
  rcases p with ⟨x, y, z⟩
  simp only [rawD, rawY, previousX, previousZ, normal_intertwining, tangent_from_path,
    pressureY, rawHorizontalD]
  simp only [pathSecond, PathPoincare.next, PathPoincare.previous, wallRow]
  split_ifs <;> ring

def combine (grid : ChannelLayout3) (rate : Axis3 → ℝ≥0) (u : Fields grid) : Fields grid where
  x p := (rate .X : ℝ) * (rawX grid u).x p + (rate .Y : ℝ) * (rawY grid u).x p + (rate .Z : ℝ) * (rawZ grid u).x p
  y p := (rate .X : ℝ) * (rawX grid u).y p + (rate .Y : ℝ) * (rawY grid u).y p + (rate .Z : ℝ) * (rawZ grid u).y p
  z p := (rate .X : ℝ) * (rawX grid u).z p + (rate .Y : ℝ) * (rawY grid u).z p + (rate .Z : ℝ) * (rawZ grid u).z p

theorem fields_viscous (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    fields grid admitted (viscousMap grid admitted rate u) = combine grid rate (fields grid admitted u) := by
  apply Fields.ext
  · funext p
    exact component_row grid admitted rate u .X p
  · funext p
    exact component_row grid admitted rate u .Y p
  · funext p
    exact component_row grid admitted rate u .Z p

theorem rawD_combine (grid : ChannelLayout3) (c rate : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) :
    rawD grid c (combine grid rate u) p =
      (rate .X : ℝ) * rawD grid c (rawX grid u) p +
      (rate .Y : ℝ) * rawD grid c (rawY grid u) p +
      (rate .Z : ℝ) * rawD grid c (rawZ grid u) p := by
  simp only [rawD, combine, lineD]
  split_ifs <;> ring

theorem raw_commutator (grid : ChannelLayout3) (c rate : Axis3 → ℝ≥0) (u : Fields grid) (p : Product grid) :
    rawD grid c (combine grid rate u) p =
      (rate .X : ℝ) * pressureX grid (rawD grid c u) p +
      (rate .Y : ℝ) * pressureY grid (rawD grid c u) p +
      (rate .Z : ℝ) * pressureZ grid (rawD grid c u) p +
      2 * (rate .Y : ℝ) * wallRow (ny grid) (fun y => rawHorizontalD grid c u (p.1, y, p.2.2)) p.2.1 := by
  rw [rawD_combine, rawD_X, rawD_Y, rawD_Z]
  ring

theorem divergence_fields (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (p : Product grid) :
    divergenceMap grid admitted c u (flatten grid admitted p) = rawD grid c (fields grid admitted u) p :=
  divergence_row grid admitted c u p

theorem value_mask (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (u : Faces grid → ℝ) (component : Axis3) (p : ComponentProduct grid component) :
    value grid admitted (horizontalMask grid admitted u) component p =
      if isNormal component then 0 else value grid admitted u component p := by
  simp only [value, horizontalMask, LinearMap.coe_mk, AddHom.coe_mk, component_face_axis]

theorem horizontal_fields (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (p : Product grid) :
    horizontalD grid admitted c u (flatten grid admitted p) = rawHorizontalD grid c (fields grid admitted u) p := by
  change divergenceMap grid admitted c (horizontalMask grid admitted u) (flatten grid admitted p) = _
  rw [divergence_row]
  simp only [value_mask, isNormal, Bool.false_eq_true, ↓reduceIte, lineD]
  split_ifs <;> simp only [sub_self, mul_zero, add_zero] <;> rfl

theorem wall_selector_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (q : Cells grid → ℝ) (p : Product grid) :
    wallSelector grid q (flatten grid admitted p) =
      wallRow (ny grid) (fun y => q (flatten grid admitted (p.1, y, p.2.2))) p.2.1 := by
  change (if (flatten grid admitted p).val / nx grid % ny grid = 0 then q (flatten grid admitted p) else 0) +
    (if (flatten grid admitted p).val / nx grid % ny grid + 1 = ny grid then q (flatten grid admitted p) else 0) = _
  rw [cell_row]
  rfl

theorem commutator_row (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (p : Product grid) :
    divergenceMap grid admitted c (viscousMap grid admitted rate u) (flatten grid admitted p) =
      pressureRateMap grid admitted rate (divergenceMap grid admitted c u) (flatten grid admitted p) +
      2 * (rate .Y : ℝ) * wallSelector grid (horizontalD grid admitted c u) (flatten grid admitted p) := by
  rw [divergence_fields, fields_viscous, raw_commutator, pressure_row, wall_selector_row]
  simp only [divergence_fields, horizontal_fields, pressureX, pressureY, pressureZ]

theorem commutator (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) :
    divergenceMap grid admitted c (viscousMap grid admitted rate u) =
      pressureRateMap grid admitted rate (divergenceMap grid admitted c u) +
      (2 * (rate .Y : ℝ)) • wallSelector grid (horizontalD grid admitted c u) := by
  funext cell
  obtain ⟨p, rfl⟩ := (cellEquiv grid admitted).surjective cell
  exact commutator_row grid admitted c rate u p

theorem solenoidal_defect (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (closed : SourceSolenoidal grid admitted c u) :
    divergenceMap grid admitted c (viscousMap grid admitted rate u) =
      (2 * (rate .Y : ℝ)) • wallSelector grid (horizontalD grid admitted c u) := by
  rw [commutator, show divergenceMap grid admitted c u = 0 from funext closed, map_zero, zero_add]

theorem horizontal_closed (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (c rate : Axis3 → ℝ≥0) (u : Faces grid → ℝ) (closed : SourceSolenoidal grid admitted c u) :
    SourceSolenoidal grid admitted c (viscousMap grid admitted (horizontalRate rate) u) := by
  have identity := solenoidal_defect grid admitted c (horizontalRate rate) u closed
  simp only [horizontalRate, NNReal.coe_zero, mul_zero, zero_smul] at identity
  exact fun cell => congrFun identity cell

theorem thin_selector (grid : ChannelLayout3) (admitted : AdmittedIntegerLayout grid)
    (thin : ny grid = 1) (q : Cells grid → ℝ) : wallSelector grid q = 2 • q := by
  funext cell
  obtain ⟨p, rfl⟩ := (cellEquiv grid admitted).surjective cell
  change wallSelector grid q (flatten grid admitted p) = (2 • q) (flatten grid admitted p)
  rw [wall_selector_row]
  have row : p.2.1.val = 0 := by have := p.2.1.isLt; omega
  simp only [wallRow, thin, row, zero_add, ↓reduceIte, Pi.smul_apply]
  ring

end
end Navier.Channel3.Certificate.WallCommutator
