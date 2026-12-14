import Navier.Grid3.FaceTable

/-!
The pressure kernel of the source-backed admitted periodic `Layout3` face table.
Connectivity is proved from the verified coordinate and neighbor correspondence.
Each axis coefficient is an explicit exact nonnegative-real input; strict
positivity here does not verify floating geometry or the binary64 operators.
-/

open Aeneas Aeneas.Std Result
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.grid3.layout
open Finset
open scoped NNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace Navier.Grid3.PressureKernel

open FaceTable

noncomputable section

/-- The cell-zero anchor exists in every admitted source layout. -/
def cell0 (grid : Layout3) (admitted : AdmittedIntegerLayout grid) : Cells grid :=
  ⟨0, cells_positive grid admitted⟩

private theorem neighbor_encoding (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) (before : Triple) (axis : Axis3) (forward : Bool)
    (decoded : Layout3.coordinates grid (wordOfFin grid.cells cell) = ok (some before)) :
    ∃ after : Triple, PeriodicUpdate grid before after axis forward ∧
      (neighbor grid admitted axis forward cell).val = Navier.Grid3.encode grid after := by
  obtain ⟨sourceBefore, after, next, sourceDecoded, _, called, _, _, changed, value, _⟩ :=
    neighbor_spec grid admitted (wordOfFin grid.cells cell) axis forward
      (by simpa only [wordOfFin_val] using cell.isLt)
  have before_same : sourceBefore = before :=
    Option.some.inj (Result.ok.inj (sourceDecoded.symm.trans decoded))
  subst sourceBefore
  have next_same : next = wordOfFin grid.cells (neighbor grid admitted axis forward cell) :=
    Option.some.inj (Result.ok.inj (called.symm.trans (neighbor_source grid admitted axis forward cell)))
  rw [next_same, wordOfFin_val] at value
  exact ⟨after, changed, value⟩

/-- A nonzero flat cell index has an actual backward neighbor of smaller index.
The selected axis decrements its first nonzero decoded coordinate without wrap. -/
theorem neighbor_descent (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) (nonzero : cell ≠ cell0 grid admitted) :
    ∃ axis : Axis3, (neighbor grid admitted axis false cell).val < cell.val := by
  obtain ⟨before, decoded, cx, cy, cz, _⟩ :=
    coordinates_spec grid admitted (wordOfFin grid.cells cell)
      (by simpa only [wordOfFin_val] using cell.isLt)
  simp only [wordOfFin_val] at cx cy cz
  have original : cell.val = (component before 0).val + nx grid *
      ((component before 1).val + ny grid * (component before 2).val) := by
    rw [cx, cy, cz, Nat.mod_add_div, Nat.mod_add_div]
  have nonzero_val : cell.val ≠ 0 := by
    intro zero
    apply nonzero
    apply Fin.ext
    exact zero
  by_cases hx : (component before 0).val = 0
  · by_cases hy : (component before 1).val = 0
    · have hz : (component before 2).val ≠ 0 := by
        intro zero
        rw [hx, hy, zero] at original
        simp only [mul_zero, add_zero] at original
        exact nonzero_val original
      obtain ⟨after, changed, value⟩ := neighbor_encoding grid admitted cell before .Z false decoded
      have ax := changed 0 (by decide)
      have ay := changed 1 (by decide)
      have az := changed 2 (by decide)
      simp [axisNumber, periodicDigit, hz] at ax ay az
      rw [Navier.Grid3.encode, ax, ay, az, hx, hy] at value
      rw [hx, hy] at original
      have less : (component before 2).val - 1 < (component before 2).val := by omega
      have scale : 0 < nx grid * ny grid := Nat.mul_pos
        (by have := admitted.nx_min; omega) (by have := admitted.ny_min; omega)
      refine ⟨.Z, ?_⟩
      rw [value, original]
      simpa only [zero_add, Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left less scale
    · obtain ⟨after, changed, value⟩ := neighbor_encoding grid admitted cell before .Y false decoded
      have ax := changed 0 (by decide)
      have ay := changed 1 (by decide)
      have az := changed 2 (by decide)
      simp [axisNumber, periodicDigit, hy] at ax ay az
      rw [Navier.Grid3.encode, ax, ay, az, hx] at value
      rw [hx] at original
      have less : (component before 1).val - 1 < (component before 1).val := by omega
      refine ⟨.Y, ?_⟩
      rw [value, original]
      simpa only [zero_add] using Nat.mul_lt_mul_of_pos_left
        (Nat.add_lt_add_right less (ny grid * (component before 2).val))
        (by have := admitted.nx_min; omega)
  · obtain ⟨after, changed, value⟩ := neighbor_encoding grid admitted cell before .X false decoded
    have ax := changed 0 (by decide)
    have ay := changed 1 (by decide)
    have az := changed 2 (by decide)
    simp [axisNumber, periodicDigit, hx] at ax ay az
    rw [Navier.Grid3.encode, ax, ay, az] at value
    have less : (component before 0).val - 1 < (component before 0).val := by omega
    refine ⟨.X, ?_⟩
    rw [value, original]
    exact Nat.add_lt_add_right less _

/-- Adjacency through actual successful periodic-neighbor calls. -/
def NeighborStep (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (left right : Cells grid) : Prop :=
  ∃ axis : Axis3, ∃ forward : Bool, neighbor grid admitted axis forward left = right

/-- Every cell is reachable from cell zero through source-derived neighbors. -/
theorem neighbor_connected (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (cell : Cells grid) :
    Relation.ReflTransGen (NeighborStep grid admitted) (cell0 grid admitted) cell := by
  induction cell using (measure Fin.val).wf.induction with
  | h cell ih =>
    by_cases zero : cell = cell0 grid admitted
    · simpa only [zero] using (show
        Relation.ReflTransGen (NeighborStep grid admitted) (cell0 grid admitted) (cell0 grid admitted)
        from .refl)
    · obtain ⟨axis, less⟩ := neighbor_descent grid admitted cell zero
      have reached := ih (neighbor grid admitted axis false cell) less
      apply reached.tail
      refine ⟨axis, true, ?_⟩
      simpa only [Bool.not_false] using neighbor_reverse grid admitted axis false cell

/-- A quantity preserved by every forward source neighbor is spatially constant. -/
theorem neighbor_invariant_constant (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (p : Cells grid → ℝ)
    (invariant : ∀ axis cell, p (neighbor grid admitted axis true cell) = p cell) :
    ∀ cell, p cell = p (cell0 grid admitted) := by
  intro cell
  have connected := neighbor_connected grid admitted cell
  induction connected with
  | refl => rfl
  | @tail before after reached step ih =>
    obtain ⟨axis, forward, rfl⟩ := step
    cases forward
    · have backward := invariant axis (neighbor grid admitted axis false before)
      have reversed := neighbor_reverse grid admitted axis false before
      simp only [Bool.not_false] at reversed
      rw [reversed] at backward
      exact backward.symm.trans ih
    · exact (invariant axis before).trans ih

/-- All three exact inverse-spacing inputs must be strictly positive. -/
def PositiveCoefficients (c : Axis3 → ℝ≥0) : Prop := ∀ axis, 0 < c axis

/-- The source-backed gradient vanishes exactly on spatially constant pressures. -/
theorem gradient_eq_zero_iff_constant (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) (p : Cells grid → ℝ) :
    (model grid admitted c).gradient p = 0 ↔ ∀ cell, p cell = p (cell0 grid admitted) := by
  constructor
  · intro zero
    apply neighbor_invariant_constant grid admitted p
    intro axis cell
    have at_face := congrFun zero (FaceTable.encode grid admitted (axisPosition axis, cell))
    simp only [Semantics.CartesianProjection.Model.gradient, model, head, tail,
      FaceTable.axis, decode_encode, axisOf_position, Pi.zero_apply] at at_face
    have nonzero : (c axis : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (ne_of_gt (positive axis))
    exact sub_eq_zero.mp ((mul_eq_zero.mp at_face).resolve_left nonzero)
  · intro constant
    have same : p = fun _ => p (cell0 grid admitted) := funext constant
    rw [same]
    exact (model grid admitted c).gradient_constant _

/-- Interface for a dimension-independent constants-only gradient premise. -/
theorem gradient_eq_zero_iff_exists_constant (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) (p : Cells grid → ℝ) :
    (model grid admitted c).gradient p = 0 ↔ ∃ value : ℝ, p = fun _ => value := by
  constructor
  · intro zero
    exact ⟨p (cell0 grid admitted), funext
      ((gradient_eq_zero_iff_constant grid admitted c positive p).mp zero)⟩
  · rintro ⟨value, rfl⟩
    exact (model grid admitted c).gradient_constant value

/-- Suitable directly as a semantic model's `GradientConstantsOnly` premise. -/
theorem gradient_constants_only (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) :
    ∀ p : Cells grid → ℝ, (model grid admitted c).gradient p = 0 →
      ∃ value : ℝ, p = fun _ => value :=
  fun p => (gradient_eq_zero_iff_exists_constant grid admitted c positive p).mp

/-- The Laplacian and gradient have the same kernel even when coefficients vanish. -/
theorem laplacian_eq_zero_iff_gradient_eq_zero (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0) (p : Cells grid → ℝ) :
    (model grid admitted c).laplacian p = 0 ↔ (model grid admitted c).gradient p = 0 := by
  constructor
  · intro zero
    have energy := model_laplacian_energy grid admitted c p
    rw [zero] at energy
    simp only [Pi.zero_apply, mul_zero, sum_const_zero] at energy
    have each := (sum_eq_zero_iff_of_nonneg (fun f (_ : f ∈ (univ : Finset (Faces grid))) =>
      sq_nonneg ((model grid admitted c).gradient p f))).mp energy.symm
    funext f
    exact sq_eq_zero_iff.mp (each f (mem_univ f))
  · intro zero
    funext cell
    simp [Semantics.CartesianProjection.Model.laplacian, zero,
      Semantics.CartesianProjection.Model.divergence]

/-- Strict positivity reduces the source-backed Laplacian kernel to constants. -/
theorem laplacian_eq_zero_iff_constant (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) (p : Cells grid → ℝ) :
    (model grid admitted c).laplacian p = 0 ↔ ∀ cell, p cell = p (cell0 grid admitted) :=
  (laplacian_eq_zero_iff_gradient_eq_zero grid admitted c p).trans
    (gradient_eq_zero_iff_constant grid admitted c positive p)

theorem laplacian_eq_zero_iff_exists_constant (grid : Layout3)
    (admitted : AdmittedIntegerLayout grid) (c : Axis3 → ℝ≥0)
    (positive : PositiveCoefficients c) (p : Cells grid → ℝ) :
    (model grid admitted c).laplacian p = 0 ↔ ∃ value : ℝ, p = fun _ => value :=
  (laplacian_eq_zero_iff_gradient_eq_zero grid admitted c p).trans
    (gradient_eq_zero_iff_exists_constant grid admitted c positive p)

/-- Exact linearity at the source-backed face table. -/
theorem gradient_sub (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p q : Cells grid → ℝ) :
    (model grid admitted c).gradient (p - q) =
      (model grid admitted c).gradient p - (model grid admitted c).gradient q := by
  funext face
  simp only [Semantics.CartesianProjection.Model.gradient, Pi.sub_apply]
  ring

private theorem divergence_sub (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (u v : Faces grid → ℝ) :
    (model grid admitted c).divergence (u - v) =
      (model grid admitted c).divergence u - (model grid admitted c).divergence v := by
  funext cell
  simp only [Semantics.CartesianProjection.Model.divergence, Pi.sub_apply, ← sum_sub_distrib]
  apply sum_congr rfl
  intro face _
  split_ifs <;> ring

theorem laplacian_sub (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (p q : Cells grid → ℝ) :
    (model grid admitted c).laplacian (p - q) =
      (model grid admitted c).laplacian p - (model grid admitted c).laplacian q := by
  funext cell
  simp only [Semantics.CartesianProjection.Model.laplacian,
    gradient_sub, divergence_sub, Pi.sub_apply]
  ring

/-- Equal gradients determine pressures once their cell-zero anchor values agree. -/
theorem gradient_eq_of_anchor_eq (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) (p q : Cells grid → ℝ)
    (same_gradient : (model grid admitted c).gradient p = (model grid admitted c).gradient q)
    (same_anchor : p (cell0 grid admitted) = q (cell0 grid admitted)) : p = q := by
  have difference : (model grid admitted c).gradient (p - q) = 0 := by
    rw [gradient_sub, same_gradient, sub_self]
  have constant := (gradient_eq_zero_iff_constant grid admitted c positive (p - q)).mp difference
  funext cell
  have at_cell := constant cell
  simp only [Pi.sub_apply, same_anchor, sub_self] at at_cell
  exact sub_eq_zero.mp at_cell

/-- Equal Laplacians determine pressures once their cell-zero anchor values agree. -/
theorem laplacian_eq_of_anchor_eq (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) (p q : Cells grid → ℝ)
    (same_laplacian : (model grid admitted c).laplacian p = (model grid admitted c).laplacian q)
    (same_anchor : p (cell0 grid admitted) = q (cell0 grid admitted)) : p = q := by
  have difference : (model grid admitted c).laplacian (p - q) = 0 := by
    rw [laplacian_sub, same_laplacian, sub_self]
  have constant := (laplacian_eq_zero_iff_constant grid admitted c positive (p - q)).mp difference
  funext cell
  have at_cell := constant cell
  simp only [Pi.sub_apply, same_anchor, sub_self] at at_cell
  exact sub_eq_zero.mp at_cell

/-- Pressures with the production cell-zero gauge fixed exactly to zero. -/
def AnchoredPressure (grid : Layout3) (admitted : AdmittedIntegerLayout grid) :=
  {p : Cells grid → ℝ // p (cell0 grid admitted) = 0}

theorem anchored_gradient_injective (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) :
    Function.Injective (fun p : AnchoredPressure grid admitted => (model grid admitted c).gradient p.val) := by
  intro p q same
  apply Subtype.ext
  exact gradient_eq_of_anchor_eq grid admitted c positive p.val q.val same
    (p.property.trans q.property.symm)

theorem anchored_laplacian_injective (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (positive : PositiveCoefficients c) :
    Function.Injective (fun p : AnchoredPressure grid admitted => (model grid admitted c).laplacian p.val) := by
  intro p q same
  apply Subtype.ext
  exact laplacian_eq_of_anchor_eq grid admitted c positive p.val q.val same
    (p.property.trans q.property.symm)

/-- Distinct exact inputs, independent of any floating geometry interpretation. -/
def noncubicAnisotropicCoefficients : Axis3 → ℝ≥0
  | .X => 1
  | .Y => 2
  | .Z => 3

theorem noncubic_anisotropic_coefficients_positive :
    PositiveCoefficients noncubicAnisotropicCoefficients := by
  intro axis
  cases axis <;> norm_num [noncubicAnisotropicCoefficients]

/-- The [3,4,5] source-constructor witness has a constants-only pressure kernel
with distinct positive exact inputs on all three axes. -/
theorem noncubic_anisotropic_pressure_kernel (p : Cells noncubicLayout → ℝ) :
    Layout3.new noncubicLayout.shape = ok (some noncubicLayout) ∧
    ((model noncubicLayout noncubic_layout_admitted noncubicAnisotropicCoefficients).gradient p = 0 ↔
      ∀ cell, p cell = p (cell0 noncubicLayout noncubic_layout_admitted)) ∧
    ((model noncubicLayout noncubic_layout_admitted noncubicAnisotropicCoefficients).laplacian p = 0 ↔
      ∀ cell, p cell = p (cell0 noncubicLayout noncubic_layout_admitted)) :=
  ⟨noncubic_layout_constructed,
    gradient_eq_zero_iff_constant noncubicLayout noncubic_layout_admitted
      noncubicAnisotropicCoefficients noncubic_anisotropic_coefficients_positive p,
    laplacian_eq_zero_iff_constant noncubicLayout noncubic_layout_admitted
      noncubicAnisotropicCoefficients noncubic_anisotropic_coefficients_positive p⟩

/-- An exact pressure depending only on the first verified coordinate digit. -/
def xCoordinatePressure (grid : Layout3) (cell : Cells grid) : ℝ :=
  (cell.val % nx grid : Nat)

private theorem neighbor_preserves_x (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (axis : Axis3) (not_x : axis ≠ .X) (cell : Cells grid) :
    (neighbor grid admitted axis true cell).val % nx grid = cell.val % nx grid := by
  obtain ⟨before, decoded, cx, _, _, inside⟩ :=
    coordinates_spec grid admitted (wordOfFin grid.cells cell)
      (by simpa only [wordOfFin_val] using cell.isLt)
  obtain ⟨after, changed, value⟩ := neighbor_encoding grid admitted cell before axis true decoded
  have not_selected : axisNumber axis ≠ 0 := by
    cases axis <;> simp_all [axisNumber]
  have ax := changed 0 (by decide)
  simp only [if_neg not_selected] at ax
  rw [value, Navier.Grid3.encode, ax, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt inside.1,
    cx, wordOfFin_val]

/-- A zero X coefficient admits a nonconstant coordinate mode, even when the
other two coefficients are positive. -/
theorem gradient_x_coordinate_eq_zero (grid : Layout3) (admitted : AdmittedIntegerLayout grid)
    (c : Axis3 → ℝ≥0) (zero_x : c .X = 0) :
    (model grid admitted c).gradient (xCoordinatePressure grid) = 0 := by
  funext face
  change (c (FaceTable.axis grid admitted face) : ℝ) *
    (xCoordinatePressure grid (head grid admitted face) -
      xCoordinatePressure grid (tail grid admitted face)) = 0
  by_cases selected_x : FaceTable.axis grid admitted face = .X
  · rw [selected_x, zero_x]
    simp
  · have same := neighbor_preserves_x grid admitted (FaceTable.axis grid admitted face)
      selected_x (tail grid admitted face)
    change (head grid admitted face).val % nx grid = (tail grid admitted face).val % nx grid at same
    simp only [xCoordinatePressure, same, sub_self, mul_zero]

def zeroXCoefficients : Axis3 → ℝ≥0
  | .X => 0
  | .Y => 1
  | .Z => 2

/-- With only the X coefficient zero, an anchored nonconstant pressure lies in
both kernels on the constructed noncubic periodic grid. -/
theorem noncubic_zero_x_counterexample :
    zeroXCoefficients .X = 0 ∧ 0 < zeroXCoefficients .Y ∧ 0 < zeroXCoefficients .Z ∧
    xCoordinatePressure noncubicLayout (cell0 noncubicLayout noncubic_layout_admitted) = 0 ∧
    (model noncubicLayout noncubic_layout_admitted zeroXCoefficients).gradient
      (xCoordinatePressure noncubicLayout) = 0 ∧
    (model noncubicLayout noncubic_layout_admitted zeroXCoefficients).laplacian
      (xCoordinatePressure noncubicLayout) = 0 ∧
    ∃ cell : Cells noncubicLayout, xCoordinatePressure noncubicLayout cell ≠
      xCoordinatePressure noncubicLayout (cell0 noncubicLayout noncubic_layout_admitted) := by
  have zero_gradient := gradient_x_coordinate_eq_zero noncubicLayout noncubic_layout_admitted
    zeroXCoefficients rfl
  refine ⟨rfl, by norm_num [zeroXCoefficients], by norm_num [zeroXCoefficients],
    ?_, zero_gradient, ?_, ?_⟩
  · norm_num [xCoordinatePressure, cell0]
  · exact (laplacian_eq_zero_iff_gradient_eq_zero noncubicLayout noncubic_layout_admitted
      zeroXCoefficients (xCoordinatePressure noncubicLayout)).mpr zero_gradient
  · refine ⟨⟨1, by norm_num [noncubicLayout]⟩, ?_⟩
    norm_num [xCoordinatePressure, cell0, nx, noncubicLayout, component, Std.Array.make]

/-- info: 'Navier.Grid3.PressureKernel.neighbor_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.neighbor_descent

/-- info: 'Navier.Grid3.PressureKernel.neighbor_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.neighbor_connected

/-- info: 'Navier.Grid3.PressureKernel.neighbor_invariant_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.neighbor_invariant_constant

/-- info: 'Navier.Grid3.PressureKernel.gradient_eq_zero_iff_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.gradient_eq_zero_iff_constant

/--
info: 'Navier.Grid3.PressureKernel.gradient_eq_zero_iff_exists_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.gradient_eq_zero_iff_exists_constant

/-- info: 'Navier.Grid3.PressureKernel.gradient_constants_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.gradient_constants_only

/--
info: 'Navier.Grid3.PressureKernel.laplacian_eq_zero_iff_gradient_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.laplacian_eq_zero_iff_gradient_eq_zero

/-- info: 'Navier.Grid3.PressureKernel.laplacian_eq_zero_iff_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.laplacian_eq_zero_iff_constant

/--
info: 'Navier.Grid3.PressureKernel.laplacian_eq_zero_iff_exists_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.laplacian_eq_zero_iff_exists_constant

/-- info: 'Navier.Grid3.PressureKernel.gradient_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.gradient_sub

/-- info: 'Navier.Grid3.PressureKernel.laplacian_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.laplacian_sub

/-- info: 'Navier.Grid3.PressureKernel.gradient_eq_of_anchor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.gradient_eq_of_anchor_eq

/-- info: 'Navier.Grid3.PressureKernel.laplacian_eq_of_anchor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.laplacian_eq_of_anchor_eq

/-- info: 'Navier.Grid3.PressureKernel.anchored_gradient_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.anchored_gradient_injective

/-- info: 'Navier.Grid3.PressureKernel.anchored_laplacian_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.anchored_laplacian_injective

/--
info: 'Navier.Grid3.PressureKernel.noncubic_anisotropic_coefficients_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.noncubic_anisotropic_coefficients_positive

/--
info: 'Navier.Grid3.PressureKernel.noncubic_anisotropic_pressure_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.noncubic_anisotropic_pressure_kernel

/-- info: 'Navier.Grid3.PressureKernel.gradient_x_coordinate_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.gradient_x_coordinate_eq_zero

/-- info: 'Navier.Grid3.PressureKernel.noncubic_zero_x_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Grid3.PressureKernel.noncubic_zero_x_counterexample

end
end Navier.Grid3.PressureKernel
