import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Centered half-open cells on a fixed physical circle. -/

namespace Navier.Spatial

structure Domain where
  length : ℝ
  positive : 0 < length

instance Domain.lengthPositive (domain : Domain) : Fact (0 < domain.length) := ⟨domain.positive⟩

abbrev Position (domain : Domain) := AddCircle domain.length

/-- Mathematical grids have no executable cell cap. -/
structure Grid (domain : Domain) where
  cells : Nat
  atLeastThree : 3 ≤ cells

noncomputable section

variable {domain : Domain}

def Grid.spacing (grid : Grid domain) : ℝ := domain.length / grid.cells

theorem Grid.cells_positive (grid : Grid domain) : 0 < grid.cells := by
  have := grid.atLeastThree
  omega

instance Grid.cellsNeZero (grid : Grid domain) : NeZero grid.cells :=
  ⟨grid.cells_positive.ne'⟩

theorem Grid.spacing_positive (grid : Grid domain) : 0 < grid.spacing :=
  div_pos domain.positive (by exact_mod_cast grid.cells_positive)

theorem Grid.cover_length (grid : Grid domain) : (grid.cells : ℝ) * grid.spacing = domain.length := by
  rw [spacing, mul_div_cancel₀ _ (by exact_mod_cast grid.cells_positive.ne')]

def Grid.center (grid : Grid domain) (cell : Fin grid.cells) : ℝ := cell.val * grid.spacing

def Grid.lower (grid : Grid domain) (cell : Fin grid.cells) : ℝ := grid.center cell - grid.spacing / 2

def Grid.upper (grid : Grid domain) (cell : Fin grid.cells) : ℝ := grid.center cell + grid.spacing / 2

def Grid.lift (grid : Grid domain) (point : Position domain) : ℝ :=
  AddCircle.equivIco domain.length (-grid.spacing / 2) point

theorem Grid.lift_mem (grid : Grid domain) (point : Position domain) :
    grid.lift point ∈ Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length) :=
  (AddCircle.equivIco domain.length (-grid.spacing / 2) point).property

theorem Grid.lift_coe (grid : Grid domain) (x : ℝ)
    (within : x ∈ Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length)) :
    grid.lift (x : Position domain) = x := by
  exact AddCircle.equivIco_coe_of_mem within

theorem Grid.coe_lift (grid : Grid domain) (point : Position domain) :
    (grid.lift point : Position domain) = point := AddCircle.coe_equivIco

def Grid.coordinate (grid : Grid domain) (point : Position domain) : ℝ :=
  (grid.lift point + grid.spacing / 2) / grid.spacing

theorem Grid.coordinate_nonnegative (grid : Grid domain) (point : Position domain) :
    0 ≤ grid.coordinate point := by
  apply div_nonneg _ grid.spacing_positive.le
  linarith [(grid.lift_mem point).1]

theorem Grid.coordinate_lt (grid : Grid domain) (point : Position domain) :
    grid.coordinate point < grid.cells := by
  rw [coordinate, div_lt_iff₀ grid.spacing_positive, grid.cover_length]
  linarith [(grid.lift_mem point).2]

def Grid.owner (grid : Grid domain) (point : Position domain) : Fin grid.cells :=
  ⟨⌊grid.coordinate point⌋₊, (Nat.floor_lt (grid.coordinate_nonnegative point)).mpr (grid.coordinate_lt point)⟩

def Grid.cell (grid : Grid domain) (cell : Fin grid.cells) : Set (Position domain) :=
  {point | grid.owner point = cell}

theorem Grid.owner_iff (grid : Grid domain) (point : Position domain) (cell : Fin grid.cells) :
    grid.owner point = cell ↔ grid.lower cell ≤ grid.lift point ∧ grid.lift point < grid.upper cell := by
  rw [Fin.ext_iff, owner, Nat.floor_eq_iff (grid.coordinate_nonnegative point)]
  rw [coordinate, le_div_iff₀ grid.spacing_positive, div_lt_iff₀ grid.spacing_positive]
  dsimp [lower, upper, center]
  constructor <;> rintro ⟨left, right⟩ <;> constructor <;> nlinarith

theorem Grid.owns (grid : Grid domain) (point : Position domain) : point ∈ grid.cell (grid.owner point) := rfl

theorem Grid.cells_cover (grid : Grid domain) : (⋃ i, grid.cell i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro point
  exact Set.mem_iUnion.mpr ⟨grid.owner point, grid.owns point⟩

theorem Grid.cells_disjoint (grid : Grid domain) {left right : Fin grid.cells} (different : left ≠ right) :
    Disjoint (grid.cell left) (grid.cell right) := by
  rw [Set.disjoint_left]
  intro point one two
  exact different (one.symm.trans two)

theorem Grid.cell_width (grid : Grid domain) (cell : Fin grid.cells) :
    grid.upper cell - grid.lower cell = grid.spacing := by
  dsimp [upper, lower]
  ring

theorem Grid.cell_subset (grid : Grid domain) (cell : Fin grid.cells) :
    Set.Ico (grid.lower cell) (grid.upper cell) ⊆
      Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length) := by
  intro x within
  have lower : 0 ≤ (cell.val : ℝ) := Nat.cast_nonneg _
  have upper : (cell.val : ℝ) + 1 ≤ grid.cells := by exact_mod_cast cell.isLt
  have lo := mul_nonneg lower grid.spacing_positive.le
  have hi := mul_le_mul_of_nonneg_right upper grid.spacing_positive.le
  rw [grid.cover_length] at hi
  dsimp [Grid.lower, Grid.upper, center] at within
  constructor <;> nlinarith [within.1, within.2]

theorem Grid.owner_coe_iff (grid : Grid domain) (cell : Fin grid.cells) (x : ℝ)
    (within : x ∈ Set.Ico (-grid.spacing / 2) (-grid.spacing / 2 + domain.length)) :
    grid.owner (x : Position domain) = cell ↔ x ∈ Set.Ico (grid.lower cell) (grid.upper cell) := by
  rw [grid.owner_iff, grid.lift_coe x within]
  rfl

theorem Grid.lower_owner (grid : Grid domain) (cell : Fin grid.cells) :
    grid.owner (grid.lower cell : Position domain) = cell := by
  have within : grid.lower cell ∈ Set.Ico (grid.lower cell) (grid.upper cell) := by
    constructor
    · exact le_rfl
    · have := grid.cell_width cell
      linarith [grid.spacing_positive]
  exact (grid.owner_coe_iff cell _ (grid.cell_subset cell within)).mpr within

theorem Grid.center_owner (grid : Grid domain) (cell : Fin grid.cells) :
    grid.owner (grid.center cell : Position domain) = cell := by
  have within : grid.center cell ∈ Set.Ico (grid.lower cell) (grid.upper cell) := by
    dsimp [lower, upper]
    constructor <;> linarith [grid.spacing_positive]
  exact (grid.owner_coe_iff cell _ (grid.cell_subset cell within)).mpr within

theorem Grid.owner_periodic (grid : Grid domain) (x : ℝ) :
    grid.owner ((x + domain.length : ℝ) : Position domain) = grid.owner (x : Position domain) := by
  rw [AddCircle.coe_add_period]

theorem Grid.displacement (grid : Grid domain) (point : Position domain) :
    -grid.spacing / 2 ≤ grid.lift point - grid.center (grid.owner point) ∧
      grid.lift point - grid.center (grid.owner point) < grid.spacing / 2 := by
  have within := (grid.owner_iff point (grid.owner point)).mp rfl
  dsimp [lower, upper] at within
  constructor <;> linarith [within.1, within.2]

theorem Domain.dist_coe_le (domain : Domain) (x y : ℝ) :
    dist (x : Position domain) (y : Position domain) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem Domain.exists_dist_lift (domain : Domain) (left right : ℝ) :
    ∃ winding : ℤ, |left - (right + winding * domain.length)| =
      dist (left : Position domain) (right : Position domain) := by
  refine ⟨round (domain.length⁻¹ * (left - right)), ?_⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  congr 1
  ring

theorem Grid.center_distance (grid : Grid domain) (point : Position domain) :
    dist point (grid.center (grid.owner point) : Position domain) ≤ grid.spacing / 2 := by
  calc
    dist point (grid.center (grid.owner point) : Position domain) =
        dist (grid.lift point : Position domain) (grid.center (grid.owner point) : Position domain) := by
      rw [grid.coe_lift]
    _ ≤ |grid.lift point - grid.center (grid.owner point)| := domain.dist_coe_le _ _
    _ ≤ grid.spacing / 2 := abs_le.mpr ⟨by linarith [(grid.displacement point).1],
      (grid.displacement point).2.le⟩

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Domain

/-- info: 'Navier.Spatial.Domain.lengthPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Domain.lengthPositive

/-- info: 'Navier.Spatial.Position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Position

/-- info: 'Navier.Spatial.Grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid

/-- info: 'Navier.Spatial.Grid.spacing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.spacing

/-- info: 'Navier.Spatial.Grid.cells_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cells_positive

/-- info: 'Navier.Spatial.Grid.spacing_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.spacing_positive

/-- info: 'Navier.Spatial.Grid.cover_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cover_length

/-- info: 'Navier.Spatial.Grid.center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.center

/-- info: 'Navier.Spatial.Grid.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.lower

/-- info: 'Navier.Spatial.Grid.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.upper

/-- info: 'Navier.Spatial.Grid.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.lift

/-- info: 'Navier.Spatial.Grid.lift_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.lift_mem

/-- info: 'Navier.Spatial.Grid.lift_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.lift_coe

/-- info: 'Navier.Spatial.Grid.coe_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.coe_lift

/-- info: 'Navier.Spatial.Grid.coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.coordinate

/-- info: 'Navier.Spatial.Grid.coordinate_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.coordinate_nonnegative

/-- info: 'Navier.Spatial.Grid.coordinate_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.coordinate_lt

/-- info: 'Navier.Spatial.Grid.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.owner

/-- info: 'Navier.Spatial.Grid.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cell

/-- info: 'Navier.Spatial.Grid.owner_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.owner_iff

/-- info: 'Navier.Spatial.Grid.owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.owns

/-- info: 'Navier.Spatial.Grid.cells_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cells_disjoint

/-- info: 'Navier.Spatial.Grid.cell_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cell_width

/-- info: 'Navier.Spatial.Grid.cell_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cell_subset

/-- info: 'Navier.Spatial.Grid.owner_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.owner_coe_iff

/-- info: 'Navier.Spatial.Grid.lower_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.lower_owner

/-- info: 'Navier.Spatial.Grid.center_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.center_owner

/-- info: 'Navier.Spatial.Grid.owner_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.owner_periodic

/-- info: 'Navier.Spatial.Grid.displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.displacement

/-- info: 'Navier.Spatial.Domain.dist_coe_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Domain.dist_coe_le

/-- info: 'Navier.Spatial.Grid.center_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.center_distance

/-- info: 'Navier.Spatial.Grid.cells_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cells_cover

/-- info: 'Navier.Spatial.Domain.exists_dist_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Domain.exists_dist_lift

/-- info: 'Navier.Spatial.Grid.cellsNeZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.cellsNeZero
