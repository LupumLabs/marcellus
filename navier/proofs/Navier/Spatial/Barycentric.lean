import Navier.Spatial.Geometry
import Mathlib.Data.NNReal.Basic

/-! A two-center release stencil indexed by its physical position. -/

namespace Navier.Spatial

open scoped NNReal

noncomputable section

variable {domain : Domain}

def Grid.next (grid : Grid domain) (cell : Fin grid.cells) : Fin grid.cells :=
  ⟨(cell.val + 1) % grid.cells, Nat.mod_lt _ grid.cells_positive⟩

theorem Grid.next_ne (grid : Grid domain) (cell : Fin grid.cells) : grid.next cell ≠ cell := by
  intro same
  have values := congrArg Fin.val same
  dsimp [next] at values
  by_cases last : cell.val + 1 < grid.cells
  · rw [Nat.mod_eq_of_lt last] at values
    omega
  · have edge : cell.val + 1 = grid.cells := by omega
    rw [edge, Nat.mod_self] at values
    have := grid.atLeastThree
    omega

theorem Grid.center_next (grid : Grid domain) (cell : Fin grid.cells) :
    (grid.center (grid.next cell) : Position domain) =
      ((grid.center cell + grid.spacing : ℝ) : Position domain) := by
  by_cases last : cell.val + 1 < grid.cells
  · simp only [center, next, Nat.mod_eq_of_lt last, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  · have edge : cell.val + 1 = grid.cells := by omega
    have shifted : grid.center cell + grid.spacing = domain.length := by
      have cast : (cell.val : ℝ) + 1 = grid.cells := by exact_mod_cast edge
      rw [center, ← add_one_mul, cast, grid.cover_length]
    rw [shifted]
    have period := AddCircle.coe_add_period (p := domain.length) (0 : ℝ)
    simpa [center, next, edge] using period.symm

structure Barycentric (grid : Grid domain) (point : Position domain) where
  left : Fin grid.cells
  fraction : Set.Ico (0 : ℝ) 1
  locates : ((grid.center left + fraction.val * grid.spacing : ℝ) : Position domain) = point

def Grid.barycentric (grid : Grid domain) (point : Position domain) : Barycentric grid point := by
  let shifted := point - ((grid.spacing / 2 : ℝ) : Position domain)
  let left := grid.owner shifted
  let offset := grid.lift shifted + grid.spacing / 2 - grid.center left
  have within := (grid.owner_iff shifted left).mp rfl
  have nonnegative : 0 ≤ offset := by
    dsimp [offset, lower, upper] at *
    linarith [within.1]
  have less : offset < grid.spacing := by
    dsimp [offset, lower, upper] at *
    linarith [within.2]
  refine ⟨left, ⟨offset / grid.spacing, div_nonneg nonnegative grid.spacing_positive.le,
    (div_lt_one grid.spacing_positive).mpr less⟩, ?_⟩
  have location : grid.center left + offset / grid.spacing * grid.spacing =
      grid.lift shifted + grid.spacing / 2 := by
    rw [div_mul_cancel₀ _ grid.spacing_positive.ne']
    dsimp [offset]
    ring
  rw [location, AddCircle.coe_add, grid.coe_lift]
  exact sub_add_cancel point _

private theorem shifted_in_cell (grid : Grid domain) (cell : Fin grid.cells) (fraction : Set.Ico (0 : ℝ) 1) :
    grid.center cell + fraction.val * grid.spacing - grid.spacing / 2 ∈
      Set.Ico (grid.lower cell) (grid.upper cell) := by
  have lower := mul_nonneg fraction.property.1 grid.spacing_positive.le
  have upper := mul_lt_mul_of_pos_right fraction.property.2 grid.spacing_positive
  dsimp [Grid.lower, Grid.upper]
  constructor <;> nlinarith

theorem Grid.barycentric_at_left (grid : Grid domain) (cell : Fin grid.cells) (fraction : Set.Ico (0 : ℝ) 1) :
    (grid.barycentric ((grid.center cell + fraction.val * grid.spacing : ℝ) : Position domain)).left = cell := by
  change grid.owner (((grid.center cell + fraction.val * grid.spacing : ℝ) : Position domain) -
    ((grid.spacing / 2 : ℝ) : Position domain)) = cell
  rw [← AddCircle.coe_sub]
  exact (grid.owner_coe_iff cell _ (grid.cell_subset cell (shifted_in_cell grid cell fraction))).mpr
    (shifted_in_cell grid cell fraction)

theorem Grid.barycentric_at_fraction (grid : Grid domain) (cell : Fin grid.cells) (fraction : Set.Ico (0 : ℝ) 1) :
    (grid.barycentric ((grid.center cell + fraction.val * grid.spacing : ℝ) : Position domain)).fraction.val =
      fraction.val := by
  change (grid.lift (((grid.center cell + fraction.val * grid.spacing : ℝ) : Position domain) -
      ((grid.spacing / 2 : ℝ) : Position domain)) + grid.spacing / 2 -
    grid.center (grid.owner (((grid.center cell + fraction.val * grid.spacing : ℝ) : Position domain) -
      ((grid.spacing / 2 : ℝ) : Position domain)))) / grid.spacing = fraction.val
  rw [← AddCircle.coe_sub, grid.lift_coe _ (grid.cell_subset cell (shifted_in_cell grid cell fraction)),
    (grid.owner_coe_iff cell _ (grid.cell_subset cell (shifted_in_cell grid cell fraction))).mpr
      (shifted_in_cell grid cell fraction)]
  field_simp [grid.spacing_positive.ne']
  ring

variable {grid : Grid domain} {point : Position domain}

def Barycentric.right (release : Barycentric grid point) : Fin grid.cells := grid.next release.left

theorem Barycentric.right_ne_left (release : Barycentric grid point) : release.right ≠ release.left :=
  grid.next_ne release.left

def Barycentric.weights (release : Barycentric grid point) (cell : Fin grid.cells) : ℝ≥0 :=
  (if cell = release.left then ⟨1 - release.fraction.val, sub_nonneg.mpr release.fraction.property.2.le⟩ else 0) +
    (if cell = release.right then ⟨release.fraction.val, release.fraction.property.1⟩ else 0)

theorem Barycentric.weights_sum (release : Barycentric grid point) : ∑ i, release.weights i = 1 := by
  simp only [weights, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply NNReal.eq
  change (1 - release.fraction.val) + release.fraction.val = 1
  ring

theorem Barycentric.weights_coe (release : Barycentric grid point) (cell : Fin grid.cells) :
    (release.weights cell : ℝ) = (if cell = release.left then 1 - release.fraction.val else 0) +
      (if cell = release.right then release.fraction.val else 0) := by
  unfold weights
  split_ifs <;> rfl

theorem Barycentric.weights_readout (release : Barycentric grid point) (values : Fin grid.cells → ℝ) :
    ∑ i, (release.weights i : ℝ) * values i =
      (1 - release.fraction.val) * values release.left + release.fraction.val * values release.right := by
  simp_rw [release.weights_coe, add_mul, ite_mul]
  simp [Finset.sum_add_distrib]

def Barycentric.amounts (release : Barycentric grid point) (stock : ℝ≥0) (cell : Fin grid.cells) : ℝ≥0 :=
  stock * release.weights cell

theorem Barycentric.amounts_sum (release : Barycentric grid point) (stock : ℝ≥0) :
    ∑ i, release.amounts stock i = stock := by
  simp only [amounts, ← Finset.mul_sum, release.weights_sum, mul_one]

def Barycentric.reset (release : Barycentric grid point) (stock : ℝ≥0)
    (field : Fin grid.cells → ℝ) (cell : Fin grid.cells) : ℝ :=
  field cell + release.amounts stock cell

theorem Barycentric.reset_mass (release : Barycentric grid point) (stock : ℝ≥0)
    (field : Fin grid.cells → ℝ) : ∑ i, release.reset stock field i = ∑ i, field i + stock := by
  simp only [reset, Finset.sum_add_distrib, ← NNReal.coe_sum, release.amounts_sum]

theorem Barycentric.reset_nonnegative (release : Barycentric grid point) (stock : ℝ≥0)
    (field : Fin grid.cells → ℝ) (nonnegative : ∀ i, 0 ≤ field i) :
    ∀ i, 0 ≤ release.reset stock field i :=
  fun i => add_nonneg (nonnegative i) (release.amounts stock i).property

end
end Navier.Spatial

/-- info: 'Navier.Spatial.Grid.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.next

/-- info: 'Navier.Spatial.Grid.next_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.next_ne

/-- info: 'Navier.Spatial.Grid.center_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.center_next

/-- info: 'Navier.Spatial.Barycentric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric

/-- info: 'Navier.Spatial.Grid.barycentric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.barycentric

/-- info: 'Navier.Spatial.Grid.barycentric_at_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.barycentric_at_left

/-- info: 'Navier.Spatial.Grid.barycentric_at_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Grid.barycentric_at_fraction

/-- info: 'Navier.Spatial.Barycentric.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.right

/-- info: 'Navier.Spatial.Barycentric.right_ne_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.right_ne_left

/-- info: 'Navier.Spatial.Barycentric.weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.weights

/-- info: 'Navier.Spatial.Barycentric.weights_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.weights_sum

/-- info: 'Navier.Spatial.Barycentric.weights_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.weights_coe

/-- info: 'Navier.Spatial.Barycentric.weights_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.weights_readout

/-- info: 'Navier.Spatial.Barycentric.amounts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.amounts

/-- info: 'Navier.Spatial.Barycentric.amounts_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.amounts_sum

/-- info: 'Navier.Spatial.Barycentric.reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reset

/-- info: 'Navier.Spatial.Barycentric.reset_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reset_mass

/-- info: 'Navier.Spatial.Barycentric.reset_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Spatial.Barycentric.reset_nonnegative
