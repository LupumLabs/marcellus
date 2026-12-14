import Navier.Spatial.Barycentric

/-! Exact release coordinates on a common positive integer scale. -/

namespace Navier.Release

structure Lattice where
  cells : Nat
  minimum : 3 ≤ cells
  scale : Nat
  scale_positive : 0 < scale
  length : Nat
  length_positive : 0 < length
  position : Fin length

namespace Lattice

theorem cells_positive (lattice : Lattice) : 0 < lattice.cells := by
  have := lattice.minimum
  omega

def left (lattice : Lattice) : Fin lattice.cells :=
  ⟨lattice.cells * lattice.position.val / lattice.length,
    (Nat.div_lt_iff_lt_mul lattice.length_positive).mpr (by
      simpa only [Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_left lattice.position.isLt lattice.cells_positive)⟩

def remainder (lattice : Lattice) : Fin lattice.length :=
  ⟨lattice.cells * lattice.position.val % lattice.length, Nat.mod_lt _ lattice.length_positive⟩

theorem coordinate (lattice : Lattice) :
    lattice.cells * lattice.position.val = lattice.left.val * lattice.length + lattice.remainder.val := by
  simpa only [left, remainder, Nat.mul_comm] using
    (Nat.div_add_mod (lattice.cells * lattice.position.val) lattice.length).symm

def right (lattice : Lattice) : Fin lattice.cells :=
  ⟨(lattice.left.val + 1) % lattice.cells, Nat.mod_lt _ lattice.cells_positive⟩

theorem right_ne_left (lattice : Lattice) : lattice.right ≠ lattice.left := by
  intro same
  have values := congrArg Fin.val same
  dsimp [right] at values
  by_cases last : lattice.left.val + 1 < lattice.cells
  · rw [Nat.mod_eq_of_lt last] at values
    omega
  · have edge : lattice.left.val + 1 = lattice.cells := by omega
    rw [edge, Nat.mod_self] at values
    have := lattice.minimum
    omega

def weight (lattice : Lattice) (cell : Fin lattice.cells) : Nat :=
  (if cell = lattice.left then lattice.length - lattice.remainder.val else 0) +
    (if cell = lattice.right then lattice.remainder.val else 0)

theorem weight_sum (lattice : Lattice) : ∑ i, lattice.weight i = lattice.length := by
  simp only [weight, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Nat.sub_add_cancel lattice.remainder.isLt.le

theorem weight_left (lattice : Lattice) :
    lattice.weight lattice.left = lattice.length - lattice.remainder.val := by
  simp [weight, Ne.symm lattice.right_ne_left]

theorem weight_right (lattice : Lattice) : lattice.weight lattice.right = lattice.remainder.val := by
  simp [weight, lattice.right_ne_left]

theorem weight_off_support (lattice : Lattice) (cell : Fin lattice.cells)
    (left : cell ≠ lattice.left) (right : cell ≠ lattice.right) : lattice.weight cell = 0 := by
  simp [weight, left, right]

noncomputable section

def domain (lattice : Lattice) : Spatial.Domain :=
  ⟨(lattice.length : ℝ) / lattice.scale,
    div_pos (by exact_mod_cast lattice.length_positive) (by exact_mod_cast lattice.scale_positive)⟩

def grid (lattice : Lattice) : Spatial.Grid lattice.domain := ⟨lattice.cells, lattice.minimum⟩

def point (lattice : Lattice) : Spatial.Position lattice.domain :=
  ((lattice.position.val : ℝ) / lattice.scale : ℝ)

def fraction (lattice : Lattice) : Set.Ico (0 : ℝ) 1 :=
  ⟨(lattice.remainder.val : ℝ) / lattice.length, by positivity,
    (div_lt_one (by exact_mod_cast lattice.length_positive)).mpr (by exact_mod_cast lattice.remainder.isLt)⟩

theorem locates (lattice : Lattice) :
    lattice.grid.center lattice.left + lattice.fraction.val * lattice.grid.spacing =
      (lattice.position.val : ℝ) / lattice.scale := by
  have coordinate : (lattice.cells : ℝ) * lattice.position.val =
      (lattice.left.val : ℝ) * lattice.length + lattice.remainder.val := by
    exact_mod_cast lattice.coordinate
  have length : (lattice.length : ℝ) ≠ 0 := by exact_mod_cast lattice.length_positive.ne'
  have scale : (lattice.scale : ℝ) ≠ 0 := by exact_mod_cast lattice.scale_positive.ne'
  have cells : (lattice.cells : ℝ) ≠ 0 := by exact_mod_cast lattice.cells_positive.ne'
  dsimp [grid, domain, Spatial.Grid.center, Spatial.Grid.spacing, fraction]
  field_simp
  nlinarith

theorem barycentric_left (lattice : Lattice) :
    (lattice.grid.barycentric lattice.point).left = lattice.left := by
  have location := congrArg (fun x : ℝ => (x : Spatial.Position lattice.domain)) lattice.locates
  rw [point, ← location]
  exact lattice.grid.barycentric_at_left lattice.left lattice.fraction

theorem barycentric_fraction (lattice : Lattice) :
    (lattice.grid.barycentric lattice.point).fraction.val = lattice.fraction.val := by
  have location := congrArg (fun x : ℝ => (x : Spatial.Position lattice.domain)) lattice.locates
  rw [point, ← location]
  exact lattice.grid.barycentric_at_fraction lattice.left lattice.fraction

theorem barycentric_weights (lattice : Lattice) (cell : Fin lattice.cells) :
    ((lattice.grid.barycentric lattice.point).weights cell : ℝ) =
      (lattice.weight cell : ℝ) / lattice.length := by
  rw [Spatial.Barycentric.weights_coe, barycentric_left, barycentric_fraction]
  have right : (lattice.grid.barycentric lattice.point).right = lattice.right := by
    simp only [Spatial.Barycentric.right, barycentric_left]
    rfl
  rw [right]
  dsimp [weight, fraction]
  rw [Nat.cast_add, add_div]
  have length : (lattice.length : ℝ) ≠ 0 := by exact_mod_cast lattice.length_positive.ne'
  split_ifs <;> simp_all [Nat.cast_sub lattice.remainder.isLt.le, sub_div]

end
end Lattice
end Navier.Release

/-- info: 'Navier.Release.Lattice' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Release.Lattice

/-- info: 'Navier.Release.Lattice.cells_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.cells_positive

/-- info: 'Navier.Release.Lattice.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.left

/-- info: 'Navier.Release.Lattice.remainder' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Release.Lattice.remainder

/-- info: 'Navier.Release.Lattice.coordinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.coordinate

/-- info: 'Navier.Release.Lattice.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.right

/-- info: 'Navier.Release.Lattice.right_ne_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.right_ne_left

/-- info: 'Navier.Release.Lattice.weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.weight

/-- info: 'Navier.Release.Lattice.weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.weight_sum

/-- info: 'Navier.Release.Lattice.weight_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.weight_left

/-- info: 'Navier.Release.Lattice.weight_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.weight_right

/-- info: 'Navier.Release.Lattice.weight_off_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.weight_off_support

/-- info: 'Navier.Release.Lattice.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.domain

/-- info: 'Navier.Release.Lattice.grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.grid

/-- info: 'Navier.Release.Lattice.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.point

/-- info: 'Navier.Release.Lattice.fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.fraction

/-- info: 'Navier.Release.Lattice.locates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.locates

/-- info: 'Navier.Release.Lattice.barycentric_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.barycentric_left

/-- info: 'Navier.Release.Lattice.barycentric_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.barycentric_fraction

/-- info: 'Navier.Release.Lattice.barycentric_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.barycentric_weights
