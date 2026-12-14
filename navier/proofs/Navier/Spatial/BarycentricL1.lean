import Navier.Spatial.Barycentric
import Navier.Endpoint.Bounds

/-! Cellwise release sensitivity on the uniform physical circle. -/

namespace Navier.Spatial

set_option autoImplicit false

noncomputable section

variable {domain : Domain} {grid : Grid domain}
variable {point otherPoint : Position domain}

def Grid.vertex (grid : Grid domain) (cell : Fin grid.cells) : Fin grid.cells → ℝ :=
  fun i => if i = cell then 1 else 0

theorem Barycentric.weights_l1_same (left : Barycentric grid point)
    (right : Barycentric grid otherPoint) (same : left.left = right.left) :
    Endpoint.distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) =
      2 * |left.fraction.val - right.fraction.val| := by
  have same_right : left.right = right.right := congrArg grid.next same
  have each (i : Fin grid.cells) :
      |(left.weights i : ℝ) - right.weights i| =
        (if i = left.left then |left.fraction.val - right.fraction.val| else 0) +
        (if i = left.right then |left.fraction.val - right.fraction.val| else 0) := by
    rw [left.weights_coe, right.weights_coe, ← same, ← same_right]
    by_cases first : i = left.left
    · have second : i ≠ left.right := by
        rw [first]
        exact Ne.symm left.right_ne_left
      simp only [if_pos first, if_neg second, add_zero]
      rw [show 1 - left.fraction.val - (1 - right.fraction.val) =
        -(left.fraction.val - right.fraction.val) by ring, abs_neg]
    · by_cases second : i = left.right
      · simp only [if_neg first, if_pos second, zero_add]
      · simp [first, second]
  simp only [Endpoint.distance, each, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem Barycentric.weights_l1_left (release : Barycentric grid point) :
    Endpoint.distance (fun i => (release.weights i : ℝ)) (grid.vertex release.left) =
      2 * release.fraction.val := by
  have each (i : Fin grid.cells) :
      |(release.weights i : ℝ) - grid.vertex release.left i| =
        (if i = release.left then release.fraction.val else 0) +
        (if i = release.right then release.fraction.val else 0) := by
    rw [release.weights_coe]
    unfold Grid.vertex
    by_cases first : i = release.left
    · have second : i ≠ release.right := by
        rw [first]
        exact Ne.symm release.right_ne_left
      simp only [if_pos first, if_neg second, add_zero]
      rw [show 1 - release.fraction.val - 1 = -release.fraction.val by ring,
        abs_neg, abs_of_nonneg release.fraction.property.1]
    · by_cases second : i = release.right
      · simp only [if_neg first, if_pos second, zero_add, sub_zero,
          abs_of_nonneg release.fraction.property.1]
      · simp [first, second]
  simp only [Endpoint.distance, each, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem Barycentric.weights_l1_right (release : Barycentric grid point) :
    Endpoint.distance (fun i => (release.weights i : ℝ)) (grid.vertex release.right) =
      2 * (1 - release.fraction.val) := by
  have nonnegative : 0 ≤ 1 - release.fraction.val := sub_nonneg.mpr release.fraction.property.2.le
  have each (i : Fin grid.cells) :
      |(release.weights i : ℝ) - grid.vertex release.right i| =
        (if i = release.left then 1 - release.fraction.val else 0) +
        (if i = release.right then 1 - release.fraction.val else 0) := by
    rw [release.weights_coe]
    unfold Grid.vertex
    by_cases first : i = release.left
    · have second : i ≠ release.right := by
        rw [first]
        exact Ne.symm release.right_ne_left
      simp only [if_pos first, if_neg second, add_zero, sub_zero, abs_of_nonneg nonnegative]
    · by_cases second : i = release.right
      · simp only [if_neg first, if_pos second, zero_add]
        rw [show release.fraction.val - 1 = -(1 - release.fraction.val) by ring,
          abs_neg, abs_of_nonneg nonnegative]
      · simp [first, second]
  simp only [Endpoint.distance, each, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

theorem Barycentric.weights_l1_adjacent (left : Barycentric grid point)
    (right : Barycentric grid otherPoint) (adjacent : left.right = right.left) :
    Endpoint.distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) ≤
      2 * (1 - left.fraction.val + right.fraction.val) := by
  have triangle := Endpoint.distance_triangle (fun i => (left.weights i : ℝ))
    (grid.vertex left.right) (fun i => (right.weights i : ℝ))
  rw [left.weights_l1_right,
    Endpoint.distance_symm (grid.vertex left.right) (fun i => (right.weights i : ℝ)),
    adjacent, right.weights_l1_left] at triangle
  linarith

theorem Barycentric.weights_l1_bounded (left : Barycentric grid point)
    (right : Barycentric grid otherPoint) :
    Endpoint.distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) ≤ 2 := by
  have each (i : Fin grid.cells) : |(left.weights i : ℝ) - right.weights i| ≤
      (left.weights i : ℝ) + right.weights i := by
    simpa using abs_sub_le (left.weights i : ℝ) 0 (right.weights i : ℝ)
  have bounded := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
  have total : (1 : ℝ) + 1 = 2 := by norm_num
  simpa only [Endpoint.distance, Finset.sum_add_distrib, ← NNReal.coe_sum,
    left.weights_sum, right.weights_sum, NNReal.coe_one, total] using bounded

theorem Grid.lift_index_mod (grid : Grid domain) (cell : Fin grid.cells) (winding : ℤ) :
    ((cell.val : ℤ) + winding * grid.cells) % grid.cells = cell.val := by
  have nonnegative : (0 : ℤ) ≤ cell.val := by exact_mod_cast Nat.zero_le cell.val
  have inside : (cell.val : ℤ) < grid.cells := by exact_mod_cast cell.isLt
  simp [Int.add_emod, Int.emod_eq_of_lt nonnegative inside]

theorem Grid.lift_index_same (grid : Grid domain) (left right : Fin grid.cells) (winding : ℤ)
    (same : (right.val : ℤ) + winding * grid.cells = left.val) : right = left := by
  have reduced := congrArg (fun value : ℤ => value % grid.cells) same
  have left_mod : (left.val : ℤ) % grid.cells = left.val := by
    simpa only [zero_mul, add_zero] using grid.lift_index_mod left 0
  rw [grid.lift_index_mod right winding, left_mod] at reduced
  exact Fin.ext (by exact_mod_cast reduced)

theorem Grid.lift_index_next (grid : Grid domain) (left right : Fin grid.cells) (winding : ℤ)
    (next : (right.val : ℤ) + winding * grid.cells = (left.val : ℤ) + 1) : right = grid.next left := by
  have reduced := congrArg (fun value : ℤ => value % grid.cells) next
  rw [grid.lift_index_mod right winding] at reduced
  apply Fin.ext
  change right.val = (left.val + 1) % grid.cells
  exact_mod_cast reduced

/-- A shortest arc shorter than one spacing meets at most two affine segments. -/
theorem Barycentric.weights_l1_close (left : Barycentric grid point)
    (right : Barycentric grid otherPoint) (close : dist point otherPoint < grid.spacing) :
    Endpoint.distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) ≤
      2 * dist point otherPoint / grid.spacing := by
  obtain ⟨winding, separation⟩ := domain.exists_dist_lift
    (grid.center left.left + left.fraction.val * grid.spacing)
    (grid.center right.left + right.fraction.val * grid.spacing)
  rw [left.locates, right.locates] at separation
  let a : ℤ := left.left.val
  let b : ℤ := right.left.val + winding * grid.cells
  have lifted : (b : ℝ) * grid.spacing = grid.center right.left + winding * domain.length := by
    dsimp [b, Grid.center]
    push_cast
    rw [← grid.cover_length]
    ring
  have a_lifted : (a : ℝ) * grid.spacing = grid.center left.left := rfl
  have delta : |((a : ℝ) + left.fraction.val - ((b : ℝ) + right.fraction.val)) * grid.spacing| =
      dist point otherPoint := by
    rw [sub_mul, add_mul, add_mul, a_lifted, lifted]
    have reordered : grid.center right.left + winding * domain.length +
        right.fraction.val * grid.spacing = grid.center right.left +
          right.fraction.val * grid.spacing + winding * domain.length := by ring
    rw [reordered]
    exact separation
  have near := close
  rw [← delta, abs_mul, abs_of_pos grid.spacing_positive] at near
  have short : |(a : ℝ) + left.fraction.val - ((b : ℝ) + right.fraction.val)| < 1 := by
    by_contra denied
    have multiplied := mul_le_mul_of_nonneg_right (le_of_not_gt denied) grid.spacing_positive.le
    linarith
  have bounds := abs_lt.mp short
  have low : (a : ℝ) - 2 < b := by linarith [left.fraction.property.1, right.fraction.property.2]
  have high : (b : ℝ) < a + 2 := by linarith [left.fraction.property.2, right.fraction.property.1]
  have low_int : a - 2 < b := by exact_mod_cast low
  have high_int : b < a + 2 := by exact_mod_cast high
  have cases : b = a ∨ b = a + 1 ∨ a = b + 1 := by omega
  rcases cases with same | next | previous
  · have indices : right.left = left.left := grid.lift_index_same left.left right.left winding same
    rw [left.weights_l1_same right indices.symm]
    have length : dist point otherPoint = |left.fraction.val - right.fraction.val| * grid.spacing := by
      rw [← delta, same]
      simp only [add_sub_add_left_eq_sub, abs_mul, abs_of_pos grid.spacing_positive]
    rw [length, ← mul_assoc, mul_div_cancel_right₀ _ grid.spacing_positive.ne']
  · have indices : right.left = left.right := grid.lift_index_next left.left right.left winding next
    have estimate := left.weights_l1_adjacent right indices.symm
    have length : dist point otherPoint = (1 - left.fraction.val + right.fraction.val) * grid.spacing := by
      rw [← delta, next]
      push_cast
      have factor : (a : ℝ) + left.fraction.val - ((a : ℝ) + 1 + right.fraction.val) ≤ 0 := by
        linarith [left.fraction.property.2, right.fraction.property.1]
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg factor grid.spacing_positive.le)]
      ring
    rw [length, ← mul_assoc, mul_div_cancel_right₀ _ grid.spacing_positive.ne']
    exact estimate
  · have reverse : (left.left.val : ℤ) + (-winding) * grid.cells = (right.left.val : ℤ) + 1 := by
      dsimp [a, b] at previous
      linarith
    have indices : left.left = right.right := grid.lift_index_next right.left left.left (-winding) reverse
    have estimate := right.weights_l1_adjacent left indices.symm
    rw [Endpoint.distance_symm] at estimate
    have length : dist point otherPoint = (1 - right.fraction.val + left.fraction.val) * grid.spacing := by
      rw [← delta, previous]
      push_cast
      have factor : (b : ℝ) + 1 + left.fraction.val - ((b : ℝ) + right.fraction.val) ≥ 0 := by
        linarith [right.fraction.property.2, left.fraction.property.1]
      rw [abs_of_nonneg (mul_nonneg factor grid.spacing_positive.le)]
      ring
    rw [length, ← mul_assoc, mul_div_cancel_right₀ _ grid.spacing_positive.ne']
    exact estimate

theorem Barycentric.weights_l1 (left : Barycentric grid point)
    (right : Barycentric grid otherPoint) :
    Endpoint.distance (fun i => (left.weights i : ℝ)) (fun i => (right.weights i : ℝ)) ≤
      min 2 (2 * dist point otherPoint / grid.spacing) := by
  apply le_min (left.weights_l1_bounded right)
  by_cases close : dist point otherPoint < grid.spacing
  · exact left.weights_l1_close right close
  · apply (left.weights_l1_bounded right).trans
    apply (le_div_iff₀ grid.spacing_positive).mpr
    linarith [le_of_not_gt close]

end

/-- info: 'Navier.Spatial.Grid.vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grid.vertex

/-- info: 'Navier.Spatial.Barycentric.weights_l1_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1_same

/-- info: 'Navier.Spatial.Barycentric.weights_l1_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1_left

/-- info: 'Navier.Spatial.Barycentric.weights_l1_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1_right

/-- info: 'Navier.Spatial.Barycentric.weights_l1_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1_adjacent

/-- info: 'Navier.Spatial.Barycentric.weights_l1_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1_bounded

/-- info: 'Navier.Spatial.Grid.lift_index_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grid.lift_index_mod

/-- info: 'Navier.Spatial.Grid.lift_index_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grid.lift_index_same

/-- info: 'Navier.Spatial.Grid.lift_index_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Grid.lift_index_next

/-- info: 'Navier.Spatial.Barycentric.weights_l1_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1_close

/-- info: 'Navier.Spatial.Barycentric.weights_l1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Barycentric.weights_l1

end Navier.Spatial
