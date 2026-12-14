import Navier.Release.Lattice
import Navier.Endpoint.Bounds
import Mathlib.Algebra.BigOperators.Field

/-! Complete-field integer residuals denote the physical barycentric reset error. -/

namespace Navier.Release.Lattice

open scoped NNReal

def difference (lattice : Lattice) (source candidate : Fin lattice.cells → Nat)
    (cell : Fin lattice.cells) : Int := (candidate cell : Int) - source cell

def cellError (lattice : Lattice) (stock : Nat) (source candidate : Fin lattice.cells → Nat)
    (cell : Fin lattice.cells) : Int :=
  lattice.length * lattice.difference source candidate cell - (stock : Int) * lattice.weight cell

def numerator (lattice : Lattice) (stock : Nat) (source candidate : Fin lattice.cells → Nat) : Nat :=
  ∑ i, (lattice.cellError stock source candidate i).natAbs

def offSupport (lattice : Lattice) (source candidate : Fin lattice.cells → Nat) : Nat :=
  ∑ i, if i = lattice.left ∨ i = lattice.right then 0 else (lattice.difference source candidate i).natAbs

theorem difference_bound (lattice : Lattice) (bound : Nat) (source candidate : Fin lattice.cells → Nat)
    (source_bound : ∀ i, source i ≤ bound) (candidate_bound : ∀ i, candidate i ≤ bound)
    (cell : Fin lattice.cells) : |lattice.difference source candidate cell| ≤ (bound : Int) := by
  rw [abs_le]
  dsimp [difference]
  have := source_bound cell
  have := candidate_bound cell
  constructor <;> omega

theorem offSupport_bound (lattice : Lattice) (bound : Nat) (source candidate : Fin lattice.cells → Nat)
    (source_bound : ∀ i, source i ≤ bound) (candidate_bound : ∀ i, candidate i ≤ bound) :
    lattice.offSupport source candidate ≤ lattice.cells * bound := by
  calc
    _ ≤ ∑ _i : Fin lattice.cells, bound := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact Nat.zero_le _
      · have estimate := lattice.difference_bound bound source candidate source_bound candidate_bound i
        rw [← Int.natCast_natAbs] at estimate
        exact_mod_cast estimate
    _ = _ := by simp

theorem numerator_factored (lattice : Lattice) (stock : Nat) (source candidate : Fin lattice.cells → Nat) :
    lattice.numerator stock source candidate = lattice.length * lattice.offSupport source candidate +
      (lattice.length * lattice.difference source candidate lattice.left -
        (stock : Int) * (lattice.length - lattice.remainder.val : Nat)).natAbs +
      (lattice.length * lattice.difference source candidate lattice.right -
        (stock : Int) * lattice.remainder.val).natAbs := by
  have decomposed (i : Fin lattice.cells) :
      (lattice.cellError stock source candidate i).natAbs =
        lattice.length * (if i = lattice.left ∨ i = lattice.right then 0
          else (lattice.difference source candidate i).natAbs) +
        (if i = lattice.left then (lattice.cellError stock source candidate lattice.left).natAbs else 0) +
        (if i = lattice.right then (lattice.cellError stock source candidate lattice.right).natAbs else 0) := by
    by_cases left : i = lattice.left
    · subst i
      simp [Ne.symm lattice.right_ne_left]
    · by_cases right : i = lattice.right
      · subst i
        simp [lattice.right_ne_left]
      · simp [left, right, cellError, lattice.weight_off_support i left right, Int.natAbs_mul]
  unfold numerator
  conv_lhs => arg 2; ext i; rw [decomposed i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [cellError, cellError, lattice.weight_left, lattice.weight_right]
  rfl

theorem numerator_bound (lattice : Lattice) (stock bound : Nat) (source candidate : Fin lattice.cells → Nat)
    (source_bound : ∀ i, source i ≤ bound) (candidate_bound : ∀ i, candidate i ≤ bound) :
    lattice.numerator stock source candidate ≤ lattice.length * (lattice.cells * bound + stock) := by
  have each (i : Fin lattice.cells) :
      (lattice.cellError stock source candidate i).natAbs ≤
        lattice.length * bound + stock * lattice.weight i := by
    have diff := lattice.difference_bound bound source candidate source_bound candidate_bound i
    have estimate := abs_sub (lattice.length * lattice.difference source candidate i)
      ((stock : Int) * lattice.weight i)
    simp only [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at estimate
    have bounded := estimate.trans
      (add_le_add (mul_le_mul_of_nonneg_left diff (Int.natCast_nonneg lattice.length)) le_rfl)
    change |lattice.cellError stock source candidate i| ≤ _ at bounded
    rw [← Int.natCast_natAbs] at bounded
    exact_mod_cast bounded
  calc
    _ ≤ ∑ i, (lattice.length * bound + stock * lattice.weight i) := Finset.sum_le_sum fun i _ => each i
    _ = lattice.length * (lattice.cells * bound + stock) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, lattice.weight_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      ring

theorem numerator_empty_candidate (lattice : Lattice) (stock : Nat) (source : Fin lattice.cells → Nat) :
    lattice.numerator stock source (fun _ => 0) = lattice.length * ((∑ i, source i) + stock) := by
  have each (i : Fin lattice.cells) : lattice.cellError stock source (fun _ => 0) i =
      -((lattice.length * source i + stock * lattice.weight i : Nat) : Int) := by
    simp only [cellError, difference, Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_mul]
    ring
  simp only [numerator, each, Int.natAbs_neg, Int.natAbs_natCast, Finset.sum_add_distrib,
    ← Finset.mul_sum, lattice.weight_sum]
  ring

theorem numerator_capacity (lattice : Lattice) (stock bound : Nat) (source candidate : Fin lattice.cells → Nat)
    (positive : 0 < bound) (maximum : lattice.cells ≤ 64) (length : lattice.length ≤ bound)
    (stock_bound : stock ≤ bound) (source_bound : ∀ i, source i ≤ bound)
    (candidate_bound : ∀ i, candidate i ≤ bound) :
    lattice.numerator stock source candidate < 128 * (bound * bound) := by
  calc
    _ ≤ lattice.length * (lattice.cells * bound + stock) :=
      lattice.numerator_bound stock bound source candidate source_bound candidate_bound
    _ ≤ bound * (64 * bound + bound) := Nat.mul_le_mul length
      (Nat.add_le_add (Nat.mul_le_mul_right bound maximum) stock_bound)
    _ = 65 * (bound * bound) := by ring
    _ < 128 * (bound * bound) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos positive positive)

noncomputable section

def values (lattice : Lattice) (field : Fin lattice.cells → Nat) : Fin lattice.cells → ℝ :=
  fun i => (field i : ℝ) / lattice.scale

def stockValue (lattice : Lattice) (stock : Nat) : ℝ≥0 := ⟨(stock : ℝ) / lattice.scale, by positivity⟩

theorem cellError_denotes (lattice : Lattice) (stock : Nat) (source candidate : Fin lattice.cells → Nat)
    (cell : Fin lattice.cells) :
    (lattice.cellError stock source candidate cell : ℝ) / ((lattice.scale : ℝ) * lattice.length) =
      lattice.values candidate cell -
        (lattice.grid.barycentric lattice.point).reset (lattice.stockValue stock) (lattice.values source) cell := by
  simp only [cellError, difference, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Spatial.Barycentric.reset, Spatial.Barycentric.amounts, NNReal.coe_mul,
    lattice.barycentric_weights]
  change ((lattice.length : ℝ) * ((candidate cell : ℝ) - source cell) -
      (stock : ℝ) * lattice.weight cell) / ((lattice.scale : ℝ) * lattice.length) =
    (candidate cell : ℝ) / lattice.scale - ((source cell : ℝ) / lattice.scale +
      ((stock : ℝ) / lattice.scale) * ((lattice.weight cell : ℝ) / lattice.length))
  have length : (lattice.length : ℝ) ≠ 0 := by exact_mod_cast lattice.length_positive.ne'
  have scale : (lattice.scale : ℝ) ≠ 0 := by exact_mod_cast lattice.scale_positive.ne'
  field_simp
  ring

theorem numerator_denotes (lattice : Lattice) (stock : Nat) (source candidate : Fin lattice.cells → Nat) :
    (lattice.numerator stock source candidate : ℝ) / ((lattice.scale : ℝ) * lattice.length) =
      Endpoint.distance (lattice.values candidate)
        ((lattice.grid.barycentric lattice.point).reset (lattice.stockValue stock) (lattice.values source)) := by
  simp only [numerator, Nat.cast_sum, Finset.sum_div, Endpoint.distance]
  apply Finset.sum_congr rfl
  intro i _
  have positive : 0 < (lattice.scale : ℝ) * lattice.length :=
    mul_pos (by exact_mod_cast lattice.scale_positive) (by exact_mod_cast lattice.length_positive)
  rw [← lattice.cellError_denotes stock source candidate i, abs_div,
    abs_of_pos positive, Nat.cast_natAbs, Int.cast_abs]

theorem numerator_zero_iff (lattice : Lattice) (stock : Nat) (source candidate : Fin lattice.cells → Nat) :
    lattice.numerator stock source candidate = 0 ↔ lattice.values candidate =
      (lattice.grid.barycentric lattice.point).reset (lattice.stockValue stock) (lattice.values source) := by
  have positive : 0 < (lattice.scale : ℝ) * lattice.length :=
    mul_pos (by exact_mod_cast lattice.scale_positive) (by exact_mod_cast lattice.length_positive)
  have same := Endpoint.distance_zero_iff (lattice.values candidate)
    ((lattice.grid.barycentric lattice.point).reset (lattice.stockValue stock) (lattice.values source))
  rw [← lattice.numerator_denotes] at same
  simpa only [div_eq_zero_iff, Nat.cast_eq_zero, positive.ne', or_false] using same

end
end Navier.Release.Lattice

/-- info: 'Navier.Release.Lattice.difference' does not depend on any axioms -/
#guard_msgs in
#print axioms Navier.Release.Lattice.difference

/-- info: 'Navier.Release.Lattice.cellError' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.cellError

/-- info: 'Navier.Release.Lattice.numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator

/-- info: 'Navier.Release.Lattice.offSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.offSupport

/-- info: 'Navier.Release.Lattice.difference_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.difference_bound

/-- info: 'Navier.Release.Lattice.offSupport_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.offSupport_bound

/-- info: 'Navier.Release.Lattice.numerator_factored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator_factored

/-- info: 'Navier.Release.Lattice.numerator_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator_bound

/-- info: 'Navier.Release.Lattice.numerator_empty_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator_empty_candidate

/-- info: 'Navier.Release.Lattice.numerator_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator_capacity

/-- info: 'Navier.Release.Lattice.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.values

/-- info: 'Navier.Release.Lattice.stockValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.stockValue

/-- info: 'Navier.Release.Lattice.cellError_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.cellError_denotes

/-- info: 'Navier.Release.Lattice.numerator_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator_denotes

/-- info: 'Navier.Release.Lattice.numerator_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Release.Lattice.numerator_zero_iff
