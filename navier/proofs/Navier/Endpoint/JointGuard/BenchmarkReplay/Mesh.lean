import Navier.Endpoint.JointGuard.BenchmarkReplay.Compute
import Navier.Endpoint.JointGuard.Overlap
import Mathlib.Algebra.BigOperators.Fin

/-! Physical overlap of the registered alternating grids. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

@[simp] theorem registeredFace_zero (N : ℕ) (shifted : Bool) : registeredFace N shifted 0 = 0 := by
  simp [registeredFace_eq]

@[simp] theorem registeredFace_last (N : ℕ) (shifted : Bool) : registeredFace N shifted N = 3 * N := by
  simp [registeredFace_eq]

theorem registeredFace_strictMono (N : ℕ) (shifted : Bool) : StrictMono (registeredFace N shifted) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have left := (registeredFace_bounds N shifted i).2
  have right := (registeredFace_bounds N shifted (i + 1)).1
  omega

theorem registeredCell_left_lt_right (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredCell N positive shifted i).left < (registeredCell N positive shifted i).right := by
  obtain ⟨left, right⟩ := registeredCell_endpoints N positive shifted i
  rw [left, right]
  exact registeredFace_strictMono N shifted (Nat.lt_succ_self _)

private theorem registeredCell_right_le (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    (registeredCell N positive shifted i).right ≤ 3 * N := by
  rw [(registeredCell_endpoints N positive shifted i).2, ← registeredFace_last N shifted]
  exact (registeredFace_strictMono N shifted).monotone (Nat.succ_le_of_lt i.isLt)

private def clampFace (left right t : ℕ) : ℕ := min right (max left t)

private theorem clampFace_monotone (left right : ℕ) : Monotone (clampFace left right) :=
  fun _ _ ordered => min_le_min le_rfl (max_le_max le_rfl ordered)

/-- The part of the old cell inside the target cell is the difference of its clamped faces. -/
private theorem overlap_eq_clamped (old target : RegisteredCell)
    (oldOrdered : old.left ≤ old.right) (targetOrdered : target.left ≤ target.right) :
    (overlapUnits old target : ℝ) = (clampFace target.left target.right old.right : ℝ) -
      (clampFace target.left target.right old.left : ℝ) := by
  have units : overlapUnits old target =
      clampFace target.left target.right old.right - clampFace target.left target.right old.left := by
    unfold overlapUnits clampFace
    omega
  rw [units, Nat.cast_sub (clampFace_monotone target.left target.right oldOrdered)]

private theorem sum_overlapUnits (N : ℕ) (positive : 0 < N) (shifted : Bool)
    (target : RegisteredCell) (ordered : target.left ≤ target.right) (inside : target.right ≤ 3 * N) :
    (∑ i : Fin N, (overlapUnits (registeredCell N positive shifted i) target : ℝ)) =
      ((target.right - target.left : ℕ) : ℝ) := by
  let clamped (i : ℕ) : ℝ := clampFace target.left target.right (registeredFace N shifted i)
  calc
    _ = ∑ i : Fin N, (clamped (i.val + 1) - clamped i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨left, right⟩ := registeredCell_endpoints N positive shifted i
      rw [overlap_eq_clamped _ _ (registeredCell_left_lt_right N positive shifted i).le ordered]
      simp only [clamped, left, right]
    _ = clamped N - clamped 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => clamped (i + 1) - clamped i), Finset.sum_range_sub]
    _ = _ := by
      simp only [clamped, registeredFace_last, registeredFace_zero, clampFace,
        max_eq_right (ordered.trans inside), min_eq_left inside, max_eq_left (Nat.zero_le target.left),
        min_eq_right ordered, Nat.cast_sub ordered]

noncomputable section

private def cellMass (N : ℕ) (cell : RegisteredCell) : ℝ :=
  ((cell.right - cell.left : ℕ) : ℝ) / (3 * (N : ℝ))

private def intersectionMass (N : ℕ) (old target : RegisteredCell) : ℝ :=
  (overlapUnits old target : ℝ) / (3 * (N : ℝ))

private theorem intersectionMass_comm (N : ℕ) (old target : RegisteredCell) :
    intersectionMass N old target = intersectionMass N target old := by
  simp only [intersectionMass, overlapUnits, min_comm, max_comm]

private theorem cellMass_pos (N : ℕ) (positive : 0 < N) (shifted : Bool) (i : Fin N) :
    0 < cellMass N (registeredCell N positive shifted i) := by
  have orderReal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast positive
  have width := Nat.sub_pos_of_lt (registeredCell_left_lt_right N positive shifted i)
  exact div_pos (by exact_mod_cast width) (by positivity)

private theorem sum_intersectionMass (N : ℕ) (positive : 0 < N) (oldShifted newShifted : Bool)
    (j : Fin N) :
    (∑ i : Fin N, intersectionMass N (registeredCell N positive oldShifted i)
      (registeredCell N positive newShifted j)) = cellMass N (registeredCell N positive newShifted j) := by
  simp only [intersectionMass, cellMass, ← Finset.sum_div]
  rw [sum_overlapUnits N positive oldShifted _ (registeredCell_left_lt_right N positive newShifted j).le
    (registeredCell_right_le N positive newShifted j)]

/-- The conservative transfer geometry used when switching between the two registered meshes. -/
def registeredOverlap (N : ℕ) (positive : 0 < N) (oldShifted : Bool) : Overlap (Fin N) (Fin N) where
  oldMass i := cellMass N (registeredCell N positive oldShifted i)
  newMass j := cellMass N (registeredCell N positive (!oldShifted) j)
  intersection j i := intersectionMass N (registeredCell N positive oldShifted i)
    (registeredCell N positive (!oldShifted) j)
  oldMass_pos := cellMass_pos N positive oldShifted
  newMass_pos := cellMass_pos N positive (!oldShifted)
  intersection_nonneg _ _ := div_nonneg (Nat.cast_nonneg _) (by positivity)
  row_mass := sum_intersectionMass N positive oldShifted (!oldShifted)
  column_mass i := by
    simp_rw [intersectionMass_comm N (registeredCell N positive oldShifted i)]
    exact sum_intersectionMass N positive (!oldShifted) oldShifted i

theorem registeredOverlap_oldMass (N : ℕ) (positive : 0 < N) (oldShifted : Bool) (i : Fin N) :
    (registeredOverlap N positive oldShifted).oldMass i =
      let old := registeredCell N positive oldShifted i
      ((old.right - old.left : ℕ) : ℝ) / (3 * (N : ℝ)) := rfl

theorem registeredOverlap_newMass (N : ℕ) (positive : 0 < N) (oldShifted : Bool) (j : Fin N) :
    (registeredOverlap N positive oldShifted).newMass j =
      let target := registeredCell N positive (!oldShifted) j
      ((target.right - target.left : ℕ) : ℝ) / (3 * (N : ℝ)) := rfl

theorem registeredOverlap_intersection (N : ℕ) (positive : 0 < N) (oldShifted : Bool) (j i : Fin N) :
    (registeredOverlap N positive oldShifted).intersection j i =
      (overlapUnits (registeredCell N positive oldShifted i)
        (registeredCell N positive (!oldShifted) j) : ℝ) / (3 * (N : ℝ)) := rfl

/-- Averages use the physical intersection divided by the target-cell volume. -/
theorem registeredOverlap_weight (N : ℕ) (positive : 0 < N) (oldShifted : Bool) (j i : Fin N) :
    (registeredOverlap N positive oldShifted).weight j i =
      let target := registeredCell N positive (!oldShifted) j
      (overlapUnits (registeredCell N positive oldShifted i) target : ℝ) /
        ((target.right - target.left : ℕ) : ℝ) := by
  have orderReal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast positive
  have scale : (3 * (N : ℝ)) ≠ 0 := by positivity
  rw [Overlap.weight, registeredOverlap_intersection, registeredOverlap_newMass]
  exact div_div_div_cancel_right₀ scale _ _

end

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
