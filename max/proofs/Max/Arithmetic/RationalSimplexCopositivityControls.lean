import Max.Arithmetic.RationalSimplexCopositivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Two three-coordinate examples with a singular family of full-support minima.
Their least retained values are `-1` and `0`, both attained on a two-coordinate support. -/

namespace Max.RationalSimplexCopositivity.Controls

open Matrix
open scoped BigOperators

set_option autoImplicit false

/-- Rows 1 and 2 coincide, and the form depends only on the sum of their coordinates. -/
def flatMatrix (a : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![a, a - 2, a - 2; a - 2, a, a; a - 2, a, a]

private theorem flatMatrix_symmetric (a : ℚ) : (flatMatrix a).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def fullWeights : Fin 3 → ℚ := ![1 / 2, 1 / 4, 1 / 4]

/-- The positive full-support stationary point has a singular bordered system. -/
theorem full_support_stationary_and_singular (a : ℚ) :
    (∀ i, 0 < fullWeights i) ∧
      borderedMatrix (flatMatrix a) *ᵥ borderedVector fullWeights (a - 1) =
        borderedVector 0 1 ∧
      (borderedMatrix (flatMatrix a)).det = 0 := by
  refine ⟨by decide +kernel, (solves_bordered_iff _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · funext i
    fin_cases i <;>
      norm_num [flatMatrix, fullWeights, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two] <;>
      ring
  · norm_num [fullWeights, Fin.sum_univ_three, Matrix.cons_val_two]
  · apply Matrix.det_zero_of_row_eq (show (some (1 : Fin 3)) ≠ some 2 by decide)
    funext j
    cases j with
    | none => rfl
    | some j => fin_cases j <;> rfl

private def pair : Finset (Fin 3) := {0, 1}

private def halfWeights : pair → ℚ := fun _ => 1 / 2

private def negativeCandidate : Retained (flatMatrix 0) pair :=
  ⟨halfWeights, -1, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def zeroCandidate : Retained (flatMatrix 1) pair :=
  ⟨halfWeights, 0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem simplex_lower_bound (a : ℚ) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    (a : ℝ) - 1 ≤ quadratic ((flatMatrix a).map (Rat.castHom ℝ)) x := by
  have hsum := hx.2
  rw [Fin.sum_univ_three] at hsum
  have hrest : x 1 + x 2 = 1 - x 0 := by linarith
  have hvalue : quadratic ((flatMatrix a).map (Rat.castHom ℝ)) x =
      (a : ℝ) * (x 0 + x 1 + x 2) ^ 2 - 4 * x 0 * (x 1 + x 2) := by
    norm_num [quadratic, flatMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_two, Rat.castHom, Rat.cast_sub]
    ring
  rw [hvalue, hsum, hrest]
  nlinarith [sq_nonneg (2 * x 0 - 1)]

theorem full_support_minimum (a : ℚ) :
    (fun i => (fullWeights i : ℝ)) ∈ stdSimplex ℝ (Fin 3) ∧
      IsMinOn (quadratic ((flatMatrix a).map (Rat.castHom ℝ))) (stdSimplex ℝ (Fin 3))
        (fun i => (fullWeights i : ℝ)) := by
  obtain ⟨hpositive, hsol, _⟩ := full_support_stationary_and_singular a
  have hsum := (solves_bordered_iff _ _ _).mp hsol |>.2
  refine ⟨⟨fun i => Rat.cast_pos.mpr (hpositive i) |>.le, ?_⟩, ?_⟩
  · change (∑ i, (fullWeights i : ℝ)) = 1
    rw [← Rat.cast_sum, hsum, Rat.cast_one]
  · intro x hx
    change quadratic _ (fun i => (fullWeights i : ℝ)) ≤ quadratic _ x
    rw [← cast_quadratic, quadratic_eq_multiplier hsol, Rat.cast_sub, Rat.cast_one]
    exact simplex_lower_bound a hx

theorem negative_singleton_value (i : Fin 3) (c : Retained (flatMatrix 0) {i}) :
    c.value = 0 := by
  have hzero : principal (flatMatrix 0) {i} = 0 := by
    ext r s
    have hr : (r : Fin 3) = i := Finset.mem_singleton.mp r.property
    have hs : (s : Fin 3) = i := Finset.mem_singleton.mp s.property
    change flatMatrix 0 r s = 0
    rw [hr, hs]
    fin_cases i <;> rfl
  rw [← quadratic_eq_multiplier c.solves, hzero]
  simp [quadratic]

/-- Skipping the singular full support still gives the negative global minimum, even though
every singleton has value zero. -/
theorem negative_flat_minimum :
    ∃ (S : Finset (Fin 3)) (c : Retained (flatMatrix 0) S),
      S.card = 2 ∧ c.value = -1 ∧
        ∀ (T : Finset (Fin 3)) (d : Retained (flatMatrix 0) T), c.value ≤ d.value := by
  refine ⟨pair, negativeCandidate, by decide +kernel, rfl,
    (negativeCandidate.isMinOn_iff_le_all (flatMatrix_symmetric 0)).mp ?_⟩
  intro x hx
  change quadratic _ (fun i => (negativeCandidate.point i : ℝ)) ≤ quadratic _ x
  rw [negativeCandidate.real_point_value]
  simpa [negativeCandidate] using simplex_lower_bound 0 hx

/-- The zero-valued singular family also has a retained minimizer on a smaller support. -/
theorem zero_flat_minimum :
    ∃ (S : Finset (Fin 3)) (c : Retained (flatMatrix 1) S),
      S.card = 2 ∧ c.value = 0 ∧
        ∀ (T : Finset (Fin 3)) (d : Retained (flatMatrix 1) T), c.value ≤ d.value := by
  refine ⟨pair, zeroCandidate, by decide +kernel, rfl,
    (zeroCandidate.isMinOn_iff_le_all (flatMatrix_symmetric 1)).mp ?_⟩
  intro x hx
  change quadratic _ (fun i => (zeroCandidate.point i : ℝ)) ≤ quadratic _ x
  rw [zeroCandidate.real_point_value]
  simpa [zeroCandidate] using simplex_lower_bound 1 hx

end Max.RationalSimplexCopositivity.Controls
