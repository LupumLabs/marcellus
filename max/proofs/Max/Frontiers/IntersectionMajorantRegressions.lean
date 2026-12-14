import Max.Frontiers.IntersectionMajorant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

/-! Exact controls for accumulation and for alternating fine and coarse parents. -/

namespace Max.IntersectionMajorantRegressions

open Matrix Max.MixedPairing
open scoped BigOperators

set_option autoImplicit false

private theorem coordinate_action {I X : Type*} [Fintype I] [Fintype X]
    (a : Matrix I X ℚ) (i : I → ℚ) (e : X → ℚ) :
    mixed a i e = ∑ k, ∑ l, a k l * i k * e l := by
  simp only [mixed, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem identity_energy {N : Type*} [Fintype N] [DecidableEq N] (v : N → ℚ) :
    energy (1 : Matrix N N ℚ) v = ∑ n, (v n)^2 := by
  simp only [mixed, one_mulVec, dotProduct, pow_two]

private def singleRow (n : ℕ) : Matrix (Fin 1) (Fin ((n + 1)^2)) ℚ :=
  fun _ _ => 1 / ((n : ℚ) + 1)

private theorem row_sum (n : ℕ) (k : Fin 1) :
    (∑ l, singleRow n k l) = (n : ℚ) + 1 := by
  simp only [singleRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  have scalePositive : 0 < (n : ℚ) + 1 := by positivity
  field_simp

/-- A row with (n + 1)^2 entries of size 1 / (n + 1) has exact squared
bound one. The signed omission attains it on constant coordinates. -/
theorem single_row_accumulation (n : ℕ) :
    UniformBound (-singleRow n) 1 1 1 ∧
    ∀ budgetSq, UniformBound (-singleRow n) 1 1 budgetSq → 1 ≤ budgetSq := by
  have scalePositive : 0 < (n : ℚ) + 1 := by positivity
  have entryNonnegative (k : Fin 1) (l : Fin ((n + 1)^2)) : 0 ≤ singleRow n k l :=
    div_nonneg zero_le_one scalePositive.le
  have rows (k : Fin 1) : (∑ l, singleRow n k l * 1) ≤ 1 * ((n : ℚ) + 1) := by
    simp only [mul_one, one_mul, row_sum, le_refl]
  have columns (l : Fin ((n + 1)^2)) :
      (∑ k, singleRow n k l * ((n : ℚ) + 1)) ≤ 1 * 1 := by
    simp [singleRow, scalePositive.ne']
  have checked := IntersectionMajorant.weighted_schur_squared (singleRow n)
    (fun _ => (n : ℚ) + 1) (fun _ => 1) 1 1 entryNonnegative (fun _ => scalePositive)
      (fun _ => zero_lt_one) rows columns
  refine ⟨?_, ?_⟩
  · refine IntersectionMajorant.uniform_squared (-singleRow n) 1 1 (singleRow n) 1
      (fun k l i e => (-singleRow n) k l * i k * e l) (fun i k => |i k|) (fun e l => |e l|)
      zero_le_one (by simpa only [mul_one] using checked) (coordinate_action _) ?_ ?_ ?_
    · intro k l i e
      simp [Matrix.neg_apply, abs_mul, abs_of_nonneg (entryNonnegative k l)]
    · intro i
      simp [identity_energy]
    · intro e
      simp [identity_energy]
  · intro budgetSq bound
    have probe := bound (fun _ => 1) (fun _ => 1)
    rw [coordinate_action, identity_energy, identity_energy] at probe
    simp only [Matrix.neg_apply, mul_one, Finset.sum_neg_distrib, row_sum,
      neg_sq, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one, one_mul] at probe
    apply le_of_mul_le_mul_right _ (pow_pos scalePositive 2)
    simpa only [one_mul] using probe

/-- A maximum entry squared misses the accumulated action for every n above zero. -/
theorem single_row_rejects_max_entry (n : ℕ) (positive : 0 < n) :
    ¬ UniformBound (-singleRow n) 1 1 ((1 / ((n : ℚ) + 1))^2) := by
  intro bound
  have tooSmall : (1 / ((n : ℚ) + 1))^2 < 1 := by
    have castPositive : (0 : ℚ) < n := Nat.cast_pos.mpr positive
    have less : 1 / ((n : ℚ) + 1) < 1 :=
      (div_lt_one (by positivity : 0 < (n : ℚ) + 1)).mpr (by linarith)
    simpa only [one_pow] using
      (sq_lt_sq₀ (by positivity : 0 ≤ 1 / ((n : ℚ) + 1)) zero_le_one).mpr less
  exact (not_le_of_gt tooSmall) ((single_row_accumulation n).2 _ bound)

private theorem diagonal_energy {N : Type*} [Fintype N] [DecidableEq N] (d v : N → ℚ) :
    energy (diagonal d) v = ∑ n, d n * (v n)^2 := by
  simp only [mixed, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private def parentScale (h : ℚ) (fine k : Bool) : ℚ := if k = fine then h else 1

private def parentGram (h : ℚ) (fine : Bool) : Matrix Bool Bool ℚ :=
  diagonal (fun k => (parentScale h fine k)^2)

private def maskGram (h : ℚ) : Matrix Bool Bool ℚ := diagonal (fun _ => h^2)

private def twoOmissions (h : ℚ) : Matrix Bool Bool ℚ := diagonal (fun _ => -(h^2))

private def diagonalMajorant (h : ℚ) : Matrix Bool Bool ℚ := diagonal (fun _ => h)

/-- Both omitted pieces have mass h^2. For h ≤ 1 the fine parents are on
different pieces, and each side's other parent has unit mass. -/
theorem alternating_parent_action (h : ℚ) (positive : 0 < h) :
    UniformBound (twoOmissions h) (parentGram h true) (parentGram h false) (h^2) ∧
    ∀ budgetSq, UniformBound (twoOmissions h) (parentGram h true) (parentGram h false)
      budgetSq → h^2 ≤ budgetSq := by
  have nonnegative (k l : Bool) : 0 ≤ diagonalMajorant h k l := by
    cases k <;> cases l <;> simp [diagonalMajorant, positive.le]
  have rows (k : Bool) : (∑ l, diagonalMajorant h k l * 1) ≤ h * 1 := by
    cases k <;> simp [diagonalMajorant, diagonal_apply]
  have columns (l : Bool) : (∑ k, diagonalMajorant h k l * 1) ≤ h * 1 := by
    cases l <;> simp [diagonalMajorant, diagonal_apply]
  have checked := IntersectionMajorant.weighted_schur_squared (diagonalMajorant h)
    (fun _ => 1) (fun _ => 1) h h nonnegative (fun _ => zero_lt_one) (fun _ => zero_lt_one)
      rows columns
  refine ⟨?_, ?_⟩
  · refine IntersectionMajorant.uniform_squared (twoOmissions h) (parentGram h true)
      (parentGram h false) (diagonalMajorant h) (h^2) (fun k l i e => twoOmissions h k l * i k * e l)
      (fun i k => parentScale h true k * |i k|) (fun e l => parentScale h false l * |e l|)
      (sq_nonneg _) (by simpa only [pow_two] using checked) (coordinate_action _) ?_ ?_ ?_
    · intro k l i e
      cases k <;> cases l <;>
        simp [twoOmissions, diagonalMajorant, parentScale, abs_mul,
          abs_of_nonneg (sq_nonneg h)] <;> ring_nf <;> exact le_rfl
    · intro i
      simp [parentGram, diagonal_energy, mul_pow]
    · intro e
      simp [parentGram, diagonal_energy, mul_pow]
  · intro budgetSq bound
    let first : Bool → ℚ := fun k => if k then 1 else 0
    have sharp := bound first first
    rw [coordinate_action] at sharp
    simp [parentGram, diagonal_energy, parentScale, twoOmissions,
      diagonal_apply, first] at sharp
    apply le_of_mul_le_mul_right _ (pow_pos positive 2)
    nlinarith only [sharp]

/-- The same pair has optimal separate restricted-energy factors of one. -/
theorem alternating_parent_fraction (h : ℚ) (positive : 0 < h) (atMostOne : h ≤ 1)
    (fine : Bool) :
    EnergyLe (maskGram h) (parentGram h fine) ∧
    ∀ factor : ℚ, (∀ v, energy (maskGram h) v ≤ factor * energy (parentGram h fine) v) →
      1 ≤ factor := by
  refine ⟨?_, ?_⟩
  · intro v
    rw [maskGram, parentGram, diagonal_energy, diagonal_energy]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases selected : k = fine
    · simp [parentScale, selected]
    · rw [parentScale, if_neg selected]
      exact (sq_le_sq₀ positive.le zero_le_one).mpr atMostOne
  · intro factor comparison
    let focus : Bool → ℚ := fun k => if k = fine then 1 else 0
    have tested := comparison focus
    have focused : h^2 ≤ factor * h^2 := by
      cases fine <;>
        simpa [maskGram, parentGram, diagonal_energy, parentScale, Fintype.sum_bool, focus] using tested
    apply le_of_mul_le_mul_right _ (pow_pos positive 2)
    simpa only [one_mul] using focused

end Max.IntersectionMajorantRegressions

/-- info: 'Max.IntersectionMajorantRegressions.single_row_accumulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.IntersectionMajorantRegressions.single_row_accumulation

/-- info: 'Max.IntersectionMajorantRegressions.single_row_rejects_max_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Max.IntersectionMajorantRegressions.single_row_rejects_max_entry

/-- info: 'Max.IntersectionMajorantRegressions.alternating_parent_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Max.IntersectionMajorantRegressions.alternating_parent_action

/-- info: 'Max.IntersectionMajorantRegressions.alternating_parent_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Max.IntersectionMajorantRegressions.alternating_parent_fraction
