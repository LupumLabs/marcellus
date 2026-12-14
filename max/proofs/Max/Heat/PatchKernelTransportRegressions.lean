import Max.Heat.PatchKernelTransport
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Small raw row errors can hide a large change of the feasible space. -/

namespace Max.PatchKernelTransportRegressions

open Matrix Max.MixedPairing Max.PatchComplement Max.PatchKernelTransport

set_option autoImplicit false

private abbrev Edge := Fin 2
private abbrev Test := Fin 1

private def row (a b : ℝ) : Matrix Test Edge ℝ := !![a, b]
private def column (a b : ℝ) : Matrix Edge Test ℝ := !![a; b]
private def graph : Matrix Edge Edge ℝ := 1
private def cut : Matrix Edge Edge ℝ := !![0, 0; 0, 1]

private theorem row_eval (a b : ℝ) (q : Edge → ℝ) :
    row a b *ᵥ q = ![a * q 0 + b * q 1] := by
  funext i
  fin_cases i
  simp [row, mulVec, dotProduct, Fin.sum_univ_two]

private theorem row_kernel (a b : ℝ) (q : Edge → ℝ) :
    row a b *ᵥ q = 0 ↔ a * q 0 + b * q 1 = 0 := by
  rw [row_eval]
  constructor
  · intro zero
    exact congrFun zero 0
  · intro zero
    funext i
    fin_cases i
    exact zero

private theorem graph_energy (q : Edge → ℝ) : energy graph q = q 0 ^ 2 + q 1 ^ 2 := by
  simp [graph, mixed, dotProduct, Fin.sum_univ_two, pow_two]

private theorem cut_energy (q : Edge → ℝ) : energy cut q = q 1 ^ 2 := by
  simp [cut, mixed, mulVec, dotProduct, Fin.sum_univ_two, pow_two]

private theorem nominal_zero (b : ℝ) (hb : b ≠ 0) : KernelEnergyBound graph cut (row 0 b) 0 := by
  intro q feasible
  have h := (row_kernel 0 b q).mp feasible
  have coordinate : q 1 = 0 := (mul_eq_zero.mp (by simpa using h)).resolve_left hb
  simp [cut_energy, coordinate]

/-- Both rows have right inverses as their raw defect tends to zero. The
nominal check accepts zero cut energy, while the true kernel attains one. -/
theorem small_full_rank_row_defect {scale : ℝ} (positive : 0 < scale) :
    row scale 0 * column scale⁻¹ 0 = 1 ∧ row 0 scale * column 0 scale⁻¹ = 1 ∧
      (∀ q, energy (1 : Matrix Test Test ℝ) ((row 0 scale - row scale 0) *ᵥ q) ≤
        2 * scale ^ 2 * energy graph q) ∧
      KernelEnergyBound graph cut (row 0 scale) 0 ∧
      (∀ fraction, KernelEnergyBound graph cut (row scale 0) fraction → 1 ≤ fraction) := by
  refine ⟨?_, ?_, ?_, nominal_zero scale positive.ne', ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [row, column, mul_apply, Fin.sum_univ_two, positive.ne']
  · ext i j
    fin_cases i
    fin_cases j
    simp [row, column, mul_apply, Fin.sum_univ_two, positive.ne']
  · intro q
    rw [sub_mulVec, row_eval, row_eval, graph_energy]
    simp [mixed, dotProduct]
    have dual := mul_nonneg (sq_nonneg scale) (sq_nonneg (q 0 + q 1))
    nlinarith only [dual]
  · intro fraction accepted
    have feasible : row scale 0 *ᵥ ![0, 1] = 0 := (row_kernel _ _ _).mpr (by simp)
    simpa [cut_energy, graph_energy] using accepted ![0, 1] feasible

private theorem lifted_defect (a b c d x y : ℝ) (q : Edge → ℝ) :
    column x y *ᵥ ((row a b - row c d) *ᵥ q) =
      ![x * ((a - c) * q 0 + (b - d) * q 1),
        y * ((a - c) * q 0 + (b - d) * q 1)] := by
  have scalar : a * q 0 + b * q 1 - (c * q 0 + d * q 1) =
      (a - c) * q 0 + (b - d) * q 1 := by ring
  rw [sub_mulVec, row_eval, row_eval]
  funext i
  fin_cases i <;> simp [column, mulVec, dotProduct, Pi.sub_apply, scalar]

/-- A graph-orthogonal lift charges the exact fraction for a tilted row.
The attained ratio tests the non-strict comparison. -/
theorem tilted_row_exact_threshold :
    KernelEnergyBound graph cut (row (-3 / 4) 1) (9 / 25) ∧
      ∀ fraction, KernelEnergyBound graph cut (row (-3 / 4) 1) fraction → 9 / 25 ≤ fraction := by
  constructor
  · have bound := energy_le_on_true_kernel graph cut (row (-3 / 4) 1) (row 0 1) (column 0 1)
      (nominal := 0) (drift := 3 / 5)
    suffices KernelEnergyBound graph cut (row (-3 / 4) 1) ((0 + 3 / 5) ^ 2) by
      convert this using 1
      norm_num
    apply bound (by norm_num) (by norm_num)
    · exact isSymm_one
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [cut]
    · intro q
      rw [cut_energy]
      exact sq_nonneg _
    · intro q
      rw [cut_energy, graph_energy]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · ext i j
      fin_cases i
      fin_cases j
      norm_num [row, column, mul_apply, Fin.sum_univ_two]
    · intro u w feasible
      have hu := (row_kernel 0 1 u).mp feasible
      simp [graph, mixed, column, dotProduct, mulVec, Fin.sum_univ_two] at hu ⊢
      simp [hu]
    · simpa using nominal_zero 1 one_ne_zero
    · intro q feasible
      have equality := (row_kernel _ _ q).mp feasible
      rw [lifted_defect, graph_energy, graph_energy]
      have coordinate : q 1 = (3 / 4 : ℝ) * q 0 := by linarith only [equality]
      simp [coordinate]
      ring_nf
      exact le_rfl
  · intro fraction accepted
    have feasible : row (-3 / 4) 1 *ᵥ ![4, 3] = 0 := (row_kernel _ _ _).mpr (by norm_num)
    have upper := accepted ![4, 3] feasible
    norm_num [cut_energy, graph_energy] at upper
    linarith only [upper]

end Max.PatchKernelTransportRegressions

/-- info: 'Max.PatchKernelTransportRegressions.small_full_rank_row_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchKernelTransportRegressions.small_full_rank_row_defect

/-- info: 'Max.PatchKernelTransportRegressions.tilted_row_exact_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PatchKernelTransportRegressions.tilted_row_exact_threshold
