import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Signed support bounds for a finite corrector edge and the initial N64 certificate. -/

namespace Navier.ChronologicalCorrelation

open Matrix
open scoped BigOperators

section Box

variable {K ι κ : Type*} [CommRing K] [LinearOrder K]

/-- The box of arrays within a common component radius of some full constant. -/
def InConstantBox (u : ι → K) (radius : K) : Prop :=
  0 ≤ radius ∧ ∃ center, ∀ i, |u i - center| ≤ radius

variable [Fintype ι] [Fintype κ]

def rowL1 (z : ι → K) : K := ∑ i, |z i|

omit [LinearOrder K] in
private theorem dotProduct_const_eq_zero {z : ι → K} (zeroSum : ∑ i, z i = 0)
    (center : K) : z ⬝ᵥ (fun _ => center) = 0 := by
  rw [dotProduct, ← Finset.sum_mul, zeroSum, zero_mul]

variable [IsOrderedRing K]

/-- A zero-sum row has the same support bound at every full constant center. -/
theorem abs_pairing_le_centered_support {z u radii : ι → K} {center : K}
    (zeroSum : ∑ i, z i = 0) (within : ∀ i, |u i - center| ≤ radii i) :
    |z ⬝ᵥ u| ≤ ∑ i, |z i| * radii i := by
  have translated : z ⬝ᵥ (u - fun _ => center) = z ⬝ᵥ u := by
    rw [dotProduct_sub, dotProduct_const_eq_zero zeroSum, sub_zero]
  calc
    |z ⬝ᵥ u| = |∑ i, z i * (u i - center)| := congrArg abs translated.symm
    _ ≤ ∑ i, |z i * (u i - center)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |z i| * radii i := by
      simp only [abs_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (within i) (abs_nonneg _)

/-- Choosing the sign of each component independently attains the support bound. -/
theorem exists_pairing_eq_centered_support {z radii : ι → K}
    (zeroSum : ∑ i, z i = 0) (nonneg : ∀ i, 0 ≤ radii i) (center : K) :
    ∃ u : ι → K, (∀ i, |u i - center| ≤ radii i) ∧ z ⬝ᵥ u = ∑ i, |z i| * radii i := by
  let offset : ι → K := fun i => if 0 ≤ z i then radii i else -radii i
  refine ⟨offset + fun _ => center, ?_, ?_⟩
  · intro i
    change |offset i + center - center| ≤ radii i
    rw [add_sub_cancel_right]
    by_cases h : 0 ≤ z i <;> simp [offset, h, abs_of_nonneg (nonneg i)]
  · rw [dotProduct_add, dotProduct_const_eq_zero zeroSum, add_zero, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ z i
    · simp [offset, h, abs_of_nonneg h]
    · simp [offset, h, abs_of_neg (lt_of_not_ge h)]

theorem abs_pairing_le_box_budget {z u : ι → K} {radius : K}
    (zeroSum : ∑ i, z i = 0) (box : InConstantBox u radius) :
    |z ⬝ᵥ u| ≤ rowL1 z * radius := by
  obtain ⟨_, center, within⟩ := box
  simpa only [rowL1, Finset.sum_mul] using abs_pairing_le_centered_support zeroSum within

private theorem abs_edge_pairing_le {P : Matrix ι κ K} {z source C1 defect : ι → K}
    {C0 : κ → K} {B0 B1 Bdefect : K} (edge : source = C1 - P *ᵥ C0 + defect)
    (initial : |(z ᵥ* P) ⬝ᵥ C0| ≤ B0) (completed : |z ⬝ᵥ C1| ≤ B1)
    (remainder : |z ⬝ᵥ defect| ≤ Bdefect) :
    |z ⬝ᵥ source| ≤ B0 + B1 + Bdefect := by
  rw [edge, dotProduct_add, dotProduct_sub, dotProduct_mulVec]
  have sub_bound : |(z ⬝ᵥ C1) - ((z ᵥ* P) ⬝ᵥ C0)| ≤ B0 + B1 := by
    have triangle := abs_add_le (z ⬝ᵥ C1) (-((z ᵥ* P) ⬝ᵥ C0))
    rw [abs_neg, add_comm |z ⬝ᵥ C1|, ← sub_eq_add_neg] at triangle
    exact triangle.trans (add_le_add initial completed)
  exact (abs_add_le ..).trans (add_le_add sub_bound remainder)

/-- The exact pulled-back row is the coefficient of the initial potential. Each of the three
box centers can be chosen independently. -/
theorem signed_row_box_bound (P : Matrix ι κ K) (z : ι → K)
    {source C1 defect : ι → K} {C0 : κ → K} {R0 R1 S : K}
    (zeroSum : ∑ i, z i = 0) (pullbackZeroSum : ∑ j, (z ᵥ* P) j = 0)
    (initial : InConstantBox C0 R0) (completed : InConstantBox C1 R1)
    (remainder : InConstantBox defect S) (edge : source = C1 - P *ᵥ C0 + defect) :
    |z ⬝ᵥ source| ≤ rowL1 (z ᵥ* P) * R0 + rowL1 z * R1 + rowL1 z * S :=
  abs_edge_pairing_le edge (abs_pairing_le_box_budget pullbackZeroSum initial)
    (abs_pairing_le_box_budget zeroSum completed) (abs_pairing_le_box_budget zeroSum remainder)

/-- Each coefficient can attain its support at the same time, with arbitrary independent centers. -/
theorem exists_box_budget_equality (P : Matrix ι κ K) (z : ι → K)
    (zeroSum : ∑ i, z i = 0) (pullbackZeroSum : ∑ j, (z ᵥ* P) j = 0)
    {R0 R1 S : K} (nonneg0 : 0 ≤ R0) (nonneg1 : 0 ≤ R1) (nonnegDefect : 0 ≤ S)
    (center0 center1 defectCenter : K) :
    ∃ (C0 : κ → K) (C1 defect : ι → K),
      (∀ j, |C0 j - center0| ≤ R0) ∧ (∀ i, |C1 i - center1| ≤ R1) ∧
      (∀ i, |defect i - defectCenter| ≤ S) ∧
        z ⬝ᵥ (C1 - P *ᵥ C0 + defect) =
          rowL1 (z ᵥ* P) * R0 + rowL1 z * R1 + rowL1 z * S := by
  have negativeZeroSum : ∑ j, (-(z ᵥ* P)) j = 0 := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, pullbackZeroSum, neg_zero]
  obtain ⟨C0, within0, pairing0⟩ := exists_pairing_eq_centered_support
    negativeZeroSum (fun _ => nonneg0) center0
  obtain ⟨C1, within1, pairing1⟩ := exists_pairing_eq_centered_support
    zeroSum (fun _ => nonneg1) center1
  obtain ⟨defect, withinDefect, pairingDefect⟩ := exists_pairing_eq_centered_support
    zeroSum (fun _ => nonnegDefect) defectCenter
  refine ⟨C0, C1, defect, within0, within1, withinDefect, ?_⟩
  simp only [neg_dotProduct, Pi.neg_apply, abs_neg, ← Finset.sum_mul] at pairing0
  simp only [← Finset.sum_mul] at pairing1 pairingDefect
  rw [dotProduct_add, dotProduct_sub, dotProduct_mulVec, sub_eq_add_neg, pairing0, pairing1,
    pairingDefect]
  simp only [rowL1, add_comm]

/-- A strict signed margin excludes an edge representation inside the three boxes. -/
theorem signed_row_separates (P : Matrix ι κ K) (z : ι → K)
    {source C1 defect : ι → K} {C0 : κ → K} {R0 R1 S : K}
    (zeroSum : ∑ i, z i = 0) (pullbackZeroSum : ∑ j, (z ᵥ* P) j = 0)
    (initial : InConstantBox C0 R0) (completed : InConstantBox C1 R1)
    (remainder : InConstantBox defect S)
    (strict : rowL1 (z ᵥ* P) * R0 + rowL1 z * R1 + rowL1 z * S < |z ⬝ᵥ source|) :
    source ≠ C1 - P *ᵥ C0 + defect :=
  fun edge => (not_le_of_gt strict)
    (signed_row_box_bound P z zeroSum pullbackZeroSum initial completed remainder edge)

end Box

/-- At the flat incoming state, the endpoint rows are identities and the interior rows
are the first-window secant with equal off-diagonals. -/
def flatFirstEvolution {K : Type*} [Field K] (N : ℕ) (coupling : K) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  fun i j =>
    if i.val = 0 ∨ i.val = N then
      if i = j then 1 else 0
    else if i = j then 1 - coupling / 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then coupling / 4
    else 0

private theorem flatFirstEvolution_row {K : Type*} [Field K] {N : ℕ} {coupling : K}
    {left i right : Fin (N + 1)} (left_adj : left.val + 1 = i.val)
    (right_adj : i.val + 1 = right.val) :
    flatFirstEvolution N coupling i =
      Pi.single left (coupling / 4) + Pi.single i (1 - coupling / 2) +
        Pi.single right (coupling / 4) := by
  have right_le := right.isLt
  have i_nonzero : i.val ≠ 0 := by omega
  have i_nonterminal : i.val ≠ N := by omega
  funext col
  simp only [flatFirstEvolution, i_nonzero, i_nonterminal, or_self, if_false,
    Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

private theorem flatFirstEvolution_action {K : Type*} [Field K] {N : ℕ} {coupling : K}
    {left i right : Fin (N + 1)} (left_adj : left.val + 1 = i.val)
    (right_adj : i.val + 1 = right.val) (u : Fin (N + 1) → K) :
    (flatFirstEvolution N coupling *ᵥ u) i =
      coupling / 4 * u left + (1 - coupling / 2) * u i + coupling / 4 * u right := by
  change flatFirstEvolution N coupling i ⬝ᵥ u = _
  rw [flatFirstEvolution_row left_adj right_adj]
  simp only [add_dotProduct, single_dotProduct]

/-- The pulled-back adjacent contrast is a weighted sum of three adjacent increments. -/
theorem flatFirstEvolution_adjacent_action {K : Type*} [Field K] {N : ℕ} {coupling : K}
    {left i j right : Fin (N + 1)} (left_adj : left.val + 1 = i.val)
    (middle_adj : i.val + 1 = j.val) (right_adj : j.val + 1 = right.val)
    (u : Fin (N + 1) → K) :
    (flatFirstEvolution N coupling *ᵥ u) i - (flatFirstEvolution N coupling *ᵥ u) j =
      -(coupling / 4 * (u i - u left) + (1 - coupling / 2) * (u j - u i) +
        coupling / 4 * (u right - u j)) := by
  rw [flatFirstEvolution_action left_adj middle_adj, flatFirstEvolution_action middle_adj right_adj]
  ring

/-- A local increment budget bounds the source contrast across any two adjacent interior faces. -/
theorem flat_local_increment_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {N : ℕ} {coupling : K} (coupling_nonneg : 0 ≤ coupling) (coupling_le : coupling ≤ 2)
    {left i j right : Fin (N + 1)} (left_adj : left.val + 1 = i.val)
    (middle_adj : i.val + 1 = j.val) (right_adj : j.val + 1 = right.val)
    {source C0 C1 defect : Fin (N + 1) → K} {J0 J1 S : K}
    (initial_left : |C0 i - C0 left| ≤ J0) (initial_middle : |C0 j - C0 i| ≤ J0)
    (initial_right : |C0 right - C0 j| ≤ J0) (completed : |C1 j - C1 i| ≤ J1)
    (remainder : InConstantBox defect S)
    (edge : source = C1 - flatFirstEvolution N coupling *ᵥ C0 + defect) :
    |source i - source j| ≤ J0 + J1 + 2 * S := by
  let z : Fin (N + 1) → K := Pi.single i 1 - Pi.single j 1
  have pairing (u : Fin (N + 1) → K) : z ⬝ᵥ u = u i - u j := by
    simp [z, sub_dotProduct, single_dotProduct]
  have initial_pairing : |(z ᵥ* flatFirstEvolution N coupling) ⬝ᵥ C0| ≤ J0 := by
    rw [← dotProduct_mulVec, pairing, flatFirstEvolution_adjacent_action left_adj middle_adj right_adj,
      abs_neg]
    have offdiag : 0 ≤ coupling / 4 := div_nonneg coupling_nonneg (by norm_num)
    have diagonal : 0 ≤ 1 - coupling / 2 :=
      sub_nonneg.mpr ((div_le_iff₀ (by norm_num : (0 : K) < 2)).mpr (by simpa using coupling_le))
    have scale_le {weight increment : K} (nonneg : 0 ≤ weight) (within : |increment| ≤ J0) :
        |weight * increment| ≤ weight * J0 := by
      rw [abs_mul, abs_of_nonneg nonneg]
      exact mul_le_mul_of_nonneg_left within nonneg
    calc
      _ ≤ |coupling / 4 * (C0 i - C0 left) + (1 - coupling / 2) * (C0 j - C0 i)| +
          |coupling / 4 * (C0 right - C0 j)| := abs_add_le ..
      _ ≤ (coupling / 4 * J0 + (1 - coupling / 2) * J0) + coupling / 4 * J0 :=
        add_le_add ((abs_add_le ..).trans
          (add_le_add (scale_le offdiag initial_left) (scale_le diagonal initial_middle)))
          (scale_le offdiag initial_right)
      _ = J0 := by ring
  have completed_pairing : |z ⬝ᵥ C1| ≤ J1 := by
    simpa only [pairing, abs_sub_comm (C1 i) (C1 j)] using completed
  have defect_pairing : |z ⬝ᵥ defect| ≤ 2 * S := by
    obtain ⟨_, center, within⟩ := remainder
    rw [pairing, show defect i - defect j = (defect i - center) + -(defect j - center) by ring]
    calc
      _ ≤ |defect i - center| + |-(defect j - center)| := abs_add_le ..
      _ ≤ S + S := by rw [abs_neg]; exact add_le_add (within i) (within j)
      _ = 2 * S := by ring
  rw [← pairing]
  exact abs_edge_pairing_le edge initial_pairing completed_pairing defect_pairing

def n64Evolution : Matrix (Fin 65) (Fin 65) ℚ := flatFirstEvolution 64 (1 / 20)

def n64SignedRow : Fin 65 → ℚ := Pi.single 20 1 - Pi.single 21 1

def n64Pullback : Fin 65 → ℚ :=
  Pi.single 19 (1 / 80) + Pi.single 20 (77 / 80) - Pi.single 21 (77 / 80) - Pi.single 22 (1 / 80)

theorem n64_row_pairing (u : Fin 65 → ℚ) : n64SignedRow ⬝ᵥ u = u 20 - u 21 := by
  simp [n64SignedRow, sub_dotProduct, single_dotProduct]

theorem n64_pullback : n64SignedRow ᵥ* n64Evolution = n64Pullback := by
  funext j
  change n64SignedRow ⬝ᵥ (fun i => n64Evolution i j) = n64Pullback j
  rw [n64_row_pairing]
  fin_cases j <;>
    norm_num [n64Evolution, flatFirstEvolution, n64Pullback, Pi.single_apply, Fin.ext_iff]

theorem n64_row_sum_zero : ∑ i, n64SignedRow i = 0 := by
  decide +kernel

theorem n64_pullback_sum_zero : ∑ j, (n64SignedRow ᵥ* n64Evolution) j = 0 := by
  rw [n64_pullback]
  decide +kernel

theorem n64_row_l1 : rowL1 n64SignedRow = 2 := by
  decide +kernel

theorem n64_pullback_l1 : rowL1 (n64SignedRow ᵥ* n64Evolution) = 39 / 20 := by
  rw [n64_pullback]
  decide +kernel

/-- Only the two selected source components at the initial uniform edge enter the pairing. -/
theorem n64_source_pairing {source : Fin 65 → ℚ}
    (face20 : source 20 = -1 / 512) (face21 : source 21 = 7 / 8192) :
    |n64SignedRow ⬝ᵥ source| = 23 / 8192 := by
  rw [n64_row_pairing, face20, face21]
  norm_num

theorem n64_box_margin {source : Fin 65 → ℚ}
    (face20 : source 20 = -1 / 512) (face21 : source 21 = 7 / 8192) :
    |n64SignedRow ⬝ᵥ source| -
      (rowL1 (n64SignedRow ᵥ* n64Evolution) * (1 / 4096) +
        rowL1 n64SignedRow * (1 / 4096) + rowL1 n64SignedRow * (1 / 4096)) = 111 / 81920 := by
  rw [n64_source_pairing face20 face21, n64_pullback_l1, n64_row_l1]
  norm_num

/-- The first N64 edge excludes the common squared-width radius for all three boxes. -/
theorem n64_box_exclusion {source C0 C1 defect : Fin 65 → ℚ}
    (face20 : source 20 = -1 / 512) (face21 : source 21 = 7 / 8192)
    (initial : InConstantBox C0 (1 / 4096)) (completed : InConstantBox C1 (1 / 4096))
    (remainder : InConstantBox defect (1 / 4096)) :
    source ≠ C1 - n64Evolution *ᵥ C0 + defect := by
  apply signed_row_separates n64Evolution n64SignedRow n64_row_sum_zero n64_pullback_sum_zero
    initial completed remainder
  apply sub_pos.mp
  rw [n64_box_margin face20 face21]
  norm_num

/-- The real initial secant is the entrywise lift of the exact rational matrix. -/
noncomputable def n64EvolutionReal : Matrix (Fin 65) (Fin 65) ℝ :=
  n64Evolution.map fun q => (q : ℝ)

theorem n64_evolution_real_eq : n64EvolutionReal = flatFirstEvolution 64 (1 / 20 : ℝ) := by
  ext i j
  simp only [n64EvolutionReal, map_apply, n64Evolution, flatFirstEvolution]
  split_ifs <;> norm_num

private noncomputable def n64SignedRowReal : Fin 65 → ℝ := fun i => (n64SignedRow i : ℝ)

private theorem n64_row_pairing_real (u : Fin 65 → ℝ) :
    n64SignedRowReal ⬝ᵥ u = u 20 - u 21 := by
  have row : n64SignedRowReal = Pi.single 20 1 - Pi.single 21 1 := by
    funext i
    simp only [n64SignedRowReal, n64SignedRow, Pi.sub_apply, Rat.cast_sub, Pi.single_apply]
    split_ifs <;> norm_num
  simp [row, sub_dotProduct, single_dotProduct]

/-- The rational signed certificate excludes real-valued potentials and defects as well. -/
theorem n64_box_exclusion_real {source C0 C1 defect : Fin 65 → ℝ}
    (face20 : source 20 = -1 / 512) (face21 : source 21 = 7 / 8192)
    (initial : InConstantBox C0 (1 / 4096)) (completed : InConstantBox C1 (1 / 4096))
    (remainder : InConstantBox defect (1 / 4096)) :
    source ≠ C1 - n64EvolutionReal *ᵥ C0 + defect := by
  have pullback :
      n64SignedRowReal ᵥ* n64EvolutionReal = fun j => ((n64SignedRow ᵥ* n64Evolution) j : ℝ) := by
    funext j
    simp only [vecMul, dotProduct, n64SignedRowReal, n64EvolutionReal, map_apply,
      Rat.cast_sum, Rat.cast_mul]
  have row_zero : ∑ i, n64SignedRowReal i = 0 := by
    simpa only [n64SignedRowReal, Rat.cast_sum, Rat.cast_zero] using
      congrArg (fun q : ℚ => (q : ℝ)) n64_row_sum_zero
  have pullback_zero : ∑ j, (n64SignedRowReal ᵥ* n64EvolutionReal) j = 0 := by
    rw [pullback]
    simpa only [Rat.cast_sum, Rat.cast_zero] using
      congrArg (fun q : ℚ => (q : ℝ)) n64_pullback_sum_zero
  have row_l1 : rowL1 n64SignedRowReal = 2 := by
    simpa only [rowL1, n64SignedRowReal, Rat.cast_sum, Rat.cast_abs, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) n64_row_l1
  have pullback_l1 : rowL1 (n64SignedRowReal ᵥ* n64EvolutionReal) = 39 / 20 := by
    rw [pullback]
    simpa only [rowL1, Rat.cast_sum, Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using
      congrArg (fun q : ℚ => (q : ℝ)) n64_pullback_l1
  apply signed_row_separates n64EvolutionReal n64SignedRowReal row_zero pullback_zero
    initial completed remainder
  rw [row_l1, pullback_l1, n64_row_pairing_real, face20, face21]
  norm_num

theorem n64_increment_margin {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {source : Fin 65 → K} (face20 : source 20 = -1 / 512) (face21 : source 21 = 7 / 8192) :
    |source 20 - source 21| - (1 / 4096 + 1 / 4096 + 2 * (1 / 4096)) = 15 / 8192 := by
  rw [face20, face21]
  norm_num

/-- The same N64 source excludes squared-width increments on the selected stencil. -/
theorem n64_increment_exclusion {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {source C0 C1 defect : Fin 65 → K}
    (face20 : source 20 = -1 / 512) (face21 : source 21 = 7 / 8192)
    (initial_left : |C0 20 - C0 19| ≤ 1 / 4096) (initial_middle : |C0 21 - C0 20| ≤ 1 / 4096)
    (initial_right : |C0 22 - C0 21| ≤ 1 / 4096) (completed : |C1 21 - C1 20| ≤ 1 / 4096)
    (remainder : InConstantBox defect (1 / 4096)) :
    source ≠ C1 - flatFirstEvolution 64 (1 / 20) *ᵥ C0 + defect := by
  intro edge
  have bound := flat_local_increment_bound (N := 64) (coupling := (1 / 20 : K))
    (by norm_num) (by norm_num) (left := 19) (i := 20) (j := 21) (right := 22)
    (by decide) (by decide) (by decide) initial_left initial_middle initial_right completed
    remainder edge
  have strict := sub_pos.mp (show
      0 < |source 20 - source 21| - (1 / 4096 + 1 / 4096 + 2 * (1 / 4096)) by
    rw [n64_increment_margin face20 face21]
    norm_num)
  exact (not_le_of_gt strict) bound

end Navier.ChronologicalCorrelation
