import Max.Hypotheses.Electrostatics.TwoShellPolynomial
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum

/-! # The Motzkin moment matrix

The degree-six table satisfies the sphere relation through degree four.
The sixteen quadratic and cubic monomials split by sign parity. Pair each
three-dimensional block with a singleton and complete squares in the four
resulting blocks. Three zero diagonal weights account for the rank defect.
-/

namespace Max.Hypotheses.Electrostatics.Motzkin

open TwoShell Matrix

set_option autoImplicit false
noncomputable section

/-- Integer weights of the normalized table in units of 1/1017. -/
def numerator : Exponent → ℕ
  | (0, 0, 0) => 1017
  | (2, 0, 0) | (0, 2, 0) => 468
  | (0, 0, 2) => 81
  | (4, 0, 0) | (0, 4, 0) => 426
  | (0, 0, 4) => 9
  | (2, 2, 0) => 6
  | (2, 0, 2) | (0, 2, 2) => 36
  | (6, 0, 0) | (0, 6, 0) => 394
  | (0, 0, 6) => 1
  | (4, 2, 0) | (2, 4, 0) | (2, 2, 2) => 2
  | (4, 0, 2) | (0, 4, 2) => 30
  | (2, 0, 4) | (0, 2, 4) => 4
  | _ => 0

/-- Normalized moments through degree six, extended by zero. -/
def moment (e : Exponent) : ℝ := numerator e / (1017 : ℝ)

@[simp] theorem moment_zero : moment (0, 0, 0) = 1 := by
  norm_num [moment, numerator]

@[simp] theorem moment_420 : moment (4, 2, 0) = 2 / 1017 := by
  norm_num [moment, numerator]

@[simp] theorem moment_240 : moment (2, 4, 0) = 2 / 1017 := by
  norm_num [moment, numerator]

@[simp] theorem moment_006 : moment (0, 0, 6) = 1 / 1017 := by
  norm_num [moment, numerator]

@[simp] theorem moment_222 : moment (2, 2, 2) = 2 / 1017 := by
  norm_num [moment, numerator]

theorem moment_radius (e : Exponent) (h : e.1 + e.2.1 + e.2.2 ≤ 4) :
    moment (e + (2, 0, 0)) + moment (e + (0, 2, 0)) + moment (e + (0, 0, 2)) = moment e := by
  have check : ∀ a b c : Fin 5, a.val + b.val + c.val ≤ 4 →
      numerator (a.val + 2, b.val, c.val) + numerator (a.val, b.val + 2, c.val) +
      numerator (a.val, b.val, c.val + 2) = numerator (a.val, b.val, c.val) := by decide
  rcases e with ⟨a, b, c⟩
  change a + b + c ≤ 4 at h
  unfold moment
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℝ) / 1017)
    (check ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h)

/-- Slot within a block, then block number. -/
abbrev Index := Fin 4 × Fin 4

/-- All degree-two and degree-three monomials, grouped by parity. -/
def basis (i : Index) : Exponent :=
  ![![(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0)],
    ![(3, 0, 0), (1, 2, 0), (1, 0, 2), (1, 0, 1)],
    ![(0, 3, 0), (2, 1, 0), (0, 1, 2), (0, 1, 1)],
    ![(0, 0, 3), (2, 0, 1), (0, 2, 1), (1, 1, 1)]] i.2 i.1

theorem basis_injective : Function.Injective basis := by
  have h : ∀ i j : Index, basis i = basis j → i = j := by decide
  exact fun _ _ => h _ _

theorem mem_range_basis (e : Exponent) :
    e ∈ Set.range basis ↔ e.1 + e.2.1 + e.2.2 = 2 ∨ e.1 + e.2.1 + e.2.2 = 3 := by
  constructor
  · rintro ⟨i, rfl⟩
    revert i
    decide
  · have h : ∀ a b c : Fin 4, a.val + b.val + c.val = 2 ∨ a.val + b.val + c.val = 3 →
        ∃ i : Index, basis i = (a.val, b.val, c.val) := by decide
    rcases e with ⟨a, b, c⟩
    intro he
    change a + b + c = 2 ∨ a + b + c = 3 at he
    exact h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ he

def gram : Matrix Index Index ℝ := of fun i j => moment (basis i + basis j)

/-- A rational sum of squares certificate in the four parity blocks. -/
structure ParityFactor where
  rows : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  weight : Fin 4 → Fin 4 → ℕ
  denominator : ℕ

namespace ParityFactor

variable (c : ParityFactor)

def changeBasis (b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  (c.rows b).map fun n => (n : ℝ)

def pivot (b i : Fin 4) : ℝ := c.weight b i / (c.denominator : ℝ)

theorem factor (a : Matrix Index Index ℝ)
    (off : ∀ i j : Index, i.2 ≠ j.2 → a i j = 0)
    (block : ∀ b i j : Fin 4, a (i,b) (j,b) =
      ((∑ k, c.rows b k i * c.weight b k * c.rows b k j : ℤ) : ℝ) / c.denominator) :
    a = (blockDiagonal c.changeBasis)ᵀ * diagonal (fun i : Index => c.pivot i.2 i.1) *
      blockDiagonal c.changeBasis := by
  rw [← blockDiagonal_diagonal c.pivot, blockDiagonal_transpose, ← blockDiagonal_mul,
    ← blockDiagonal_mul]
  ext ⟨i, b⟩ ⟨j, d⟩
  by_cases h : b = d
  · subst d
    rw [blockDiagonal_apply_eq, mul_apply, block]
    simp only [mul_diagonal, transpose_apply, changeBasis, map_apply, pivot,
      Int.cast_natCast, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intros
    ring
  · rw [blockDiagonal_apply_ne _ _ _ h, off (i,b) (j,d) h]

theorem unit (h : ∀ b : Fin 4, (c.rows b).det ≠ 0) :
    IsUnit (blockDiagonal c.changeBasis).det := by
  rw [isUnit_iff_ne_zero, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro b _
  rw [changeBasis, ← Int.cast_det]
  exact_mod_cast h b

end ParityFactor

private def rows : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![1, 1, 0, 0; 1, -1, 0, 0; 4, 4, 1, 0; 0, 0, 0, 1]
  | 3 => !![1, 4, 4, 0; 0, 1, -1, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | _ => !![1, 1, 1, 0; 14, 0, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def weight (b i : Fin 4) : ℕ :=
  ![![72, 210, 9, 6], ![2, 2, 0, 36], ![2, 2, 0, 36], ![1, 14, 0, 2]] b i

private def cert : ParityFactor := ⟨rows, weight, 1017⟩

private theorem factor :
    gram = (blockDiagonal cert.changeBasis)ᵀ * diagonal (fun i : Index => cert.pivot i.2 i.1) *
      blockDiagonal cert.changeBasis := by
  apply cert.factor
  · have off : ∀ i j : Index, i.2 ≠ j.2 → numerator (basis i + basis j) = 0 := by decide
    intro i j h
    simp [gram, moment, off i j h]
  · have block : ∀ b i j : Fin 4, (numerator (basis (i, b) + basis (j, b)) : ℤ) =
        ∑ k, rows b k i * weight b k * rows b k j := by
      simp only [Fin.sum_univ_four]
      decide
    intro b i j
    simpa only [Int.cast_natCast, cert, Nat.cast_ofNat, gram, of_apply, moment] using
      congrArg (fun n : ℤ => (n : ℝ) / 1017) (block b i j)

theorem gram_posSemidef : gram.PosSemidef := by
  have h : (diagonal (fun i : Index => cert.pivot i.2 i.1)).PosSemidef :=
    PosSemidef.diagonal fun i => div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [factor]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (blockDiagonal cert.changeBasis)

theorem square_nonneg (v : Index → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * (moment (basis i + basis j) * v j) := by
  simpa only [star_trivial, dotProduct, mulVec, gram, of_apply, Finset.mul_sum] using
    gram_posSemidef.dotProduct_mulVec_nonneg v

theorem gram_rank : gram.rank = 13 := by
  have unit := cert.unit (by
    simp only [det_succ_row (n := 3) _ 3, Fin.sum_univ_four, det_fin_three]
    decide)
  rw [factor, rank_mul_eq_left_of_isUnit_det _ _ unit,
    rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact unit),
    rank_diagonal]
  have h : ∀ i : Index, cert.pivot i.2 i.1 ≠ 0 ↔ weight i.2 i.1 ≠ 0 := by
    intro i
    simp [ParityFactor.pivot, cert]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
  decide

end
end Max.Hypotheses.Electrostatics.Motzkin
