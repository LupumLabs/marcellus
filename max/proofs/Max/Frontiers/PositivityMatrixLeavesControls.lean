import Max.Frontiers.PositivityMatrixLeaves
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Controls for the block and bordered tests, and a rank obstruction

Matrices are real and `PosSemidef` is that of Mathlib. `oneSided` holds for every finite index
type `ι : Type*` with decidable equality and every index `i₀ : ι`; `block_zero` and
`bordered_zero` hold for every index type with decidable equality and every index.

The one-sided block test. `oneSidedB i₀` is the diagonal matrix with `-2` at `i₀` and `0`
elsewhere, `diag(-2, 0)` on `Fin 2` with `i₀ = 0`. With `A = 1` and `q = 1`, `√1 • A - B` is
positive semidefinite, while `√1 • A + B` and the block matrix are not (`oneSided`); so the
second test of `block_posSemidef_iff` alone does not imply the block test without the hypothesis
that `B` is positive semidefinite of `block_posSemidef_iff_of_posSemidef`.

The hypothesis `0 < q`. With `q = 0`, `A = -1` and `B = 0`, both `√0 • A + B` and `√0 • A - B` are
positive semidefinite, and the block matrix is not (`block_zero`).

The hypothesis `0 < a`. With `a = 0`, `h = 0` and `D = -1`, `a • D - vecMulVec h h` is positive
semidefinite, and `bordered a h D` is not (`bordered_zero`); `bordered_zero_posSemidef_iff` is the
correct test at `a = 0`.

A rank obstruction. `rankOne x` is `[[1, x], [x, x^2]] = (1, x)ᵀ (1, x)`, positive semidefinite
for every real `x` (`rankOne_posSemidef`). For every finite family of positive semidefinite
`C i : Matrix (Fin 2) (Fin 2) ℝ` and real functions `φ i`, there are no two distinct real points
`x₀ ≠ x₁` at which all `φ i` are positive and `rankOne x = ∑ i, φ i x • C i`
(`rankOne_not_combination`). In particular, for every degree `n` and every interval `[α, β]` with
`α < β`, no positive semidefinite `C 0, …, C n` give `rankOne x = ∑ k, bern n k α β x • C k` at
every `x ∈ [α, β]`, where `bern n k α β` is the Bernstein basis of degree `n` on `[α, β]`
(`rankOne_not_bernstein`); since this holds on every interval, no finite subdivision helps.
-/

namespace Max.PositivityMatrixLeavesControls

open Matrix Max.PositivityMatrixLeaves

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The one-sided block test -/

/-- The diagonal matrix with `-2` at `i₀` and `0` elsewhere. -/
def oneSidedB (i₀ : ι) : Matrix ι ι ℝ := diagonal (Pi.single i₀ (-2))

theorem oneSided (i₀ : ι) :
    (√1 • (1 : Matrix ι ι ℝ) - oneSidedB i₀).PosSemidef ∧
      ¬ (√1 • (1 : Matrix ι ι ℝ) + oneSidedB i₀).PosSemidef ∧
      ¬ (fromBlocks ((1 : ℝ) • (1 : Matrix ι ι ℝ)) (oneSidedB i₀) (oneSidedB i₀) 1).PosSemidef := by
  have minus : (√1 • (1 : Matrix ι ι ℝ) - oneSidedB i₀).PosSemidef := by
    rw [Real.sqrt_one, one_smul, oneSidedB, ← diagonal_one, diagonal_sub,
      posSemidef_diagonal_iff]
    intro i
    by_cases h : i = i₀
    · subst h
      norm_num
    · simp [h]
  have plus : ¬ (√1 • (1 : Matrix ι ι ℝ) + oneSidedB i₀).PosSemidef := by
    rw [Real.sqrt_one, one_smul, oneSidedB, ← diagonal_one, diagonal_add,
      posSemidef_diagonal_iff]
    intro h
    have := h i₀
    norm_num at this
  refine ⟨minus, plus, fun h => plus ((block_posSemidef_iff one_pos).1 h).1⟩

/-! ## The hypothesis `0 < q` -/

omit [Fintype ι] in
theorem block_zero (i₀ : ι) :
    (√0 • (-1 : Matrix ι ι ℝ) + 0).PosSemidef ∧ (√0 • (-1 : Matrix ι ι ℝ) - 0).PosSemidef ∧
      ¬ (fromBlocks ((0 : ℝ) • (-1 : Matrix ι ι ℝ)) 0 0 (-1 : Matrix ι ι ℝ)).PosSemidef := by
  have z : (√0 • (-1 : Matrix ι ι ℝ)) = 0 := by rw [Real.sqrt_zero, zero_smul]
  refine ⟨by rw [z, add_zero]; exact PosSemidef.zero, by rw [z, sub_zero]; exact PosSemidef.zero,
    fun h => ?_⟩
  have := h.diag_nonneg (i := Sum.inr i₀)
  norm_num at this

/-! ## The hypothesis `0 < a` -/

omit [Fintype ι] in
theorem bordered_zero (i₀ : ι) :
    ((0 : ℝ) • (-1 : Matrix ι ι ℝ) - vecMulVec (0 : ι → ℝ) 0).PosSemidef ∧
      ¬ (bordered 0 (0 : ι → ℝ) (-1 : Matrix ι ι ℝ)).PosSemidef := by
  have z : (0 : ℝ) • (-1 : Matrix ι ι ℝ) - vecMulVec (0 : ι → ℝ) 0 = 0 := by
    ext i j
    simp [vecMulVec]
  refine ⟨by rw [z]; exact PosSemidef.zero, fun h => ?_⟩
  have := h.diag_nonneg (i := Sum.inr i₀)
  norm_num [bordered] at this

/-! ## A rank obstruction -/

/-- `[[1, x], [x, x^2]]`. -/
def rankOne (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, x; x, x ^ 2]

theorem rankOne_eq (x : ℝ) : rankOne x = vecMulVec ![1, x] ![1, x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankOne, vecMulVec, sq]

theorem rankOne_posSemidef (x : ℝ) : (rankOne x).PosSemidef := by
  rw [rankOne_eq]
  simpa using posSemidef_vecMulVec_self_star ![1, x]

/-- `(x, -1) ⬝ᵥ (M *ᵥ (x, -1))`, written out. -/
private def qx (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  x ^ 2 * M 0 0 - x * (M 0 1 + M 1 0) + M 1 1

private theorem quad_two (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    w ⬝ᵥ (M *ᵥ w) = w 0 * (M 0 0 * w 0 + M 0 1 * w 1) + w 1 * (M 1 0 * w 0 + M 1 1 * w 1) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

private theorem qx_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef) (x : ℝ) :
    0 ≤ qx M x := by
  have := hM.dotProduct_mulVec_nonneg ![x, -1]
  simp only [star_trivial, quad_two] at this
  simp only [qx]
  simp at this
  linarith

private theorem entry_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef) {x₀ x₁ : ℝ}
    (hne : x₀ ≠ x₁) (h₀ : qx M x₀ = 0) (h₁ : qx M x₁ = 0) : M 0 0 = 0 := by
  have hw := hM.dotProduct_mulVec_nonneg ![x₀ + x₁, -2]
  have hp := hM.dotProduct_mulVec_nonneg ![1, 0]
  simp only [star_trivial, quad_two] at hw hp
  simp at hw hp
  simp only [qx] at h₀ h₁
  have key : 0 ≤ -(M 0 0 * (x₀ - x₁) ^ 2) := by nlinarith
  have sq : 0 < (x₀ - x₁) ^ 2 := by
    have : x₀ - x₁ ≠ 0 := sub_ne_zero.2 hne
    positivity
  nlinarith

private theorem qx_sum {k : ℕ} (C : Fin k → Matrix (Fin 2) (Fin 2) ℝ) (φ : Fin k → ℝ) (x : ℝ) :
    qx (∑ i, φ i • C i) x = ∑ i, φ i * qx (C i) x := by
  calc qx (∑ i, φ i • C i) x
      = ∑ i, (x ^ 2 * (φ i * C i 0 0) - (x * (φ i * C i 0 1) + x * (φ i * C i 1 0)) +
          φ i * C i 1 1) := by
        simp only [qx, sum_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_add]
    _ = ∑ i, φ i * qx (C i) x := Finset.sum_congr rfl fun i _ => by simp only [qx]; ring

/-- No combination of positive semidefinite matrices with weights positive at two distinct
points represents `rankOne` at both points. -/
theorem rankOne_not_combination {k : ℕ} (C : Fin k → Matrix (Fin 2) (Fin 2) ℝ)
    (hC : ∀ i, (C i).PosSemidef) (φ : Fin k → ℝ → ℝ) {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁)
    (pos₀ : ∀ i, 0 < φ i x₀) (pos₁ : ∀ i, 0 < φ i x₁) (h₀ : rankOne x₀ = ∑ i, φ i x₀ • C i)
    (h₁ : rankOne x₁ = ∑ i, φ i x₁ • C i) : False := by
  have zero : ∀ x, qx (rankOne x) x = 0 := fun x => by simp [qx, rankOne]; ring
  have each : ∀ x, (∀ i, 0 < φ i x) → rankOne x = ∑ i, φ i x • C i → ∀ i, qx (C i) x = 0 := by
    intro x pos h i
    have hs : ∑ i, φ i x * qx (C i) x = 0 := by rw [← qx_sum, ← h, zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (pos i).le (qx_nonneg (hC i) x)).1 hs i (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_left (pos i).ne'
  have c00 : ∀ i, C i 0 0 = 0 := fun i =>
    entry_zero (hC i) hne (each x₀ pos₀ h₀ i) (each x₁ pos₁ h₁ i)
  have := congrFun (congrFun h₀ 0) 0
  simp [rankOne, sum_apply, c00] at this

/-- The Bernstein basis function of degree `n` and index `k` on `[α, β]`, for all real inputs. -/
noncomputable def bern (n k : ℕ) (α β x : ℝ) : ℝ :=
  n.choose k * ((x - α) / (β - α)) ^ k * ((β - x) / (β - α)) ^ (n - k)

theorem bern_pos {n k : ℕ} (hk : k ≤ n) {α β x : ℝ} (hαx : α < x) (hxβ : x < β) :
    0 < bern n k α β x := by
  have hβα : 0 < β - α := by linarith
  have h1 : 0 < (x - α) / (β - α) := div_pos (by linarith) hβα
  have h2 : 0 < (β - x) / (β - α) := div_pos (by linarith) hβα
  have h3 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold bern
  positivity

/-- For every degree `n` and every interval `[α, β]` with `α < β`, `rankOne` has no expansion
`∑ k, bern n k α β x • C k` with positive semidefinite `C k` on `[α, β]`. -/
theorem rankOne_not_bernstein (n : ℕ) {α β : ℝ} (hαβ : α < β)
    (C : Fin (n + 1) → Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ k, (C k).PosSemidef) :
    ¬ ∀ x, α ≤ x → x ≤ β → rankOne x = ∑ k : Fin (n + 1), bern n k α β x • C k := by
  intro h
  refine rankOne_not_combination C hC (fun k x => bern n k α β x)
    (x₀ := (2 * α + β) / 3) (x₁ := (α + 2 * β) / 3) (by intro e; linarith) (fun k => ?_)
    (fun k => ?_) (h _ (by linarith) (by linarith)) (h _ (by linarith) (by linarith))
  · exact bern_pos (Nat.lt_succ_iff.1 k.2) (by linarith) (by linarith)
  · exact bern_pos (Nat.lt_succ_iff.1 k.2) (by linarith) (by linarith)

end Max.PositivityMatrixLeavesControls

/-- info: 'Max.PositivityMatrixLeavesControls.oneSided' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeavesControls.oneSided

/-- info: 'Max.PositivityMatrixLeavesControls.block_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeavesControls.block_zero

/-- info: 'Max.PositivityMatrixLeavesControls.bordered_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeavesControls.bordered_zero

/-- info: 'Max.PositivityMatrixLeavesControls.rankOne_not_combination' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeavesControls.rankOne_not_combination

/-- info: 'Max.PositivityMatrixLeavesControls.rankOne_not_bernstein' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeavesControls.rankOne_not_bernstein
