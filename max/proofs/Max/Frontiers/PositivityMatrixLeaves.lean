import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block and bordered semidefinite tests

Matrices are real, `Matrix ι ι ℝ` over a finite index type `ι : Type*`, and `PosSemidef` is that
of Mathlib: symmetric, with `0 ≤ x ⬝ᵥ (M *ᵥ x)` for every real vector `x`.

The block test. For every `A`, `B : Matrix ι ι ℝ` and every real `q > 0`,
`fromBlocks (q • A) B B A` is positive semidefinite exactly when both `√q • A + B` and
`√q • A - B` are (`block_posSemidef_iff`). No symmetry or commutation hypothesis is needed: each
side forces `A` and `B` to be symmetric. If `B` is positive semidefinite, the second test implies
the first (`block_posSemidef_iff_of_posSemidef`).

The bordered test. For a real `a`, a vector `h : ι → ℝ` and `D : Matrix ι ι ℝ`, `bordered a h D` is
the matrix on `Unit ⊕ ι` with the corner `a`, the border `h` in the first row and the first
column, and the block `D`. For `a > 0` it is positive semidefinite exactly when
`a • D - vecMulVec h h` is (`bordered_posSemidef_iff`). For `a = 0` it is positive semidefinite
exactly when `h = 0` and `D` is positive semidefinite (`bordered_zero_posSemidef_iff`).
-/

namespace Max.PositivityMatrixLeaves

open Matrix

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem isHermitian_iff_real (M : Matrix ι ι ℝ) : M.IsHermitian ↔ ∀ i j, M j i = M i j := by
  constructor
  · intro h i j
    simpa using h.apply i j
  · intro h
    exact IsHermitian.ext fun i j => by simpa using h i j

private theorem posSemidef_iff_real {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : κ → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp

/-! ## The block test -/

private theorem quad_block (A B : Matrix ι ι ℝ) (q : ℝ) (x y : ι → ℝ) :
    Sum.elim x y ⬝ᵥ (fromBlocks (q • A) B B A *ᵥ Sum.elim x y) =
      q * (x ⬝ᵥ (A *ᵥ x)) + x ⬝ᵥ (B *ᵥ y) + y ⬝ᵥ (B *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- With `x = (a + b) / c` and `y = a - b`, the block form is `2 / c` times the sum of the forms
of `c • A + B` at `a` and of `c • A - B` at `b`. -/
private theorem quad_block_split (A B : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (a b : ι → ℝ) :
    c * (Sum.elim ((1 / c) • (a + b)) (a - b) ⬝ᵥ
        (fromBlocks (c ^ 2 • A) B B A *ᵥ Sum.elim ((1 / c) • (a + b)) (a - b))) =
      2 * (a ⬝ᵥ ((c • A + B) *ᵥ a) + b ⬝ᵥ ((c • A - B) *ᵥ b)) := by
  rw [quad_block]
  simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, smul_mulVec, mulVec_smul,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  field_simp
  ring

omit [Fintype ι] in
private theorem isHermitian_block_iff (A B : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) :
    (fromBlocks (c ^ 2 • A) B B A).IsHermitian ↔
      (c • A + B).IsHermitian ∧ (c • A - B).IsHermitian := by
  rw [isHermitian_fromBlocks_iff]
  simp only [isHermitian_iff_real, add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hB : Bᴴ = B ↔ ∀ i j, B j i = B i j := by
    rw [← IsHermitian, isHermitian_iff_real]
  rw [hB]
  constructor
  · rintro ⟨hA2, hB1, -, hA⟩
    exact ⟨fun i j => by rw [hA i j, hB1 i j], fun i j => by rw [hA i j, hB1 i j]⟩
  · rintro ⟨hP, hN⟩
    have hA : ∀ i j, A j i = A i j := fun i j => by
      have := hP i j
      have := hN i j
      have h2 : c * (A j i - A i j) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hc)
    have hB' : ∀ i j, B j i = B i j := fun i j => by
      have := hP i j
      have := hN i j
      linarith
    exact ⟨fun i j => by rw [hA i j], hB', hB', hA⟩

/-- The block test: for every `q > 0`, `fromBlocks (q • A) B B A` is positive semidefinite exactly
when both `√q • A + B` and `√q • A - B` are. -/
theorem block_posSemidef_iff {A B : Matrix ι ι ℝ} {q : ℝ} (hq : 0 < q) :
    (fromBlocks (q • A) B B A).PosSemidef ↔ (√q • A + B).PosSemidef ∧ (√q • A - B).PosSemidef := by
  set c := √q with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 hq
  have hqc : q = c ^ 2 := (Real.sq_sqrt hq.le).symm
  rw [hqc]
  simp only [posSemidef_iff_real]
  rw [isHermitian_block_iff A B hc.ne']
  constructor
  · rintro ⟨⟨hP, hN⟩, hform⟩
    refine ⟨⟨hP, fun a => ?_⟩, hN, fun b => ?_⟩
    · have key := quad_block_split A B hc.ne' a 0
      have h0 := hform (Sum.elim ((1 / c) • (a + 0)) (a - 0))
      simp only [zero_dotProduct, add_zero, sub_zero] at key h0
      linarith [mul_nonneg hc.le h0]
    · have key := quad_block_split A B hc.ne' 0 b
      have h0 := hform (Sum.elim ((1 / c) • (0 + b)) (0 - b))
      simp only [zero_dotProduct, zero_add, zero_sub] at key h0
      linarith [mul_nonneg hc.le h0]
  · rintro ⟨⟨hP, hPf⟩, hN, hNf⟩
    refine ⟨⟨hP, hN⟩, fun w => ?_⟩
    set x := w ∘ Sum.inl
    set y := w ∘ Sum.inr
    set a : ι → ℝ := (1 / 2 : ℝ) • (c • x + y)
    set b : ι → ℝ := (1 / 2 : ℝ) • (c • x - y)
    have hx : (1 / c) • (a + b) = x := by
      ext i
      simp only [a, b, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    have hy : a - b = y := by
      ext i
      simp only [a, b, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hw : w = Sum.elim ((1 / c) • (a + b)) (a - b) := by
      rw [hx, hy]
      exact (Sum.elim_comp_inl_inr w).symm
    have key := quad_block_split A B hc.ne' a b
    rw [← hw] at key
    have := hPf a
    have := hNf b
    nlinarith

/-- With `B` positive semidefinite and `q > 0`, the block test reduces to `√q • A - B`. -/
theorem block_posSemidef_iff_of_posSemidef {A B : Matrix ι ι ℝ} {q : ℝ} (hq : 0 < q)
    (hB : B.PosSemidef) :
    (fromBlocks (q • A) B B A).PosSemidef ↔ (√q • A - B).PosSemidef := by
  rw [block_posSemidef_iff hq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have : √q • A + B = (√q • A - B) + B + B := by abel
  rw [this]
  exact (h.add hB).add hB

/-! ## The bordered test -/

/-- The matrix on `Unit ⊕ ι` with the corner `a`, the border `h` in the first row and the first
column, and the block `D`, for all `a`, `h`, `D`. -/
def bordered (a : ℝ) (h : ι → ℝ) (D : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks (of fun _ _ => a) (of fun _ j => h j) (of fun i _ => h i) D

private theorem quad_bordered (a : ℝ) (h : ι → ℝ) (D : Matrix ι ι ℝ) (t : ℝ) (y : ι → ℝ) :
    Sum.elim (fun _ : Unit => t) y ⬝ᵥ (bordered a h D *ᵥ Sum.elim (fun _ : Unit => t) y) =
      a * t ^ 2 + 2 * t * (h ⬝ᵥ y) + y ⬝ᵥ (D *ᵥ y) := by
  have e1 : (of fun (_ : Unit) (_ : Unit) => a) *ᵥ (fun _ : Unit => t) = fun _ => a * t := by
    ext
    simp [mulVec, dotProduct]
  have e2 : (of fun (_ : Unit) j => h j) *ᵥ y = fun _ => h ⬝ᵥ y := by
    ext
    simp [mulVec, dotProduct]
  have e3 : (of fun i (_ : Unit) => h i) *ᵥ (fun _ : Unit => t) = t • h := by
    ext
    simp [mulVec, dotProduct, mul_comm]
  rw [bordered, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim, e1, e2, e3]
  have e4 : (fun _ : Unit => t) ⬝ᵥ ((fun _ => a * t) + fun _ => h ⬝ᵥ y) =
      t * (a * t + h ⬝ᵥ y) := by
    simp [dotProduct]
  rw [e4, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm y h]
  ring

private theorem quad_vecMulVec (h y : ι → ℝ) :
    y ⬝ᵥ (vecMulVec h h *ᵥ y) = (h ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype ι] in
private theorem isHermitian_bordered_iff (a : ℝ) (h : ι → ℝ) (D : Matrix ι ι ℝ) :
    (bordered a h D).IsHermitian ↔ D.IsHermitian := by
  rw [bordered, isHermitian_fromBlocks_iff]
  constructor
  · exact fun hh => hh.2.2.2
  · intro hD
    refine ⟨?_, ?_, ?_, hD⟩
    · exact IsHermitian.ext fun _ _ => by simp
    · ext i j
      simp
    · ext i j
      simp

/-- The bordered test: for `a > 0`, `bordered a h D` is positive semidefinite exactly when
`a • D - vecMulVec h h` is. -/
theorem bordered_posSemidef_iff {a : ℝ} (ha : 0 < a) (h : ι → ℝ) (D : Matrix ι ι ℝ) :
    (bordered a h D).PosSemidef ↔ (a • D - vecMulVec h h).PosSemidef := by
  simp only [posSemidef_iff_real, isHermitian_bordered_iff]
  have herm : D.IsHermitian ↔ (a • D - vecMulVec h h).IsHermitian := by
    simp only [isHermitian_iff_real, sub_apply, smul_apply, smul_eq_mul, vecMulVec_apply]
    constructor
    · intro hD i j
      rw [hD i j, mul_comm (h j)]
    · intro hS i j
      have := hS i j
      have h2 : a * (D j i - D i j) = 0 := by linarith [mul_comm (h i) (h j)]
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left ha.ne')
  have form : ∀ y : ι → ℝ, y ⬝ᵥ ((a • D - vecMulVec h h) *ᵥ y) =
      a * (y ⬝ᵥ (D *ᵥ y)) - (h ⬝ᵥ y) ^ 2 := fun y => by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, quad_vecMulVec]
  rw [← herm]
  constructor
  · rintro ⟨hD, hf⟩
    refine ⟨hD, fun y => ?_⟩
    have := hf (Sum.elim (fun _ => -(h ⬝ᵥ y) / a) y)
    rw [quad_bordered] at this
    rw [form]
    have key : a * (a * (-(h ⬝ᵥ y) / a) ^ 2 + 2 * (-(h ⬝ᵥ y) / a) * (h ⬝ᵥ y) +
        y ⬝ᵥ (D *ᵥ y)) = a * (y ⬝ᵥ (D *ᵥ y)) - (h ⬝ᵥ y) ^ 2 := by
      field_simp
      ring
    rw [← key]
    exact mul_nonneg ha.le this
  · rintro ⟨hD, hf⟩
    refine ⟨hD, fun w => ?_⟩
    have hw : w = Sum.elim (fun _ : Unit => w (Sum.inl ())) (w ∘ Sum.inr) := by
      ext i
      cases i <;> rfl
    rw [hw, quad_bordered]
    have := hf (w ∘ Sum.inr)
    rw [form] at this
    have key : a * (a * w (Sum.inl ()) ^ 2 + 2 * w (Sum.inl ()) * (h ⬝ᵥ (w ∘ Sum.inr)) +
        (w ∘ Sum.inr) ⬝ᵥ (D *ᵥ (w ∘ Sum.inr))) =
        (a * w (Sum.inl ()) + h ⬝ᵥ (w ∘ Sum.inr)) ^ 2 +
          (a * ((w ∘ Sum.inr) ⬝ᵥ (D *ᵥ (w ∘ Sum.inr))) - (h ⬝ᵥ (w ∘ Sum.inr)) ^ 2) := by
      ring
    have : 0 ≤ a * (a * w (Sum.inl ()) ^ 2 + 2 * w (Sum.inl ()) * (h ⬝ᵥ (w ∘ Sum.inr)) +
        (w ∘ Sum.inr) ⬝ᵥ (D *ᵥ (w ∘ Sum.inr))) := by
      rw [key]
      positivity
    exact (mul_nonneg_iff_of_pos_left ha).1 this

/-- The bordered test at `a = 0`: `bordered 0 h D` is positive semidefinite exactly when `h = 0` and
`D` is positive semidefinite. -/
theorem bordered_zero_posSemidef_iff (h : ι → ℝ) (D : Matrix ι ι ℝ) :
    (bordered 0 h D).PosSemidef ↔ h = 0 ∧ D.PosSemidef := by
  simp only [posSemidef_iff_real, isHermitian_bordered_iff]
  constructor
  · rintro ⟨hD, hf⟩
    have lin : ∀ y : ι → ℝ, h ⬝ᵥ y = 0 := by
      intro y
      by_contra hne
      have := hf (Sum.elim (fun _ => -(y ⬝ᵥ (D *ᵥ y) + 1) / (2 * (h ⬝ᵥ y))) y)
      rw [quad_bordered] at this
      have key : 0 * (-(y ⬝ᵥ (D *ᵥ y) + 1) / (2 * (h ⬝ᵥ y))) ^ 2 +
          2 * (-(y ⬝ᵥ (D *ᵥ y) + 1) / (2 * (h ⬝ᵥ y))) * (h ⬝ᵥ y) + y ⬝ᵥ (D *ᵥ y) = -1 := by
        field_simp
        ring
      linarith
    have h0 : h = 0 := by
      have := lin h
      exact dotProduct_self_eq_zero.1 this
    refine ⟨h0, hD, fun y => ?_⟩
    have := hf (Sum.elim (fun _ => 0) y)
    rw [quad_bordered] at this
    simpa using this
  · rintro ⟨rfl, hD, hf⟩
    refine ⟨hD, fun w => ?_⟩
    have hw : w = Sum.elim (fun _ : Unit => w (Sum.inl ())) (w ∘ Sum.inr) := by
      ext i
      cases i <;> rfl
    rw [hw, quad_bordered]
    simpa using hf (w ∘ Sum.inr)

end Max.PositivityMatrixLeaves

/-- info: 'Max.PositivityMatrixLeaves.block_posSemidef_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeaves.block_posSemidef_iff

/-- info: 'Max.PositivityMatrixLeaves.block_posSemidef_iff_of_posSemidef' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeaves.block_posSemidef_iff_of_posSemidef

/-- info: 'Max.PositivityMatrixLeaves.bordered_posSemidef_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeaves.bordered_posSemidef_iff

/-- info: 'Max.PositivityMatrixLeaves.bordered_zero_posSemidef_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.PositivityMatrixLeaves.bordered_zero_posSemidef_iff
