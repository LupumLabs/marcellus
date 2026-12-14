import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Schur elimination with generalized inverses

The block energy `x₁ᵀ J x₁ + 2 x₂ᵀ Q x₁ + x₂ᵀ P x₂` belongs to the symmetric block matrix
`[[J, Qᵀ], [Q, P]]`. A generalized inverse of `P` is any `G` with `P G P = P`.

Ledger:
* H2 proved for positive semidefinite blocks: `schur_isLeast`. The range condition
  `Q x₁ ∈ range P` is automatic, and the naive value `x₁ᵀ J x₁ - (Q x₁)ᵀ G (Q x₁)` is the
  attained minimum for every generalized inverse (`schur_indep`).
* H2 refuted for saddle blocks: `saddle_refuted`. Adjoining one work row on a zero-energy
  coordinate gives the multiplier block `[[0, 1], [1, 0]]`. Every `g` is a generalized
  inverse of the zero block, the naive value is `-g`, and the energy is unbounded below.
* H2' corrected: `stationary_of_range`. Here `x₂` is stationary at `x₁` when it satisfies the
  balance equation `P x₂ + Q x₁ = 0`. For symmetric `P` and `Q x₁ ∈ range P`, `-G Q x₁` is
  stationary, every stationary point has the naive value, and so the value is independent
  of `G`. Off the range the balance equation has no solution, so the eliminated object is a
  partial value whose domain is the range condition, as in H1.

The balance equation is half the first variation of the block energy in `x₂`. The two notions
agree when `(2 : R) ≠ 0`. In characteristic two the first variation vanishes identically, so
only the balance equation is meant.
-/

namespace Max.TreeCondensation.Schur

open Matrix

set_option autoImplicit false

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {m n : Type*} [Fintype m] [Fintype n]

/-- The energy of the symmetric block matrix `[[J, Qᵀ], [Q, P]]` at `(x₁, x₂)`. -/
def blockEnergy (J : Matrix m m R) (Q : Matrix n m R) (P : Matrix n n R) (x₁ : m → R)
    (x₂ : n → R) : R :=
  x₁ ⬝ᵥ (J *ᵥ x₁) + 2 * (x₂ ⬝ᵥ (Q *ᵥ x₁)) + x₂ ⬝ᵥ (P *ᵥ x₂)

/-- The naive Schur value `x₁ᵀ (J - Qᵀ G Q) x₁`. -/
def schurValue (J : Matrix m m R) (Q : Matrix n m R) (G : Matrix n n R) (x₁ : m → R) : R :=
  x₁ ⬝ᵥ (J *ᵥ x₁) - (Q *ᵥ x₁) ⬝ᵥ (G *ᵥ (Q *ᵥ x₁))

variable {J : Matrix m m R} {Q : Matrix n m R} {P G : Matrix n n R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem symm_pair (hP : Pᵀ = P) (u v : n → R) : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

/-- A nonnegative affine function of one scalar has zero slope. -/
private theorem slope_zero {c a : R} (h : ∀ t : R, 0 ≤ c + 2 * t * a) : a = 0 := by
  by_contra ha
  have := h (-(c + 1) / (2 * a))
  rw [show c + 2 * (-(c + 1) / (2 * a)) * a = -1 by field_simp; ring] at this
  linarith

/-- Positive semidefinite blocks: work on the kernel of `P` sees no coupling. -/
theorem coupling_kernel (psd : ∀ x₁ x₂, 0 ≤ blockEnergy J Q P x₁ x₂) (x₁ : m → R) {v : n → R}
    (hv : P *ᵥ v = 0) : v ⬝ᵥ (Q *ᵥ x₁) = 0 := by
  apply slope_zero (c := x₁ ⬝ᵥ (J *ᵥ x₁))
  intro t
  have := psd x₁ (t • v)
  simp only [blockEnergy, mulVec_smul, hv, smul_zero, dotProduct_zero, add_zero,
    smul_dotProduct, smul_eq_mul] at this
  linarith

/-- Positive semidefinite blocks satisfy the range condition, witnessed by any generalized
inverse. -/
theorem range_of_psd (hP : Pᵀ = P) (psd : ∀ x₁ x₂, 0 ≤ blockEnergy J Q P x₁ x₂)
    (hG : P * G * P = P) (x₁ : m → R) : P *ᵥ (G *ᵥ (Q *ᵥ x₁)) = Q *ᵥ x₁ := by
  set w := Q *ᵥ x₁
  have hGt : P * Gᵀ * P = P := by
    have := congrArg Matrix.transpose hG
    rwa [transpose_mul, transpose_mul, hP, ← Matrix.mul_assoc] at this
  have orth (z : n → R) : z ⬝ᵥ (w - P *ᵥ (G *ᵥ w)) = 0 := by
    have hv : P *ᵥ (z - Gᵀ *ᵥ (P *ᵥ z)) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hGt, sub_self]
    have h0 := coupling_kernel psd x₁ hv
    have h1 : (Gᵀ *ᵥ (P *ᵥ z)) ⬝ᵥ w = z ⬝ᵥ (P *ᵥ (G *ᵥ w)) := by
      rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm (P *ᵥ z), symm_pair hP]
    rw [sub_dotProduct, h1] at h0
    rw [dotProduct_sub]
    exact h0
  have := orth (w - P *ᵥ (G *ᵥ w))
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp this)).symm

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Completing the square around a stationary point `s` with `P s = -Q x₁`. -/
private theorem complete_square (hP : Pᵀ = P) (x₁ : m → R) {s : n → R}
    (hs : P *ᵥ s = -(Q *ᵥ x₁)) (x₂ : n → R) :
    blockEnergy J Q P x₁ x₂ =
      x₁ ⬝ᵥ (J *ᵥ x₁) + s ⬝ᵥ (Q *ᵥ x₁) + (x₂ - s) ⬝ᵥ (P *ᵥ (x₂ - s)) := by
  have hw : Q *ᵥ x₁ = -(P *ᵥ s) := by rw [hs, neg_neg]
  have cross := symm_pair hP s x₂
  simp only [blockEnergy, hw, mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_neg]
  rw [cross]
  ring

/-- H2 proved for positive semidefinite blocks. The naive Schur value is the attained
minimum over the eliminated block, for every generalized inverse. -/
theorem schur_isLeast (hP : Pᵀ = P) (psd : ∀ x₁ x₂, 0 ≤ blockEnergy J Q P x₁ x₂)
    (hG : P * G * P = P) (x₁ : m → R) :
    IsLeast {e | ∃ x₂, blockEnergy J Q P x₁ x₂ = e} (schurValue J Q G x₁) := by
  set s := -(G *ᵥ (Q *ᵥ x₁))
  have hs : P *ᵥ s = -(Q *ᵥ x₁) := by rw [mulVec_neg, range_of_psd hP psd hG]
  have value : x₁ ⬝ᵥ (J *ᵥ x₁) + s ⬝ᵥ (Q *ᵥ x₁) = schurValue J Q G x₁ := by
    rw [schurValue, neg_dotProduct, dotProduct_comm (G *ᵥ (Q *ᵥ x₁)), sub_eq_add_neg]
  have Ppsd (v : n → R) : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by
    simpa [blockEnergy] using psd 0 v
  refine ⟨⟨s, ?_⟩, ?_⟩
  · rw [complete_square hP x₁ hs, sub_self, mulVec_zero, dotProduct_zero, add_zero, value]
  · rintro e ⟨x₂, rfl⟩
    rw [complete_square hP x₁ hs, value]
    exact le_add_of_nonneg_right (Ppsd _)

/-- For positive semidefinite blocks the naive value does not depend on the generalized
inverse. -/
theorem schur_indep (hP : Pᵀ = P) (psd : ∀ x₁ x₂, 0 ≤ blockEnergy J Q P x₁ x₂)
    {G' : Matrix n n R} (hG : P * G * P = P) (hG' : P * G' * P = P) (x₁ : m → R) :
    schurValue J Q G x₁ = schurValue J Q G' x₁ :=
  (schur_isLeast hP psd hG x₁).unique (schur_isLeast hP psd hG' x₁)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- H2' corrected. For symmetric `P` under the range condition at `x₁`, the point `-G Q x₁`
solves the balance equation `P x₂ + Q x₁ = 0`, and every solution has the naive value, whatever
the generalized inverse. Holds over any field. The balance equation is the vanishing first
variation only when `(2 : R) ≠ 0`. -/
theorem stationary_of_range (hP : Pᵀ = P) (hG : P * G * P = P) (x₁ : m → R)
    (range : ∃ y, P *ᵥ y = Q *ᵥ x₁) :
    P *ᵥ (-(G *ᵥ (Q *ᵥ x₁))) + Q *ᵥ x₁ = 0 ∧
      ∀ x₂, P *ᵥ x₂ + Q *ᵥ x₁ = 0 → blockEnergy J Q P x₁ x₂ = schurValue J Q G x₁ := by
  obtain ⟨y, hy⟩ := range
  have hs : P *ᵥ (-(G *ᵥ (Q *ᵥ x₁))) = -(Q *ᵥ x₁) := by
    rw [mulVec_neg, ← hy, mulVec_mulVec, mulVec_mulVec, hG]
  refine ⟨by rw [hs, neg_add_cancel], fun x₂ hx => ?_⟩
  have hx' : P *ᵥ x₂ = -(Q *ᵥ x₁) := eq_neg_of_add_eq_zero_left hx
  rw [complete_square hP x₁ hs]
  have zero : P *ᵥ (x₂ - -(G *ᵥ (Q *ᵥ x₁))) = 0 := by rw [mulVec_sub, hx', hs, sub_self]
  rw [zero, dotProduct_zero, add_zero, schurValue, neg_dotProduct,
    dotProduct_comm (G *ᵥ (Q *ᵥ x₁)), sub_eq_add_neg]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Without the range condition the balance equation `P x₂ + Q x₁ = 0` has no solution at
`x₁`. -/
theorem no_stationary_of_not_range (x₁ : m → R) (range : ¬ ∃ y, P *ᵥ y = Q *ᵥ x₁) (x₂ : n → R) :
    P *ᵥ x₂ + Q *ᵥ x₁ ≠ 0 := fun h =>
  range ⟨-x₂, by rw [mulVec_neg, neg_eq_iff_eq_neg, eq_neg_of_add_eq_zero_left h]⟩

section Saddle

/-- The multiplier block for one work row on a zero-energy coordinate. The first block is the
multiplier, the second the field. -/
def J₀ : Matrix (Fin 1) (Fin 1) ℚ := 0
def Q₀ : Matrix (Fin 1) (Fin 1) ℚ := 1
def P₀ : Matrix (Fin 1) (Fin 1) ℚ := 0

/-- H2 refuted for the saddle. Every scalar `g` is a generalized inverse of the zero block,
the naive Schur value at multiplier `1` is `-g`, the block energy at that multiplier is
unbounded below, and the balance equation has no solution. -/
theorem saddle_refuted :
    (∀ g : ℚ, P₀ * (g • 1) * P₀ = P₀ ∧ schurValue J₀ Q₀ (g • 1) (fun _ => 1) = -g) ∧
    (∀ c : ℚ, ∃ x₂, blockEnergy J₀ Q₀ P₀ (fun _ => 1) x₂ < c) ∧
    (∀ x₂, P₀ *ᵥ x₂ + Q₀ *ᵥ (fun _ => 1) ≠ 0) ∧
    blockEnergy J₀ Q₀ P₀ (fun _ => 1) (fun _ => -1) < 0 := by
  refine ⟨fun g => ⟨by simp [P₀], ?_⟩, fun c => ⟨fun _ => (c - 1) / 2, ?_⟩, fun x₂ => ?_, ?_⟩
  · simp [schurValue, J₀, Q₀, dotProduct, smul_mulVec]
  · simp [blockEnergy, J₀, Q₀, P₀, dotProduct]
    linarith
  · intro h
    have := congrFun h 0
    simp [P₀, Q₀] at this
  · simp [blockEnergy, J₀, Q₀, P₀, dotProduct]

end Saddle

end Max.TreeCondensation.Schur

/-- info: 'Max.TreeCondensation.Schur.schur_isLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.schur_isLeast

/-- info: 'Max.TreeCondensation.Schur.schur_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.schur_indep

/-- info: 'Max.TreeCondensation.Schur.stationary_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.stationary_of_range

/-- info: 'Max.TreeCondensation.Schur.saddle_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TreeCondensation.Schur.saddle_refuted
