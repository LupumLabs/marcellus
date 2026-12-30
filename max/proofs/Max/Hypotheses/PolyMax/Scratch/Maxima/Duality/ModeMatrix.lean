import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeExact
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The ten-column determinant test

The first eight columns are the signed corner modes. Columns nine and ten
are at arbitrary additional positions. The coordinates are explicitly the
two gradients and symmetric moments in the order of the paired jet. Cramer's
rule tests both unsigned coefficients by signs of determinants. This module
is pure linear algebra and does not assume the corner rank.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeMatrix

open Jet Rank ModeExact Matrix

set_option autoImplicit false
noncomputable section

abbrev I := Fin 8 ⊕ Fin 2

/-- Five entries for the first observation followed by five for the second. -/
def coordinates : Two →ₗ[ℝ] (I → ℝ) where
  toFun J := Sum.elim
    ![J.1.1.1, J.1.1.2, J.1.2.1, J.1.2.2.1, J.1.2.2.2,
      J.2.1.1, J.2.1.2, J.2.2.1] ![J.2.2.2.1, J.2.2.2.2]
  map_add' _ _ := by ext i; rcases i with i | i <;> fin_cases i <;> rfl
  map_smul' _ _ := by ext i; rcases i with i | i <;> fin_cases i <;> rfl

theorem faithful : Function.Injective coordinates := by
  intro a b h
  ext
  exacts [congrFun h (.inl 0), congrFun h (.inl 1), congrFun h (.inl 2), congrFun h (.inl 3),
    congrFun h (.inl 4), congrFun h (.inl 5), congrFun h (.inl 6), congrFun h (.inl 7),
    congrFun h (.inr 0), congrFun h (.inr 1)]

/-- Rows index scalar coordinates and columns index modes or point sources. -/
def table (u : I → Two) : Matrix I I ℝ := Matrix.of fun i j => coordinates (u j) i

variable {u : I → Two} {c : I → ℝ} {T : Two}

theorem product (u : I → Two) (c : I → ℝ) :
    table u *ᵥ c = coordinates (∑ i, c i • u i) := by
  ext i
  simp only [mulVec, dotProduct, table, Matrix.of_apply, map_sum, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem det_ne (li : LinearIndependent ℝ u) : (table u).det ≠ 0 := by
  intro hz
  obtain ⟨v,nz,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [product, ← map_zero coordinates] at hv
  exact nz (funext (Fintype.linearIndependent_iff.mp li v (faithful hv)))

/-- Cramer numerators have exactly the common signed determinant factor. -/
theorem cramer (eq : ∑ i, c i • u i = T) (i : I) :
    ((table u).updateCol i (coordinates T)).det = (table u).det * c i := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, ← eq, ← product,
    mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  rfl

/-- A singular table is not a witness to this sign test. -/
def Bad (u : I → Two) (T : Two) : Prop :=
  (table u).det ≠ 0 ∧ ∀ j : Fin 2,
    0 ≤ ((table u).updateCol (.inr j) (coordinates T)).det * (table u).det

theorem bad_of_solution (li : LinearIndependent ℝ u) (eq : ∑ i, c i • u i = T)
    (pos : ∀ j, 0 ≤ c (.inr j)) : Bad u T := by
  refine ⟨det_ne li,fun j => ?_⟩
  rw [cramer eq,mul_comm _ (c _),mul_assoc,← sq]
  exact mul_nonneg (pos j) (sq_nonneg _)

theorem solution (h : Bad u T) :
    ∃ c : I → ℝ, (∀ j, 0 ≤ c (.inr j)) ∧ ∑ i, c i • u i = T := by
  let A := table u
  have hn : A.det ≠ 0 := h.1
  refine ⟨A.det⁻¹ • A.cramer (coordinates T),fun j => ?_,?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, ← div_eq_inv_mul]
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hn)
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ hn]
    exact h.2 j
  apply faithful
  rw [← product, mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hn]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeMatrix
