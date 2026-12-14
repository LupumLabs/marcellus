import Mhd.Kyp.Hall.Locality.ContactFullCircle

/-!
# Order bounds for all compressed witnesses

For a two-by-two matrix N of positive determinant and trace, suppose
subtracting a symmetric H can only decrease every output norm. Then H
is positive semidefinite. To see this, test the mixed term at the input
and at its image under the adjugate of N. Apply this to both orthogonal
factors of the diagonal bound.
-/

namespace Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
noncomputable section

open Modal FirstMode Matrix

private theorem order (a b c d u v w : ℝ) (hdet : 0 < a*d-b*c) (htr : 0 < a+d)
    (h : ∀ X Y, (a*X+b*Y-(u*X+v*Y))^2 + (c*X+d*Y-(v*X+w*Y))^2 ≤
      (a*X+b*Y)^2 + (c*X+d*Y)^2) (X Y : ℝ) : 0 ≤ pair u v w X Y := by
  let L (x y : ℝ) := (a*x+b*y)*(u*x+v*y)+(c*x+d*y)*(v*x+w*y)
  have hL (x y : ℝ) : 0 ≤ L x y := by
    unfold L
    linarith only [h x y,sq_nonneg (u*x+v*y),sq_nonneg (v*x+w*y)]
  apply nonneg_of_mul_nonneg_right _ (mul_pos hdet htr)
  rw [show (a*d-b*c)*(a+d)*pair u v w X Y =
      (a*d-b*c)*L X Y + L (d*X-b*Y) (-c*X+a*Y) by
    unfold L pair
    ring]
  exact add_nonneg (mul_nonneg hdet.le (hL _ _)) (hL _ _)

variable {s t k y A B σ τ j e α β : ℝ}

private theorem Circle.det (h : Circle s t k y A B σ τ j) :
    0 < A*τ*(B*τ)-(j+1-s*y)*(j-1) := by
  rw [h.right,show j-1 = -(A*σ) by linarith only [h.left]]
  linarith only [mul_pos h.pos₁ h.pos₂,congrArg (A*B*·) h.norm]

theorem Circle.extremal (h : Circle s t k y A B σ τ j) (hc : compressed s t k y e α β)
    (X Y : ℝ) :
    0 ≤ pair (α-A*(-τ)) (e-j) (β-B*(-τ)) X Y ∧
    0 ≤ pair (A*τ-α) (j-e) (B*τ-β) X Y := by
  have hn (x y' : ℝ) : 0 ≤ residual s t k y e α β x y' := pair_iff.mpr hc x y'
  have htr := add_pos (mul_pos h.pos₁ h.pos) (mul_pos h.pos₂ h.pos)
  constructor
  · apply order (A*τ) (-(j+1-s*y)) (-(j-1)) (B*τ) _ _ _ _ htr
    · intro x y'
      have he := h.zero (z := -τ) (neg_sq τ) x y'
      have hp := hn x y'
      rw [h.residual_eq] at he hp
      linarith only [he,hp]
    · simpa only [neg_mul_neg] using h.det
  apply order (A*τ) (j+1-s*y) (j-1) (B*τ) _ _ _ h.det htr
  intro x y'
  have he := h.zero (z := τ) rfl x y'
  have hp := hn x y'
  rw [h.residual_eq] at he hp
  linarith only [he,hp]

theorem difference (s l t k y e₁ α₁ β₁ e₂ α₂ β₂ : ℝ) (x : Fin 4 → ℝ) :
    x ⬝ᵥ (storage s l t k y e₁ α₁ β₁ *ᵥ x) - x ⬝ᵥ (storage s l t k y e₂ α₂ β₂ *ᵥ x) =
      unit s l*pair (α₁-α₂) (e₁-e₂) (β₁-β₂) (x 3-y*x 0) (x 2-t*x 1) := by
  simp [storage,family,offset,edge01,edge02,edge13,mulVec,dotProduct,Fin.sum_univ_four,
    Matrix.cons_val,pair]
  ring

end
end Mhd.Kyp.Hall.Model.Cycle.Envelope.Contact
