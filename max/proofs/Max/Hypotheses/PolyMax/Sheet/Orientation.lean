import Max.Hypotheses.PolyMax.Sheet.Orientation.Identity
import Max.Hypotheses.PolyMax.Sheet.Orientation.Degree
import Max.Hypotheses.PolyMax.Bidegree.Divided.Jacobian

/-! # Jacobian orientation on the signed ratio sheets

The fixed-bidegree multiplier `H` gives a positive diagonal on the
all-positive sheet. On any other sheet the residual sign is exactly
the product of the signs of the non-anchor ratios. These conclusions
need simplicity of the derivative but no sign condition on the
physical strengths.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orientation

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {z : Point j} {s : Signs n} {x : Space}

open Bidegree (jacobian)

theorem determinant (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j)
    (ratios : ∀ i : Ratio j, z.2 i ^ 2 * D p j t z i.val = D p j t z j) :
    (jacobian (system p q j t) z).det * D p j t z j ^ 3 =
      H p q j t z * ∏ i, diagonal p t z i :=
  factor p q t z ratios _ (Bidegree.jacobian_mulVec _ _)

private theorem signed_pivots (ht : 0 < t) (p : Fin n → Space) (j : Fin n)
    (s : Signs n) (x : Space) :
    0 < (∏ i, diagonal p t (lift p j t s x) i) * ∏ i : Ratio j, polarity (s i.val) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ => ?_
  rw [diagonal,D_lift]
  have hj := radial_pos ht p x j
  have hi := radial_pos ht p x i.val
  have sq := Soft.square_pos p ht.ne' x i.val
  cases hs : s i.val <;> simp [lift,polarity,hs,neg_div] <;> positivity

private theorem sign_of_identity {A B C D S : ℝ} (eq : A * D^3 = B * C)
    (ha : A ≠ 0) (hd : 0 < D) (hc : 0 < C*S) : 0 < B*A*S := by
  have hs : S ≠ 0 := right_ne_zero_of_mul hc.ne'
  rw [← mul_pos_iff_of_pos_right hc]
  rw [show B*A*S*(C*S) = (B*C)*A*S^2 by ring,← eq,
    show A * D^3 * A = A^2 * D^3 by ring]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero ha) (pow_pos hd _)) (sq_pos_of_ne_zero hs)

/-- The target sign depends only on the parity of the negative ratios. -/
theorem signed (ht : 0 < t)
    (simple : Function.Bijective (fderiv ℝ (system p q j t) (lift p j t s x))) :
    0 < H p q j t (lift p j t s x) * (jacobian (system p q j t) (lift p j t s x)).det *
      ∏ i : Ratio j, polarity (s i.val) := by
  have ratios (i : Ratio j) : (lift p j t s x).2 i ^ 2 * D p j t (lift p j t s x) i.val =
      D p j t (lift p j t s x) j :=
    sub_eq_zero.mp (graph_ratio ht p q s x i)
  refine sign_of_identity (determinant p q t _ ratios) (Bidegree.det_jacobian_ne_zero simple)
    ?_ (signed_pivots ht p j s x)
  rw [D_lift]
  exact Soft.square_pos p ht.ne' x j

theorem positive (ht : 0 < t) (simple : Function.Bijective
    (fderiv ℝ (system p q j t) (lift p j t (fun _ => true) x))) :
    0 < H p q j t (lift p j t (fun _ => true) x) *
      (jacobian (system p q j t) (lift p j t (fun _ => true) x)).det := by
  simpa [polarity] using signed ht simple

end
end Max.Hypotheses.PolyMax.Sheet.Orientation
