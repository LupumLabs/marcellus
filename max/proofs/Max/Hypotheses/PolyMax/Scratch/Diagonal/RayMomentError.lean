import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentWindow

/-! # Approximation by the inner monopole and summed dipole

For the Jacobian the omitted exterior pays its own fixed slope.
For the second derivative the exterior gains the same ε as the
interior Taylor error. The signed moment vector is the same in
both comparisons, including when it vanishes exactly.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentError

open Resolution.BranchCuspKernel RayMomentBase RayMomentInner RaySignedPlan RaySignedCloud
open RaySplit RayDipoleInside RayMomentSum

set_option autoImplicit false
noncomputable section

variable {n l k : ℕ} {p : Fin n → Space} {x c : Space} {s : Finset (Fin n)}
  {ε C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K F : Space → E} {q : Fin n → ℝ} {a : Plan n l}

theorem signed (q : Fin n → ℝ) (s : Finset (Fin n)) : |RayDipoleInside.net q s| ≤ load q s :=
  Finset.abs_sum_le_sum_abs ..

theorem mono (b : Bounds K (k+3) C) (rp : 0 < dist x c) (Q : ℝ) :
    dist x c^k * ‖Q • K (x-c)‖ ≤ C * (|Q|/dist x c^3) := by
  rw [norm_smul,Real.norm_eq_abs]
  have h := b.value rp (x-c) (dist_eq_norm ..).le
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (abs_nonneg _)) (by positivity : 0 ≤ dist x c^k)).trans_eq
  rw [pow_add]
  field_simp

theorem dipole (b : Bounds K (k+3) C) (rp : 0 < dist x c) (a : Plan n l)
    (p : Fin n → Space) (s : Finset (Fin n)) :
    dist x c^k * ‖fderiv ℝ K (x-c) (vector p a s)‖ ≤ C * (carry p a s/dist x c^4) := by
  have cp := zero_lt_one.trans_le b.one
  have le := ((fderiv ℝ K (x-c)).le_opNorm (vector p a s)).trans (mul_le_mul
    (b.derivative rp _ (dist_eq_norm ..).le) (size p a s) (norm_nonneg _) (by positivity))
  apply (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ dist x c^k)).trans_eq
  rw [pow_add _ (k+3),pow_add _ k]
  field_simp

theorem bound (b : Bounds K (k+3) C) (h : Quiet p x c s ε) (src : Sources p (add q a) K F) :
    dist x c^k * ‖F x - RayDipoleInside.net q s • K (x-c) - fderiv ℝ K (x-c) (vector p a s)‖ ≤
      16*C*ε * (load q s / dist x c^3) + 4*C*ε * (carry p a s / dist x c^4) +
        2^(k+4)*C*ε^k * exterior p q a c s := by
  have off (i) := dist_pos.mp (h.1.pos.trans_le (h.1.least i))
  have rp : 0 ≤ dist x c^k := by positivity
  let Q := RayDipoleInside.net q s
  let V := fderiv ℝ K (x-c) (vector p a s)
  have eq : F x - Q • K (x-c) - V =
      (raw p q K x s - Q • K (x-c)) + (edges p a K x (inner a s) - V) + last p q a K x s := by
    rw [RayMomentSum.split src off s]
    abel
  rw [eq]
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) rp).trans
  rw [mul_add]
  refine add_le_add ?_ (RayMomentSum.outer b h.1 (by rw [dist_self]; positivity)
    (RayMomentOuter.ratio h) q a)
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) rp).trans
  rw [mul_add]
  exact add_le_add (RayMomentSum.mono b h q) (RayMomentSum.dipole b h a)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentError
