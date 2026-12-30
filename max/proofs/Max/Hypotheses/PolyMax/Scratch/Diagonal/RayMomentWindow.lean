import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSum

/-! # The grouped slope controls every nearby derivative

This estimate works also when the retained charges are all zero. The
thresholds compare with a slope formed before the observation moves
through the half-gap ball. Consequently a single selected centre and
transfer plan can pay for a whole region.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentWindow

open Resolution.BranchCuspKernel RayMomentBase RayMomentSum RaySignedPlan RaySignedCloud
open RaySplit Finset
set_option autoImplicit false
noncomputable section

variable {n l k j : ℕ} {p : Fin n → Space} {x y c : Space} {s : Finset (Fin n)}
  {r ε C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K F : Space → E} {q : Fin n → ℝ} {a : Plan n l}

theorem clear (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2) (i : Fin n) :
    dist x c / 2 ≤ ‖y-p i‖ := by
  rw [← dist_eq_norm]
  linarith only [h.least i,hy,dist_triangle x y (p i)]

theorem atoms (b : Bounds K (k+3) C) (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2)
    (q : Fin n → ℝ) :
    dist x c^k * ‖raw p q K y s‖ ≤ 2^(k+4)*C * (load q s / dist x c^3) := by
  rw [raw,load,sum_div]
  simp_rw [← mul_one_div (|q _|)]
  refine RayMomentSum.scale (by positivity) q ?_
  intro i _
  have rp := h.pos
  have est := RayMomentOuter.resize k (by decide : 3 ≤ 4) rp rp (zero_lt_one.trans_le b.one)
    zero_le_one (show dist x c ≤ 1*dist x c by simp)
  rw [one_pow,mul_one,mul_one] at est
  exact (mul_le_mul_of_nonneg_left (b.value (half_pos rp) _ (clear h hy i))
    (by positivity : 0 ≤ dist x c^k)).trans est

theorem edges (b : Bounds K (k+3) C) (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2)
    (a : Plan n l) :
    dist x c^k * ‖RayMomentSum.edges p a K y (inner a s)‖ ≤
      2^(k+4)*C * (carry p a s / dist x c^4) := by
  rw [RayMomentSum.edges,carry,sum_div]
  simp_rw [mul_div_assoc (|a.strength _|)]
  refine RayMomentSum.scale (by positivity) a.strength ?_
  intro i _
  have rp := h.pos
  have est := RayMomentOuter.resize k (le_refl 4) rp rp (zero_lt_one.trans_le b.one)
    (dist_nonneg (x := p (a.left i)) (y := p (a.right i)))
    (show dist x c ≤ 1*dist x c by simp)
  rw [one_pow,mul_one] at est
  have z := b.difference (half_pos rp) _ _ (clear h hy (a.left i)) (clear h hy (a.right i))
  rw [show y-p (a.left i)-(y-p (a.right i)) = p (a.right i)-p (a.left i) by abel,
    ← dist_eq_norm (p (a.right i)),dist_comm (p (a.right i))] at z
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ dist x c^k)).trans est

theorem bound (b : Bounds K (k+3) C) (h : Layout p x c s) (hy : dist x y ≤ dist x c / 2)
    (src : Sources p (add q a) K F) :
    dist x c^k * ‖F y‖ ≤ 2^(k+4)*C * gauge p q a x c s := by
  have off (i) := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos h.pos).trans_le (clear h hy i)))
  rw [RayMomentSum.split src off s,RayMomentBase.gauge,mul_add,mul_add]
  have aa := atoms b h hy q
  have bb := edges b h hy a
  have cc := RayMomentSum.outer b h hy (RayMomentOuter.coarse h) q a
  rw [one_pow,mul_one] at cc
  have rp : 0 ≤ dist x c^k := by positivity
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) rp).trans
  rw [mul_add]
  refine add_le_add ?_ cc
  apply (mul_le_mul_of_nonneg_left (norm_add_le ..) rp).trans
  rw [mul_add]
  exact add_le_add aa bb

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentWindow
