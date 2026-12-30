import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDipoleBound
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStatic

/-! # A small original force puts a quiet moving zero in the original region

The error on the original determinant follows from the force error
at the same point. This uses signed cancellation of the two sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReturn

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel
open JointMixedLinear JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointMixedTolerance JointMixedJacobian

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space} {t δ : ℝ}

theorem strength (d : Directed q i j) (p : Fin n → Space) (x : Space) :
    slope p (merge q i j - q) x ≤ slope p q x := by
  refine Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Pi.sub_apply]
  by_cases a : k = i
  · rw [a,JointWeakDeleteMerge.zero q d.ne,zero_sub,abs_neg]
  by_cases b : k = j
  · rw [b,at_target q d.ne,add_sub_cancel_left]
    exact d.le
  rw [unchanged q a b,sub_self,abs_zero]
  exact abs_nonneg _

theorem moved (d : Directed q i j) (lo : 0 ≤ t) (hi : t ≤ 1) (p : Fin n → Space) (x : Space) :
    slope p (load q (merge q i j) t) x ≤ 2 * slope p q x := by
  apply (slope_affine ..).trans
  rw [abs_of_nonneg lo,two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (slope_nonneg ..) hi).trans (strength d p x))

theorem impulse (lo : 0 ≤ t) (root : Equilibrium p (load q (merge q i j) t) x) :
    t * ‖field p (merge q i j - q) x‖ = ‖field p q x‖ := by
  have e := root.2
  rw [load,JointMixedImpulse.affine,add_eq_zero_iff_neg_eq] at e
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg lo,norm_neg] using congrArg norm e.symm

variable [NeZero n]

theorem difference (d : Directed q i j) (lo : 0 ≤ t)
    (root : Equilibrium p (load q (merge q i j) t) x) (u v : Axis) :
    |J p (load q (merge q i j) t) x u v - J p q x u v| ≤
      20 * ‖field p q x‖ / gap p x := by
  rw [load,affine,add_sub_cancel_left,abs_mul,abs_of_nonneg lo,le_div_iff₀ (gap_pos root.1),
    ← impulse lo root]
  linear_combination t * JointMixedDipoleBound.estimate root.1 d u v

theorem original (d : Directed q i j) (lo : 0 ≤ t) (hi : t ≤ 1) (dp : 0 < δ)
    (root : Equilibrium p (load q (merge q i j) t) x)
    (quiet : |(fderiv ℝ (field p (load q (merge q i j) t)) x).det| <
      δ/1024 * slope p (load q (merge q i j) t) x ^ 3)
    (small : ‖field p q x‖ < δ/32768 * scale p q x) :
    x ∈ near p q δ := by
  let a := load q (merge q i j) t
  have gp := gap_pos root.1
  have sp := slope_nonneg p q x
  rw [scale_eq] at small
  change ‖field p q x‖ < δ/32768 * (gap p x * slope p q x) at small
  refine ⟨⟨root.1,?_⟩,?_⟩
  · rw [scale_eq]
    exact small.trans_le (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg gp.le sp))
  have sizeA (u v) : |J p a x u v| ≤ 8 * slope p q x := by
    linarith only [JointMixedLinear.size root.1 a u v,show slope p a x ≤ 2*slope p q x
      from moved d lo hi p x]
  have sizeB (u v) : |J p q x u v| ≤ 8 * slope p q x := by
    linarith only [JointMixedLinear.size root.1 q u v,sp]
  have err (u v) : |J p a x u v - J p q x u v| ≤ 20*δ/32768 * slope p q x := by
    refine (difference d lo root u v).trans ((div_le_iff₀ gp).mpr ?_)
    linarith only [small]
  have dif := EventDet.lipschitz _ _ sizeA sizeB err
  rw [J,J,exact_det root.1,exact_det root.1,abs_sub_comm] at dif
  have up := (abs_sub_abs_le_abs_sub ..).trans dif
  have cap : δ/1024 * slope p a x ^ 3 ≤ δ/1024 * (2 * slope p q x)^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (slope_nonneg ..) (moved d lo hi p x) 3)
      (by positivity)
  linarith only [up,quiet.trans_le cap,show 0 ≤ δ*slope p q x^3 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReturn
