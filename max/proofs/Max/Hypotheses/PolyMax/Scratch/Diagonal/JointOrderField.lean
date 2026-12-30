import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderCurve

/-! # Small original force on the entire lifted section

The time of the section is unrestricted. Control its original field
by the displacement from the small-field base, measured in units of
the original nearest-site distance.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderField

open Electrostatics Conditioned Resolution.SplitScale SignSpread EventModel Set
open JointMixedSliceMap JointMixedSliceGain JointOrderScale JointMixedRegularTest
open JointOrderCurve JointMixedLinear

set_option autoImplicit false
noncomputable section

variable {n m L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {K : Set Space} {x y : Space} {k : Axis}

theorem radius (m : ℕ) : 262144 * (2:ℝ)^m * fraction (m+1) ≤ 1 ∧
    6 * (tol (precision (m+1)) + 520 * fraction (m+1)) < tol m := by
  have h : tol (precision (m+1)) ≤ fraction (m+1) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by unfold precision; omega))
  have eq : fraction (m+1) = tol m / 2^55 := by
    rw [fraction,tol,tol,show m+1+54=m+55 by omega,pow_add,mul_inv,div_eq_mul_inv]
  rw [eq] at h ⊢
  refine ⟨?_,by linarith [pos m]⟩
  rw [tol]
  field_simp
  norm_num

theorem near (live : ∃ i, q i ≠ 0) (start : x ∈ smallField p q (tol (precision (m+1))))
    (low : L ≤ m) (short : dist x y ≤ 2 * limit p x (m+1)) :
    y ∈ smallField p q (tol L) := by
  have g := gap_pos start.1
  have s := slope_pos live start.1
  have f := frac_pos (m+1)
  have st : Step p q q x y (gap p x) (2 * fraction (m+1)) 0 :=
    ⟨g,nearest p x,by positivity,JointMixedSliceGain.half _,
      by rw [mul_assoc]; exact short,by rw [abs_zero,zero_mul]; positivity⟩
  have close : dist x y ≤ 2 * reach p x m := by
    refine short.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [limit,reach,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (radius m).1 g.le]
  have pay := scale_ratio live start.1 (centre start.1 m) close
  have p0 := Resolution.Component.scale_positive live start.1
  have size : scale p q x = gap p x * slope p q x := scale_eq ..
  have err : ‖field p q y‖ - ‖field p q x‖ ≤ 520 * fraction (m+1) * scale p q x := by
    refine ((norm_sub_norm_le ..).trans (JointMixedImpulse.change st)).trans ?_
    rw [size]
    exact (mul_le_mul_of_nonneg_left st.motion (by positivity)).trans_eq (by ring)
  have t : tol m ≤ tol L :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) low)
  have small := (radius m).2.trans_le t
  refine ⟨st.clear,?_⟩
  linarith only [err,start.2,mul_lt_mul_of_pos_right small p0,
    mul_le_mul_of_nonneg_left pay (pos L).le]

theorem along (live : ∃ i, q i ≠ 0) (sub : K ⊆ zone p q Q k m) (low : L ≤ m) :
    ∀ w ∈ curve p q Q k m K, w.2 ∈ smallField p q (tol L) := by
  rintro w ⟨u,hu,v,hv,rfl⟩
  apply near live (sub hu).1 low
  simp only [atPoint,base,dist_self_add_right]
  exact (plane_le k v).trans (mul_le_mul_of_nonneg_left hv.1 (by norm_num))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderField
