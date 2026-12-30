import Max.Hypotheses.PolyMax.Challenge.Record.Exact.Radial
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # A lower bound on the field scale outside the split

Measure the radius from the fixed site. Once the separation of the
two sites is at most half that radius, the closest charge is at least
half a radius away, and the fixed charge alone supplies enough scale.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Record

open Electrostatics Set Metric Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
    {e x : Space} {r t s τ : ℝ}

theorem unit_radial (a x : Space) (ne : x ≠ a) :
    ∃ u : Space, ‖u‖ = 1 ∧ a + ‖x-a‖ • u = x := by
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne)
  refine ⟨‖x-a‖⁻¹ • (x-a),?_,by rw [smul_inv_smul₀ nz,add_sub_cancel]⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ nz]

theorem connected_annulus (a : Space) (r R : ℝ) (hr : 0 < r) :
    IsPreconnected {y | r ≤ ‖y-a‖ ∧ ‖y-a‖ ≤ R} := by
  let f (z : ℝ × Space) := a + z.1 • z.2
  have eq : {y | r ≤ ‖y-a‖ ∧ ‖y-a‖ ≤ R} = f '' (Icc r R ×ˢ sphere (0 : Space) 1) := by
    ext y
    constructor
    · rintro ⟨lo,hi⟩
      obtain ⟨u,hu,h⟩ := unit_radial a y (sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le lo)))
      exact ⟨(‖y-a‖,u),⟨⟨lo,hi⟩,by simpa using hu⟩,h⟩
    · rintro ⟨⟨t,u⟩,⟨⟨lo,hi⟩,hu⟩,rfl⟩
      have unit : ‖u‖ = 1 := by simpa using hu
      change r ≤ ‖a + t • u - a‖ ∧ ‖a + t • u - a‖ ≤ R
      rw [add_sub_cancel_left,norm_smul,unit,mul_one,Real.norm_of_nonneg (hr.le.trans lo)]
      exact ⟨lo,hi⟩
  rw [eq]
  have dim : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space])
  exact (isPreconnected_Icc.prod (isPreconnected_sphere dim 0 1)).image f
    (by unfold f; fun_prop)

theorem shift_scale (unit : ‖e‖ = 1) (hr : 0 < r) (radius : ‖x-p i‖ = r)
    (near : ∀ k, r ≤ ‖x-p k‖) (tiny : |s| ≤ r/2) (big : 2 * |q i| ≤ t) :
    (∀ k, x ≠ shift p i e s k) ∧
      t / 4 ≤ r^2 * scale (shift p i e s) (split q i t) x := by
  have sep (k) : r/2 ≤ dist x (shift p i e s k) := by
    refine Fin.cases ?_ (fun j => ?_) k
    · have h := dist_triangle x (p i + s • e) (p i)
      rw [dist_eq_norm (p i + s • e),add_sub_cancel_left,norm_smul,unit,mul_one,
        Real.norm_eq_abs,dist_eq_norm x (p i),radius] at h
      rw [shift,Fin.cons_zero]
      linarith
    · rw [shift,Fin.cons_succ,dist_eq_norm]
      exact (half_le_self hr.le).trans (near _)
  refine ⟨fun k => dist_pos.mp ((half_pos hr).trans_le (sep k)),?_⟩
  have hi : t/2 ≤ |split q i t i.succ| := by
    have eq : split q i t i.succ = q i - t := by simp [split,balanced,sub_eq_add_neg]
    rw [eq]
    linarith [neg_le_abs (q i-t),le_abs_self (q i)]
  let w (k) := |weight (shift p i e s) (split q i t) x k|
  have nn (k) : 0 ≤ w k := abs_nonneg _
  have factor : w i.succ = |split q i t i.succ| / r^3 := by
    simp [w,weight,shift,dist_eq_norm,radius,abs_div]
  have low : r/2 * w i.succ ≤ scale (shift p i e s) (split q i t) x :=
    mul_le_mul ((Finset.le_inf'_iff ..).mpr (fun k _ => sep k))
      (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ _))
      (nn _) ((half_pos hr).le.trans ((Finset.le_inf'_iff ..).mpr fun k _ => sep k))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (sq_nonneg r))
  rw [factor]
  field_simp
  linarith

end
end Max.Hypotheses.PolyMax.Challenge.Record
