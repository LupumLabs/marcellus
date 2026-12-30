import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionWide

/-! # True exterior derivative control without a field-value floor

The spherical linearization removes an ambient rank-one term.
It costs at most 48 times the inner inverse-cube scale or 48 times
the exterior inverse-fourth sum times the radius. Both are small
throughout an exterior-dominated annulus, including at its faces.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDerivative

open Electrostatics RayPruneSectionRadii RayPruneSectionJet
open RayPruneSectionRadii renaming scale → spanAt
open Conditioned.WeakSite (derivative derivative_apply)
open RayPruneSectionModel RayPruneSectionWide Finset
open Metric (sphere mem_sphere)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s : Finset (Fin n)}
  {x c a : Space} {R : ℝ}

theorem rank_one (c a x v : Space) :
    derivative 1 (x-a) v - jet c a x v =
      (3/dist x a^5 * ⟪c-x,v⟫) • (x-a) := by
  rw [derivative_apply,identity,dist_eq_norm,inner_sub_left,inner_sub_left,inner_sub_left]
  module

theorem loss (rp : 0 < R) (sep : Split c R a) (hx : x ∈ sphere c R) (v : Space) :
    ‖derivative 1 (x-a) v - jet c a x v‖ ≤ 48 * (R / spanAt c R a ^ 4) * ‖v‖ := by
  have bound := RayPruneSectionJet.linear (c-x) v (x-a) (3/dist x a^5)
  have lo := (radii rp sep hx).1
  have pos := half_pos (positive rp c a)
  have dp := pos.trans_le lo
  rw [abs_of_pos (by positivity : 0 < 3/dist x a^5),← dist_eq_norm c x,dist_comm c x,
    mem_sphere.mp hx,← dist_eq_norm x a] at bound
  rw [rank_one]
  apply bound.trans
  rw [show 3/dist x a^5*R*dist x a = 3*R/dist x a^4 by field_simp]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left (by positivity)
    (pow_pos pos _) (pow_le_pow_left₀ pos.le lo _)).trans_eq
      (by rw [div_pow]; ring)) (norm_nonneg v)

def width (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) :=
  ∑ i, |q i| * (R / spanAt c R (p i)^4)

theorem debit (h : Wide p q c s M R) :
    depth M * width p q c R ≤ 3 * RaySplit.grade p q c s := by
  have each (i : Fin n) :
      |q i| * (R / spanAt c R (p i)^4) ≤
        (if i ∈ s then |q i| / R^3 else 0) + R * (|q i| * rate c R (p i)) := by
    by_cases hi : i ∈ s
    · rw [if_pos hi,near (h.inn i hi)]
      have rp := h.rp
      rw [show |q i| * (R / R ^ 4) = |q i| / R^3 by field_simp]
      exact le_add_of_nonneg_right (mul_nonneg rp.le
        (mul_nonneg (abs_nonneg _) (nn rp _ _)))
    have lo := RayPruneSectionWide.outer h i (mem_compl.mpr hi)
    have dp : 0 < dist c (p i) := by linarith [h.rp]
    rw [if_neg hi,zero_add,rate,far h.rp lo]
    exact le_of_eq (by field_simp)
  have cap := sum_le_sum (s := univ) fun i _ => each i
  have eq : Finset.univ.filter (fun i : Fin n => i ∈ s) = s := by ext; simp
  rw [sum_add_distrib,← sum_filter,eq,← sum_div,← mul_sum] at cap
  apply (mul_le_mul_of_nonneg_left cap (pos M).le).trans
  change depth M * (RaySplit.load q s / R^3 + R * bill p q c R) ≤ _
  linarith only [h.light,budget h]

theorem derivative_sum (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v : Space) :
    fderiv ℝ (field p q) x v = ∑ i, q i • derivative 1 (x-p i) v := by
  rw [fderiv_field off,jacobian_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_apply,dist_eq_norm]
  module

theorem compare (h : Wide p q c s M R) (hx : x ∈ sphere c R) (v : Space) :
    depth M * ‖fderiv ℝ (field p q) x v - RayPruneSectionModel.linear p q c x v‖ ≤
      144 * RaySplit.grade p q c s * ‖v‖ := by
  have one (i) : ‖derivative 1 (x-p i) v - jet c (p i) x v‖ ≤
      48 * ‖v‖ * (R / spanAt c R (p i)^4) :=
    (loss h.rp (RayPruneSectionWide.split h i) hx v).trans_eq (by ring)
  have le := cost q one
  simp only [smul_sub,sum_sub_distrib] at le
  rw [derivative_sum (fun i => off h.rp (RayPruneSectionWide.split h i) hx),
    RayPruneSectionModel.linear,_root_.sum_apply]
  simp only [smul_apply]
  apply (mul_le_mul_of_nonneg_left le (pos M).le).trans
  have b := mul_le_mul_of_nonneg_right (debit h) (norm_nonneg v)
  unfold width at b
  linarith only [b]

theorem outer (h : Wide p q c s M R) (hx : x ∈ sphere c R) (v : Space) :
    depth M * ‖fderiv ℝ (field p q) x v - base p q c s v‖ ≤
      2353 * RaySplit.grade p q c s * ‖v‖ := by
  let H := RayPruneSectionModel.linear p q c x v
  have eq := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (field p q) x v) H (base p q c s v)
  have step := norm_sub_le_norm_sub_add_norm_sub H (model p q c R v) (base p q c s v)
  apply (mul_le_mul_of_nonneg_left (eq.trans (add_le_add le_rfl step)) (pos M).le).trans
  rw [mul_add,mul_add]
  have a := RayPruneSectionModel.error h.rp (RayPruneSectionWide.split h) hx q v
  have b := mul_le_mul_of_nonneg_left a (pos M).le
  unfold H
  linarith only [b,compare h hx v,centre h v,
    mul_le_mul_of_nonneg_right (budget h) (norm_nonneg v)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDerivative
