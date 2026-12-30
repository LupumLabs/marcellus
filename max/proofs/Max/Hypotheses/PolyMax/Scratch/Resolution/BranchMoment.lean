import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFold
import Mathlib.Analysis.Calculus.MeanValue

/-! # Directional second derivatives of the Coulomb field

The scalar moment is the second derivative in direction v of the
projection of the field onto w. It has radial power four and a bounded
angular factor. Taking v = w = e a unit direction gives the axial
polynomial 15a³ − 9a in the direction cosine a.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchMoment

open Electrostatics NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y v w e a : Space} {t : ℝ}

/-- Angular factor for the second derivative in direction v, paired with w. -/
def angular (u v w : Space) : ℝ :=
  15 * ⟪u,v⟫^2 * ⟪w,u⟫ - 3 * (‖v‖^2 * ⟪w,u⟫ + 2 * ⟪u,v⟫ * ⟪w,v⟫)

/-- Sum of the physical source moments. -/
def moment (p : Fin n → Space) (q : Fin n → ℝ) (x v w : Space) :=
  ∑ i, q i / dist x (p i)^4 * angular (normalize (x-p i)) v w

/-- Scalar first derivative in the same directions. -/
def first (p : Fin n → Space) (q : Fin n → ℝ) (x v w : Space) :=
  ∑ i, (q i / dist x (p i)^3 * ⟪w,v⟫ -
    3*q i / dist x (p i)^5 * ⟪x-p i,v⟫ * ⟪w,x-p i⟫)

theorem axial (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (unit : ‖e‖ = 1) :
    moment p q x e e =
      ∑ i, q i / dist x (p i)^4 * (15 * ⟪normalize (x-p i),e⟫^3 -
        9 * ⟪normalize (x-p i),e⟫) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [angular,unit,real_inner_self_eq_norm_sq,unit,real_inner_comm e (normalize (x-p i))]
  ring

theorem negate (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) :
    moment p q x (-e) (-e) = -moment p q x e e := by
  rw [moment,moment,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [angular,inner_neg_left,inner_neg_right,norm_neg]
  ring

theorem first_eq (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (v w : Space) :
    first p q x v w = ⟪w,fderiv ℝ (field p q) x v⟫ := by
  rw [fderiv_field off,jacobian_apply,inner_sum]
  simp only [first,inner_sub_right,real_inner_smul_right]

private theorem path (x v : Space) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x

theorem derivative (off : ∀ i, x + t • v ≠ p i) (q : Fin n → ℝ) (w : Space) :
    HasDerivAt (fun s : ℝ => ⟪w,field p q (x+s • v)⟫) (first p q (x+t • v) v w) t := by
  have h := (hasStrictFDerivAt_field (q := q) off).hasFDerivAt.comp_hasDerivAt t (path x v t)
  rw [first_eq off,fderiv_field off]
  simpa only [Function.comp_def,inner_zero_left,add_zero] using (hasDerivAt_const t w).inner ℝ h

private theorem distance (off : x + t • v ≠ a) :
    HasDerivAt (fun s : ℝ => dist (x + s • v) a) (⟪x+t • v-a,v⟫ / dist (x+t • v) a) t := by
  have h := ((path x v t).sub_const a).norm_sq.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr off)))
  simp only [Real.sqrt_sq dist_nonneg,← dist_eq_norm] at h
  exact h.congr_deriv (by rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)])

private theorem single (off : x + t • v ≠ a) (c : ℝ) (w : Space) :
    HasDerivAt (fun s : ℝ => c / dist (x+s • v) a ^ 3 * ⟪w,v⟫ -
        3*c / dist (x+s • v) a ^ 5 * ⟪x+s • v-a,v⟫ * ⟪w,x+s • v-a⟫)
      (c / dist (x+t • v) a^4 * angular (normalize (x+t • v-a)) v w) t := by
  have dr := distance off
  have hn := dist_ne_zero.mpr off
  have dv := (path x v t).sub_const a
  have one := ((hasDerivAt_const t c).fun_div (dr.fun_pow 3) (pow_ne_zero 3 hn)).mul_const
    ⟪w,v⟫
  have two := (((hasDerivAt_const t (3*c)).fun_div (dr.fun_pow 5) (pow_ne_zero 5 hn)).mul
    (dv.inner ℝ (hasDerivAt_const t v))).mul ((hasDerivAt_const t w).inner ℝ dv)
  apply (one.sub two).congr_deriv
  simp only [Pi.mul_apply,angular,NormedSpace.normalize,
    real_inner_smul_left,real_inner_smul_right,
    ← dist_eq_norm,
    real_inner_self_eq_norm_sq,inner_zero_right,inner_zero_left,zero_add,add_zero]
  field_simp
  ring

theorem second (off : ∀ i, x + t • v ≠ p i) (q : Fin n → ℝ) (w : Space) :
    HasDerivAt (fun s : ℝ => first p q (x+s • v) v w) (moment p q (x+t • v) v w) t :=
  HasDerivAt.fun_sum fun i _ => single (off i) (q i) w

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchMoment
