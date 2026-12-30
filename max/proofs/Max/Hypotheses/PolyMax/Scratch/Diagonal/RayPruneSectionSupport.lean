import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionModel

/-! # Strict support from the signed cluster model

An invertible spherical linearization at each point transports the
inward radial functional to field space. The exact radius constraint
pays for the entire quadratic error. No absolute field size, no lower
bound on the ambient Jacobian, and no angle of incidence are needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSupport

open Electrostatics RayPruneSectionRadii RayPruneSectionModel
open Metric (sphere mem_sphere)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {c x y : Space} {R : ℝ}

structure Layout (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ) : Prop where
  pos : 0 < R
  split : ∀ i, Split c R (p i)
  clear : ∀ v ≠ 0, 8192 * R * bill p q c R * ‖v‖ < ‖model p q c R v‖

theorem lower (h : Layout p q c R) (hx : x ∈ sphere c R) {v : Space} (nv : v ≠ 0) :
    6336 * R * bill p q c R * ‖v‖ < ‖linear p q c x v‖ := by
  have left := norm_sub_norm_le (model p q c R v) (linear p q c x v)
  rw [norm_sub_rev] at left
  linarith only [left,h.clear v nv,error h.pos h.split hx q v,
    mul_nonneg (mul_nonneg h.pos.le (nonneg p q c h.pos)) (norm_nonneg v)]

theorem invert (h : Layout p q c R) (hx : x ∈ sphere c R) :
    ∃ e : Space ≃L[ℝ] Space, ∀ v, e v = linear p q c x v := by
  let A := linear p q c x
  have inj : Function.Injective A := by
    intro v w eq
    by_contra ne
    have hi : 6336 * R * bill p q c R * ‖v-w‖ < ‖A (v-w)‖ :=
      lower h hx (sub_ne_zero.mpr ne)
    rw [map_sub,eq,sub_self,norm_zero] at hi
    exact hi.not_ge (by have := h.pos; have := nonneg p q c h.pos; positivity)
  have onto : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr onto),fun _ => rfl⟩

theorem inward (hx : x ∈ sphere c R) (hy : y ∈ sphere c R) :
    2 * ⟪c-x,y-x⟫ = ‖y-x‖^2 := by
  have len : ‖y-c‖ = ‖c-x‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm c x,mem_sphere.mp hx,mem_sphere.mp hy]
  have eq := norm_sub_sq_real (c-x) (y-x)
  rw [sub_sub_sub_cancel_right,norm_sub_rev c y,len] at eq
  linarith only [eq]

theorem strict (h : Layout p q c R) (hx : x ∈ sphere c R) (hy : y ∈ sphere c R)
    (ne : y ≠ x) {z : Space} (eq : linear p q c x z = field p q y - field p q x) :
    0 < ⟪c-x,z⟫ := by
  let v := z-(y-x)
  have small : 2 * R * ‖v‖ < ‖y-x‖^2 := by
    by_cases zero : v = 0
    · rw [zero,norm_zero,mul_zero]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _
    have gap := lower h hx zero
    have e : linear p q c x v =
        field p q y - field p q x - linear p q c x (y-x) := by
      unfold v
      rw [map_sub,eq]
    rw [e] at gap
    have bound := gap.trans_le (RayPruneSectionModel.chord h.pos h.split hx hy q)
    by_contra! bad
    linarith only [bound,mul_le_mul_of_nonneg_left bad (nonneg p q c h.pos)]
  have cross := abs_real_inner_le_norm (c-x) v
  rw [← dist_eq_norm c x,dist_comm,mem_sphere.mp hx] at cross
  have low := (abs_le.mp cross).1
  unfold v at low small
  rw [inner_sub_right] at low
  linarith only [low,small,inward hx hy]

theorem supports (h : Layout p q c R) : RayExpose.Supports (sphere c R) (field p q) := by
  intro x hx
  obtain ⟨e,lin⟩ := invert h hx
  refine ⟨ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap (c-x),?_⟩
  intro y hy ne
  rw [ContinuousLinearMap.adjoint_inner_left]
  apply strict h hx hy ne
  rw [← lin]
  exact e.apply_symm_apply _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionSupport
