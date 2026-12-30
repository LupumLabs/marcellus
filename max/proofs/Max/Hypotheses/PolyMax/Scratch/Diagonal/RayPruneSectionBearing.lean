import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionTilt
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSection

/-! # Sphere support after a linear correction along the target

The price of the second-order chord remainder is unchanged.
When testing the original field preimages, the corrected image
remains on the very same line, with a possibly different parameter.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBearing

open Electrostatics RaySurface RayAngle JointTailSection JointTailTally
open RayPruneSectionRadii RayPruneSectionModel RayPruneSectionTilt
open Metric (sphere)
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x c e : Space} {R : ℝ} {A : Space →L[ℝ] Space} {a : Plane}

structure Clear (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (R : ℝ)
    (A : Space →L[ℝ] Space) : Prop where
  pos : 0 < R
  split : ∀ i, Split c R (p i)
  high : ∀ v ≠ 0, 8192 * R * bill p q c R * ‖v‖ < ‖model p q c R v + A v‖

theorem lower (h : Clear p q c R A) (hx : x ∈ sphere c R) {v : Space} (nz : v ≠ 0) :
    6336 * R * bill p q c R * ‖v‖ < ‖(linear p q c x + A) v‖ := by
  have low := norm_sub_norm_le (model p q c R v + A v) (linear p q c x v + A v)
  rw [add_sub_add_right_eq_sub,norm_sub_rev] at low
  rw [add_apply]
  linarith only [h.high v nz,low,error h.pos h.split hx q v,
    mul_nonneg (mul_nonneg h.pos.le (nonneg p q c h.pos)) (norm_nonneg v)]

theorem supports (h : Clear p q c R A) :
    RayExpose.Supports (sphere c R) (fun x => field p q x + A x) := by
  intro x hx
  let D := linear p q c x + A
  have inj : Function.Injective D := by
    intro v w eq
    by_contra ne
    have hi : 6336 * R * bill p q c R * ‖v-w‖ < ‖D (v-w)‖ :=
      lower h hx (sub_ne_zero.mpr ne)
    rw [map_sub,eq,sub_self,norm_zero] at hi
    exact hi.not_ge (by have := h.pos; have := nonneg p q c h.pos; positivity)
  have onto := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  let f := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr onto)
  refine ⟨ContinuousLinearMap.adjoint f.symm.toContinuousLinearMap (c-x),?_⟩
  intro y hy ne
  rw [ContinuousLinearMap.adjoint_inner_left]
  let z := f.symm (field p q y + A y - (field p q x + A x))
  let v := z-(y-x)
  have eq : D z = field p q y + A y - (field p q x + A x) := f.apply_symm_apply _
  have small : 2 * R * ‖v‖ < ‖y-x‖^2 := by
    by_cases zero : v = 0
    · rw [zero,norm_zero,mul_zero]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _
    have gap := lower h hx zero
    have act : D v = field p q y - field p q x - linear p q c x (y-x) := by
      unfold v
      rw [map_sub,eq]
      simp only [D,add_apply,map_sub]
      abel
    rw [act] at gap
    have bound := gap.trans_le (chord h.pos h.split hx hy q)
    by_contra! bad
    linarith only [bound,mul_le_mul_of_nonneg_left bad (nonneg p q c h.pos)]
  have cr := abs_real_inner_le_norm (c-x) v
  rw [← dist_eq_norm c x,dist_comm,Metric.mem_sphere.mp hx] at cr
  have low := (abs_le.mp cr).1
  unfold v at low small
  rw [inner_sub_right] at low
  change 0 < ⟪c-x,z⟫
  linarith only [low,small,RayPruneSectionSupport.inward hx hy]

theorem cap (h : Clear p q c R (correction p q x e a L)) :
    Capped p q (sphere c R) a 2 := by
  apply RayExpose.line (supports h) 0 (dir a)
  rintro y ⟨hy,t,eq⟩
  refine ⟨hy,t + Conditioned.slope p q x / 2^L * ⟪e,y⟫,?_⟩
  rw [along,zero_add,add_smul,← eq]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionBearing
