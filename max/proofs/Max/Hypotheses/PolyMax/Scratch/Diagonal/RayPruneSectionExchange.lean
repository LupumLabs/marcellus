import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDerivative
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPair

/-! # Inner and exterior increments across a complete annulus

For the inner charges estimate the two endpoint fields directly. A
segment between observations may enter the inner hole or hit a pole.
For exterior charges the full ball is clear, so only there do we use
the mean value inequality against the fixed derivative at the center.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExchange

open Conditioned.WeakSite RayPruneSectionJet RaySignedPair Metric

set_option autoImplicit false
noncomputable section

variable {a y z c : Space} {R : ℝ}

theorem translated (a y z : Space) :
    dist (a-z) (a-y) = dist z y := by
  rw [dist_eq_norm,show a-z-(a-y) = y-z by abel,← dist_eq_norm,dist_comm]

theorem swap (a y z : Space) :
    radius 0 (a-z) (a-y) = min (dist z a) (dist y a) := by
  simp only [radius,dist_eq_norm,zero_sub,norm_neg,norm_sub_rev a]

theorem inner (rp : 0 < R) (inside : 2*dist c a ≤ R)
    (hy : R ≤ dist y c) (hz : R ≤ dist z c) :
    ‖atom a z - atom a y‖ ≤ 64 * ‖z-y‖ / R^3 := by
  have sep : R/2 ≤ radius 0 (a-z) (a-y) := by
    rw [swap]
    exact le_min (by linarith only [inside,hz,dist_triangle z a c,dist_comm a c])
      (by linarith only [inside,hy,dist_triangle y a c,dist_comm a c])
  have h := (pair 1 (half_pos rp) sep).1
  rw [change,size,translated,abs_one,one_mul,div_pow,dist_eq_norm] at h
  unfold atom
  simp only [RayEuler.force,source,zero_sub,neg_sub,dist_eq_norm] at h ⊢
  exact h.trans_eq (by ring)

theorem live (rp : 0 < R) (far : 2*R ≤ dist c a) (hy : y ∈ closedBall c R) :
    0 < dist c a ∧ dist c a / 2 ≤ dist y a := by
  have lo := mem_closedBall.mp hy
  constructor <;> linarith only [rp,far,lo,dist_triangle c y a,dist_comm c y]

theorem change_bound (rp : 0 < R) (far : 2*R ≤ dist c a) (hy : y ∈ closedBall c R) :
    ‖derivative 1 (y-a) - derivative 1 (c-a)‖ ≤ 384 * R / dist c a ^ 4 := by
  obtain ⟨dp,lo⟩ := live rp far hy
  have sep : dist c a / 2 ≤ radius 0 (a-y) (a-c) := by
    rw [swap]
    exact le_min lo (half_le_self dp.le)
  have h := (pair 1 (half_pos dp) sep).2
  rw [size,translated,abs_one,one_mul,response] at h
  simp only [RayEuler.jac,zero_sub,neg_sub] at h
  field_simp at h ⊢
  linarith only [h,mem_closedBall.mp hy]

theorem exterior (rp : 0 < R) (far : 2*R ≤ dist c a)
    (hy : dist y c ≤ R) (hz : dist z c ≤ R) :
    ‖atom a z - atom a y - jet c a c (z-y)‖ ≤ 384 * R / dist c a ^ 4 * ‖z-y‖ := by
  let D := derivative 1 (c-a)
  let f (v : Space) := source 1 (v-a) - D v
  have der (v) (hv : v ∈ closedBall c R) :
      HasFDerivAt f (derivative 1 (v-a) - D) v := by
    obtain ⟨dp,lo⟩ := live rp far hv
    have ne := sub_ne_zero.mpr (dist_pos.mp ((half_pos dp).trans_le lo))
    have id := (hasFDerivAt_id (𝕜 := ℝ) v).sub_const a
    exact ((hasFDerivAt_source 1 ne).comp v id).sub D.hasFDerivAt
  have b (v) (hv : v ∈ closedBall c R) : ‖fderiv ℝ f v‖ ≤ 384 * R / dist c a ^ 4 := by
    rw [(der v hv).fderiv]
    exact change_bound rp far hv
  have t := (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (der v hv).differentiableAt) b (mem_closedBall.mpr hy) (mem_closedBall.mpr hz)
  have eq : D (z-y) = jet c a c (z-y) := by
    simpa [D] using sub_eq_zero.mp (RayPruneSectionDerivative.rank_one c a c (z-y) |>.trans
      (by simp))
  rw [← eq,atom,atom,dist_eq_norm,dist_eq_norm,map_sub]
  unfold f source at t
  rwa [sub_sub_sub_comm] at t

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionExchange
