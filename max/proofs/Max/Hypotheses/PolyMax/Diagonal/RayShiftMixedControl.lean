import Max.Hypotheses.PolyMax.Resolution.BranchCuspImplicit
import Max.Hypotheses.PolyMax.Diagonal.RayShiftCrossLift

/-! # Inverse displacement in the selected direction

Use a uniform lower singular value only to limit the variation
of the derivative. The admissible target is priced by the norm
of its own exact inverse under the initial linearization.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.RayShiftMixedControl

open Electrostatics Resolution.BranchCuspImplicit RayShiftCrossLift RayTube RayTrace
open Metric

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y c w : Space}
  {R α : ℝ} {v : unitInterval}

structure Control (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (R α : ℝ) : Prop where
  rp : 0 < R
  pos : 0 < α
  lower : ∀ v, α * ‖v‖ ≤ ‖J p q x v‖
  clear : ∀ z, dist x z ≤ R → ∀ i, z ≠ p i
  change : ∀ z, dist x z ≤ R → ‖J p q z - J p q x‖ ≤ α / 2

theorem regular (h : Control p q x R α) (near : dist x y ≤ R) :
    Function.Bijective (fderiv ℝ (field p q) y) := by
  have inj : Function.Injective (J p q y) := by
    intro u v eq
    have high := ((J p q y - J p q x).le_opNorm (u-v)).trans
      (mul_le_mul_of_nonneg_right (h.change _ near) (norm_nonneg _))
    rw [_root_.sub_apply,map_sub,eq,sub_self,zero_sub,norm_neg] at high
    by_contra ne
    linarith only [high,h.lower (u-v),mul_pos h.pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]
  exact ⟨inj,(LinearMap.injective_iff_surjective (f := (J p q y).toLinearMap)).mp inj⟩

theorem difference (h : Control p q x R α) (near : dist x y ≤ R) :
    ‖field p q y - field p q x - J p q x (y-x)‖ ≤ α/2 * dist x y := by
  let F (z : Space) := field p q z - J p q x z
  have der (z) (hz : z ∈ closedBall x R) : HasFDerivAt F (J p q z - J p q x) z :=
    (analyticAt_field (h.clear z ((dist_comm x z).trans_le hz)) q).differentiableAt.hasFDerivAt.sub
      (J p q x).hasFDerivAt
  have b (z) (hz : z ∈ closedBall x R) : ‖fderiv ℝ F z‖ ≤ α/2 := by
    rw [(der z hz).fderiv]
    exact h.change z ((dist_comm x z).trans_le hz)
  have t := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (der z hz).differentiableAt) b (mem_closedBall_self h.rp.le)
    (mem_closedBall.mpr ((dist_comm y x).trans_le near))
  rw [← dist_eq_norm y x,dist_comm y x] at t
  rw [show field p q y - field p q x - J p q x (y-x) = F y - F x by
    unfold F
    rw [map_sub]
    abel]
  exact t

theorem remainder (h : Control p q x R α) (near : dist x y ≤ R) (zero : field p q x = 0) :
    ‖field p q y - J p q x (y-x)‖ ≤ α/2 * dist x y := by
  simpa only [zero,sub_zero] using difference h near

theorem relative (h : Control p q x R α) (root : Equilibrium p q x)
    (near : dist x y ≤ R) (eq : J p q x w = c) (val : field p q y = path c v) :
    dist x y ≤ 2 * ‖w‖ := by
  have low := h.lower ((v:ℝ) • w - (y-x))
  rw [map_sub,map_smul,eq,show (v:ℝ) • c = field p q y from val.symm] at low
  have e := low.trans (remainder h near root.2)
  have sub : ‖(v:ℝ) • w - (y-x)‖ ≤ dist x y / 2 := by
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [e]
  have s := norm_sub_norm_le (y-x) ((v:ℝ) • w)
  rw [norm_sub_rev (y-x),← dist_eq_norm,dist_comm y x,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg v.property.1] at s
  linarith only [sub,s,mul_le_of_le_one_left (norm_nonneg w) v.property.2]

theorem confine (h : Control p q x R α) (root : Equilibrium p q x)
    (eq : J p q x w = c) (small : 2 * ‖w‖ < R)
    (hit : (v,y) ∈ route p q x c) : dist x y < R := by
  refine trap h.rp ?_ hit
  intro z edge t val
  exact small.not_ge (edge.symm.trans_le (relative h root edge.le eq val))

theorem full (h : Control p q x R α) (root : Nondegenerate p q x)
    (eq : J p q x w = c) (small : 2 * ‖w‖ < R) :
    ∃ y, (1,y) ∈ route p q x c :=
  terminal root (closed (fun _ _ => confine h root.1 eq small)
    (fun z near => ⟨h.clear z near,regular h near⟩))

end
end Max.Hypotheses.PolyMax.Diagonal.RayShiftMixedControl
