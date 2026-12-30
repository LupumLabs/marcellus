import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCuspBounds
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchSpectrum

/-! # Real derivative recovery off a flat centre

The second derivative acts linearly from displacements to operators.
If this map has gain, then throughout a punctured neighbourhood the
first derivative is large relative to the displacement, except inside
a core controlled by the first derivative at the centre. Neither the
centre nor the observation needs to be an equilibrium. In particular
this argument allows directions where the leading quadratic vanishes.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRay

open Electrostatics Conditioned SplitScale BranchCuspImplicit BranchCuspBounds
open BranchSpectrum Metric

set_option autoImplicit false
noncomputable section

variable {n K M D : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {x y : Space} {C : ℝ}

/-- Quantitative absence of an axis of invariance in the leading quadratic. -/
def SecondGain (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (K : ℕ) : Prop :=
  ∀ v : Space, slope p q x * ‖v‖ ≤ (2:ℝ)^K * (gap p x * ‖H p q x v‖)

/-- Taylor estimate for the derivative, on the entire comparison ball. -/
theorem error (off : ∀ i, x ≠ p i) (ctrl : Control p q x M C)
    (hy : dist x y ≤ reach p x M) :
    2^M * (gap p x * ‖J p q y - J p q x - H p q x (y-x)‖) ≤
      C * slope p q x * dist x y := by
  have rp := reach_pos off M
  have gp := gap_pos off
  let F (z : Space) := J p q z - H p q x z
  have close (z) (hz : z ∈ closedBall x (reach p x M)) : dist x z ≤ reach p x M := by
    rw [dist_comm]; exact hz
  have der (z) (hz : z ∈ closedBall x (reach p x M)) :
      HasFDerivAt F (H p q z - H p q x) z := by
    have away := off_near off (show dist x z ≤ 2 * reach p x M by linarith [close z hz])
    exact (analyticAt_field away q).fderiv.differentiableAt.hasFDerivAt.fun_sub
      (H p q x).hasFDerivAt
  have change := (convex_closedBall x (reach p x M)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (der z hz).differentiableAt)
    (C := C * slope p q x / (2^M * gap p x))
    (fun z hz => by
      rw [(der z hz).fderiv,le_div_iff₀ (by positivity),mul_comm,mul_assoc]
      exact ctrl.changeH z (close z hz))
    (mem_closedBall_self rp.le) (show y ∈ closedBall x (reach p x M) by
      rwa [mem_closedBall,dist_comm])
  have sub : F y - F x = J p q y - J p q x - H p q x (y-x) := by
    unfold F
    rw [map_sub]
    abel
  rw [sub,← dist_eq_norm y x,dist_comm y x] at change
  rw [← mul_assoc,mul_comm (_ * gap p x),← le_div_iff₀ (by positivity)]
  rwa [div_mul_eq_mul_div] at change

theorem recovery (off : ∀ i, x ≠ p i)
    (ctrl : Control p q x M C) (scale : 4 * 2^K * C ≤ 2^M)
    (gain : SecondGain p q x K) (hy : dist x y ≤ reach p x M)
    (core : 4 * 2^K * gap p x * ‖J p q x‖ ≤ slope p q x * dist x y) :
    slope p q x * dist x y ≤ (2:ℝ)^(K+1) * gap p x * ‖J p q y‖ := by
  have gp := gap_pos off
  have cp : 0 < C := lt_of_lt_of_le (by norm_num) ctrl.one
  let E := J p q y - J p q x - H p q x (y-x)
  have rem : 4 * 2^K * (gap p x * ‖E‖) ≤ slope p q x * dist x y := by
    apply le_of_mul_le_mul_left _ cp
    rw [← mul_assoc,mul_comm C,← mul_assoc C]
    exact (mul_le_mul_of_nonneg_right scale (by positivity)).trans (error off ctrl hy)
  have first := gain (y-x)
  rw [← dist_eq_norm y x,dist_comm y x] at first
  have cmp : ‖H p q x (y-x)‖ ≤ ‖J p q y‖ + ‖J p q x‖ + ‖E‖ := by
    have eq : H p q x (y-x) = J p q y - J p q x - E := by unfold E; abel
    rw [eq]
    exact (norm_sub_le ..).trans (add_le_add_left (norm_sub_le ..) _)
  have comb := first.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cmp gp.le) (by positivity))
  rw [pow_succ]
  linarith only [core,rem,comb]

/-- A full annulus with derivative gain in two directions at each point.
The particular transverse plane may change across the annulus. -/
theorem annulus (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (ctrl : Control p q x M C) (scale : 4 * 2^K * C ≤ 2^M)
    (gain : SecondGain p q x K) (flat : Flat p q x (K+D+3))
    (hy : dist x y ≤ reach p x M) (out : gap p x ≤ 2^D * dist x y) :
    ¬ Flat p q y (K+D+4) := by
  have gp := gap_pos off
  have sp := slope_pos live off
  have rp := reach_pos off M
  have close : dist x y ≤ 2 * reach p x M := by linarith
  have sy := slope_ratio (q := q) off close (centre off M)
  change 2^(K+D+3) * ‖J p q x‖ ≤ 2 * slope p q x at flat
  rw [pow_add,pow_add] at flat
  have core : 4 * 2^K * gap p x * ‖J p q x‖ ≤ slope p q x * dist x y := by
    have c := mul_le_mul_of_nonneg_right out (by positivity : 0 ≤ 4 * 2^K * ‖J p q x‖)
    linarith only [c,mul_le_mul_of_nonneg_right flat (dist_nonneg (x := x) (y := y))]
  have recov := recovery off ctrl scale gain hy core
  have lo : slope p q x ≤ 2^(K+D+1) * ‖J p q y‖ := by
    apply le_of_mul_le_mul_left _ gp
    rw [pow_add,pow_add]
    rw [pow_succ] at recov
    linarith only [mul_le_mul_of_nonneg_right out sp.le,
      mul_le_mul_of_nonneg_left recov (by positivity : (0:ℝ) ≤ 2^D)]
  intro bad
  change 2^(K+D+4) * ‖J p q y‖ ≤ 2 * slope p q y at bad
  rw [pow_add] at lo bad
  linarith only [lo,bad,sy,sp]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatRay
