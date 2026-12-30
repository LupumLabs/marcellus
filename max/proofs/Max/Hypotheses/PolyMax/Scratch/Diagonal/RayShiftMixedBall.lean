import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedRate
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedControl

/-! # Size of an inverse ball measured by signed transport

If the smallest singular value is at least β times the signed cost
at an off-site point, the distance permitted here is gap·β/(32C).
C is the same absolute comparison constant for all plans and labels.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedBall

open Electrostatics Resolution.SplitScale Resolution.BranchCuspImplicit
open RayShiftMixedCost RayShiftMixedRate RayShiftMixedControl RaySignedPlan Metric

set_option autoImplicit false
noncomputable section

variable {n l : ℕ} [NeZero n] {p : Fin n → Space} {q u : Fin n → ℝ}
  {T : Plan n l} {x y : Space} {β C : ℝ}

def radius (p : Fin n → Space) (x : Space) (C β : ℝ) := gap p x * β / (32*C)

theorem range (b : Bounds C) (off : ∀ i, x ≠ p i) (bp : 0 < β) (le : β ≤ 1) :
    0 < radius p x C β ∧ radius p x C β ≤ gap p x / 4 := by
  have gp := gap_pos off
  have cp := zero_lt_one.trans_le b.one
  unfold radius
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (le.trans b.one) gp.le,mul_pos gp cp]

theorem around (b : Bounds C) (off : ∀ i, x ≠ p i) (ap : 0 < cost p u T x)
    (eq : add u T = q) (bp : 0 < β) (le : β ≤ 1)
    (low : ∀ v, β * cost p u T x * ‖v‖ ≤ ‖J p q x v‖) :
    Control p q x (radius p x C β) (β * cost p u T x) := by
  have gp := gap_pos off
  have cp := zero_lt_one.trans_le b.one
  obtain ⟨rp,cap⟩ := range b off bp le
  let S := closedBall x (radius p x C β)
  have close (z) (hz : z ∈ S) : dist x z ≤ gap p x / 4 :=
    ((dist_comm x z).trans_le (mem_closedBall.mp hz)).trans cap
  have der (z) (hz : z ∈ S) : DifferentiableAt ℝ (J p q) z :=
    (analyticAt_field (safe off (close z hz)) q).fderiv.differentiableAt
  let M := 8 * C * cost p u T x / gap p x
  have high (z) (hz : z ∈ S) : ‖fderiv ℝ (J p q) z‖ ≤ M :=
    (le_div_iff₀' gp).mpr (local_bound b off (close z hz) eq)
  refine ⟨rp,mul_pos bp ap,low,fun z h => safe off (h.trans cap),?_⟩
  intro z hz
  have near : ‖z-x‖ ≤ radius p x C β := (dist_eq_norm z x).symm.trans_le
    ((dist_comm z x).trans_le hz)
  refine ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le der high
    (mem_closedBall_self rp.le) (mem_closedBall.mpr ((dist_comm z x).trans_le hz))).trans ?_
  refine (mul_le_mul_of_nonneg_left near (show 0 ≤ M by unfold M; positivity)).trans ?_
  have eq' : M * radius p x C β = β * cost p u T x / 4 := by
    unfold M radius
    field_simp
    ring
  rw [eq']
  linarith only [mul_pos bp ap]

theorem on_ball (b : Bounds C) (root : Nondegenerate p q x) (eq : add u T = q)
    (bp : 0 < β) (le : β ≤ 1)
    (low : ∀ v, β * cost p u T x * ‖v‖ ≤ ‖J p q x v‖) :
    Control p q x (radius p x C β) (β * cost p u T x) :=
  around b root.1.1 (positive b root eq) eq bp le low

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMixedBall
