import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSignal

/-! # Derivative-only control on an original ball

The terminal change of derivative can be tested on its own. The
increment at the centre may be much larger than the radius times
the weakest gain. Its direction will enter a separate estimate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLinear

open Electrostatics Conditioned Resolution.SplitScale Resolution.SplitGain Metric
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteSignal

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q Q : Fin n → ℝ}
  {x y : Space} {i j : Fin n}

def Controlled (p : Fin n → Space) (q Q : Fin n → ℝ) (x : Space) (L : ℕ) :=
  ∀ y, dist x y ≤ reach p x L → ∀ v,
    2^L * ‖fderiv ℝ (field p Q) y v - fderiv ℝ (field p q) y v‖ ≤ slope p q x * ‖v‖ / 4

theorem invertible (active : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (gain : Gain p q x L) (near : dist x y ≤ reach p x L) (h : Controlled p q Q x L) :
    Function.Bijective (fderiv ℝ (field p Q) y) := by
  have inj : Function.Injective (fderiv ℝ (field p Q) y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v zero
    have small := h y near v
    rw [zero,zero_sub,norm_neg] at small
    by_contra ne
    have pos := mul_pos (slope_pos active off) (norm_pos_iff.mpr ne)
    linarith only [pos,small,nearby active off gain near v]
  exact ⟨inj,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (field p Q) y).toLinearMap)).mp inj⟩

theorem scale (off : ∀ i, x ≠ p i) (h : Controlled p q Q x L) (t : unitInterval) :
    Controlled p q (w q Q t) x L := by
  intro y near v
  have live := off_near off (by linarith [reach_pos off L] : dist x y ≤ 2 * reach p x L)
  rw [JointWeakDeleteTransfer.linear live]
  exact (mul_le_mul_of_nonneg_left (JointWeakDeleteTransfer.scale t _) (by positivity)).trans
    (h y near v)

theorem lipschitz (off : ∀ i, x ≠ p i) (h : Controlled p q Q x L)
    (near : dist x y ≤ reach p x L) :
    2^L * ‖(field p Q y - field p q y) - (field p Q x - field p q x)‖ ≤
      slope p q x * dist x y / 4 := by
  let B := closedBall x (reach p x L)
  let F := fun z => field p Q z - field p q z
  let M := fun z => fderiv ℝ (field p Q) z - fderiv ℝ (field p q) z
  have pos := reach_pos off L
  have bound (z) (hz : z ∈ B) : dist x z ≤ reach p x L :=
    (dist_comm ..).trans_le (mem_closedBall.mp hz)
  have der (z) (hz : z ∈ B) : HasFDerivWithinAt F (M z) B z := by
    have live := off_near off (by linarith [bound z hz] : dist x z ≤ 2 * reach p x L)
    exact ((analyticAt_field live Q).differentiableAt.hasFDerivAt.sub
      (analyticAt_field live q).differentiableAt.hasFDerivAt).hasFDerivWithinAt
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  have op (z) (hz : z ∈ B) : ‖M z‖ ≤ slope p q x / (4 * 2^L) := by
    refine (M z).opNorm_le_bound (by positivity) (fun v => ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold M
    rw [sub_apply]
    linarith only [h z (bound z hz) v]
  have lip := (convex_closedBall x (reach p x L)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    der op (mem_closedBall_self pos.le) (mem_closedBall.mpr ((dist_comm ..).trans_le near))
  rw [← dist_eq_norm y x,dist_comm y x,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at lip
  unfold F at lip
  linarith only [lip]

theorem cost (off : ∀ i, x ≠ p i)
    (small : 2^(L+12) * signal p q i j x ≤ gap p x * slope p q x) :
    Controlled p q (merge q i j) x L := by
  let δ := ((2:ℝ)^(L+11))⁻¹
  have price : 2 * signal p q i j x ≤ δ * gap p x * slope p q x := by
    rw [mul_assoc,show δ = _ from rfl,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    rw [show L+12 = L+11+1 by omega,pow_succ] at small
    linarith only [small]
  have e := uniform off (by unfold δ; positivity : 0 < δ) price
  have paid : (2:ℝ)^L * δ = 1/2048 := by
    unfold δ
    rw [pow_add]
    field_simp
    norm_num
  intro y near v
  have le := (e y (by linarith only [tight off L,near,reach_pos off L])).2 v
  apply (mul_le_mul_of_nonneg_left le (by positivity)).trans
  have sn : 0 ≤ slope p q x := Finset.sum_nonneg fun _ _ => by positivity
  linarith only [congrArg (fun a => a * slope p q x * ‖v‖) paid,
    mul_nonneg sn (norm_nonneg v)]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteLinear
