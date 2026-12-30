import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPlane

/-! # A genuine regular hit between a near and a far visit

Neither visit has to be the initial point. The comparison centre
need not lie on the path. Both visits are on the regular
route, even when its terminal position has returned to the ball.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPass

open Electrostatics RaySurface RayAngle Resolution Resolution.SplitScale
open Resolution.BranchCone Resolution.BranchEigen Conditioned
open Level RayTrace RayIntegral JointTailPlane JointTailChord
open JointTailSection JointTailTally Set Metric
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L K : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c e x y v b : Space} {a : Plane} {z : Fin m → Space} {j : Fin m}

def gate (c e : Space) (R : ℝ) (v : Space) :=
  max (dist c v - R) (|⟪e,v-c⟫| - R/4)

omit [NeZero n] in
theorem start (he : ‖e‖ = 1) {R : ℝ} (near : dist c x < R/8) : gate c e R x < 0 := by
  have h := abs_real_inner_le_norm e (x-c)
  rw [he,one_mul,← dist_eq_norm,dist_comm] at h
  unfold gate
  exact max_lt (by linarith [dist_nonneg (x := c) (y := x)]) (by linarith [abs_nonneg ⟪e,x-c⟫])

theorem face (h : Chart p q c e a L K) (near : dist c x < reach p c (bits L K) / 8)
    {t : ℝ} (diff : field p q v - field p q x = t • dir a)
    (hit : gate c e (reach p c (bits L K)) v = 0) :
    v ∈ panes p c e (bits L K) := by
  let R := reach p c (bits L K)
  have low : dist c v ≤ R := sub_nonpos.mp ((le_max_left ..).trans_eq hit)
  have hi : |⟪e,v-c⟫| ≤ R/4 := sub_nonpos.mp ((le_max_right ..).trans_eq hit)
  refine ⟨low,le_antisymm hi ?_⟩
  by_contra! small
  change |⟪e,v-c⟫| < R/4 at small
  have rp : 0 < R := reach_pos h.off _
  have nd : dist c x < R/8 := near
  have length := lower h (by change dist c x ≤ R; linarith) low diff
  have proj := abs_real_inner_le_norm e (x-c)
  rw [h.weak.1,one_mul,← dist_eq_norm,dist_comm] at proj
  have side := abs_sub ⟪e,v-c⟫ ⟪e,x-c⟫
  rw [← inner_sub_right,sub_sub_sub_cancel_right] at side
  have close : dist c v < R := by
    linarith only [dist_triangle c x v,nd,proj,side,length,small,rp]
  exact (max_lt (sub_neg.mpr close) (sub_neg.mpr small)).ne hit

omit [NeZero n] in
theorem along {u w : unitInterval} (pos : 0 < b 0) (eq : angle b = a)
    (hx : (u,x) ∈ route p q y b) (hv : (w,v) ∈ route p q y b) :
    ∃ t : ℝ, field p q v - field p q x = t • dir a := by
  refine ⟨((w:ℝ)-u) * b 0,?_⟩
  rw [FlowLift.signed hx,FlowLift.signed hv,← sub_smul,mul_smul,← eq,← recover pos.ne']

theorem pass (h : Chart p q c e a L K) (pos : 0 < b 0) (eq : angle b = a)
    {u w : unitInterval} (hx : (u,x) ∈ route p q y b) (hv : (w,v) ∈ route p q y b)
    (near : dist c x < reach p c (bits L K) / 8) (far : reach p c (bits L K) < dist c v) :
    ∃ t r, (t,r) ∈ route p q y b ∧ r ∈ panes p c e (bits L K) := by
  let R := reach p c (bits L K)
  have cont : Continuous (fun w : RayTube.Point => gate c e R w.2) := by
    unfold gate
    fun_prop
  have lo : gate c e R x < 0 := start h.weak.1 near
  have hi : 0 < gate c e R v := lt_of_lt_of_le (sub_pos.mpr far) (le_max_left ..)
  obtain ⟨⟨t,r⟩,hr,hit⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hx hv cont.continuousOn (show 0 ∈ Icc (gate c e R x) (gate c e R v) from ⟨lo.le,hi.le⟩)
  obtain ⟨s,hs⟩ := along pos eq hx hr
  exact ⟨t,r,hr,face h near hs hit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPass
