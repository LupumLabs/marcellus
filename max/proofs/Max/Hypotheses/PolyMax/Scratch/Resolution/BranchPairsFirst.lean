import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRobust

/-! # Joint first derivative estimate on a smaller fixed interval

An unrestricted perturbation of the input changes the response,
its height derivative and the spatial lift by at most one common
multiple of the input error. The comparison is with the explicit
one-variable profile at every height, including the two endpoints.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFirst

open BranchArcSystem BranchPairsMoments BranchPairsDirections BranchPairsData BranchPairsChart
open BranchPairsControl BranchPairsScale BranchCircleInverse BranchCirclePath BranchCircleMixed
open Metric Set Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

variable {m L : ℕ} {u : Idx m → Space} {C : Model u L} (D : Chart C)
  {a : Data (N m)} {R K t h z : ℝ}

structure Comparison (a : Data (N m)) (t h z δ : ℝ) : Prop where
  path : dist (BranchCirclePath.path D (a,z)) (z • Z) < δ
  signal : dist (response D (a,z)) (axial m t h z) < δ
  rate : dist (deriv (fun y => response D (a,y)) z) (deriv (axial m t h) z) < δ

structure First (R K : ℝ) : Prop where
  src : closedBall (base u,0) R ⊆ D.P.source
  patch : ∀ a ∈ ball (base u) R, ∀ z ∈ Icc (-R) R, Patch D a z
  compare : ∀ a ∈ ball (base u) R, ∀ t h, 0 < t → data u (t,h) ∈ ball (base u) R →
    ∀ z ∈ Icc (-R) R, ∀ δ, K * dist a (data u (t,h)) < δ → Comparison D a t h z δ

theorem common (good : Good u) {d : ℝ} (dp : 0 < d) :
    ∃ R > 0, R ≤ d ∧ ∃ K > 0, First D R K := by
  obtain ⟨s,sp,J,jp,box⟩ := BranchPairsControl.common D good
  have c := regular (analytic D) 1
  obtain ⟨K,S,mem,lip⟩ := (c.of_le (by simp : (1 : WithTop ℕ∞) ≤ ω)).exists_lipschitzOnWith
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp mem
  let R := min (min r d) (s/2)
  have rr : R ≤ r := (min_le_left ..).trans (min_le_left ..)
  have rd : R ≤ d := (min_le_left ..).trans (min_le_right ..)
  have rs : R < s := (min_le_right ..).trans_lt (half_lt_self sp)
  have keep (a) (ha : a ∈ ball (base u) R) (z) (hz : z ∈ Icc (-R) R) : (a,z) ∈ S := by
    apply sub
    rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact (max_le (mem_ball.mp ha).le (abs_le.mpr hz)).trans rr
  have larger := ball_subset_ball (x := base u) rs.le
  have wide := Icc_subset_Icc (neg_le_neg rs.le) rs.le
  refine ⟨R,by unfold R; positivity,rd,max J (K:ℝ),jp.trans_le (le_max_left ..),
    (closedBall_subset_closedBall rs.le).trans box.src,
    fun a ha z hz => box.patch _ (larger ha) z (wide hz),?_⟩
  intro a ha t h tp hb z hz δ bound
  have step := lipschitzOnWith_iff_dist_le_mul.mp lip _ (keep a ha z hz) _
    (keep _ hb z hz)
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at step
  have hi := (step.trans (mul_le_mul_of_nonneg_right (le_max_right J _) dist_nonneg)).trans_lt
    bound
  have lo := ((box.lip _ (larger ha) _ (larger hb) z (wide hz)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)).trans_lt bound
  have germ : (fun y => response D (data u (t,h),y)) =ᶠ[𝓝 z] axial m t h := by
    filter_upwards [Icc_mem_nhds ((neg_lt_neg rs).trans_le hz.1) (hz.2.trans_lt rs)] with y hy
    exact (explicit D good tp.le (box.patch _ (larger hb) y hy)).2
  have onA := box.patch _ (larger ha) z (wide hz)
  have onB := box.patch _ (larger hb) z (wide hz)
  rw [value onA.smooth,value onB.smooth,iteratedDeriv_one,iteratedDeriv_one,
    germ.deriv_eq] at hi
  simp only [jet,Prod.dist_eq,max_lt_iff] at lo
  obtain ⟨p,r⟩ := explicit D good tp.le onB
  rw [p,r] at lo
  exact ⟨lo.1,lo.2.1,hi⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsFirst
