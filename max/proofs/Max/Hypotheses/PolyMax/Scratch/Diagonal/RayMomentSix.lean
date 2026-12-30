import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentNearby
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSplit

/-! # A fixed level for the actual six-site array

Split the outer site into opposite charges. One transport recovers the
bounded retained charges. Smallness is imposed on t, u and Au only.
All physical critical points in one fixed ball pass the new test at
every sufficiently high level. The level is independent of A.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSix

open RayBiasSites RayPairSplit RayMomentSplit RaySignedPlan RaySignedList RayMomentZone
open RayMomentAxis RayMomentNearby RayExposeFive RayExposeExtend
open RayDipoleCritical (axis)
open Metric Filter Topology Set

set_option autoImplicit false
noncomputable section

variable {A t u ρ : ℝ} {k d L : ℕ} {x : Space}

def plans (A u : ℝ) : Unit → Plan 6 1 := fun _ => edge A u

theorem ordinary : Ordinary sites (charges 0) 0 axis := by
  refine ⟨off,⟨model.unit,model.kill⟩,model.live,?_⟩
  rw [RayFoldSignal.cubic,mixed,show axis 2 = 1 from rfl]
  norm_num

theorem union (h : Covered (P u) (base t u (A*u)) (edge A u) L (closedBall 0 ρ))
    (near : ‖x‖ < ρ) (crit : Discriminant.critical (P u) (Q A t u) x)
    (high : L ≤ k) (d : ℕ) : x ∈ zone (P u) (Q A t u) (plans A u) k d := by
  have eq : remain (Q A t u) (edge A u) = base t u (A*u) := by
    rw [charges_eq]
    funext i
    simp [remain,add]
  apply includes (i := ())
  change RayMomentSignal.eligible (P u) (remain (Q A t u) (edge A u)) (edge A u) k x
  rw [eq]
  rw [charges_eq] at crit
  exact h x (by simpa only [mem_closedBall,dist_zero_right] using near.le) crit k high

theorem joint :
    ∃ ρ > 0, ∃ L, ∀ᶠ z : Params in 𝓝 0, ∀ A : ℝ, 0 ≤ z.2.1 → z.2.2 = A*z.2.1 →
      Covered (P z.2.1) (base z.1 z.2.1 z.2.2) (edge A z.2.1) L (closedBall 0 ρ) := by
  obtain ⟨ρ,rp,ε,ep,L,h⟩ := RayMomentNearby.stable ordinary (by norm_num : (0:ℝ) < 1/2)
  have c : Continuous params := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    have move : Continuous (fun z : Params => charges z.1 i) :=
      ((continuous_apply i).comp varying).comp continuous_fst
    simp only [shift]
    split <;> fun_prop
  have eq : params 0 = (sites,charges 0) := by
    simp [params]
    funext i
    simp [shift]
  rw [← eq] at h
  have small : ∀ᶠ z : Params in 𝓝 0, 2*|z.2.2| * (1+z.2.1)^2 < ε :=
    (show Continuous (fun z : Params => 2*|z.2.2| * (1+z.2.1)^2) by
      fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using ep))
  refine ⟨ρ,rp,L,?_⟩
  filter_upwards [small,c.continuousAt.eventually h] with z hz ok
  intro A up val
  apply ok _ _ _ _ _ _ (retained ..) (gap up)
  rwa [size A up,← val]

theorem radius :
    ∃ ρ > 0, ∃ L, ∀ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      Covered (P u) (base t u (A*u)) (edge A u) L (closedBall 0 ρ) := by
  obtain ⟨r,rp,L,h⟩ := joint
  refine ⟨r,rp,L,fun a => ?_⟩
  have c : Continuous (fun z : ℝ × ℝ => (z.1,z.2,a*z.2)) := by fun_prop
  have start : (fun z : ℝ × ℝ => (z.1,z.2,a*z.2)) 0 = (0 : Params) := by simp
  rw [← start] at h
  have k' := (c.continuousAt (x := 0)).eventually h
  have left : Continuous (fun t : ℝ => (t,(0:ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [(left.continuousAt.eventually k'.eventually_nhds).filter_mono
    nhdsWithin_le_nhds] with t ht
  have right : Continuous (fun u : ℝ => (t,u)) := continuous_const.prodMk continuous_id
  filter_upwards [self_mem_nhdsWithin,(right.continuousAt.eventually ht).filter_mono
    nhdsWithin_le_nhds] with u up hu
  exact hu a (show 0 < u from up).le rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSix
