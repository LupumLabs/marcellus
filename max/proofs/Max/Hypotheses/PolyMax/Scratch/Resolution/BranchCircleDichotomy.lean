import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleInterval
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleUniform

/-! # At most three isolated equilibria near the balanced four-site array

The assertion holds on an entire neighborhood of *all* arrays.
Both positions and strengths can move independently. One common
closed spatial ball either contains at most three equilibria, or
contains infinitely many and none there is isolated. The two
radii, in parameter space and physical space, may differ.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleDichotomy

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleEdit BranchCircleInterval BranchCircleCorrection BranchCircleCone
open Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

def isolated (a : Data 4) (ρ : ℝ) := {z | dist 0 z ≤ ρ ∧ z ∈ isolatedLocus a.1 a.2}

def Split (a : Data 4) (ρ : ℝ) :=
  (roots a 0 ρ).encard ≤ 3 ∨ ((roots a 0 ρ).Infinite ∧ isolated a ρ = ∅)

variable {C : BranchCircleChart.Chart 0} (H : Chart C)

theorem wide {R : ℝ} (rp : 0 < R) :
    ∃ s > 0, ∀ᶠ A in 𝓝 initial, BranchCircleBalanced.Balanced A.1 A.2 →
      ∀ t ∈ Ioo (-s) s, Trace H R A.1 t := by
  obtain ⟨s,pos,sub⟩ := Metric.eventually_nhds_iff.mp (interval H rp)
  refine ⟨s,pos,?_⟩
  filter_upwards [ball_mem_nhds initial pos] with A near h t ht
  apply sub (y := (A,t)) _ h
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt (mem_ball.mp near) (abs_lt.mpr ht)

include H in
theorem control {R : ℝ} (rp : 0 < R) :
    ∃ ρ > 0, ρ ≤ R ∧ ∀ᶠ A in 𝓝 initial, BranchCircleBalanced.Balanced A.1 A.2 →
      (roots A.1 0 ρ).Infinite ∧ isolated A.1 ρ = ∅ := by
  obtain ⟨s,sp,large⟩ := wide H rp
  obtain ⟨r,pos,src⟩ := nhds_basis_closedBall.mem_iff.mp (H.P.open_source.mem_nhds H.src)
  let ρ := min R (min (s/2) r)
  have pp : 0 < ρ := by unfold ρ; positivity
  have low : ρ < s := lt_of_le_of_lt (min_le_of_right_le (min_le_left ..)) (by linarith)
  have low' : ρ ≤ r := min_le_of_right_le (min_le_right ..)
  obtain ⟨δ,dp,small⟩ := wide H pp
  refine ⟨ρ,pp,min_le_left ..,?_⟩
  filter_upwards [small,large,ball_mem_nhds initial pos] with A lo hi near h
  refine ⟨many H dp (lo h),eq_empty_of_forall_notMem fun z hz => ?_⟩
  have sub : (A.1,z) ∈ H.P.source := by
    apply src
    rw [mem_closedBall,Prod.dist_eq,dist_comm z]
    have fst := (mem_ball.mp near).le
    rw [Prod.dist_eq] at fst
    exact max_le (max_le_iff.mp fst).1
      (hz.1.trans low')
  exact crowded H (hi h) sub (hz.1.trans_lt low) hz.2

theorem dichotomy : ∃ ρ > 0, ∀ᶠ a in 𝓝 reference, Split a ρ := by
  obtain ⟨C⟩ := BranchCircleChart.exists_chart (ε := 0) le_rfl (by norm_num)
  obtain ⟨H⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨R,rp,price⟩ := BranchCircleUniform.common
  obtain ⟨ρ,pos,le,wild⟩ := control H rp
  obtain ⟨g,eq,cg,hit⟩ := adjust
  have lim : Tendsto g (𝓝 reference) (𝓝 initial) := by rw [← eq]; exact cg
  refine ⟨ρ,pos,?_⟩
  filter_upwards [hit,lim.eventually wild,ball_mem_nhds reference rp,
    lim.fst_nhds.eventually (ball_mem_nhds reference rp)] with a ha h near close
  obtain ⟨many,empty⟩ := h ha.1
  obtain ⟨v,av⟩ := ha.2
  by_cases zero : v = 0
  · rw [zero,map_zero,add_zero] at av
    exact Or.inr (av.symm ▸ And.intro many empty)
  have infinite := many.mono (BranchCircleUniform.mono le)
  have cap := price _ close infinite _ zero (by rwa [← av])
  rw [← av] at cap
  exact Or.inl ((encard_mono (BranchCircleUniform.mono le)).trans cap)

theorem bound :
    ∃ ρ > 0, ∃ δ > 0, ∀ a ∈ ball reference δ, (isolated a ρ).encard ≤ 3 := by
  obtain ⟨ρ,pos,h⟩ := dichotomy
  obtain ⟨δ,dp,sub⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ρ,pos,δ,dp,?_⟩
  intro a ha
  rcases sub (mem_ball.mp ha) with few | ⟨_,empty⟩
  · exact (encard_mono (show isolated a ρ ⊆ roots a 0 ρ from
      fun _ h => ⟨h.1,h.2.1⟩)).trans few
  rw [empty,encard_empty]
  exact zero_le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleDichotomy
