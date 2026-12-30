import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcInterval
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcUniform

/-! # An unrestricted local cap in rational arc coordinates

The balanced branch contributes infinitely many equilibria and no
isolated ones in the same fixed ball. Every other nearby input has
at most two or three equilibria there, allowing all four locations
and all four signed strengths to vary.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcDichotomy

open Electrostatics BranchCircleInverse BranchArcEdit BranchArcInterval BranchArcCorrection
open BranchCircleCone BranchArcFrame BranchArcPolynomial Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

def isolated (a : Data 4) (x : Space) (ρ : ℝ) := {z | dist x z ≤ ρ ∧ z ∈ isolatedLocus a.1 a.2}

def Split (a : Data 4) (x : Space) (ρ : ℝ) (m : ℕ) :=
  (roots a x ρ).encard ≤ m ∨ ((roots a x ρ).Infinite ∧ isolated a x ρ = ∅)

variable {L M : ℕ} {p : Fin 4 → Space} {q : Fin 4 → ℝ} {x e v : Space} {a b : ℝ}
  {C : BranchChartLine.Param p q x e L M} (H : Chart C)

theorem wide (ok : BranchArcInterval.Balanced (p,q) x) {R : ℝ} (rp : 0 < R) :
    ∃ s > 0, ∀ᶠ A : State in 𝓝 ((p,q),x), BranchArcInterval.Balanced A.1 A.2 →
      ∀ t ∈ Ioo (-s) s, Trace H R A.1 t := by
  obtain ⟨s,pos,sub⟩ := Metric.eventually_nhds_iff.mp (interval H ok rp)
  refine ⟨s,pos,?_⟩
  filter_upwards [ball_mem_nhds ((p,q),x) pos] with A near h t ht
  apply sub (y := (A,t)) _ h
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt (mem_ball.mp near) (abs_lt.mpr ht)

include H in
theorem control (ok : BranchArcInterval.Balanced (p,q) x) {R : ℝ} (rp : 0 < R) :
    ∃ ρ > 0, ρ ≤ R ∧ ∀ᶠ A : State in 𝓝 ((p,q),x), BranchArcInterval.Balanced A.1 A.2 →
      (roots A.1 x ρ).Infinite ∧ isolated A.1 x ρ = ∅ := by
  obtain ⟨s,sp,large⟩ := wide H ok rp
  obtain ⟨r,pos,src⟩ := nhds_basis_closedBall.mem_iff.mp (H.P.open_source.mem_nhds H.src)
  let ρ := min R (min (s/2) r)
  have pp : 0 < ρ := by unfold ρ; positivity
  have low : ρ < s := lt_of_le_of_lt (min_le_of_right_le (min_le_left ..)) (by linarith)
  have low' : ρ ≤ r := min_le_of_right_le (min_le_right ..)
  obtain ⟨δ,dp,small⟩ := wide H ok pp
  refine ⟨ρ,pp,min_le_left ..,?_⟩
  filter_upwards [small,large,ball_mem_nhds ((p,q),x) pos] with A lo hi near h
  refine ⟨many H dp (lo h),eq_empty_of_forall_notMem fun z hz => ?_⟩
  have sub : (A.1,z) ∈ H.P.source := by
    apply src
    rw [mem_closedBall,Prod.dist_eq,dist_comm z]
    have fst := (mem_ball.mp near).le
    rw [Prod.dist_eq] at fst
    exact max_le (max_le_iff.mp fst).1 (hz.1.trans low')
  exact crowded H (hi h) sub (hz.1.trans_lt low) hz.2

theorem dichotomy (C : BranchChartLine.Param p q x e L M) (h : Frame p x e v a b)
    (ok : BranchArcInterval.Balanced (p,q) x) (live : a ≠ 0 ∨ b ≠ 0) :
    ∃ ρ > 0, ∀ᶠ f in 𝓝 (p,q), Split f x ρ (budget a b) := by
  obtain ⟨J⟩ := exists_chart C
  obtain ⟨R,rp,price⟩ := BranchArcUniform.common C h live ok.sum ok.active
  obtain ⟨ρ,pos,le,wild⟩ := control J ok rp
  obtain ⟨g,eq,cg,hit⟩ := adjust C h ok
  have lim : Tendsto g (𝓝 (p,q)) (𝓝 ((p,q),x)) := by
    simpa only [eq] using cg.tendsto
  refine ⟨ρ,pos,?_⟩
  filter_upwards [hit,lim.eventually wild,ball_mem_nhds (p,q) rp,
    lim.fst_nhds.eventually (ball_mem_nhds (p,q) rp)] with f hf good near close
  obtain ⟨large,empty⟩ := good hf.1
  obtain ⟨u,fu⟩ := hf.2
  by_cases zero : u = 0
  · rw [zero,map_zero,add_zero] at fu
    exact Or.inr (fu.symm ▸ And.intro large empty)
  have infinite := large.mono (BranchArcUniform.mono le)
  have cap := price _ close infinite _ zero (by rwa [← fu])
  rw [← fu] at cap
  exact Or.inl ((encard_mono (BranchArcUniform.mono le)).trans cap)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchArcDichotomy
