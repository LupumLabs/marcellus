import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleConcyclic

/-! # A finite test for the exceptional nearby arrays

On a fixed small ball, excess over three, infinitude, and the
existence of a nearby balanced observation are equivalent. This
exception requires exact concyclicity of the moved sites and leaves
no isolated root in that ball. Every other nearby array has at most
three equilibria even if degenerate roots are included.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCriterion

open EuclideanGeometry BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleCorrection BranchCircleCone BranchCircleBalanced BranchCircleDichotomy
open Filter Metric Set Topology

set_option autoImplicit false
noncomputable section

def Exceptional (a : Data 4) (s : ℝ) := ∃ y ∈ ball (0 : Space) s, Balanced a y

theorem criterion :
    ∃ ρ > 0, ∃ s > 0, ∀ᶠ a in 𝓝 reference,
      (3 < (roots a 0 ρ).encard ↔ Exceptional a s) ∧
      (Exceptional a s ↔ (roots a 0 ρ).Infinite) ∧
      (Exceptional a s → Concyclic (range a.1) ∧ isolated a ρ = ∅) := by
  obtain ⟨C⟩ := BranchCircleChart.exists_chart (ε := 0) le_rfl (by norm_num)
  obtain ⟨H⟩ := BranchCircleInverse.exists_chart C
  obtain ⟨R,rp,price⟩ := BranchCircleUniform.common
  obtain ⟨ρ,pos,le,wild⟩ := control H rp
  obtain ⟨s,sp,test⟩ := Metric.eventually_nhds_iff.mp wild
  obtain ⟨g,eq,cg,hit⟩ := adjust
  have lim : Tendsto g (𝓝 reference) (𝓝 initial) := by rw [← eq]; exact cg
  refine ⟨ρ,pos,s,sp,?_⟩
  filter_upwards [hit,lim.eventually wild,ball_mem_nhds reference rp,
    lim.fst_nhds.eventually (ball_mem_nhds reference rp),
    lim.snd_nhds.eventually (ball_mem_nhds (0 : Space) sp),
    ball_mem_nhds reference sp,BranchCircleConcyclic.near] with a ha h small close inside lo ai
  have rich : 3 < (roots a 0 ρ).encard → Exceptional a s := by
    intro excess
    obtain ⟨v,av⟩ := ha.2
    by_cases zero : v = 0
    · rw [zero,map_zero,add_zero] at av
      rw [av]
      exact ⟨(g a).2,inside,ha.1⟩
    have infinite := (h ha.1).1.mono (BranchCircleUniform.mono le)
    have cap := price _ close infinite _ zero (by rwa [← av])
    rw [← av] at cap
    exact (excess.not_ge ((encard_mono (BranchCircleUniform.mono le)).trans cap)).elim
  have exact' : Exceptional a s →
      (roots a 0 ρ).Infinite ∧ Concyclic (range a.1) ∧ isolated a ρ = ∅ := by
    rintro ⟨y,hy,b⟩
    have zone : dist (a,y) initial < s := by
      rw [Prod.dist_eq]
      exact max_lt lo hy
    obtain ⟨many,none⟩ := test zone b
    exact ⟨many,BranchCircleConcyclic.circle b ai,none⟩
  have high : (roots a 0 ρ).Infinite → 3 < (roots a 0 ρ).encard := by
    intro infinite
    rw [infinite.encard_eq]
    exact ENat.coe_lt_top 3
  exact ⟨⟨rich,fun u => high (exact' u).1⟩,⟨fun u => (exact' u).1,rich ∘ high⟩,
    fun u => (exact' u).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleCriterion
