import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOpen
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleDichotomy
import Max.Hypotheses.PolyMax.SignSpread.GenericDense

/-! # Sharpness of the local count at the equilibrium circle

There is a fixed positive radius R such that three nondegenerate
equilibria can be concentrated into any smaller ball about zero
without another equilibrium in the R-ball. This happens arbitrarily
close to the reference and on genuine signed arrays in general
position. Every equilibrium, including those outside, is regular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSharp

open Electrostatics BranchCircleData BranchCircleApproach BranchCircleInverse
open BranchCircleCone BranchCircleDichotomy Filter Metric Set Topology
open Challenge SignSpread

set_option autoImplicit false
noncomputable section

def Generic (a : Data 4) :=
  Prepared.Data a.1 a.2 ∧ GeneralPosition a.1 ∧ ∀ i, 0 < q 0 i * a.2 i

theorem lower {ρ : ℝ} (pos : 0 < ρ) :
    ∃ᶠ a in 𝓝 reference, Generic a ∧ 3 ≤ (roots a 0 ρ).encard := by
  have signs : ∀ᶠ a in 𝓝 reference, ∀ i, 0 < q 0 i * a.2 i := by
    refine eventually_all.mpr fun i => ?_
    have ct : Continuous (fun a : Data 4 => q 0 i * a.2 i) := by fun_prop
    exact ct.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr
      (active le_rfl (by norm_num) i)))
  rw [← frequently_frequently_nhds]
  apply ((BranchCircleOpen.frequent pos).and_eventually signs.eventually_nhds).mono
  rintro a ⟨many,stable⟩
  exact ((GenericDense.nearby (n := 4) le_rfl a).and_eventually
    (stable.and many)).mono fun _ h => ⟨⟨h.1.1,h.1.2,h.2.1⟩,h.2.2⟩

theorem sharp :
    ∃ R > 0, ∀ ρ ∈ Ioc (0:ℝ) R,
      ∃ᶠ a in 𝓝 reference, Generic a ∧
        (roots a 0 ρ).encard = 3 ∧ roots a 0 ρ = roots a 0 R := by
  obtain ⟨R,rp,d,dp,cap⟩ := bound
  refine ⟨R,rp,?_⟩
  intro ρ pos
  apply ((lower pos.1).and_eventually (ball_mem_nhds reference dp)).mono
  rintro a ⟨⟨good,le⟩,near⟩
  have sub : roots a 0 R ⊆ isolated a R := by
    intro y hy
    have reg := good.1.initial _ hy.2
    exact ⟨hy.1,hy.2,reg.isolated.mono fun _ h u => h u.2⟩
  have hi := (encard_mono sub).trans (cap a near)
  have inc : roots a 0 ρ ⊆ roots a 0 R := BranchCircleUniform.mono pos.2
  have eq := le_antisymm ((encard_mono inc).trans hi) le
  have fin := finite_of_encard_eq_coe (k := 3) eq
  exact ⟨good,eq,fin.eq_of_subset_of_encard_le inc (hi.trans le)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleSharp
