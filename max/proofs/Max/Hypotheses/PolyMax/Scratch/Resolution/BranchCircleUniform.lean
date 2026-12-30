import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleEdit

/-! # One count radius for the entire transverse complement

Compactness is used only on the unit sphere of the three coordinates
of the edit. The reference configuration inside the comparison
may move independently of the edit and of the observation radius.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleUniform

open Electrostatics BranchCircleApproach BranchCircleInverse BranchCircleEdit
open BranchCircleCone Filter Metric Topology Set

set_option autoImplicit false
noncomputable section

def Pay (ρ : ℝ) (u : Space) :=
  ∀ b ∈ ball reference ρ, (roots b 0 ρ).Infinite →
    ∀ t : ℝ, t ≠ 0 → b+t • edit u ∈ ball reference ρ →
      (roots (b+t • edit u) 0 ρ).encard ≤ 3

theorem mono {a : Data 4} {ρ r : ℝ} (le : ρ ≤ r) : roots a 0 ρ ⊆ roots a 0 r :=
  fun _ h => ⟨h.1.trans le,h.2⟩

theorem compact : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ u ∈ sphere (0:Space) 1, Pay ρ u := by
  apply (isCompact_sphere (0:Space) 1).eventually_forall_of_forall_eventually
  intro v hv
  have norm : ‖v‖ = 1 := by simpa using hv
  obtain ⟨r,rp,cap⟩ := price (v := v) (by exact norm_ne_zero_iff.mp (by rw [norm]; norm_num))
  have dir : Continuous (fun a : ℝ × Space => edit a.2) := edit.continuous.comp continuous_snd
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds rp),
    dir.continuousAt.eventually (ball_mem_nhds (edit v) rp)] with w lo close
  intro b hb many t nz ht
  have le : w.1 ≤ r := lo.le
  have inc := ball_subset_ball (x := reference) le
  exact (encard_le_encard (mono le)).trans
    (cap b (inc hb) (many.mono (mono le)) _ close t nz (inc ht))

theorem common :
    ∃ ρ > 0, ∀ b ∈ ball reference ρ, (roots b 0 ρ).Infinite →
      ∀ v : Space, v ≠ 0 → b+edit v ∈ ball reference ρ →
        (roots (b+edit v) 0 ρ).encard ≤ 3 := by
  obtain ⟨ρ,h,pos⟩ := ((compact.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  refine ⟨ρ,pos,?_⟩
  intro b hb many v nz ht
  have live := norm_ne_zero_iff.mpr nz
  have unit : ‖v‖⁻¹ • v ∈ sphere (0:Space) 1 := by
    simp [norm_smul,inv_mul_cancel₀ live]
  have eq : ‖v‖ • edit (‖v‖⁻¹ • v) = edit v := by rw [← map_smul,smul_inv_smul₀ live]
  have le := h _ unit b hb many _ live (by rwa [eq])
  rwa [eq] at le

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleUniform
