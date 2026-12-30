import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeCharge
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasLoss

/-! # Near-unit angular mass in a fixed neighborhood of the five-site fold

First fix a directional margin. In one fixed ball all critical positions
cost at most one plus that margin. For any cancellation threshold and
small radius, sufficiently small positive perturbations also have a
reached subset costing at least one minus the margin. Every direction
in the closed strip reaches the unique critical position there.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeSandwich

open Electrostatics RayBiasSites RayBiasReach RayBiasRefusal RayExposeStrip
open RayAngle RayAtlas RayReached RayDirection Metric Set Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {η : ℝ}

theorem actual (high : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ B δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ (tp : 0 < t) (short : t < 1/16),
        (∀ a ∈ strip η, ∃ x, Accessible (dir a) (sample tp short) x ∧
          x ∈ hard t B δ ∧ ‖x‖ ≤ r ∧
          ∀ y, ‖y‖ ≤ r → Critical sites (charges t) (dir a) y → y = x) ∧
        ENNReal.ofReal (1-η) ≤ RayApart.charge sites (charges t)
          (ends (sample tp short) ∩ (hard t B δ ∩ closedBall 0 r)) ∧
        RayApart.charge sites (charges t) (Domain sites (charges t) ∩ closedBall 0 r) ≤
          1 + ENNReal.ofReal η := by
  obtain ⟨r,rp,ok⟩ := RayExposeStrip.ball high
  refine ⟨r,rp,fun B δ dp => ?_⟩
  filter_upwards [ok.filter_mono nhdsWithin_le_nhds,coverage high (lt_min dp rp) B] with t h ht
  obtain ⟨tp,short,hits⟩ := ht
  have all : ∀ a ∈ strip η, ∃ x, Accessible (dir a) (sample tp short) x ∧
      x ∈ hard t B δ ∩ closedBall 0 r := by
    intro a ha
    obtain ⟨x,hit,close,near,small,low⟩ := hits a ha
    exact ⟨x,hit,fail short ⟨close,(lt_min_iff.mp near).1,(lt_min_iff.mp small).1,low⟩,
      by simpa only [mem_closedBall,dist_zero_right] using (lt_min_iff.mp near).2.le⟩
  refine ⟨tp,short,?_,RayBiasCharge.represented high _ all,
    RayExposeCharge.upper high h inter_subset_right inter_subset_left⟩
  intro a ha
  obtain ⟨x,hit,hardx,near⟩ := all a ha
  have hx : ‖x‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using near
  exact ⟨x,hit,hardx,hx,fun _ hy cy =>
    RayExposeStrip.unique high h ha hy hx cy (on_ray hit)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeSandwich
