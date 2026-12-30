import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleRealize
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleOrbit

/-! # Four nearby roots force contact with an actual motion of circles

The input curve need only be differentiable at zero. Frequencies
are taken on the punctured parameter line so that the infinite
fibre at zero alone cannot trigger the implication.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleApproach

open Electrostatics BranchCircleInverse BranchCircleCone BranchCircleContact
open BranchCircleData BranchCircleOrbit BranchCircleTerms Filter Metric Topology

set_option autoImplicit false
noncomputable section

def reference : Data 4 := (p,q 0)

variable {f : ℝ → Data 4} {d : Data 4}

theorem fails (init : f 0 = reference) (diff : HasDerivAt f d 0)
    (crowd : ∀ ρ > 0, ∃ᶠ s in 𝓝[≠] (0:ℝ), 3 < (roots (f s) 0 ρ).encard) :
    ∀ ρ > 0, ¬ Cap reference 0 d ρ 3 := by
  intro ρ pos bound
  have many := central frame (root 0) (by rw [value]; ring) pos
  have near : ∀ᶠ s in 𝓝[≠] (0:ℝ), f s ∈ ball reference ρ :=
    (diff.continuousAt.eventually (ball_mem_nhds _ pos : ball (f 0) ρ ∈ 𝓝 (f 0))
      |>.filter_mono nhdsWithin_le_nhds) |>.mono fun _ h => by rwa [← init]
  have close := (hasDerivAt_iff_tendsto_slope.mp diff).eventually (ball_mem_nhds _ pos)
  obtain ⟨s,high,lo,ns,dir⟩ := ((crowd ρ pos).and_eventually
    (near.and (eventually_mem_nhdsWithin.and close))).exists
  change s ≠ 0 at ns
  have eq : reference + s • slope f 0 s = f s := by
    rw [slope_def_module,sub_zero,smul_inv_smul₀ ns,init,add_sub_cancel]
  have pay := bound reference (mem_ball_self pos) many _ dir s ns (by rwa [eq])
  rw [eq] at pay
  exact high.not_ge pay

theorem motion (init : f 0 = reference) (diff : HasDerivAt f d 0)
    (crowd : ∀ ρ > 0, ∃ᶠ s in 𝓝[≠] (0:ℝ), 3 < (roots (f s) 0 ρ).encard) :
    A p (q 0) 0 d = 0 ∧
      ∃ (z : ℝ → Fin 4 → Space) (c v : ℝ → Space) (r : ℝ → ℝ),
        z 0 = p ∧ HasDerivAt z d.1 0 ∧ c 0 = center ∧ v 0 = e ∧ r 0 = 3/7 ∧
        DifferentiableAt ℝ c 0 ∧ DifferentiableAt ℝ v 0 ∧ DifferentiableAt ℝ r 0 ∧
        (∀ᶠ s in 𝓝 (0:ℝ), BranchCircleSites.Ring (z s) (c s) (v s) (r s)) := by
  obtain ⟨tan,a⟩ := contact d (fails init diff crowd)
  exact ⟨a,BranchCircleRealize.realize (BranchCircleSites.ring frame) (by norm_num) tan⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleApproach
