import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsUniform
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCircleMixed

/-! # Uniform positivity of a prescribed height derivative

The (2m+1)-st ordinary derivative dominates (2m+1)!·t^m on a fixed
height interval for every sufficiently small positive radial change t.
The splitting scale h can be arbitrarily small in that neighborhood.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRise

open BranchPairsUniform BranchPairsScale BranchCircleMixed Filter Topology
open scoped ContDiff

set_option autoImplicit false
noncomputable section

theorem fixed (m : ℕ) :
    ∀ᶠ w : W in 𝓝 0, 0 < w.1.1 →
      ((2*m+1).factorial:ℝ) * w.1.1^m < iteratedDeriv (2*m+1) (axial m w.1.1 w.1.2) w.2 := by
  obtain ⟨G,cg,eq,lead⟩ := extract m
  have strong : ((2*m+1).factorial:ℝ) < vertical G (2*m+1) 0 := by
    change _ < vertical G (2*m+1) (0,0)
    rw [value cg,lead.2]
    exact lt_mul_of_one_lt_right (by positivity) (by norm_num)
  filter_upwards [eventually_eventually_nhds.mpr eq,cg.eventually (by simp),
    (regular cg (2*m+1)).continuousAt.eventually (lt_mem_nhds strong)] with w e h l tp
  have ct : Tendsto (fun z => (w.1,z)) (𝓝 w.2) (𝓝 w) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have line : (axial m w.1.1 w.1.2) =ᶠ[𝓝 w.2] fun z => w.1.1^m * G (w.1,z) :=
    ct.eventually e
  rw [line.iteratedDeriv_eq,iteratedDeriv_const_mul_field,← value h,mul_comm _ (w.1.1^m)]
  exact mul_lt_mul_of_pos_left l (pow_pos tp _)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRise
