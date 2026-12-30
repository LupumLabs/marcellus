import Max.Hypotheses.PolyMax.Sheet.Proper.Compact

/-! # Compact containment for deformations of bounded bidegree -/

namespace Max.Hypotheses.PolyMax.Sheet.Proper

open Filter Topology Set Bidegree

set_option autoImplicit false
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β]

/-- In each perturbing row only the degree in each of the two blocks
matters. The perturbations may couple all variables. -/
theorem perturb (d : ι → Degree) (F : Point α β → ι → ℝ)
    (H : Blocks α β → ι → ℝ) (cont : Continuous H)
    (rule : ∀ z a b i, H (chart z a b) i = a ^ (d i).1 * b ^ (d i).2 * F z i)
    (away : ∀ z, z.1 ≠ 0 → z.2 ≠ 0 → H z = 0 → z.1.1 ≠ 0 ∧ z.2.1 ≠ 0)
    (U W : Point α β → ι → ℝ)
    (du : ∀ i, (fun z => U z i) ∈ level α β (d i))
    (dw : ∀ i, (fun z => W z i) ∈ level α β (d i)) :
    ∃ K : Set (Point α β), IsCompact K ∧ ∀ᶠ r : ℝ in 𝓝 0,
      ∀ z, F z + r • U z + r^2 • W z = 0 → z ∈ K := by
  choose A ca ha using fun i => Extends.of_level (du i)
  choose B cb hb using fun i => Extends.of_level (dw i)
  let L (r : ℝ) (y : Blocks α β) (i : ι) := H y i + r * A i y + r^2 * B i y
  refine compact_of_boundary (fun r z => F z + r • U z + r^2 • W z) 0 L ?_ ?_ ?_
  · refine continuous_pi fun i => ?_
    change Continuous (fun y : ℝ × Blocks α β => H y.2 i + y.1 * A i y.2 + y.1^2 * B i y.2)
    exact (((continuous_apply i).comp (cont.comp continuous_snd)).add
      (continuous_fst.mul ((ca i).comp continuous_snd))).add
        ((continuous_fst.pow 2).mul ((cb i).comp continuous_snd))
  · intro r z eq a b
    funext i
    have hi := congrFun eq i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    simp only [L,rule,ha,hb,Pi.zero_apply]
    linear_combination (a ^ (d i).1 * b ^ (d i).2) * hi
  · intro y l r eq
    apply away y l r
    funext i
    simpa [L] using congrFun eq i

end
end Max.Hypotheses.PolyMax.Sheet.Proper
