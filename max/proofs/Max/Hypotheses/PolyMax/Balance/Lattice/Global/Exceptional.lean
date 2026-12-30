import Max.Hypotheses.PolyMax.Balance
import Max.Hypotheses.Electrostatics.CoulombDerivative

/-! # Exceptional points for proper supports

At an in-span exceptional point the field derivative has image in
the direction space of the support. This precludes regularity in the
ambient space whenever the direction space is proper.
-/

namespace Max.Hypotheses.PolyMax.Balance

open Electrostatics AffineSubspace Set

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

/-- At a regular root, vanishing total inverse-cube weight is equivalent
to lying outside the affine span, provided that span is proper. -/
theorem exceptional_iff_off_span_of_regular (proper : vectorSpan ℝ (range p) ≠ ⊤)
    (h : Nondegenerate p q x) :
    Exceptional p q x ↔ x ∉ affineSpan ℝ (range p) := by
  refine ⟨fun hx mem => ?_,exceptional_of_off_span h.1⟩
  apply proper
  apply top_unique
  intro w _
  obtain ⟨v,rfl⟩ := h.2.2 w
  rw [fderiv_field hx.1.1,jacobian_apply,Finset.sum_sub_distrib,← Finset.sum_smul]
  change (∑ i, weight p q x i) • v - _ ∈ _
  rw [hx.2,zero_smul,zero_sub]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  have e := vsub_mem_direction mem (mem_affineSpan ℝ (mem_range_self i))
  rwa [direction_affineSpan,vsub_eq_sub] at e

/-- Thus the exceptional and off-span counts coincide under global regularity.
No condition on signs, distinctness or the number of sites is needed. -/
theorem exceptional_eq_off_span_of_regular (proper : vectorSpan ℝ (range p) ≠ ⊤)
    (reg : ∀ y, Equilibrium p q y → Nondegenerate p q y) :
    {y | Exceptional p q y} = {y | Equilibrium p q y ∧ y ∉ affineSpan ℝ (range p)} := by
  ext y
  exact ⟨fun h => ⟨h.1,(exceptional_iff_off_span_of_regular proper (reg y h.1)).mp h⟩,
    fun h => exceptional_of_off_span h.1 h.2⟩

end
end Max.Hypotheses.PolyMax.Balance
