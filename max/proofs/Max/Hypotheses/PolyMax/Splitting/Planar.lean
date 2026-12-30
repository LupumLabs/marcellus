import Max.Hypotheses.PolyMax.Splitting.Planar.Alternative
import Max.Hypotheses.PolyMax.Splitting.SingularAxis
import Max.Hypotheses.PolyMax.WeightGeneric.Target

/-! # Generic strength perturbations at a root in the site plane

The Coulomb field preserves the plane, hence so does its principal
part. Strength variations cover its direction space. This allows
the planar dichotomy to be pulled back to the original parameters.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics Filter Topology MeasureTheory Intrinsic AffineSubspace

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- Displacements in the site plane give fields in its direction space. -/
theorem PlaneTarget.field_mem (mem : x ∈ affineSpan ℝ (Set.range p))
    (q : Fin n → ℝ) {v : Space} (hv : v ∈ vectorSpan ℝ (Set.range p)) :
    field p q (x + v) ∈ vectorSpan ℝ (Set.range p) := by
  unfold field
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hi := vsub_mem_direction mem (mem_affineSpan ℝ (Set.mem_range_self i))
  rw [direction_affineSpan,vsub_eq_sub] at hi
  rw [add_sub_right_comm]
  exact Submodule.add_mem _ hi hv

/-- The planar alternative holds at almost every strength perturbation
direction, including when the initial strengths have mixed signs. -/
theorem ae_planar_strength_section {H : Space → Space} {k : ℕ}
    (principal : Principal (field p q) x H k)
    (off : ∀ i, x ≠ p i) (dim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) = 2)
    (mem : x ∈ affineSpan ℝ (Set.range p)) :
    ∀ᵐ e ∂volume, field p e x ≠ 0 ∧
      (Nonempty (PowerSection H (-field p e x)) ∨
        PlanarHit (vectorSpan ℝ (Set.range p)) H (-field p e x)) := by
  let E := vectorSpan ℝ (Set.range p)
  have horizontal (y : E) : H y ∈ E := by
    apply E.closed_of_finiteDimensional.mem_of_tendsto (principal.rescale y)
    exact Eventually.of_forall fun t =>
      E.smul_mem _ (PlaneTarget.field_mem mem q (E.smul_mem t y.property))
  have sub (e : Fin n → ℝ) : strengthMap p x e ∈ E := by
    simpa using! (PlaneTarget.field_mem mem e (E.zero_mem))
  let L := (strengthMap p x).codRestrict E sub
  have onto : Function.Surjective L := by
    haveI : Nonempty (Fin n) := by
      by_contra! empty
      have h : affineSpan ℝ (Set.range p) ≤ ⊥ :=
        affineSpan_le.mpr (by rw [Set.range_eq_empty]; simp)
      exact notMem_bot ℝ Space _ (h mem)
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    intro b
    obtain ⟨e,he⟩ := direction_le_range i off b.property
    exact ⟨e,Subtype.ext he⟩
  filter_upwards [ae_of_surjective_linear volume L onto
    (PlaneTarget.ae_neg (principal.ae_plane dim horizontal))] with e he
  exact ⟨fun eq => he.1 (Subtype.ext (neg_eq_zero.mpr eq)),he.2⟩

end Max.Hypotheses.PolyMax
