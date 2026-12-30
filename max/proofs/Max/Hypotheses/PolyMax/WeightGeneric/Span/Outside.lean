import Max.Hypotheses.PolyMax.WeightGeneric.Span.Inside

/-! # Strength perturbations outside the affine span

The range of the derivative with respect to strengths contains every
site displacement. Outside the affine span this gains one dimension
over the span of the pairwise differences, so codimension one suffices.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics AffineSubspace MeasureTheory

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

namespace Intrinsic

/-- The Coulomb field as a linear map of the strengths at a fixed point. -/
def strengthMap (p : ι → V) (x : V) : (ι → ℝ) →ₗ[ℝ] V where
  toFun q := field p q x
  map_add' q r := by
    simp only [field, weight, Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
  map_smul' a q := by
    simp only [field, weight, Pi.smul_apply, smul_eq_mul, mul_div_assoc, Finset.smul_sum,
      smul_smul, RingHom.id_apply]

/-- Independent strength variations generate all the site displacements. -/
theorem displacement (off : ∀ i, x ≠ p i) (i : ι) :
    x - p i ∈ (strengthMap p x).range := by
  classical
  refine ⟨Pi.single i (dist x (p i) ^ 3), ?_⟩
  change field p _ x = _
  have h := pow_ne_zero 3 (dist_ne_zero.mpr (off i))
  simp [field, weight, Pi.single_apply, ite_div, ite_smul, h]

theorem direction_le_range (k : ι) (off : ∀ i, x ≠ p i) :
    vectorSpan ℝ (Set.range p) ≤ (strengthMap p x).range := by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ p k]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := (strengthMap p x).range.sub_mem (displacement off k) (displacement off i)
  simpa only [vsub_eq_sub, sub_sub_sub_cancel_left] using! h

theorem surjective [FiniteDimensional ℝ V] [Nonempty ι]
    (rank : Module.finrank ℝ V ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1)
    (off : ∀ i, x ≠ p i) (outside : x ∉ affineSpan ℝ (Set.range p)) (q : ι → ℝ) :
    Function.Surjective (fderiv ℝ (fun r => field p r x) q) := by
  let k : ι := Classical.arbitrary ι
  let E := (strengthMap p x).range
  have lt : vectorSpan ℝ (Set.range p) < E := by
    refine lt_of_le_not_ge (direction_le_range k off) fun h => outside ?_
    rw [← vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ (Set.mem_range_self k)) x,
      direction_affineSpan]
    exact h (displacement off k)
  have full : E = ⊤ := by
    by_contra h
    have a := Submodule.finrank_lt_finrank_of_lt lt
    have b := Submodule.finrank_lt h
    omega
  let L := (strengthMap p x).toContinuousLinearMap
  change Function.Surjective (fderiv ℝ L q)
  rw [L.fderiv]
  exact LinearMap.range_eq_top.mp (show (strengthMap p x).range = ⊤ from full)

end Intrinsic

/-- For fixed sites of affine codimension at most one, almost every signed
strength vector makes every equilibrium regular, including exceptional
points outside the span. -/
theorem ae_regular_weights_of_codimension [FiniteDimensional ℝ V] [Nonempty ι]
    (rank : Module.finrank ℝ V ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → Nondegenerate p q x := by
  let U := {z : (ι → ℝ) × V | (∀ i, z.2 ≠ p i) ∧ z.2 ∉ affineSpan ℝ (Set.range p)}
  have outside := Parametric.ae_regular volume (F := Function.uncurry (field p)) (U := U)
    (fun z h => contDiffAt_uncurry_field h.1)
    (fun z h _ => Intrinsic.surjective rank h.1 h.2 z.1)
  filter_upwards [ae_regular_weights_on_span p, outside] with q good reg x hx
  by_cases h : x ∈ affineSpan ℝ (Set.range p)
  · exact (good x hx h).2
  · exact ⟨hx,reg x ⟨hx.1,h⟩ hx.2⟩

/-- In three dimensions, noncollinearity suffices. -/
theorem ae_regular_weights_of_noncollinear {p : ι → Space}
    (h : ¬ Collinear ℝ (Set.range p)) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → Nondegenerate p q x := by
  haveI : Nonempty ι := by
    by_contra! hι
    exact h (by rw [Set.range_eq_empty]; exact collinear_empty ℝ Space)
  apply ae_regular_weights_of_codimension
  rw [collinear_iff_finrank_le_one] at h
  rw [show Module.finrank ℝ Space = 3 by simp [Space]]
  omega

end
end Max.Hypotheses.PolyMax
