import Max.Hypotheses.Electrostatics.SevenZero
import Max.Hypotheses.Electrostatics.WeightRank

/-! # Projective span of arbitrary seven-site exceptional families -/

namespace Max.Hypotheses.Electrostatics

open SevenSystem

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ}

/-- Any infinite subset already spans the whole three-dimensional
space of affine relations. -/
theorem seven_weight_span (size : Fintype.card ι = 7) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    {S : Set V} (ex : ∀ x ∈ S, Exceptional p q x) (inf : S.Infinite) :
    Submodule.span ℝ (weight p q '' S) = LinearMap.ker (moments p) := by
  let W := Submodule.span ℝ (weight p q '' S)
  have le : W ≤ LinearMap.ker (moments p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact mem_moments.mpr ((exceptional_iff ..).mp (ex x hx)).2
  apply le.antisymm
  by_contra bad
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le bad)
  rw [finrank_affine size dim span] at lt
  apply inf
  apply ((seven_zero_finite size dim hp hq span).union
    (finite_nonzero_of_weight_plane hq span (W := W) (by omega))).subset
  intro x hx
  by_cases h : Kelvin.potential p q x = 0
  · exact .inl ⟨ex x hx, h⟩
  exact .inr ⟨ex x hx, h, Submodule.subset_span (Set.mem_image_of_mem _ hx)⟩

end Max.Hypotheses.Electrostatics
