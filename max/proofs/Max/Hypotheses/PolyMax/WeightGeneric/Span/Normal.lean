import Max.Hypotheses.PolyMax.WeightGeneric.Span.Fiber
import Max.Hypotheses.PolyMax.WeightGeneric.Span.Lift

/-! # The generic critical locus outside the affine span

Each off-span equilibrium lies on a sphere consisting of equilibria.
Locally this is the full zero set, and the derivative kernel is exactly
its tangent space. This includes a zero-dimensional sphere in the
hyperplane case.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics AffineSubspace MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

/-- A round equilibrium sphere with the correct tangent kernel at x. -/
structure NormalSphere (p : ι → V) (q : ι → ℝ) (x o : V) : Prop where
  center : o ∈ affineSpan ℝ (Set.range p)
  normal : x - o ∈ (vectorSpan ℝ (Set.range p))ᗮ
  nonzero : x ≠ o
  contains : ∀ y, y - o ∈ (vectorSpan ℝ (Set.range p))ᗮ →
    ‖y - o‖ = ‖x - o‖ → Equilibrium p q y
  near : ∀ᶠ y in 𝓝 x, Equilibrium p q y →
    y - o ∈ (vectorSpan ℝ (Set.range p))ᗮ ∧ ‖y - o‖ = ‖x - o‖
  kernel : LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap =
    (vectorSpan ℝ (Set.range p) ⊔ ℝ ∙ (x-o))ᗮ

variable [FiniteDimensional ℝ V]

theorem NormalSphere.corank {o : V} (h : NormalSphere p q x o) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap) +
      (Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1) = Module.finrank ℝ V := by
  have out : x - o ∉ vectorSpan ℝ (Set.range p) := fun mem =>
    sub_ne_zero.mpr h.nonzero (inner_self_eq_zero.mp
      (((vectorSpan ℝ (Set.range p)).mem_orthogonal _).mp h.normal _ mem))
  rw [h.kernel,add_comm,← Submodule.finrank_sup_span_singleton out]
  exact Submodule.finrank_add_finrank_orthogonal _

/-- Generic equilibria outside the affine span form regular normal
spheres in every finite dimension. The same exceptional null set of
strengths works simultaneously for all points and all normal directions. -/
theorem ae_normal_sphere_weights [Nonempty ι] (p : ι → V) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → x ∉ affineSpan ℝ (Set.range p) →
      ∃ o, NormalSphere p q x o := by
  by_cases full : vectorSpan ℝ (Set.range p) = ⊤
  · have h := (affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V
      (Set.range_nonempty p)).mpr full
    exact Filter.Eventually.of_forall fun _ x _ outside =>
      (outside (by rw [h]; exact AffineSubspace.mem_top _ _ x)).elim
  obtain ⟨E,a,g,dim,cont,turn⟩ := Intrinsic.slice (Classical.arbitrary ι) full
  filter_upwards [ae_regular_weights_of_codimension dim] with q reg x hx outside
  have total := (Balance.exceptional_of_off_span hx outside).2
  obtain ⟨local_eq,ker⟩ := Intrinsic.lift cont turn reg hx total
  obtain ⟨o,ho,normal⟩ := Intrinsic.center p x
  refine ⟨o,ho,normal,fun h => outside (h ▸ ho),?_,?_,?_⟩
  · exact fun y hy same => Intrinsic.equal_distances hx total
      ((Intrinsic.fiber ho normal y).mpr ⟨hy,same⟩)
  · filter_upwards [local_eq] with y h root using
      (Intrinsic.fiber ho normal y).mp (h.mp root)
  · ext v
    exact (ker v).trans (Intrinsic.tangent ho x v)

end
end Max.Hypotheses.PolyMax
