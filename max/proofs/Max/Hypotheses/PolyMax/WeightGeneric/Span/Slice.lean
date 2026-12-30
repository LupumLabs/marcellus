import Max.Hypotheses.PolyMax.WeightGeneric.Span.Outside
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # One fixed slice for all normal directions

Center at one site and add a single normal direction to the span of
the site differences. Folding the orthogonal component onto that ray
is continuous. At every point a single reflection realizes the fold
simultaneously on all site displacements.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics AffineSubspace MeasureTheory
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

namespace Intrinsic

omit [Fintype ι] in
private theorem rank_bound {E : Submodule ℝ V} {a : ι → E} (k : ι)
    (rep : ∀ i, (a i : V) = p i - p k)
    (dim : Module.finrank ℝ E = Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1)
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ E ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range a)) + 1 := by
  have eq : (vectorSpan ℝ (Set.range a)).map E.subtype = vectorSpan ℝ (Set.range p) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ a k, Submodule.map_span,
      ← Set.range_comp, vectorSpan_range_eq_span_range_vsub_right ℝ p k]
    simp only [Function.comp_def, vsub_eq_sub, Submodule.subtype_apply, Submodule.coe_sub,
      rep, sub_self, sub_zero]
  rw [dim, ← eq]
  exact Nat.add_le_add_right (Submodule.finrank_map_le E.subtype _) 1

variable [FiniteDimensional ℝ V]

omit [Fintype ι] in
theorem slice (k : ι) (proper : vectorSpan ℝ (Set.range p) ≠ ⊤) :
    ∃ (E : Submodule ℝ V) (a : ι → E) (g : V → E),
      Module.finrank ℝ E ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range a)) + 1 ∧
      Continuous g ∧ ∀ x, ∃ U : V ≃ₗᵢ[ℝ] V, ∀ i, (↑(g x - a i) : V) = U (x - p i) := by
  let D := vectorSpan ℝ (Set.range p)
  obtain ⟨u,hu,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Dᗮ ≠ ⊥ from mt Submodule.orthogonal_eq_bot_iff.mp proper)
  have nu : u ∉ D := fun h => nz (inner_self_eq_zero.mp ((D.mem_orthogonal _).mp hu u h))
  let E := D ⊔ ℝ ∙ u
  have site (i) : p i - p k ∈ D :=
    vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self k)
  let a : ι → E := fun i => ⟨p i - p k, Submodule.mem_sup_left (site i)⟩
  let d (x : V) := D.starProjection (x - p k)
  let v (x : V) := x - p k - d x
  let w (x : V) := (‖v x‖ / ‖u‖) • u
  have hd (x) : d x ∈ D := (D.orthogonalProjectionOnto (x - p k)).property
  have hw (x) : w x ∈ E := Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  let g : V → E := fun x => ⟨d x + w x,E.add_mem (Submodule.mem_sup_left (hd x)) (hw x)⟩
  refine ⟨E,a,g,rank_bound (p := p) k (fun _ => rfl) (Submodule.finrank_sup_span_singleton nu),
    ?_,fun x => ?_⟩
  · apply Continuous.subtype_mk
    unfold w v d
    fun_prop
  · have normal : v x - w x ∈ Dᗮ := Dᗮ.sub_mem
      (Submodule.sub_starProjection_mem_orthogonal _) (Dᗮ.smul_mem _ hu)
    let U := (ℝ ∙ (v x - w x))ᗮ.reflection
    have fixed (z) (hz : z ∈ D) : U z = z :=
      Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          ((D.mem_orthogonal' _).mp normal z hz))
    have turn : U (v x) = w x := by
      apply Submodule.reflection_sub
      unfold w
      rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nz)]
    refine ⟨U, fun i => ?_⟩
    change d x + w x - (p i - p k) = _
    rw [show x - p i = d x + v x - (p i - p k) by unfold v; abel,
      map_sub, map_add, fixed _ (hd x), turn, fixed _ (site i)]

end Intrinsic

end
end Max.Hypotheses.PolyMax
