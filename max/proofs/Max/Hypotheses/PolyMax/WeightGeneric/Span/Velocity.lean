import Max.Hypotheses.PolyMax.WeightGeneric.Span.Normal

/-! # Every generic null vector is an actual equilibrium velocity

Normalize the affine path through a point in a tangent direction to
stay on the normal sphere. At regular points the constant path suffices.
The reverse implication is the chain rule and needs no genericity.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics MeasureTheory

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ι → V} {q : ι → ℝ} {x : V}

theorem NormalSphere.velocity {o v : V} (h : NormalSphere p q x o)
    (null : fderiv ℝ (field p q) x v = 0) :
    ∃ γ : ℝ → V, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ t, Equilibrium p q (γ t) := by
  have tangent : v ∈ LinearMap.ker (fderiv ℝ (field p q) x).toLinearMap := null
  rw [h.kernel, ← Submodule.inf_orthogonal, Submodule.mem_inf,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at tangent
  let w := x - o
  have nz : w ≠ 0 := sub_ne_zero.mpr h.nonzero
  have orth : ⟪w,v⟫ = 0 := tangent.2
  let u (t : ℝ) := w + t • v
  have u0 : u 0 = w := by simp [u]
  have ne (t) : ‖u t‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro ht
    have a := congrArg (fun z => ⟪w,z⟫) ht
    simp only [u,inner_add_right,real_inner_smul_right,orth,mul_zero,add_zero,
      inner_zero_right] at a
    exact nz (inner_self_eq_zero.mp a)
  have du : HasDerivAt u v 0 := by
    simpa [u] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
  have dn : HasDerivAt (fun t => ‖u t‖) 0 0 := by
    simpa only [Real.sqrt_sq (norm_nonneg _), u0, orth, mul_zero, zero_div] using
      du.norm_sq.sqrt (pow_ne_zero 2 (ne 0))
  let γ (t : ℝ) := o + (‖w‖ / ‖u t‖) • u t
  have unit : ‖w‖ / ‖u 0‖ = 1 := by rw [u0,div_self (norm_ne_zero_iff.mpr nz)]
  refine ⟨γ,?_,?_,fun t => ?_⟩
  · unfold γ
    rw [unit,one_smul,u0]
    exact add_sub_cancel o x
  · have d := (((hasDerivAt_const (0 : ℝ) ‖w‖).div dn (ne 0)).fun_smul du).const_add o
    simpa only [Pi.div_apply, unit,one_smul,zero_mul,mul_zero,sub_zero,zero_div,zero_smul,add_zero] using! d
  · apply h.contains
    · unfold γ
      rw [add_sub_cancel_left]
      exact (vectorSpan ℝ (Set.range p))ᗮ.smul_mem _
        ((vectorSpan ℝ (Set.range p))ᗮ.add_mem h.normal
          ((vectorSpan ℝ (Set.range p))ᗮ.smul_mem t tangent.1))
    · unfold γ
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (ne t)]

/-- The Morse-Bott property for the Coulomb potential, stated directly in
terms of the field. Every kernel vector is tangent to a path of equilibria.
The local normal sphere itself is supplied by `ae_normal_sphere_weights`. -/
theorem ae_morse_bott_weights [FiniteDimensional ℝ V] [Nonempty ι] (p : ι → V) :
    ∀ᵐ q : ι → ℝ, ∀ x, Equilibrium p q x → ∀ v, fderiv ℝ (field p q) x v = 0 ↔
      ∃ γ : ℝ → V, γ 0 = x ∧ HasDerivAt γ v 0 ∧ ∀ t, Equilibrium p q (γ t) := by
  filter_upwards [ae_regular_weights_on_span p,ae_normal_sphere_weights p]
    with q inside outside x hx v
  constructor
  · intro null
    by_cases h : x ∈ affineSpan ℝ (Set.range p)
    · have hv : v = 0 := (inside x hx h).2.2.1 (null.trans (map_zero _).symm)
      exact ⟨fun _ => x,rfl,hv ▸ hasDerivAt_const (0 : ℝ) x,fun _ => hx⟩
    · obtain ⟨o, sphere⟩ := outside x hx h
      exact sphere.velocity null
  · rintro ⟨γ,rfl,dγ,root⟩
    have diff := (hasStrictFDerivAt_field (q := q) hx.1).hasFDerivAt
    have d := diff.comp_hasDerivAt 0 dγ
    have eq : field p q ∘ γ = fun _ => 0 := funext fun t => (root t).2
    rw [eq] at d
    rw [diff.fderiv]
    exact d.unique (hasDerivAt_const _ _)

end
end Max.Hypotheses.PolyMax
