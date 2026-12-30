import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionOne

/-! # Large minimum derivative at every nearby equilibrium

The common bound holds for two arbitrary pole-free observations
in the chosen neighborhood with small measured field. At a root
the difference quotient gives the same lower bound in every
direction, even at arbitrarily small pair separations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionResponse

open Electrostatics FusionData FusionSolve FusionOne Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n}
  {x : Space} {K : ℝ}

def force (a : Data n) (i : Fin n) := field (sites a i) (load a i)

theorem lower (hp : Function.Injective p) (live : q i ≠ 0) (K : ℝ) :
    ∃ U ∈ 𝓝 (p i), ∃ B ∈ 𝓝 (0:Space), ∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 →
      ∀ x ∈ U, (∀ j, x ≠ sites a i j) → force a i x ∈ B →
      ∀ y ∈ U, (∀ j, y ≠ sites a i j) → force a i y ∈ B →
      K * ‖x-y‖ ≤ ‖force a i x - force a i y‖ := by
  obtain ⟨U,hu,B,hb,app⟩ := FusionOne.compare hp live K
  refine ⟨U,hu,B,hb,?_⟩
  filter_upwards [app] with a h he x ux off bx y uy away by'
  exact h x ux y uy _ bx _ by' ((response he off).trans (response he away).symm)

private theorem deriv {f : Space → Space} (d : DifferentiableAt ℝ f x)
    (le : ∀ᶠ y in 𝓝 x, K * ‖y-x‖ ≤ ‖f y-f x‖) (v : Space) :
    K * ‖v‖ ≤ ‖fderiv ℝ f x v‖ := by
  have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    simpa [Function.comp_def] using
      ((show DifferentiableAt ℝ f (x + (0:ℝ) • v) by simpa using d).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) l)
  have lim : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using l.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ge_of_tendsto h.tendsto_slope_zero_right.norm ?_
  filter_upwards [lim.eventually le,self_mem_nhdsWithin] with t ht (pos : 0 < t)
  simpa [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos pos,inv_mul_le_iff₀,
    mul_left_comm,le_inv_mul_iff₀ pos] using ht

theorem large (hp : Function.Injective p) (live : q i ≠ 0) (K : ℝ) :
    ∀ᶠ z in 𝓝 (base p q,p i), Hit z.1 i z.2 →
      ∀ v, K * ‖v‖ ≤ ‖fderiv ℝ (force z.1 i) z.2 v‖ := by
  obtain ⟨U,hu,B,hb,app⟩ := lower hp live K
  filter_upwards [continuousAt_fst.eventually app,continuousAt_snd.eventually
    (eventually_eventually_nhds.mpr hu)] with z h inside hit v
  have d : DifferentiableAt ℝ (force z.1 i) z.2 :=
    (analyticAt_field hit.2.1 _).differentiableAt
  have bx : B ∈ 𝓝 (force z.1 i z.2) := by rwa [force,hit.2.2]
  apply deriv d _ v
  have off : ∀ᶠ y in 𝓝 z.2, ∀ j, y ≠ sites z.1 i j :=
    eventually_all.mpr fun j => isOpen_ne.mem_nhds (hit.2.1 j)
  filter_upwards [inside,off,d.continuousAt.eventually bx] with y uy hy by'
  exact h hit.1 y uy hy by' _ (mem_of_mem_nhds inside) hit.2.1 (mem_of_mem_nhds bx)

theorem regular (hp : Function.Injective p) (live : q i ≠ 0) :
    ∀ᶠ z in 𝓝 (base p q,p i), Hit z.1 i z.2 → Nondegenerate (sites z.1 i) (load z.1 i) z.2 := by
  filter_upwards [large hp live 1] with z h hit
  let D := (fderiv ℝ (force z.1 i) z.2).toLinearMap
  have inj : Function.Injective D := by
    intro x y eq
    have hz : D (x-y) = 0 := by rw [map_sub,eq,sub_self]
    have le : 1 * ‖x-y‖ ≤ ‖D (x-y)‖ := h hit (x-y)
    simpa [hz,sub_eq_zero] using le
  exact ⟨hit.2,inj,LinearMap.injective_iff_surjective.mp inj⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionResponse
