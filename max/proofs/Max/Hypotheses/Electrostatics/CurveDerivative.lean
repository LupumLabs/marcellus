import Max.Hypotheses.Electrostatics.CoulombDerivative
import Max.Hypotheses.Electrostatics.SixSites

/-! # Regular arcs have singular spatial derivatives -/

namespace Max.Hypotheses.Electrostatics

open scoped Topology

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ} {γ : ℝ → V} {t : ℝ}

/-- The tangent lies in the kernel with all sites and charges held fixed. -/
theorem jacobian_tangent (hd : DifferentiableAt ℝ γ t)
    (he : ∀ᶠ s in 𝓝 t, Equilibrium p q (γ s)) :
    jacobian p q (γ t) (deriv γ t) = 0 := by
  have h := (hasStrictFDerivAt_field (q := q) he.self_of_nhds.1).hasFDerivAt.comp_hasDerivAt t
    hd.hasDerivAt
  have zero : field p q ∘ γ =ᶠ[𝓝 t] fun _ => 0 := he.mono fun _ e => e.2
  rw [← h.deriv, zero.deriv_eq, deriv_const]

theorem degenerate_of_arc (reg : deriv γ t ≠ 0)
    (he : ∀ᶠ s in 𝓝 t, Equilibrium p q (γ s)) : ¬ Nondegenerate p q (γ t) := by
  intro nd
  have inj := nd.2.1
  rw [fderiv_field nd.1.1] at inj
  exact reg (inj ((jacobian_tangent (differentiableAt_of_deriv_ne_zero reg) he).trans
    (map_zero _).symm))

namespace MirrorCapture

open MirrorArc MaxMirrorSource.mirror

/-- Every accepted certificate gives an arc of singular field zeros. -/
theorem singular_arc {a b c : MirrorPair}
    (ok : verify_mirror_arc a b c = Aeneas.Std.Result.ok (.Ok ())) :
    ∃ f : ℝ → Point, f 1 = 0 ∧ ∀ᶠ s in 𝓝 1, deriv f s ≠ 0 ∧
      Exceptional (layout a b c) signs (f s) ∧ ¬ Nondegenerate (layout a b c) signs (f s) := by
  obtain ⟨_, _, _, _, f, base, arc⟩ := certified ok
  refine ⟨f, base, ?_⟩
  filter_upwards [arc, arc.eventually_nhds] with s hs near
  exact ⟨hs.2.1, hs.2.2, degenerate_of_arc hs.2.1 (near.mono fun _ h => h.2.2.1)⟩

attribute [local simp] Matrix.cons_val_two

/-- For the integer example the tangent accounts for the entire kernel. -/
theorem example_kernel (v : Point) :
    fderiv ℝ (field (layout first second third) signs) 0 v = 0 ↔
      v 2 = 0 ∧ v 0 = 4 * v 1 := by
  rw [example_layout]
  let P := sites Example.x Example.y Example.z
  have rad (i) : dist (0 : Point) (P i) = 3 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mp
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    rcases i with i | i <;> fin_cases i <;>
      norm_num [P, sites, Example.x, Example.y, Example.z, Real.dist_eq]
  have away (i) : (0 : Point) ≠ P i := dist_pos.mp (by rw [rad]; norm_num)
  rw [fderiv_field away, jacobian_apply]
  simp only [rad, Fintype.sum_sum_type, Fin.sum_univ_three]
  norm_num [PiLp.ext_iff, Fin.forall_fin_succ, P, sites, Example.x, Example.y, Example.z,
    signs, PiLp.inner_apply, Fin.sum_univ_three]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨hz, hx⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end MirrorCapture
end Max.Hypotheses.Electrostatics
