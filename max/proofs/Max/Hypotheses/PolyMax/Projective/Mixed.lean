import Max.Hypotheses.PolyMax.Projective.MixedScale

/-! # Jacobian on arbitrary products of real and complex slots -/

namespace Max.Hypotheses.PolyMax.Projective

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {n b : ℕ} {d c : Fin n → ℝ} {r : Fin b → ℝ}
  {y : Fin b → ℂ} {s : Finset (Fin b)}

theorem mixed_smooth (c : Fin n → ℝ) (r : Fin b → ℝ) (hn : NoPole d (project s y))
    {k : WithTop ℕ∞} : ContDiffAt ℝ k (mixed d c r s) y :=
  ((smooth c r hn).comp y (project s).contDiff.contDiffAt).add
    (contDiffAt_id.sub (project s).contDiff.contDiffAt)

private theorem project_along (r : Fin b → ℝ) (v : Fin b → ℂ) (hy : project s y = y) :
    project s (along r y 1 v) = project s v + interaction r y v := by
  have value : along r y 1 v = v + interaction r y v := by
    ext i : 1
    rw [along_apply,one_smul,Pi.add_apply]
  rw [value,map_add,project_block r v hy]

theorem mixed_jacobian (hn : NoPole d y) (root : mixed d c r s y = 0) :
    fderiv ℝ (mixed d c r s) y =
      (mixedScale s (slope d (weights d c r y) y)).comp (along r y 1) := by
  obtain ⟨hy,h⟩ := mixed_zero.mp root
  have der : HasFDerivAt (system d c r) (fderiv ℝ (system d c r) y) (project s y) := by
    rw [hy]
    exact ((smooth c r hn (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have add := (der.comp y (project s).hasFDerivAt).add
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub (project s).hasFDerivAt)
  unfold mixed
  rw [show (fun z => system d c r (project s z) + (z - project s z)) =
      system d c r ∘ ⇑(project s) + (id - ⇑(project s)) from rfl,add.fderiv]
  ext v i : 2
  change fderiv ℝ (system d c r) y (project s v) i + (v i - project s v i) =
    mixedScale s _ (along r y 1 v) i
  rw [jacobian_apply hn h,project_interaction r v hy,mixedScale_apply,
    project_along r v hy,along_apply,one_smul,Pi.add_apply]
  ring

/-- Each real restriction contributes one real slope. Every remaining
slot contributes a squared modulus, including an unrestricted real root. -/
theorem mixed_det (hn : NoPole d y) (root : mixed d c r s y = 0) :
    let a := slope d (weights d c r y) y
    (fderiv ℝ (mixed d c r s) y).det =
      (∏ i ∈ s, (a i).re) * (∏ i ∈ sᶜ, ‖a i‖^2) * (along r y 1).det := by
  intro a
  rw [mixed_jacobian hn root,det_comp,mixedScale_det,← prod_mul_prod_compl s]
  congr 2
  · exact prod_congr rfl fun i hi => if_pos hi
  exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)

theorem real_slope {i : Fin b} (hy : project s y = y) (hi : i ∈ s) (w : Fin n → ℝ) :
    ((slope d w y i).re : ℂ) = slope d w y i := by
  apply Complex.conj_eq_iff_re.mp
  rw [slope,conj_cross,project_eq.mp hy i hi]

end
end Max.Hypotheses.PolyMax.Projective
