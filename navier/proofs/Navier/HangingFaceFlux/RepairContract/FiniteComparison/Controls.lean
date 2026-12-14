import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram

/-! A one-column Gram certificate attains its reported constant on a real two-dimensional
space. The same data reject a stronger constant, and a missing test makes detection fail. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.Controls

noncomputable section

private def w : Fin 1 → ℂ := fun _ => 1 + Complex.I
private def grad : Fin 1 → ℂ := fun _ => 1
private abbrev V := Submodule.span ℝ (Set.range w)
private abbrev X := Submodule.span ℝ (Set.range grad)
private abbrev Zc := Xᗮ

private theorem diagonal_span : V = ℝ ∙ (1 + Complex.I) := by
  unfold V w
  rw [Set.range_const]

private instance : FiniteDimensional ℝ X :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range grad)

private def scalarMatrix (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => x

private theorem comparison_difference (γ : ℝ) :
    (scalarMatrix 1 * scalarMatrix 1)ᵀ * scalarMatrix 1 -
        γ • ((scalarMatrix 1)ᵀ * scalarMatrix 2 * scalarMatrix 1) =
      scalarMatrix (1 - γ * 2) := by
  ext i j
  simp [Matrix.mul_apply, scalarMatrix]

private theorem inner_diagonal : inner ℝ (1 + Complex.I) (1 + Complex.I) = 2 := by
  norm_num [Complex.inner, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sq_norm,
    Complex.normSq_apply]

private def halfCertificate : GramCertificate V ⊥ w grad (1 / 2) (Fin 1) where
  G := scalarMatrix 2
  S := scalarMatrix 1
  B := scalarMatrix 1
  R := scalarMatrix 1
  Y := scalarMatrix 1
  mass _ _ := inner_diagonal.symm
  stiffness := by
    intro i j
    norm_num [scalarMatrix, grad, Complex.inner]
  coupling := by
    intro i j
    norm_num [scalarMatrix, w, grad, Complex.inner]
  covers := by
    intro r hr
    have h : r ∈ ℝ ∙ (1 + Complex.I) := by rw [← diagonal_span]; exact hr.1
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨fun _ => x, by simp [synthesis, scalarMatrix, Matrix.mulVec, dotProduct, w]⟩
  solves := rfl
  comparison := by
    rw [comparison_difference]
    have h : (1 : ℝ) - (1 / 2) * 2 = 0 := by norm_num
    rw [h]
    exact Matrix.PosSemidef.zero

/-- With a freely translated anchor, the exact one-column certificate gives the comparison
for every target whose translated difference lies in the diagonal line. -/
theorem diagonal_comparison {a q : ℂ} (h : q - a ∈ ℝ ∙ (1 + Complex.I)) :
    minimumError ⊥ a q ≤ Real.sqrt 2 * minimumError Zc a q ∧
      (minimumError ⊥ a q = 0 ↔ minimumError Zc a q = 0) := by
  have ht : q - a ∈ V := diagonal_span.symm ▸ h
  have ha : ∀ t : ℂ, t - a ∈ Zc → ∀ i, inner ℝ (grad i) t = inner ℝ (grad i) a := by
    intro t ht i
    have he := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (show grad i ∈ Set.range grad from ⟨i, rfl⟩)) ht
    rwa [inner_sub_right, sub_eq_zero] at he
  simpa using finite_comparison_of_gram Zc bot_le bot_le ht ha halfCertificate (by norm_num)

/-- The constant `√2` is attained by the target `1 + I` with the zero anchor. -/
theorem diagonal_errors :
    minimumError (⊥ : Submodule ℝ ℂ) 0 (1 + Complex.I) = Real.sqrt 2 ∧
      minimumError Zc 0 (1 + Complex.I) = 1 := by
  have hp := halfCertificate.projection_eq (fun _ => 1)
  change X.starProjection (synthesis w (scalarMatrix 1 *ᵥ (fun _ => 1))) =
    synthesis grad (scalarMatrix 1 *ᵥ (fun _ => 1)) at hp
  have hp' : X.starProjection (1 + Complex.I) = 1 := by
    simpa [synthesis, w, grad, scalarMatrix, Matrix.mulVec, dotProduct] using hp
  unfold minimumError
  rw [affineMinimizer_residual, affineMinimizer_residual]
  simp only [sub_zero, Submodule.starProjection_bot, zero_apply,
    Submodule.starProjection_orthogonal_val, sub_sub_cancel, hp', norm_one, and_true]
  rw [norm_eq_sqrt_real_inner, inner_diagonal]

/-- The exact data reject `γ = 1`, even though the normal equation still holds. -/
theorem unit_certificate_rejected :
    ¬ ((scalarMatrix 1 * scalarMatrix 1)ᵀ * scalarMatrix 1 -
        (1 : ℝ) • ((scalarMatrix 1)ᵀ * scalarMatrix 2 * scalarMatrix 1)).PosSemidef := by
  rw [comparison_difference]
  intro h
  have hu := h.dotProduct_mulVec_nonneg (fun _ : Fin 1 => 1)
  norm_num [scalarMatrix, Matrix.mulVec, dotProduct] at hu

/-- With the test removed, the same nonzero broken residual is invisible. -/
theorem empty_tests_do_not_detect (C : ℝ) :
    ¬ ∀ r ∈ V ⊓ (⊥ : Submodule ℝ ℂ)ᗮ,
      ‖r‖ ^ 2 ≤ C ^ 2 * ‖(⊥ : Submodule ℝ ℂ).starProjection r‖ ^ 2 := by
  apply no_detection_of_invisible_residual V ⊥ ⊥ (r := 1 + Complex.I)
  · exact ⟨Submodule.subset_span ⟨0, rfl⟩, by simp⟩
  · simp
  · intro h
    have hre := congrArg Complex.re h
    norm_num at hre

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.Controls
