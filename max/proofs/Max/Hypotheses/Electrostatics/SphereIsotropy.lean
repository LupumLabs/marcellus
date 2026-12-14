import Max.Hypotheses.Electrostatics.SphereBalanceArea
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Second moments of spherical area rules

A reflection equates the quadratic moments of equal-length vectors.
Summing over an orthonormal basis gives their common scale. Polarization
then gives the cancellation in the field derivative at the center.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
open MeasureTheory Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {ι : Type*} [Fintype ι] {p : ι → V} {w : ι → ℝ} {n : ℕ}

private theorem square_eq_of_norm_eq (hn : 2 ≤ n)
    (rule : ∀ f ∈ space V n, ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere)
    {u v : V} (h : ‖u‖ = ‖v‖) :
    ∑ i, w i * ⟪u, p i⟫ ^ 2 = ∑ i, w i * ⟪v, p i⟫ ^ 2 := by
  have hsq (a : V) : (fun x => ⟪a, x⟫ ^ 2) ∈ space V n := by
    have hl : (innerₗ V a : V → ℝ) ∈ space V 1 := by
      rw [space_one]
      exact ⟨0, innerₗ V a, by simp⟩
    exact mono hn (pow_mem hl 2)
  let T := (ℝ ∙ (v - u))ᗮ.reflection
  have hT : T v = u := Submodule.reflection_sub h.symm
  rw [rule _ (hsq u), rule _ (hsq v), area_invariant T _ (continuous_of_mem (hsq u))]
  simp only [← hT, T.inner_map_map]

/-- Quadratic moments are isotropic, with scale fixed by the trace. -/
theorem second_moment_of_area_quadrature (dim : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (hn : 2 ≤ n)
    (rule : ∀ f ∈ space V n, ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere)
    (v : V) : 3 * ∑ i, w i * ⟪v, p i⟫ ^ 2 = ‖v‖ ^ 2 * ∑ i, w i := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr dim)
  have he (j : Fin 3) : ∑ i, w i * ⟪v, p i⟫ ^ 2 =
      ‖v‖ ^ 2 * ∑ i, w i * ⟪e j, p i⟫ ^ 2 := by
    rw [square_eq_of_norm_eq hn rule (v := ‖v‖ • e j)
      (by simp [norm_smul, e.orthonormal.1]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  have hz (i) : ∑ j, ⟪e j, p i⟫ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (e.repr (p i))
    simpa only [LinearIsometryEquiv.norm_map, unit, one_pow, e.repr_apply_apply,
      Real.norm_eq_abs, sq_abs] using h.symm
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← Finset.mul_sum, Finset.sum_comm] at h
  simpa only [← Finset.mul_sum, hz, mul_one] using h

/-- Degree-two area exactness makes the entire central field derivative vanish. -/
theorem jacobian_zero_of_area_quadrature (dim : finrank ℝ V = 3) (unit : ∀ i, ‖p i‖ = 1)
    (hn : 2 ≤ n)
    (rule : ∀ f ∈ space V n, ∑ i, w i * f (p i) = ⨍ x, f x.val ∂(volume : Measure V).toSphere) :
    jacobian p w 0 = 0 := by
  have hs := second_moment_of_area_quadrature dim unit hn rule
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [zero_apply, inner_zero_right]
  have h : 2 * ⟪u, jacobian p w 0 v⟫ =
      (2 * ⟪u, v⟫) * ∑ i, w i -
      (3 * ∑ i, w i * ⟪u + v, p i⟫ ^ 2 -
       3 * ∑ i, w i * ⟪u, p i⟫ ^ 2 - 3 * ∑ i, w i * ⟪v, p i⟫ ^ 2) := by
    rw [jacobian_apply, inner_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_sub_right, real_inner_smul_right, dist_zero_left, unit, one_pow,
      div_one, zero_sub, inner_neg_left, inner_neg_right, real_inner_comm v (p i),
      inner_add_left]
    ring
  rw [hs, hs, hs, norm_add_sq_real] at h
  linarith

end Max.Hypotheses.Electrostatics.SpherePolynomial
