import Max.Hypotheses.PolyMax.Spatial.SphericalGeometry
import Max.Hypotheses.Electrostatics.SphereBalanceArea
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # A finite mean value rule for null powers

Area invariance makes the square of a real directional moment a
multiple of the corresponding power of the squared norm. Along u+t v
this polynomial identity extends to t = i, where the norm form vanishes.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Electrostatics SpherePolynomial MeasureTheory Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Space} {w : ι → ℝ} {d : ℕ}

private theorem moment_eq
    (rule : ∀ f ∈ space Space d, ∑ i, w i * f (p i) =
      ⨍ x, f x.val ∂(volume : Measure Space).toSphere)
    {k : ℕ} (hk : k ≤ d) {u v : Space} (h : ‖u‖ = ‖v‖) :
    ∑ i, w i * ⟪u, p i⟫ ^ k = ∑ i, w i * ⟪v, p i⟫ ^ k := by
  have power (a : Space) : (fun x => ⟪a, x⟫ ^ k) ∈ space Space d := by
    have lin : (innerₗ Space a : Space → ℝ) ∈ space Space 1 := by
      rw [space_one]
      exact ⟨0, innerₗ Space a, by simp⟩
    exact mono (by omega : 1 * k ≤ d) (pow_mem lin k)
  let T := (ℝ ∙ (v - u))ᗮ.reflection
  have hT : T v = u := Submodule.reflection_sub h.symm
  rw [rule _ (power u), rule _ (power v), area_invariant T _ (continuous_of_mem (power u))]
  simp only [← hT, T.inner_map_map]

private theorem square
    (rule : ∀ f ∈ space Space d, ∑ i, w i * f (p i) =
      ⨍ x, f x.val ∂(volume : Measure Space).toSphere)
    {k : ℕ} (hk : k ≤ d) (z : NullDirection) (t : ℝ) :
    (∑ i, w i * (⟪z.u, p i⟫ + t * ⟪z.v, p i⟫) ^ k) ^ 2 =
      (1 + t ^ 2) ^ k * (∑ i, w i * ⟪z.u, p i⟫ ^ k) ^ 2 := by
  let r := Real.sqrt (1 + t ^ 2)
  have hr : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hn : ‖z.u + t • z.v‖ = ‖r • z.u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real, real_inner_smul_right, z.orthogonal, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hr, z.equal_norm]
    ring
  have h := moment_eq rule hk hn
  simp only [inner_add_left, real_inner_smul_left] at h
  rw [h, ← hr, pow_right_comm r 2 k, ← mul_pow, mul_sum]
  simp only [mul_pow, mul_left_comm (w _)]

open Polynomial in
theorem area_rule
    (rule : ∀ f ∈ space Space d, ∑ i, w i * f (p i) =
      ⨍ x, f x.val ∂(volume : Measure Space).toSphere) :
    Rule p w 0 d := by
  intro z k hk
  by_cases kz : k = 0
  · simp [kz]
  let P : ℂ[X] := ∑ i, C (w i : ℂ) *
    (C (⟪z.u, p i⟫ : ℂ) + X * C (⟪z.v, p i⟫ : ℂ)) ^ k
  let a := ∑ i, w i * ⟪z.u, p i⟫ ^ k
  have eq : P ^ 2 = (1 + X ^ 2) ^ k * C (a : ℂ) ^ 2 := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_setOf_eq, P, a, eval_pow, eval_finsetSum, eval_mul, eval_add,
      eval_C, eval_X, eval_one]
    have h := congrArg Complex.ofReal (square rule hk z t)
    push_cast at h
    push_cast
    exact h
  have vanish : P.eval Complex.I ^ 2 = 0 := by
    rw [← eval_pow, eq, eval_mul, eval_pow, eval_add, eval_one, eval_pow, eval_X,
      Complex.I_sq, add_neg_cancel, zero_pow kz, zero_mul]
  rw [map_zero, zero_pow kz, mul_zero]
  simpa only [P, eval_finsetSum, eval_mul, eval_add, eval_pow, eval_X, eval_C,
    NullDirection.coord_apply] using sq_eq_zero_iff.mp vanish

theorem exists_mean_grid (d : ℕ) :
    ∃ n : ℕ, ∃ p : Fin n → Space, (∀ i, ‖p i‖ = 1) ∧ Unisolvent p d ∧
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ Rule p w 0 d := by
  obtain ⟨n, _, p, _, hp, _, grid, w, pos, mass, rule⟩ :=
    exists_area_quadrature (EuclideanSpace.basisFun (Fin 3) ℝ) d d
  exact ⟨n, p, hp, grid, w, pos, mass, area_rule rule⟩

end
end Max.Hypotheses.PolyMax.Spatial
