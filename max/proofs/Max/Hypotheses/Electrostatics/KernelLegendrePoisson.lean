import Max.Hypotheses.Electrostatics.KernelLegendrePoissonRecurrence
import Max.Hypotheses.Electrostatics.KernelLegendreProduct

/-! # Poisson reproduction of height harmonics

On a polynomial in the height, the spherical Laplacian is the derivative of
the Legendre flux. Thus the moment recurrence applies to every height layer.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle

set_option autoImplicit false
noncomputable section

open Polynomial Module
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (dim : finrank ℝ V = 3) (a : UnitNode V)

namespace Legendre

private theorem laplacian_power (k : ℕ) (z : V) (hz : ‖z‖ = 1) :
    Rotation.laplacian dim (⇑(innerₗ V a.val) ^ k) z =
      (derivative (flux (X^k))).eval ⟪a.val,z⟫ := by
  match k with
  | 0 =>
    rw [pow_zero, pow_zero, Rotation.laplacian_apply]
    change (∑ i, Rotation.X dim i (Rotation.X dim i (fun _ => 1)) z) = _
    simp [Rotation.constant, flux]
  | 1 =>
    rw [pow_one, pow_one, Rotation.laplacian_apply]
    have h := Rotation.eigen dim (n := 1) (one dim a) z hz
    change (∑ i, Rotation.X dim i (Rotation.X dim i (fun x => ⟪a.val,x⟫)) z) = _
    rw [h]
    norm_num [flux, derivative_mul, derivative_X_pow]
  | k + 2 =>
    rw [laplacian_pow dim a k z hz]
    simp only [flux, derivative_mul, map_sub, derivative_one, derivative_X_pow,
      Nat.reduceSub, derivative_C, eval_add, eval_mul, eval_sub,
      eval_zero, eval_X_pow, eval_C, eval_one, innerₗ_apply_apply]
    push_cast
    ring

private theorem laplacian_poly (p : ℝ[X]) (z : V) (hz : ‖z‖ = 1) :
    Rotation.laplacian dim (fun x => p.eval ⟪a.val,x⟫) z =
      (derivative (flux p)).eval ⟪a.val,z⟫ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have eq : (fun x => (p+q).eval ⟪a.val,x⟫) =
        (fun x => p.eval ⟪a.val,x⟫) + (fun x => q.eval ⟪a.val,x⟫) := by
      funext x
      rw [eval_add]
      rfl
    have add : flux (p+q) = flux p + flux q := by simp only [flux, map_add, mul_add]
    rw [eq, map_add, Pi.add_apply, hp, hq, add, map_add, eval_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial]
    have eq : (fun x => (C c * X^k).eval ⟪a.val,x⟫) =
        c • (⇑(innerₗ V a.val) ^ k) := by
      funext x
      simp
    have mul : flux (C c * X^k) = C c * flux (X^k) := by
      simp only [flux, derivative_C_mul, mul_left_comm (1-X^2) (C c)]
    rw [eq, map_smul, Pi.smul_apply, smul_eq_mul, laplacian_power dim a k z hz, mul,
      derivative_C_mul, eval_mul, eval_C]

include dim in
theorem eigen_of_layer (n : ℕ) (p : ℝ[X])
    (layer : Band.Layer n (fun z => p.eval ⟪a.val,z⟫)) : Eigen (n+1) p := by
  apply eq_of_infinite_eval_eq
  refine (Set.Icc_infinite (by norm_num : (-1:ℝ) < 1)).mono ?_
  intro t ht
  obtain ⟨z, hz, rfl⟩ := exists_height dim a ht
  change (derivative (flux p)).eval ⟪a.val,z⟫ =
    (-(↑(n+1:ℕ) : ℝ[X]) * (↑(n+1:ℕ)+1) * p).eval ⟪a.val,z⟫
  rw [← laplacian_poly dim a p z hz, Rotation.laplacian_apply,
    Rotation.eigen dim (n := n+1) layer z hz]
  simp only [eval_mul, eval_neg, eval_natCast, eval_add, eval_one]

end Legendre

include dim in
/-- A height harmonic takes its value at the pole times the radial factor
under the Poisson average. The interval has length two. -/
theorem poisson_reproduce {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (n : ℕ) (p : ℝ[X])
    (layer : Band.Layer n (fun z => p.eval ⟪a.val,z⟫)) :
    (∫ t in (-1:ℝ)..1, p.eval t * poisson r t) = 2 * r^(n+1) * p.eval 1 :=
  Legendre.moment_eigen hr hr' (n+1) p (Legendre.eigen_of_layer dim a n p layer)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Latitude.Circle
