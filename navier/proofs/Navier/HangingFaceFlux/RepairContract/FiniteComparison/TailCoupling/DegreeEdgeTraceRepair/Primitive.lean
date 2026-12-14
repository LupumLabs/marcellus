import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair.Defect

/-! The two primitive pieces retain their common midpoint value. Differentiating in the
physical coarse coordinate recovers the signed fine defect, with the factor two on each half. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair

open Polynomial PhysicalRTk
noncomputable section

/-- For positive `n` this is the primitive of `Lₙ` vanishing at both endpoints, obtained
from the existing adjacent-mode identity. -/
def primitive (n : ℕ) : ℝ[X] :=
  (2 * (n : ℝ) + 1)⁻¹ • (EndpointRecovery.primitiveMode n).map (algebraMap ℚ ℝ)

private theorem map_rat_smul (a : ℚ) (p : ℚ[X]) :
    (a • p).map (algebraMap ℚ ℝ) = (a : ℝ) • p.map (algebraMap ℚ ℝ) := by simp [smul_eq_C_mul]

theorem primitive_derivative (n : ℕ) : (primitive n).derivative = mode n := by
  rw [primitive, derivative_smul, derivative_map, EndpointRecovery.primitiveMode_derivative, map_rat_smul,
    smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]
  rfl

theorem primitive_adjacent (j : ℕ) : primitive (j+1) =
    (1 / (2 * (2 * (j+1 : ℕ) + 1 : ℝ))) • (mode j - mode (j+2)) := by
  rw [primitive, EndpointRecovery.primitiveMode, EndpointRecovery.previous, map_rat_smul, Polynomial.map_sub,
    smul_smul]
  change _ • (mode j - mode (j+2)) = _
  congr 1
  push_cast
  field_simp

private theorem mode_zero (n : ℕ) : (mode n).eval 0 = 1 := by
  rw [mode, eval_zero_map, EndpointRecovery.legendre_at_zero, map_one]

private theorem mode_one (n : ℕ) : (mode n).eval 1 = (-1 : ℝ)^n := by
  rw [mode, eval_one_map, EndpointRecovery.legendre_at_one, map_pow, map_neg, map_one]

theorem primitive_endpoints {n : ℕ} (hn : 0 < n) : (primitive n).eval 0 = 0 ∧ (primitive n).eval 1 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [primitive_adjacent, eval_smul, mode_zero, mode_one, pow_add]

/-- Exact single-interval primitive mass for each positive degree. -/
theorem primitive_mass {n : ℕ} (hn : 0 < n) :
    coarsePair (primitive n) (primitive n) = 1 / (2 * (2*(n:ℝ)+1) * (2*n-1) * (2*n+3)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd : mode j ∈ degreeLT ℝ (j+2) := mem_degreeLT.mpr
    ((mem_degreeLE.mp (mode_degreeLE j)).trans_lt (WithBot.coe_lt_coe.mpr (show j < j+2 by omega)))
  have ho := mode_orthogonal (j+2) hd
  have ho' := (coarsePair_comm _ _).trans ho
  simp only [primitive_adjacent, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    ho', ho, mode_mass]
  push_cast
  ring_nf
  field_simp
  ring

/-- The local polynomial pieces of the common physical primitive, in the two fine coordinates. -/
def primitiveHalves (n : ℕ) (α : ℝ) : Halves :=
  α • (restrict (primitive n) - (scale n / 2) • (primitive n, primitive n))

/-- Physical cross integral of the restricted primitive with its two local copies. -/
def primitiveCross (n : ℕ) : ℝ :=
  finePair (restrict (primitive n)) (primitive n, primitive n)

/-- Both half Jacobians appear in `primitiveCross`. Expanding in the physical metric isolates
the cross integral needed for the squared norm of the glued primitive. -/
theorem primitiveHalves_mass (n : ℕ) (α : ℝ) :
    finePair (primitiveHalves n α) (primitiveHalves n α) = α^2 *
      ((1 + scale n^2 / 4) * coarsePair (primitive n) (primitive n) - scale n * primitiveCross n) := by
  have hdiag : finePair (primitive n, primitive n) (primitive n, primitive n) = coarsePair (primitive n) (primitive n) := by
    rw [finePair_apply]
    ring
  have hsym := finePair_comm (primitive n, primitive n) (restrict (primitive n))
  simp only [primitiveHalves, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    restrict_isometry, hsym, hdiag, primitiveCross]
  ring

private def localDerivative : Halves →ₗ[ℝ] Halves := derivative.prodMap derivative

private theorem derivative_restrict (p : ℝ[X]) :
    localDerivative (restrict p) = (1/2 : ℝ) • restrict p.derivative := by
  apply Prod.ext
  · change (lowerHalf p).derivative = (1/2 : ℝ) • lowerHalf p.derivative
    simp only [lowerHalf, derivative_comp, derivative_C_mul_X, smul_eq_C_mul]
  · change (upperHalf p).derivative = (1/2 : ℝ) • upperHalf p.derivative
    simp only [upperHalf, derivative_comp, derivative_C_mul, derivative_add, derivative_X,
      derivative_one, add_zero, mul_one, smul_eq_C_mul]

private theorem local_derivative (n : ℕ) (α : ℝ) :
    localDerivative (primitiveHalves n α) = (1/2 : ℝ) • defect n α := by
  have hd : localDerivative (primitive n, primitive n) = diagonalMode n := Prod.ext
    (primitive_derivative n) (primitive_derivative n)
  simp only [primitiveHalves, map_smul, map_sub, hd, derivative_restrict, primitive_derivative, defect]
  module

/-- The normal `∂ᵧ` is twice the derivative in each increasing local coordinate. -/
theorem primitiveHalves_physical_derivative (n : ℕ) (α : ℝ) :
    (2 : ℝ) • ((primitiveHalves n α).1.derivative, (primitiveHalves n α).2.derivative) = defect n α := by
  change (2 : ℝ) • localDerivative (primitiveHalves n α) = _
  rw [local_derivative, smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul]

private theorem degree_of_derivative {n : ℕ} {p : ℝ[X]} (h : p.derivative ∈ degreeLT ℝ n) :
    p ∈ degreeLE ℝ n := by
  apply mem_degreeLE.mpr
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro m hm
  have hm' : n < m := WithBot.coe_lt_coe.mp hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hc := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp h) j (by omega)
  rw [coeff_derivative] at hc
  exact (mul_eq_zero.mp hc).resolve_right (by positivity)

/-- Cancellation of the apparent degree `n+1` on both actual primitive pieces. -/
theorem primitiveHalves_degree (n : ℕ) (α : ℝ) :
    (primitiveHalves n α).1 ∈ degreeLE ℝ n ∧ (primitiveHalves n α).2 ∈ degreeLE ℝ n := by
  have hl := congrArg Prod.fst (local_derivative n α)
  have hu := congrArg Prod.snd (local_derivative n α)
  change (primitiveHalves n α).1.derivative = (1/2 : ℝ) • (defect n α).1 at hl
  change (primitiveHalves n α).2.derivative = (1/2 : ℝ) • (defect n α).2 at hu
  exact ⟨degree_of_derivative (hl ▸ (degreeLT ℝ n).smul_mem _ (defect_local_degree n α).1),
    degree_of_derivative (hu ▸ (degreeLT ℝ n).smul_mem _ (defect_local_degree n α).2)⟩

/-- The primitive vanishes at the exterior endpoints and takes the same prescribed value on
both sides of the hanging midpoint, which need not vanish. -/
theorem primitiveHalves_endpoints {n : ℕ} (hn : 0 < n) (α : ℝ) :
    (primitiveHalves n α).1.eval 0 = 0 ∧
    (primitiveHalves n α).1.eval 1 = α * (primitive n).eval (1/2) ∧
    (primitiveHalves n α).2.eval 0 = α * (primitive n).eval (1/2) ∧
    (primitiveHalves n α).2.eval 1 = 0 := by
  obtain ⟨hl, hu⟩ := primitive_endpoints hn
  norm_num [primitiveHalves, restrict, lowerHalf, upperHalf, eval_smul, hl, hu]

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.DegreeEdgeTraceRepair
