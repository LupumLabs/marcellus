import Navier.Semantics.FreeSurfacePrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Polynomial representatives in the original unit-interval L2 carrier. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePrimitive

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def monomial (n : ℕ) : L2 :=
  (continuous_memLp (continuous_id.pow n)).toLp (fun r : ℝ => r ^ n)

theorem monomial_coe (n : ℕ) :
    monomial n =ᵐ[unitMeasure] (fun r : ℝ => r ^ n) :=
  (continuous_memLp (continuous_id.pow n)).coeFn_toLp

theorem monomial_zero : monomial 0 = one := by
  apply Lp.ext
  filter_upwards [monomial_coe 0, one_coe] with r hr ho
  simp only [hr, ho, pow_zero]

@[simp] theorem primitive_zero_class (r : ℝ) : primitive (0 : L2) r = 0 := by
  simpa only [zero_smul, zero_mul] using primitive_smul 0 one r

theorem primitive_monomial (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    primitive (monomial n) r = r ^ (n + 1) / (n + 1 : ℝ) := by
  rw [primitive_eq_prefix _ hr]
  calc
    _ = ∫ s in Icc (0 : ℝ) r, s ^ n ∂unitMeasure :=
      integral_congr_ae (ae_restrict_of_ae (monomial_coe n))
    _ = ∫ s in (0 : ℝ)..r, s ^ n := by
      rw [unitMeasure, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc le_rfl hr.2), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hr.1]
    _ = r ^ (n + 1) / (n + 1 : ℝ) := by
      rw [_root_.integral_pow]
      simp

@[simp] theorem K_monomial (n : ℕ) :
    K (monomial n) = (1 / (n + 1 : ℝ)) • monomial (n + 1) := by
  apply Lp.ext
  filter_upwards [K_coe (monomial n),
    Lp.coeFn_smul (1 / (n + 1 : ℝ)) (monomial (n + 1)),
    monomial_coe (n + 1), ae_restrict_mem measurableSet_Icc] with r hk hs hm hr
  rw [hk, hs]
  simp only [Pi.smul_apply, smul_eq_mul, hm, primitive_monomial n hr]
  ring

@[simp] theorem trace_monomial (n : ℕ) :
    trace (monomial n) = 1 / (n + 1 : ℝ) := by
  rw [trace_primitive, primitive_monomial n (by norm_num)]
  simp

@[simp] theorem inner_monomial (m n : ℕ) :
    inner ℝ (monomial m) (monomial n) = 1 / (m + n + 1 : ℝ) := by
  rw [monomial, monomial, inner_toLp, unitIntegral_eq_interval]
  simp_rw [← pow_add]
  rw [_root_.integral_pow]
  simp [Nat.cast_add]

end
end Navier.Semantics.FreeSurfaceSurfaceActiveModeBridgePolynomial
