import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Legendre
import Mathlib.Algebra.Polynomial.Sequence

/-! Primitive differences for the shifted Legendre system on the original unit interval. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery

open Polynomial PhysicalRTk
open Navier.Semantics.FreeSurfacePolynomial (moment moment_add)
open Navier.Semantics.FreeSurfacePolynomialDenotation (moment_smul moment_sub)

noncomputable section

@[simp] theorem legendre_at_zero (n : ℕ) : (legendre n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, legendre, coeff_map, coeff_shiftedLegendre]
  simp

@[simp] theorem legendre_at_one (n : ℕ) : (legendre n).eval 1 = (-1 : ℚ) ^ n := by
  have h := shiftedLegendre_eval_symm n (1 : ℚ)
  have hh (x : ℚ) : aeval x (shiftedLegendre n) = (legendre n).eval x := by
    rw [aeval_def, legendre, eval_map]
    rfl
  simpa only [hh, sub_self, legendre_at_zero, mul_one] using h

private def seq : Polynomial.Sequence ℚ where
  elems' := legendre
  degree_eq' i := by
    rw [degree_eq_natDegree (fun h => by simpa [h] using legendre_at_zero i), natDegree_legendre]

private def basis := seq.basis (fun i => isUnit_iff_ne_zero.mpr
  (leadingCoeff_ne_zero.mpr (seq.ne_zero i)))

private theorem basis_apply (i : ℕ) : basis i = legendre i := by
  simp [basis, seq]

private def test (j : ℕ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun p := moment (p * legendre j)
  map_add' p q := by rw [add_mul, moment_add]
  map_smul' c p := by simp only [smul_mul_assoc, moment_smul, smul_eq_mul, RingHom.id_apply]

private theorem gram (i j : ℕ) : moment (legendre i * legendre j) =
    if i = j then 1 / (2 * (j : ℚ) + 1) else 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, mul_comm, shiftedLegendre_orthogonal j _ (by simpa using h)]
  · simp [shiftedLegendre_norm]
  · rw [if_neg h.ne', shiftedLegendre_orthogonal i _ (by simpa using h)]

private theorem test_ext {p q : ℚ[X]}
    (h : ∀ j, moment (p * legendre j) = moment (q * legendre j)) : p = q := by
  apply basis.ext_elem_iff.mpr
  intro j
  have hm : test j = (1 / (2 * (j : ℚ) + 1)) • basis.coord j := by
    apply basis.ext
    intro i
    change moment (basis i * legendre j) = _
    rw [basis_apply, gram, ← basis_apply i]
    by_cases hi : i = j
    · simp [hi, Module.Basis.coord_apply]
    · simp [hi, Ne.symm hi, Module.Basis.coord_apply]
  have hp : test j p = test j q := h j
  rw [hm] at hp
  exact mul_left_cancel₀ (by positivity : (1 / (2 * (j : ℚ) + 1)) ≠ 0) hp

private theorem deriv_pair (i j : ℕ) : moment ((legendre i).derivative * legendre j) =
    if j < i then (-1 : ℚ) ^ i * (-1) ^ j - 1 else 0 := by
  split_ifs with hj
  · rw [moment_derivative_mul, legendre_at_zero, legendre_at_zero, legendre_at_one,
      legendre_at_one, shiftedLegendre_orthogonal i _]
    · ring
    · have hd := natDegree_derivative_le (legendre j)
      rw [natDegree_legendre] at hd
      omega
  · by_cases hi : i = 0
    · subst i
      have hz : legendre 0 = 1 := by simp [legendre, shiftedLegendre]
      simp [hz, moment]
    · rw [mul_comm, shiftedLegendre_orthogonal j _]
      have hd := natDegree_derivative_le (legendre i)
      rw [natDegree_legendre] at hd
      omega

/-- Reflecting the ghost mode with a minus sign gives the correct nonzero trace at zero. -/
def previous : ℕ → ℚ[X]
  | 0 => -legendre 0
  | j + 1 => legendre j

/-- A normalized integrated mode, vanishing at the remote endpoint. -/
def primitiveMode (j : ℕ) : ℚ[X] :=
  (1 / 2 : ℚ) • (previous j - legendre (j + 1))

theorem primitiveMode_derivative (j : ℕ) :
    (primitiveMode j).derivative = (2 * (j : ℚ) + 1) • legendre j := by
  cases j with
  | zero =>
    norm_num [primitiveMode, previous, legendre, shiftedLegendre, Finset.sum_range_succ,
      Nat.choose, derivative_smul, smul_eq_C_mul]
    rw [← C_ofNat 2, ← C_mul]
    norm_num
  | succ i =>
    apply test_ext
    intro j
    simp only [primitiveMode, previous, derivative_smul, derivative_sub, smul_mul_assoc,
      sub_mul, moment_smul, moment_sub, deriv_pair, gram]
    have hsq : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, show j < i + 1 + 1 by omega, show i + 1 ≠ j by omega, pow_succ]
    · simp [pow_succ, hsq]
    · by_cases he : j = i + 1
      · subst j
        simp [pow_succ, hsq, Nat.cast_succ]
        field_simp
        norm_num
      · simp [show ¬ j < i by omega, show ¬ j < i + 1 + 1 by omega,
          show i + 1 ≠ j by omega]

end
end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.EndpointRecovery
