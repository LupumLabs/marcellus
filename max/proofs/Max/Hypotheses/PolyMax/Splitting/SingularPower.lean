import Max.Hypotheses.PolyMax.Splitting.Section
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Homogeneous planar fields with symmetric trace-free derivative

After conjugation the derivative is complex linear. Euler's identity then
makes the quotient by the corresponding complex power constant.
-/

namespace Max.Hypotheses.PolyMax.Singular

open Complex
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

private theorem one_inner (z : ℂ) : ⟪(1 : ℂ),z⟫ = z.re := by
  simp

private theorem i_inner (z : ℂ) : ⟪I,z⟫ = z.im := by
  simp

private theorem conjugate (T : ℂ →L[ℝ] ℂ)
    (symm : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (tr : LinearMap.trace ℝ ℂ T.toLinearMap = 0) (z : ℂ) :
    conj (T z) = z * conj (T 1) := by
  have h := symm I 1
  rw [real_inner_comm, one_inner, i_inner] at h
  rw [LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI,Fin.sum_univ_two] at tr
  simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearMap.coe_coe, one_inner, i_inner] at tr
  have hi : T I = -I * T 1 := by
    apply Complex.ext
    · simpa using h
    · simp; linarith
  have hz : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.real_smul]
  calc
    _ = conj (T (z.re • (1 : ℂ) + z.im • I)) := congrArg (fun w => conj (T w)) hz
    _ = (z.re • (1 : ℂ) + z.im • I) * conj (T 1) := by
      rw [map_add, map_smul, map_smul,hi]
      simp only [Complex.real_smul, map_add, map_mul, map_neg, conj_I, conj_ofReal]
      ring
    _ = _ := by rw [← hz]

theorem power {W : ℂ → ℂ} {T : ℂ → ℂ →L[ℝ] ℂ} {l : ℕ} (hl : 0 < l)
    (der : ∀ z, HasFDerivAt W (T z) z)
    (symm : ∀ z u v, ⟪T z u,v⟫ = ⟪u,T z v⟫)
    (tr : ∀ z, LinearMap.trace ℝ ℂ (T z).toLinearMap = 0)
    (euler : ∀ z, T z z = (l : ℝ) • W z) (z : ℂ) :
    conj (W z) = conj (W 1) * z ^ l := by
  have lin (w) := conjugate (T w) (symm w) (tr w)
  have hd (w) : HasDerivAt (fun u => conj (W u)) (conj (T w 1)) w := by
    apply hasDerivAt_iff_hasFDerivAt.mpr
    refine hasFDerivAt_of_restrictScalars ℝ (conjCLE.toContinuousLinearMap.hasFDerivAt.comp w
      (der w)) ?_
    apply ContinuousLinearMap.ext
    exact fun u => (lin w u).symm
  let g (w : ℂ) := conj (W w) / w ^ l
  have dg (w : ℂ) (hw : w ≠ 0) : HasDerivAt g 0 w := by
    have e := lin w w
    rw [euler, Complex.real_smul,map_mul,conj_ofReal,ofReal_natCast] at e
    have eq : conj (T w 1) * w ^ l - conj (W w) * (l * w ^ (l-1)) = 0 := by
      rw [show w ^ l = w ^ (l-1) * w by rw [← pow_succ,Nat.sub_add_cancel hl]]
      linear_combination -(w ^ (l-1)) * e
    simpa only [eq,zero_div] using! (hd w).div (hasDerivAt_pow l w) (pow_ne_zero l hw)
  by_cases hz : z = 0
  · subst z
    have h := euler 0
    rw [map_zero,eq_comm,smul_eq_zero] at h
    rw [h.resolve_left (by exact_mod_cast hl.ne'),map_zero,zero_pow hl.ne',mul_zero]
  have con := isConnected_compl_singleton_of_one_lt_rank (E := ℂ)
    (by simp [Complex.rank_real_complex]) 0
  have eq := isClosed_singleton.isOpen_compl.is_const_of_deriv_eq_zero con.isPreconnected
    (fun w hw => (dg w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (dg w hw).deriv) (x := z) (y := 1) hz one_ne_zero
  apply (div_eq_iff (pow_ne_zero l hz)).mp
  simpa only [g,one_pow,div_one] using eq

end
end Max.Hypotheses.PolyMax.Singular
