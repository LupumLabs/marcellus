import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Traces on the tangent plane

Compress a symmetric trace-free map to a plane in three dimensions.
Represent the planar operator as an ambient endomorphism killing the
normal. Its second elementary symmetric function is the planar determinant.
-/

namespace Max.Hypotheses.PolyMax.Energy.Curvature

open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

abbrev End := Module.End ℝ Space
abbrev tr := LinearMap.trace ℝ Space

/-- Orthogonal projection when v is a unit normal. -/
def tangent (v : Space) : End := 1 - (innerₗ Space v).smulRight v

/-- Tangent compression extended by zero on the normal. -/
def compress (v : Space) (A : End) : End := tangent v * A * tangent v

/-- The second elementary symmetric function of an endomorphism. -/
def second (A : End) : ℝ := (tr A ^ 2 - tr (A ^ 2)) / 2

/-- The trace-free part in two dimensions, extended by zero on the normal. -/
def deviator (v : Space) (B : End) : End := B - (tr B / 2) • tangent v

/-- Squared Frobenius norm. -/
def energy (B : End) : ℝ := ∑ i, ‖B (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2

variable {v : Space} {A : End}

theorem tangent_apply (v w : Space) : tangent v w = w - ⟪v, w⟫ • v := rfl

theorem tangent_self (hv : ‖v‖ = 1) : tangent v v = 0 := by
  simp [tangent_apply, hv]

theorem tangent_eq {w : Space} (h : ⟪v, w⟫ = 0) : tangent v w = w := by
  simp [tangent_apply, h]

theorem tangent_symm (v : Space) : (tangent v).IsSymmetric := by
  intro x y
  simp only [tangent_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x v]
  ring

theorem tangent_range (hv : ‖v‖ = 1) (w : Space) : ⟪v, tangent v w⟫ = 0 := by
  rw [← tangent_symm, tangent_self hv, inner_zero_left]

theorem tangent_idem (hv : ‖v‖ = 1) : tangent v * tangent v = tangent v :=
  LinearMap.ext fun w => tangent_eq (tangent_range hv w)

theorem compress_symm (v : Space) (symm : A.IsSymmetric) : (compress v A).IsSymmetric := by
  intro x y
  simp only [compress, Module.End.mul_apply]
  rw [tangent_symm, symm, tangent_symm]

theorem compress_self (hv : ‖v‖ = 1) (A : End) : compress v A v = 0 := by
  simp [compress, tangent_self hv]

theorem trace_right (v : Space) (A : End) : tr (A * tangent v) = tr A - ⟪v, A v⟫ := by
  have eq : A * tangent v = A - (innerₗ Space v).smulRight (A v) := by
    apply LinearMap.ext
    intro w
    simp [tangent_apply]
  rw [eq, map_sub, LinearMap.trace_smulRight]
  rfl

theorem trace_tangent (hv : ‖v‖ = 1) : tr (tangent v) = 2 := by
  have h := trace_right v 1
  rw [one_mul, LinearMap.trace_one, finrank_euclideanSpace_fin, Module.End.one_apply,
    real_inner_self_eq_norm_sq, hv] at h
  norm_num at h
  exact h

theorem trace_compress (hv : ‖v‖ = 1) (A : End) :
    tr (compress v A) = tr A - ⟪v, A v⟫ := by
  rw [compress, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, tangent_idem hv, trace_right]

theorem trace_compress_sq (hv : ‖v‖ = 1) (symm : A.IsSymmetric) :
    tr (compress v A ^ 2) = tr (A ^ 2) - 2 * ‖A v‖ ^ 2 + ⟪v, A v⟫ ^ 2 := by
  have cy : tr (A * (tangent v * A)) = tr (A ^ 2 * tangent v) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, sq]
  have e : compress v A ^ 2 = compress v (A * (tangent v * A)) := by
    unfold compress
    simp only [sq, mul_assoc]
    rw [← mul_assoc (tangent v) (tangent v), tangent_idem hv]
  rw [e, trace_compress hv, cy, trace_right, sq, Module.End.mul_apply, ← symm,
    real_inner_self_eq_norm_sq]
  simp only [Module.End.mul_apply, ← symm v, tangent_apply, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem second_compress (hv : ‖v‖ = 1) (symm : A.IsSymmetric) (zero : tr A = 0) :
    2 * second (compress v A) = 2 * ‖A v‖ ^ 2 - tr (A ^ 2) := by
  rw [second, trace_compress hv, trace_compress_sq hv symm, zero]
  ring

/-- In any orthonormal frame ending in a kernel vector, the second
elementary symmetric function is exactly the tangent block determinant. -/
theorem second_eq_det (e : OrthonormalBasis (Fin 3) ℝ Space) (h : A (e 2) = 0) :
    second A = ⟪e 0, A (e 0)⟫ * ⟪e 1, A (e 1)⟫ - ⟪e 0, A (e 1)⟫ * ⟪e 1, A (e 0)⟫ := by
  have twice (i : Fin 3) : A (A (e i)) =
      ⟪e 0, A (e i)⟫ • A (e 0) + ⟪e 1, A (e i)⟫ • A (e 1) := by
    have eq := congrArg A (e.sum_repr (A (e i)))
    simpa [Fin.sum_univ_three, OrthonormalBasis.repr_apply_apply, h] using eq.symm
  rw [second, LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e,
    Fin.sum_univ_three, Fin.sum_univ_three, sq A]
  simp only [Module.End.mul_apply, h, map_zero, inner_zero_right, twice,
    inner_add_right, real_inner_smul_right]
  ring

theorem energy_eq (symm : A.IsSymmetric) : energy A = tr (A ^ 2) := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ), sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, ← symm, real_inner_self_eq_norm_sq]

theorem energy_nonneg (A : End) : 0 ≤ energy A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tangent_sq (hv : ‖v‖ = 1) (w : Space) :
    ‖tangent v w‖ ^ 2 = ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2 := by
  rw [tangent_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm w v,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem energy_deviator (hv : ‖v‖ = 1) (symm : A.IsSymmetric) :
    energy (deviator v (compress v A)) =
      tr (compress v A ^ 2) - tr (compress v A) ^ 2 / 2 := by
  let B := compress v A
  have left : tangent v * B = B := by
    simp only [B, compress, ← mul_assoc, tangent_idem hv]
  have right : B * tangent v = B := by
    simp only [B, compress, mul_assoc, tangent_idem hv]
  have sym : (deviator v B).IsSymmetric :=
    (compress_symm v symm).sub ((tangent_symm v).smul (by simp))
  change energy (deviator v B) = tr (B ^ 2) - tr B ^ 2 / 2
  rw [energy_eq sym, deviator, sq, sq B]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, left, right, tangent_idem hv,
    map_sub, map_smul, trace_tangent hv, smul_eq_mul]
  ring

theorem defect (hv : ‖v‖ = 1) (symm : A.IsSymmetric) (zero : tr A = 0) :
    ‖A v‖ ^ 2 / 2 - 2 * second (compress v A) =
      energy (deviator v (compress v A)) + ‖tangent v (A v)‖ ^ 2 / 2 := by
  rw [energy_deviator hv symm, tangent_sq hv, second, trace_compress hv, zero]
  ring

end
end Max.Hypotheses.PolyMax.Energy.Curvature
