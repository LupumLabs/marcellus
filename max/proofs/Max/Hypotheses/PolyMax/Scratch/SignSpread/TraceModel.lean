import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The quadratic local algebra and its genuine trace pairing

Identify the quotient by Z²−t with the two-coordinate quadratic algebra.
The basis remains free at t=0. Its trace matrix, unlike its dimension,
changes type through the singular value. This calculation is local and
will only be used where a physical fiber has separately been identified.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceModel

open Polynomial QuadraticAlgebra

set_option autoImplicit false
noncomputable section


abbrev A (t : ℝ) := QuadraticAlgebra ℝ t 0

def relation (t : ℝ) : ℝ[X] := X^2 - C t

def toModel (t : ℝ) : AdjoinRoot (relation t) →ₐ[ℝ] A t :=
  AdjoinRoot.liftAlgHom (relation t) (Algebra.ofId ℝ (A t)) omega (by
    simp only [relation,eval₂_sub,eval₂_C,sq]
    apply sub_eq_zero.mpr
    ext <;> simp [Algebra.ofId])

def fromModel (t : ℝ) : A t →ₐ[ℝ] AdjoinRoot (relation t) :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root (relation t),by
    have h : AdjoinRoot.mk (relation t) (X^2 - C t) = 0 := AdjoinRoot.mk_self
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero,sq] at h
    rw [zero_smul,add_zero,← Algebra.algebraMap_eq_smul_one]
    exact h⟩

theorem root (t : ℝ) : toModel t (AdjoinRoot.root (relation t)) = omega := by
  simp [toModel]

theorem generator (t : ℝ) : fromModel t omega = AdjoinRoot.root (relation t) := by
  change (omega : A t).re • (1 : AdjoinRoot (relation t)) +
    (omega : A t).im • AdjoinRoot.root (relation t) = _
  simp

def quotient (t : ℝ) : AdjoinRoot (relation t) ≃ₐ[ℝ] A t :=
  AlgEquiv.ofAlgHom (toModel t) (fromModel t)
    (QuadraticAlgebra.algHom_ext (by rw [AlgHom.comp_apply,generator,root]; rfl))
    (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply,root,generator]; rfl))

theorem dimension (t : ℝ) : Module.finrank ℝ (AdjoinRoot (relation t)) = 2 :=
  (quotient t).toLinearEquiv.finrank_eq.trans (QuadraticAlgebra.finrank_eq_two t 0)

theorem first (t : ℝ) : basis t 0 0 = 1 := by
  apply (basis t 0).repr.injective
  ext i
  rw [Module.Basis.repr_self,basis_repr_apply]
  fin_cases i <;> simp

theorem second (t : ℝ) : basis t 0 1 = omega := by
  apply (basis t 0).repr.injective
  ext i
  rw [Module.Basis.repr_self,basis_repr_apply]
  fin_cases i <;> simp

theorem trace {t : ℝ} (x : A t) : Algebra.trace ℝ (A t) x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (basis t 0),Matrix.trace,Fin.sum_univ_two]
  simp [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,first,second,basis_repr_apply,
    two_mul]

theorem matrix (t : ℝ) :
    Algebra.traceMatrix ℝ (basis t 0) = !![2,0;0,2*t] := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,trace]
  fin_cases i <;> fin_cases j <;> simp [first,second,omega_mul_omega_eq_mk]

theorem nonreduced : (omega : A 0) ≠ 0 ∧ (omega : A 0)^2 = 0 := by
  constructor
  · intro h
    have := congrArg QuadraticAlgebra.im h
    simp at this
  rw [sq,omega_mul_omega_eq_mk]
  rfl

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceModel
