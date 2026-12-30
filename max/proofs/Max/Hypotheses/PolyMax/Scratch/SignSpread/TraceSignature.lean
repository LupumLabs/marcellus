import Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceModel
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inertia of the quotient trace form counts its different real roots

The positive and negative indices are the actual maximal dimensions of
definite subspaces. Subtraction is expressed additively. The formula
also holds on the nonreduced central fiber, counted without multiplicity.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceSignature

open TraceModel Set QuadraticMap QuadraticForm

set_option autoImplicit false
noncomputable section


def form (t : ℝ) : QuadraticForm ℝ (AdjoinRoot (relation t)) :=
  (Algebra.traceForm ℝ (AdjoinRoot (relation t))).toQuadraticMap

def weights (t : ℝ) : Fin 2 → ℝ := ![2,2*t]

theorem diagonal (t : ℝ) : Equivalent (form t) (weightedSumSquares ℝ (weights t)) := by
  refine ⟨⟨(quotient t).toLinearEquiv.trans (QuadraticAlgebra.linearEquivTuple t 0),?_⟩⟩
  intro x
  change weightedSumSquares ℝ (weights t)
    (QuadraticAlgebra.linearEquivTuple t 0 (quotient t x)) = _
  rw [form,LinearMap.BilinMap.toQuadraticMap_apply,Algebra.traceForm_apply,
    ← Algebra.trace_eq_of_algEquiv (quotient t),map_mul,TraceModel.trace]
  simp [weights,weightedSumSquares_apply,Fin.sum_univ_two]
  ring

theorem inertia (t : ℝ) :
    sigPos (form t) = (if 0 < t then 2 else 1) ∧
    sigNeg (form t) = (if t < 0 then 1 else 0) := by
  rw [sigPos_of_equiv_weightedSumSquares (diagonal t),
    sigNeg_of_equiv_weightedSumSquares (diagonal t)]
  constructor
  · split_ifs with h
    · have e : {i | 0 < weights t i} = ({0,1} : Set (Fin 2)) := by
        ext i
        fin_cases i <;> norm_num [weights,h]
      exact e ▸ ncard_pair (by decide : (0 : Fin 2) ≠ 1)
    have e : {i | 0 < weights t i} = ({0} : Set (Fin 2)) := by
      ext i
      fin_cases i <;> norm_num [weights,h]
    rw [e,ncard_singleton]
  split_ifs with h
  · have e : {i | weights t i < 0} = ({1} : Set (Fin 2)) := by
      ext i
      fin_cases i <;> norm_num [weights,h]
      linarith
    rw [e,ncard_singleton]
  have e : {i | weights t i < 0} = (∅ : Set (Fin 2)) := by
    ext i
    fin_cases i <;> norm_num [weights,h]
    linarith
  rw [e,ncard_empty]

def realRoots (t : ℝ) := {x : ℝ | x^2 = t}

theorem roots (t : ℝ) :
    (realRoots t).encard = if 0 < t then 2 else if t < 0 then 0 else 1 := by
  rcases lt_trichotomy 0 t with h|h|h
  · have e : realRoots t = {Real.sqrt t,-Real.sqrt t} := by
      ext x
      simp only [realRoots,mem_setOf_eq,mem_insert_iff,mem_singleton_iff,
        ← sq_eq_sq_iff_eq_or_eq_neg,Real.sq_sqrt h.le]
    rw [e,encard_pair (by linarith [Real.sqrt_pos.mpr h]),if_pos h]
  · subst t
    simp [realRoots]
  have e : realRoots t = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (sq_nonneg x).not_gt (lt_of_eq_of_lt hx h)
  rw [if_neg h.not_gt,if_pos h,e,encard_empty]

theorem counts (t : ℝ) :
    (realRoots t).encard + sigNeg (form t) = sigPos (form t) := by
  rw [roots,(inertia t).1,(inertia t).2]
  rcases lt_trichotomy 0 t with h|h|h
  · simp [h,h.not_gt]
  · simp [← h]
  simp [h,h.not_gt]

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TraceSignature
