import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.Polynomial.Derivative

/-! # Simple rational equations for dependent coordinates

Over a maximal independent subfamily, each omitted coordinate satisfies
a polynomial with a nonvanishing derivative in that coordinate. Work
over the polynomial ring on the subfamily so that the test equations
range over a countable set, independently of the sample.
-/

namespace Max.Hypotheses.PolyMax.Parametric.Relation

open Set Polynomial

set_option autoImplicit false
noncomputable section

variable {ι : Type} {s : Set ι}

abbrev Equation (s : Set ι) := Polynomial (MvPolynomial s ℚ)

def specialize (p : Equation s) (x : ι → ℝ) : Polynomial ℝ :=
  p.map (MvPolynomial.aeval (fun i : s => x i.val)).toRingHom

private theorem simple (p : Equation s) (x : ι → ℝ) (a : ℝ)
    (nz : specialize p x ≠ 0) (root : (specialize p x).eval a = 0) :
    ∃ q : Equation s, (specialize q x).eval a = 0 ∧
      (derivative (specialize q x)).eval a ≠ 0 := by
  by_cases h : (derivative (specialize p x)).eval a = 0
  · have dc : derivative (specialize p x) ≠ 0 := by
      intro zero
      have eq := eq_C_of_derivative_eq_zero zero
      rw [eq,eval_C] at root
      exact nz (eq.trans (by rw [root,map_zero]))
    have d : (specialize p x).natDegree ≠ 0 := by
      intro degree
      exact dc (by rw [eq_C_of_natDegree_eq_zero degree,derivative_C])
    have eq : specialize (derivative p) x = derivative (specialize p x) :=
      by rw [specialize,specialize,derivative_map]
    exact simple (derivative p) x a (eq.symm ▸ dc) (by rw [eq,h])
  exact ⟨p,root,h⟩
termination_by (specialize p x).natDegree
decreasing_by rw [eq]; exact natDegree_derivative_lt d

private theorem relation {x : ι → ℝ} (hx : AlgebraicIndepOn ℚ x s)
    {i : ι} (hi : i ∉ s) (fail : ¬ AlgebraicIndepOn ℚ x (insert i s)) :
    ∃ q : Equation s, (specialize q x).eval (x i) = 0 ∧
      (derivative (specialize q x)).eval (x i) ≠ 0 := by
  let f (k : s) := x k.val
  have ind : AlgebraicIndependent ℚ f := hx
  have dep : IsAlgebraic (Algebra.adjoin ℚ (x '' s)) (x i) := by
    by_contra! tr
    exact fail ((AlgebraicIndepOn.insert_iff hi).mpr ⟨hx,tr⟩)
  rw [show x '' s = range f from (range_restrict x s).symm] at dep
  obtain ⟨p,nz,root⟩ := dep
  have eq : specialize (p.map ind.repr.toRingHom) x =
      p.map (algebraMap (Algebra.adjoin ℚ (range f)) ℝ) := by
    rw [specialize,map_map]
    congr 1
    exact RingHom.ext fun t => ind.aeval_repr t
  apply simple (p.map ind.repr.toRingHom) x (x i)
  · rw [eq]
    exact (Polynomial.map_ne_zero_iff (fun _ _ h => Subtype.ext h)).mpr nz
  rw [eq,← eval₂_eq_eval_map,← aeval_def]
  exact root

/-- Pick a single independent coordinate set and one regular equation
over it for every omitted coordinate. -/
theorem basis [Finite ι] (x : ι → ℝ) :
    ∃ s : Set ι, AlgebraicIndepOn ℚ x s ∧ ∀ i ∉ s, ∃ q : Equation s,
      (specialize q x).eval (x i) = 0 ∧ (derivative (specialize q x)).eval (x i) ≠ 0 := by
  let U := {s : Set ι | AlgebraicIndepOn ℚ x s}
  have start : U.Nonempty := ⟨∅,algebraicIndependent_empty_type⟩
  obtain ⟨s,hs,maximal⟩ := (Set.toFinite U).exists_maximalFor id U start
  refine ⟨s,hs,fun i hi => relation hs hi fun h => ?_⟩
  exact hi ((maximal h (subset_insert i s)) (mem_insert i s))

end
end Max.Hypotheses.PolyMax.Parametric.Relation
