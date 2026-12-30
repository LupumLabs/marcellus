import Max.Hypotheses.PolyMax.Bidegree.Interpolation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.Complex.Basic

/-! # Finite real samples for complex evaluations

Every polynomial in a fixed bidegree box is determined by its values
on a finite real grid. Store a complex evaluation as weights on that
grid. This keeps the real bidegree filtration intact. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Module

variable {α β : Type} {h : Degree}

/-- Coefficients against the nodes are unique, and include evaluation
at every real point. -/
structure Grid (α β : Type) (h : Degree) where
  I : Type
  [finite : Fintype I]
  node : I → Point α β
  basis : Basis I ℝ (Dual ℝ (level α β h))
  apply : ∀ i f, basis i f = f.val (node i)

attribute [instance] Grid.finite

namespace Grid

private def point (x : Point α β) : Dual ℝ (level α β h) where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_grid (α β : Type) [Finite α] [Finite β] (h : Degree) :
    Nonempty (Grid α β h) := by
  classical
  let E := level α β h
  let ev : Point α β → Dual ℝ E := point
  have top : Submodule.span ℝ (range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f ne
    by_contra! bad
    exact ne (Subtype.ext (funext fun x => bad _ (mem_range_self x)))
  obtain ⟨ι,x,_,span,li⟩ := exists_linearIndependent' ℝ ev
  letI := li.finite
  letI := Fintype.ofFinite ι
  exact ⟨⟨ι,x,Basis.mk li (span.trans top).ge,fun i f => by
    rw [Basis.mk_apply]; rfl⟩⟩

variable (G : Grid α β h)

abbrev Weight := G.I → ℂ

/-- The formula extends linearly to arbitrary functions. Its
multiplicative interpretation will be confined to the degree box. -/
def test (a : G.Weight) : Form α β →ₗ[ℝ] ℂ where
  toFun f := ∑ i, a i * f (G.node i)
  map_add' f g := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Complex.ofReal_mul,
      Complex.real_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

def atom (x : Point α β) : G.Weight :=
  fun i => G.basis.repr (point x) i

theorem test_atom (x : Point α β) {f : Form α β} (hf : f ∈ level α β h) :
    G.test (G.atom x) f = f x := by
  have eq := DFunLike.congr_fun (G.basis.sum_repr (point x)) (⟨f,hf⟩ : level α β h)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,G.apply] at eq
  change (∑ i, _ * f (G.node i)) = f x at eq
  simpa [test,atom] using congrArg Complex.ofReal eq

theorem ext [Finite α] [Finite β] {a b : G.Weight} (same : ∀ f ∈ level α β h, G.test a f = G.test b f) :
    a = b := by
  classical
  funext i
  let f := (evalEquiv ℝ (level α β h)).symm (G.basis.coord i)
  have id (j) : f.val (G.node j) = if j = i then 1 else 0 := by
    rw [← G.apply]
    simp [f,Finsupp.single_apply,eq_comm]
  simpa [test,id,apply_ite Complex.ofReal] using same f.val f.property

theorem test_conj (a : G.Weight) (f : Form α β) :
    G.test (fun i => conj (a i)) f = conj (G.test a f) := by
  simp [test]

end Grid

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
