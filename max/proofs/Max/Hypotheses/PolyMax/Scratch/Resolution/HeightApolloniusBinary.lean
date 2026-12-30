import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.StdBasis

/-! # Binary supports of products of squared distances

Multiplication of two square classes takes the symmetric difference
of their supports. We isolate the finite-dimensional combinatorics
here. A spanning family in n labels can always be reduced to at most
n original words before any algebraic representatives are multiplied.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinary

open Finset Module Submodule
open scoped Classical symmDiff

set_option autoImplicit false
noncomputable section

abbrev Bits (n : ℕ) := Fin n → ZMod 2

variable {n : ℕ}

def mark (S : Finset (Fin n)) : Bits n := fun i => if i ∈ S then 1 else 0

def support (w : Bits n) : Finset (Fin n) := univ.filter fun i => w i ≠ 0

theorem binary (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

theorem cancel (w : Bits n) : w + w = 0 := by ext i; exact CharTwo.add_self_eq_zero (w i)

theorem read (S : Finset (Fin n)) : support (mark S) = S := by
  ext i
  simp [support,mark]

theorem recover (w : Bits n) : mark (support w) = w := by
  ext i
  rcases binary (w i) with e|e <;> simp [support,mark,e]

theorem add (v w : Bits n) : support (v + w) = support v ∆ support w := by
  ext i
  rcases binary (v i) with a|a <;> rcases binary (w i) with b|b <;>
    simp [support,mem_symmDiff,a,b,CharTwo.add_self_eq_zero]

theorem axis (i : Fin n) : mark {i} = Pi.basisFun (ZMod 2) (Fin n) i := by
  rw [Pi.basisFun_apply]
  ext j
  simp [mark,Pi.single_apply]

theorem total (S : Finset (Fin n)) : ∑ i ∈ S, mark {i} = mark S := by
  ext j
  simp only [sum_apply,mark,mem_singleton]
  rw [sum_ite_eq]

theorem represent {V ι : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype ι]
    {v : ι → V} {x : V} (h : x ∈ span (ZMod 2) (Set.range v)) :
    ∃ T : Finset ι, ∑ i ∈ T, v i = x := by
  obtain ⟨a,eq⟩ := (mem_span_range_iff_exists_fun _).mp h
  refine ⟨univ.filter fun i => a i ≠ 0,?_⟩
  rw [sum_filter,← eq]
  apply sum_congr rfl
  intro i _
  rcases binary (a i) with e|e <;> simp [e]

theorem generators (A : Set (Bits n)) :
    ∃ B : Finset (Bits n), B.card ≤ n ∧ (∀ w ∈ B, w ∈ A) ∧
      ∀ w ∈ span (ZMod 2) A, ∃ T ⊆ B, ∑ v ∈ T, v = w := by
  obtain ⟨V,sub,eq,ind⟩ := exists_linearIndependent (ZMod 2) A
  let f : V → Bits n := Subtype.val
  have sz : Fintype.card V ≤ n := by
    simpa only [Bits,finrank_pi,Fintype.card_fin] using ind.fintype_card_le_finrank
  refine ⟨univ.image f,card_image_le.trans (card_univ.trans_le sz),?_,?_⟩
  · rintro _ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact sub i.property
  intro w hw
  have hv : w ∈ span (ZMod 2) (Set.range f) := by
    simpa only [f,Subtype.range_coe,eq] using hw
  obtain ⟨T,hT⟩ := represent hv
  refine ⟨T.image f,image_mono f (subset_univ T),?_⟩
  rwa [sum_image Subtype.val_injective.injOn]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinary
