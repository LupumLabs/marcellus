import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Joint
import Max.Hypotheses.PolyMax.ComplexDegree.Generic.Chevalley
import Max.Hypotheses.PolyMax.ComplexRoots.Projection

/-! # Projection of singular roots and distinct root families -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Joint

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : Vec ι → Vec κ → Vec κ}

theorem singular (h : Joint F) :
    Stable (fun a => ∃ z, F a z = 0 ∧ ¬ Simple (F a) z) := by
  let row (i : Option κ) (z : Vec (ι ⊕ κ)) :=
    i.elim (det F (z ∘ Sum.inl) (z ∘ Sum.inr)) (F (z ∘ Sum.inl) (z ∘ Sum.inr))
  have pol : ∀ i, CPoly (row i) := by
    rintro (_|i)
    · exact h.determinant
    · exact h i
  apply (Stable.projection Sum.inl pol).congr
  intro a
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z ∘ Sum.inr,funext fun i => hz (some i),fun hs => ?_⟩
    exact ((jacobian_ne (F := fun _ => F (z ∘ Sum.inl)) 0 _).mpr hs.regular) (hz none)
  rintro ⟨z,hz,bad⟩
  refine ⟨Sum.elim a z,?_,rfl⟩
  rintro (_|i)
  · change jacobian (fun _ => F a) 0 z = 0
    by_contra ne
    exact bad ⟨hz,(jacobian_ne _ _).mp ne⟩
  · exact congrFun hz i

/-- A separate linear witness for each pair records inequality of
the two points by a polynomial equation. -/
theorem many (h : Joint F) (m : ℕ) : Stable (fun a =>
    ∃ x : Fin m → Vec κ, Function.Injective x ∧ ∀ i, F a (x i) = 0) := by
  classical
  let J := Fin m
  let E := ι ⊕ (J × κ) ⊕ (Pairs J × κ)
  let x (z : Vec E) (j : J) (i : κ) := z (.inr (.inl (j,i)))
  let w (z : Vec E) (r : Pairs J) (i : κ) := z (.inr (.inr (r,i)))
  let equations : (J × κ) ⊕ Pairs J → Vec E → ℂ :=
    Sum.elim (fun ji z => F (z ∘ Sum.inl) (x z ji.1) ji.2)
      (fun r z => (∑ i, w z r i * (x z r.val.1 i - x z r.val.2 i)) - 1)
  have poly (k) : CPoly (equations k) := by
    cases k with
    | inl ji =>
      exact h.substitute (a := fun z : Vec E => z ∘ Sum.inl) (x := fun z => x z ji.1)
        (fun _ => CPoly.coord _) (fun _ => CPoly.coord _) ji.2
    | inr r =>
      exact (CPoly.sum _ (fun i _ => (CPoly.coord _).mul
        ((CPoly.coord _).sub (CPoly.coord _)))).sub (CPoly.const 1)
  apply (Stable.projection Sum.inl poly).congr
  intro a
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨x z,?_,fun j => funext fun i => hz (.inl (j,i))⟩
    intro j k eq
    by_contra ne
    have e := hz (.inr ⟨(j,k),ne⟩)
    change (∑ i, w z ⟨(j,k),ne⟩ i * (x z j i - x z k i)) - 1 = 0 at e
    simp [eq] at e
  rintro ⟨y,inj,root⟩
  obtain ⟨c,sep⟩ := separates_of_injective inj
  let g (r : Pairs J) (i : κ) := if i = c r then (y r.val.1 i - y r.val.2 i)⁻¹ else 0
  let z : Vec E := Sum.elim a (Sum.elim (fun ji => y ji.1 ji.2) (fun ri => g ri.1 ri.2))
  refine ⟨z,?_,rfl⟩
  rintro (⟨j,i⟩ | r)
  · exact congrFun (root j) i
  change (∑ i, g r i * (y r.val.1 i - y r.val.2 i)) - 1 = 0
  rw [Finset.sum_eq_single_of_mem (c r) (Finset.mem_univ _) (fun i _ ne => by simp [g,ne])]
  simp [g,inv_mul_cancel₀ (sub_ne_zero.mpr (sep r))]

end Joint

end
end Max.Hypotheses.PolyMax.ComplexDegree
