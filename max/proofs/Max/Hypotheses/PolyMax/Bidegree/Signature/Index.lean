import Max.Hypotheses.PolyMax.Bidegree.Signature.Complete

/-! # A rank bound for either sign of the real diagonal -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
variable {ι : Type} {D : ι → Degree} {F : Point α β → ι → ℝ}
  {cost total d : Degree} {K : Kernel α β} {k m : ℕ} {a b : G.Weight}


theorem Grid.atom_injective (G : Grid α β h) (large : (1,1) ≤ h) :
    Function.Injective G.atom := by
  intro x y eq
  have coincides (f) (hf : f ∈ level α β (1,1)) : f x = f y := by
    have ht := G.test_atom x (mono large hf)
    rw [eq,G.test_atom y (mono large hf)] at ht
    exact Complex.ofReal_injective ht.symm
  exact Prod.ext (funext fun i => coincides _ (mono (by decide) (left_mem i)))
    (funext fun i => coincides _ (mono (by decide) (right_mem i)))

theorem Grid.solution (G : Grid α β h)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i)) (le : ∀ i, D i ≤ h)
    {x : Point α β} (hx : F x = 0) : Solution G F (G.atom x) := by
  refine ⟨G.character x,fun i => ?_⟩
  rw [G.test_atom x (mono (le i) (deg i))]
  simp [hx]

namespace Diagonal

theorem neg (s : Diagonal G F K m) : Diagonal G F (-K) m := by
  have eq (a b : G.Weight) : G.pair (-K) a b = -G.pair K a b := by
    simp [Grid.pair,Finset.sum_neg_distrib]
  exact ⟨s.finite,s.size,fun a b ha hb ne => by rw [eq,s.off a b ha hb ne,neg_zero],
    fun a ha => by rw [eq]; exact neg_ne_zero.mpr (s.nz a ha)⟩

variable [Finite α] [Finite β] {J : Type} [Fintype J] {x : J → Point α β}

theorem index (s : Diagonal G F K m)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (red : Spans D F d k) (le : d ≤ h) (bound : PairBound cost total K)
    (split : ∀ a b : Degree, a+b+cost ≤ total → a ≤ d ∨ b ≤ d)
    (large : (1,1) ≤ h) (rows : ∀ i, D i ≤ h) (fits : total ≤ h)
    (inj : Function.Injective x) (exactly : ∀ z, F z = 0 ↔ z ∈ range x)
    (A : Finset J) (positive : ∀ i ∈ A, 0 < K (x i) (x i)) :
    m + 2*A.card ≤ Fintype.card J + 2*k := by
  classical
  obtain ⟨T,sol,size⟩ := s.representatives (real_atom · deg large rows exactly)
  let R := A.image (G.atom ∘ x)
  have real (a) (ha : a ∈ R) :
      G.bar a = a ∧ Solution G F a ∧ 0 < (G.pair K a a).re := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    dsimp only [Function.comp_apply]
    rw [G.pair_atom bound fits,Complex.ofReal_re]
    exact ⟨G.bar_atom _,G.solution deg rows ((exactly _).mpr (mem_range_self i)),positive i hi⟩
  have nonreal (a) (ha : a ∈ T) : G.bar a ≠ a :=
    fun eq => (sol a ha).2 (eq.symm ▸ ha)
  have sep : Disjoint R T := Finset.disjoint_left.mpr fun a ha hb =>
    nonreal a hb (real a ha).1
  have small : (R ∪ T).card ≤ k := by
    apply s.count deg red le bound split
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (fun hr => (real a hr).2.1) (fun ht => (sol a ht).1)
    · intro a ha b hb eq
      rcases Finset.mem_union.mp ha with hr|ht
      · exact (real a hr).1.symm.trans eq
      rcases Finset.mem_union.mp hb with hr|hu
      · rw [← (real b hr).1,← eq,G.bar_bar]
      exact ((sol a ht).2 (eq.symm ▸ hu)).elim
    intro a ha eq
    exact (Finset.mem_union.mp ha).elim (fun hr => (real a hr).2.2)
      (fun ht => (nonreal a ht eq).elim)
  have eq : R.card = A.card := Finset.card_image_of_injective _ ((G.atom_injective large).comp inj)
  rw [Finset.card_union_of_disjoint sep,eq] at small
  omega

end Diagonal

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
