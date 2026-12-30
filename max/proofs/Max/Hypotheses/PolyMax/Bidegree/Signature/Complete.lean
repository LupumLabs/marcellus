import Max.Hypotheses.PolyMax.Bidegree.Signature.Trace
import Max.Hypotheses.PolyMax.Bidegree.Signature.Projection.Basic

/-! # Saturating the complex count

The high-degree budget makes an orthogonal witness exhaustive. Charge
one real dimension to each pair of nonreal solutions. -/

namespace Max.Hypotheses.PolyMax.Bidegree.Signature

open Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset

variable {α β : Type} {h : Degree} {G : Grid α β h}
variable {ι : Type} {D : ι → Degree} {F : Point α β → ι → ℝ}
  {cost total d : Degree} {K : Kernel α β} {k m : ℕ} {a b : G.Weight}

variable [Finite α] [Finite β]

theorem Witness.complete (w : Witness G F K m)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i))
    (red : Spans D F d m) (high : (m+1,m+1) ≤ d) (le : d ≤ h) :
    Diagonal G F K m := by
  obtain ⟨u,sol,off,nz⟩ := w
  have inj : Function.Injective u := by
    intro i j eq
    by_contra ne
    exact nz j (eq ▸ off i j ne)
  have all (a : G.Weight) (ha : Solution G F a) : a ∈ range u := by
    by_contra bad
    have inj' : Function.Injective (Fin.cons a u) := Fin.cons_injective_iff.mpr ⟨bad,inj⟩
    have extra := red.card deg (by simpa using high) le inj' (by
      rw [Fin.forall_fin_succ]
      exact ⟨ha,sol⟩)
    simp at extra
  have eq : {a | Solution G F a} = range u :=
    Subset.antisymm (fun _ ha => all _ ha) (range_subset_iff.mpr sol)
  refine ⟨eq.symm ▸ finite_range u,by rw [eq,ncard_range_of_injective inj,Nat.card_fin],?_,?_⟩
  · intro x y hx hy ne
    obtain ⟨i,rfl⟩ := all _ hx
    obtain ⟨j,rfl⟩ := all _ hy
    exact off i j fun h => ne (congrArg u h)
  intro x hx
  obtain ⟨i,rfl⟩ := all _ hx
  exact nz i

namespace Diagonal

variable {J : Type} [Fintype J] {x : J → Point α β}

omit [Finite α] [Finite β] in
theorem representatives (s : Diagonal G F K m)
    (real : ∀ a, Solution G F a → G.bar a = a → ∃ i : J, G.atom (x i) = a) :
    ∃ T : Finset G.Weight, (∀ a ∈ T, Solution G F a ∧ G.bar a ∉ T) ∧
      m ≤ Fintype.card J + 2*T.card := by
  classical
  let A := s.finite.toFinset
  let P (T : Finset G.Weight) := ∀ a ∈ T, G.bar a ∉ T
  have mem (a : G.Weight) : a ∈ A ↔ Solution G F a := Set.Finite.mem_toFinset _
  have start : (A.powerset.filter P).Nonempty := ⟨∅,by simp [P]⟩
  obtain ⟨T,hT,big⟩ := exists_max_image _ Finset.card start
  rw [mem_filter,Finset.mem_powerset] at hT
  refine ⟨T,fun a ha => ⟨(mem a).mp (hT.1 ha),hT.2 a ha⟩,?_⟩
  have cover : A ⊆ Finset.univ.image (G.atom ∘ x) ∪ (T ∪ T.image G.bar) := by
    intro a ha
    by_cases fixed : G.bar a = a
    · obtain ⟨i,eq⟩ := real a ((mem a).mp ha) fixed
      exact mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
    by_cases included : a ∈ T
    · exact mem_union_right _ (mem_union_left _ included)
    by_cases other : G.bar a ∈ T
    · exact mem_union_right _ (mem_union_right _ (Finset.mem_image.mpr
        ⟨_,other,G.bar_bar a⟩))
    have ok : P (insert a T) := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · simpa using And.intro fixed other
      rw [Finset.mem_insert,not_or]
      exact ⟨fun eq => other (by rw [← eq,G.bar_bar]; exact hb),hT.2 b hb⟩
    have more := big _ (mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hT.1),ok⟩)
    rw [card_insert_of_notMem included] at more
    omega
  have size : A.card = m := (Set.ncard_eq_toFinset_card _ s.finite).symm.trans s.size
  rw [← size,two_mul]
  refine (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add (Finset.card_image_le.trans (Finset.card_univ : (#(Finset.univ : Finset J)) =
    Fintype.card J).le) ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

omit [Fintype J] in
theorem real_atom (a : G.Weight)
    (deg : ∀ i, (fun z => F z i) ∈ level α β (D i)) (large : (1,1) ≤ h)
    (le : ∀ i, D i ≤ h) (exactly : ∀ z, F z = 0 ↔ z ∈ range x)
    (sol : Solution G F a) (fixed : G.bar a = a) : ∃ i, G.atom (x i) = a := by
  obtain ⟨z,rfl⟩ := sol.toCharacter.real large fixed
  obtain ⟨i,rfl⟩ := (exactly z).mp (by
    ext i
    have hi := sol.roots i
    rw [G.test_atom z (mono (le i) (deg i))] at hi
    exact_mod_cast hi)
  exact ⟨i,rfl⟩

end Diagonal

end
end Max.Hypotheses.PolyMax.Bidegree.Signature
