import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRepeatRoots

/-! # The physical mate of a start, independent of the retained lists

For one donor, the opposite endpoint on the true connected component
is unique. On a retained family it is a partial involution and it
reverses the original determinant sign.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMate

open Electrostatics JointWeakDeleteGeneric JointWeakDeleteTips JointWeakDeletePolynomialContact
open JointWeakDeletePairs JointMixedLocus JointMixedComponent JointMixedMinority
open JointMixedNetwork JointMixedStar JointMixedScales
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {T : Finset Space}
  {F : Finset (Edge n)} {x y z : Space}

def plus (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) : Bool := decide (0 < jac p q x)

def Paired (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x y : Space) :=
  Link p q i j x y ∨ Link p q i j y x

def mate (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) :=
  if h : ∃ y, Paired p q i j x y then h.choose else x

theorem reverse (h : Paired p q i j x y) : Paired p q i j y x := Or.symm h

theorem other (h : Paired p q i j x y) : x ≠ y :=
  Or.elim h distinct (fun l => (distinct l).symm)

theorem opposite (h : Paired p q i j x y) : plus p q x ≠ plus p q y := by
  rcases h with l|l <;> simp [plus,l.2.2.1,not_lt.mpr l.2.2.2.1.le]

theorem ends (r : Ready p q) (d : Directed q i j) (h : Paired p q i j x y) :
    Equilibrium p q x ∧ ((0:ℝ),y) ∈ component p q i j x := by
  rcases h with l|l
  · exact ⟨l.1,((link r d).mp l).2.2.2⟩
  have same : component p q i j y = component p q i j x :=
    connectedComponentIn_eq ((link r d).mp l).2.2.2
  exact ⟨l.2.1,same ▸ seated l.1 i j⟩

theorem eq (r : Ready p q) (d : Directed q i j) (h : Paired p q i j x y) :
    mate p q i j x = y := by
  have ex : ∃ z, Paired p q i j x z := ⟨y,h⟩
  rw [mate,dif_pos ex]
  obtain ⟨root,hy⟩ := ends r d h
  exact ((exhausted r d root (other h) hy).1 _ (ends r d ex.choose_spec).2).resolve_left
    (other ex.choose_spec).symm

theorem involutive (r : Ready p q) (d : Directed q i j) :
    Function.Involutive (mate p q i j) := by
  intro x
  by_cases h : ∃ y, Paired p q i j x y
  · obtain ⟨y,h⟩ := h
    rw [eq r d h,eq r d (reverse h)]
  have self : mate p q i j x = x := dif_neg h
  rw [self,self]

theorem used (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (mem : i ∈ donors T x F) :
    let y := mate p q i j x
    Paired p q i j x y ∧ y ∈ T ∧ i ∈ donors T y F ∧ mate p q i j y = x ∧
      (⟨i,component p q i j x⟩ : Edge n) ∈ F := by
  obtain ⟨⟨i',C⟩,hc,hi⟩ := Finset.mem_image.mp mem
  change i' = i at hi
  subst i'
  obtain ⟨edge,root⟩ := Finset.mem_filter.mp hc
  obtain ⟨donor,mix⟩ := JointMixedNetwork.member.mp (sub edge)
  have d : Directed q i j := ⟨(Finset.mem_erase.mp donor).1,big i⟩
  have hx : ((0:ℝ),x) ∈ C := (Finset.mem_filter.mp root).2
  have same := recover (Finset.mem_filter.mp mix).1 hx
  have ex : ∃ y ∈ T, Paired p q i j x y ∧ ((0:ℝ),y) ∈ C := by
    obtain ⟨u,hu,v,hv,l,rfl⟩ := (JointMixedMinority.member r d).mp mix
    rcases JointMixedComponent.singleton r d l hx with rfl|rfl
    · exact ⟨v,hv,Or.inl l,((link r d).mp l).2.2.2⟩
    exact ⟨u,hu,Or.inr l,seated l.1 _ _⟩
  obtain ⟨y,hy,h,inside⟩ := ex
  dsimp only
  rw [eq r d h]
  refine ⟨h,hy,?_,eq r d (reverse h),same ▸ edge⟩
  exact Finset.mem_image.mpr ⟨⟨i,C⟩,Finset.mem_filter.mpr
    ⟨edge,Finset.mem_filter.mpr ⟨hy,inside⟩⟩,rfl⟩

theorem injective (r : Ready p q) (big : Hub q j) (sub : F ⊆ pool p q j T)
    (hx : i ∈ donors T x F) (hy : i ∈ donors T y F) (h : mate p q i j x = mate p q i j y) :
    x = y :=
  (used r big sub hx).2.2.2.1.symm.trans
    ((congrArg (mate p q i j) h).trans (used r big sub hy).2.2.2.1)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedMate
