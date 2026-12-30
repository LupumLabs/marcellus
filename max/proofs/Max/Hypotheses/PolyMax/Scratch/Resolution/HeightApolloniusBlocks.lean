import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCore

/-! # Simultaneous markers before choosing a spatial test

Delete at most d times twice the mixed two-equation budget. Every
remaining position has a marker among at most max(1,d) positions.
They share a fixed irreducible factor of every equation through
degree d on the full population, unless there is no such equation.
Both the factor and the marker are chosen before any tests.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBlocks

open HeightApolloniusJet HeightApolloniusCore HeightApolloniusFactors
open HeightApolloniusCoprime HeightApolloniusThin Set

set_option autoImplicit false
noncomputable section

variable {S : Set Space} {d n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {L : Finset (Fin n)}

def loss (d n m : ℕ) := d*(2*price d n m)

def United (S : Set Space) (d : ℕ) (x z : Space) : Prop :=
  (¬ ∃ P : Poly, Equation S d P) ∨
    ∃ A : Poly, Irreducible A ∧ x ∈ zeroSet A ∧ z ∈ zeroSet A ∧
      ∀ P : Poly, Equation S d P → A ∣ P

def Representatives (S T : Set Space) (R : Finset Space) (d : ℕ) :=
  ∀ x ∈ T, ∃ z ∈ R, United S d x z

theorem select (ev : Population p q L S) (d : ℕ) :
    ∃ T ⊆ S, (S \ T).encard ≤ loss d n L.card ∧
      ∃ R : Finset Space, (R : Set Space) ⊆ T ∧ R.card ≤ max 1 d ∧ Representatives S T R d := by
  classical
  rcases S.eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · subst S
    exact ⟨∅,Subset.refl _,by simp,∅,by simp,by simp,by simp [Representatives]⟩
  by_cases existsP : ∃ P : Poly, Equation S d P
  · obtain ⟨P,eq⟩ := existsP
    obtain ⟨F,cap,good,out⟩ := extract ev eq
    let T := S ∩ {z | ∃ A ∈ F, z ∈ regular A}
    have nonempty (A) (h : A ∈ F) : (S ∩ regular A).Nonempty := by
      by_contra! empty
      have many := (good A h).2.many
      simp [empty] at many
    choose! v mem using nonempty
    refine ⟨T,inter_subset_left,?_,F.image v,?_,?_,?_⟩
    · refine (encard_mono ?_).trans out
      exact fun _ h => ⟨h.1,fun over => h.2 ⟨h.1,over⟩⟩
    · intro y hy
      obtain ⟨A,h,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(mem A h).1,A,h,(mem A h).2⟩
    · exact Finset.card_image_le.trans (cap.trans (le_max_right ..))
    intro y hy
    obtain ⟨A,hA,reg⟩ := hy.2
    have c := (good A hA).2
    exact ⟨v A,Finset.mem_image_of_mem v hA,Or.inr
      ⟨A,c.irr,reg.1,(mem A hA).2.1,fun _ h => divides c h⟩⟩
  refine ⟨S,Subset.refl _,by simp,{x},by simpa,by simp,?_⟩
  exact fun _ _ => ⟨x,by simp,Or.inl existsP⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBlocks
