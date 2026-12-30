import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDescent

/-! # Simultaneous transverse pairs on any real sample

A low evaluation rank produces one list for the entire sample, including
the singular points of both original equations. The gradients are
independent for the selected pair at that point. The selected equations
can change with the point, and need not cut out the original locus.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCover

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusOmit
open HeightApolloniusDescent MvPolynomial

set_option autoImplicit false
noncomputable section

variable {α : Type*} {v : α → Point} {P Q : Poly} {N d : ℕ}

def Covers (v : α → Point) (F : Finset (Poly × Poly)) (D : ℕ) : Prop :=
  F.card ≤ 2*D^2 ∧
    (∀ a ∈ F, a.1.totalDegree ≤ D ∧ a.2.totalDegree ≤ D) ∧
    ∀ x, ∃ a ∈ F, eval (v x) a.1 = 0 ∧ eval (v x) a.2 = 0 ∧ Transverse a.1 a.2 (v x)

theorem cover (h : Thin v N) : ∃ F, Covers v F (N+1) := by
  classical
  choose T size good hit using table h
  let V := T 1 ∪ T 2
  have cap : V.card ≤ N+1+(N+1) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (size 1) (size 2))
  refine ⟨(T 0) ×ˢ V,?_,?_,?_⟩
  · rw [Finset.card_product]
    exact (Nat.mul_le_mul (size 0) cap).trans (le_of_eq (by ring))
  · intro a ha
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha
    refine ⟨(good 0 _ hp).1,?_⟩
    exact (Finset.mem_union.mp hq).elim (fun h => (good 1 _ h).1) (fun h => (good 2 _ h).1)
  intro y
  obtain ⟨P,hp,zero,j,nz⟩ := hit 0 y
  obtain ⟨Q,hq,other,l,nonzero⟩ := hit j y
  have nj : j ≠ 0 := by
    intro eq
    rw [eq,(good 0 _ hp).2,map_zero] at nz
    exact nz rfl
  have sub : Q ∈ V := by
    apply Finset.mem_union.mpr
    fin_cases j
    · exact False.elim (nj rfl)
    · exact Or.inl hq
    exact Or.inr hq
  exact ⟨(P,Q),Finset.mem_product.mpr ⟨hp,sub⟩,zero,other,
    independent nz (good j _ hq).2 nonzero⟩

theorem coprime (hp : P ≠ 0) (hq : Q ≠ 0) (cop : IsRelPrime P Q)
    (dp : P.totalDegree ≤ d) (dq : Q.totalDegree ≤ d)
    (a : ∀ x, eval (v x) P = 0) (b : ∀ x, eval (v x) Q = 0) :
    ∃ F, Covers v F (2*d^2+1) :=
  cover (thin hp hq cop dp dq a b)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCover
