import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFactors

/-! # Common smooth components for all low-degree tests at once

Factor a single nonzero position equation P. If the two-equation
budget is B, discard the components with at most 2B occupied points
and the singular part of each remaining one. This costs ≤2dB in
total. Every retained component has more than B smooth observations.
Every degree-d test vanishing on more than B of its occupied positions
is divisible by that component. Both the component selection and the
exceptional set precede the choice of any further test.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCore

open HeightApolloniusJet HeightApolloniusCoprime HeightApolloniusThin
open HeightApolloniusFactors HeightApolloniusRestriction MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {n d B : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {L : Finset (Fin n)}
  {S : Set Space} {P A Q : Poly}

def regular (A : Poly) := {x ∈ zeroSet A | ∃ j, read x (pderiv j A) ≠ 0}

structure Core (S : Set Space) (d B : ℕ) (A : Poly) : Prop where
  irr : Irreducible A
  deg : A.totalDegree ≤ d
  many : (B : ℕ∞) < (S ∩ regular A).encard
  test : ∀ Q : Poly, Q.totalDegree ≤ d →
    (B : ℕ∞) < (S ∩ zeroSet A ∩ zeroSet Q).encard → A ∣ Q

theorem divides (core : Core S d B A) (eq : Equation S d Q) : A ∣ Q :=
  core.test _ eq.2.1 (core.many.trans_le (encard_mono
    (fun x hx => ⟨⟨hx.1,hx.2.1⟩,eq.2.2 x hx.1⟩)))

theorem singular (ev : Population p q L S) (ir : Irreducible A) (da : A.totalDegree ≤ d) :
    ((S ∩ zeroSet A) \ regular A).encard ≤ price d n L.card := by
  obtain ⟨j,cap⟩ := smooth_part ev ir da
  apply (encard_mono ?_).trans cap
  rintro x ⟨h,ne⟩
  exact ⟨h,show read x (pderiv j A) = 0 from by_contra fun nz => ne ⟨h.2,j,nz⟩⟩

theorem core (ev : Population p q L S) (ir : Irreducible A) (da : A.totalDegree ≤ d)
    (many : (↑(2 * price d n L.card) : ℕ∞) < (S ∩ zeroSet A).encard) :
    Core S d (price d n L.card) A := by
  refine ⟨ir,da,?_,fun Q dq large => by_contra fun nd => large.not_ge (cut ev ir da dq nd)⟩
  by_contra! small
  have sub : S ∩ zeroSet A ⊆ (S ∩ regular A) ∪ ((S ∩ zeroSet A) \ regular A) := by
    intro y hy
    by_cases ok : y ∈ regular A
    · exact Or.inl ⟨hy.1,ok⟩
    exact Or.inr ⟨hy,ok⟩
  apply many.not_ge
  rw [two_mul,Nat.cast_add]
  exact (encard_mono sub).trans ((encard_union_le ..).trans
    (add_le_add small (singular ev ir da)))

theorem extract (ev : Population p q L S) (eq : Equation S d P) :
    ∃ F : Finset Poly, F.card ≤ d ∧
      (∀ A ∈ F, A ∣ P ∧ Core S d (price d n L.card) A) ∧
      (S \ {x | ∃ A ∈ F, x ∈ regular A}).encard ≤
        (↑(d*(2 * price d n L.card)) : ℕ∞) := by
  classical
  obtain ⟨T,size,good,covers⟩ := factors eq.1
  let B := price d n L.card
  let F := T.filter fun A => (↑(2*B) : ℕ∞) < (S ∩ zeroSet A).encard
  let U := S \ {x | ∃ A ∈ F, x ∈ regular A}
  have bound := size.trans eq.2.1
  have deg (A) (h : A ∈ T) :=
    (totalDegree_le_of_dvd_of_isDomain (good A h).2 eq.1).trans eq.2.1
  refine ⟨F,(Finset.card_filter_le ..).trans bound,?_,?_⟩
  · intro A h
    obtain ⟨mem,large⟩ := Finset.mem_filter.mp h
    exact ⟨(good _ mem).2,core ev (good _ mem).1 (deg _ mem) large⟩
  have cover : ∀ x ∈ U, ∃ A ∈ T, x ∈ zeroSet A := fun x hx => covers x (eq.2.2 x hx.1)
  refine (HeightApolloniusAtlas.combine T zeroSet cover ?_).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ bound))
  intro A h
  by_cases large : (↑(2*B) : ℕ∞) < (S ∩ zeroSet A).encard
  · refine (encard_mono ?_).trans ((singular ev (good A h).1 (deg A h)).trans
      (Nat.cast_le.mpr (show B ≤ 2*B by omega)))
    rintro x ⟨hx,hz⟩
    exact ⟨⟨hx.1,hz⟩,fun hr => hx.2 ⟨A,Finset.mem_filter.mpr ⟨h,large⟩,hr⟩⟩
  refine (encard_mono ?_).trans (le_of_not_gt large)
  exact fun _ hx => ⟨hx.1.1,hx.2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCore
