import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusIdentity

/-! # A simultaneous component transfer for low-degree product identities

Start with one nonempty support of distinct sites and a law on the
occupied set. After the explicit polynomial price for exceptional
positions, every subsequent law holding on enough observations of
a retained component is realized in the same component field.
The field identity is squared. It imposes no arbitrary coherent
choice of a sign on different real components.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProducts

open HeightApolloniusJet HeightApolloniusSquare HeightApolloniusRestriction
open HeightApolloniusFactors HeightApolloniusCore HeightApolloniusRatio
open HeightApolloniusCoprime HeightApolloniusThin HeightApolloniusIdentity
open Set

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {s L : Finset (Fin n)}
  {S : Set Space} {A P Q : Poly}

def cap (r n m : ℕ) := price (cost r n) n m

def exception (r n m : ℕ) := cost r n * (2 * cap r n m)

theorem extract (ev : Population p q L S) (inj : Set.InjOn p s) (hs : s.Nonempty)
    (h : Law S p s P Q r) :
    ∃ F : Finset Poly, F.card ≤ cost r n ∧
      (∀ A ∈ F, Identity A p s P Q ∧ Core S (cost r n) (cap r n L.card) A) ∧
      (S \ {x | ∃ A ∈ F, x ∈ regular A}).encard ≤ exception r n L.card := by
  rcases S.eq_empty_or_nonempty with empty | ne
  · exact ⟨∅,by simp,by simp,by simp [empty]⟩
  obtain ⟨F,size,good,left⟩ := HeightApolloniusCore.extract ev (equation inj hs ne h)
  refine ⟨F,size,?_,left⟩
  intro A hA
  have c := (good _ hA).2
  exact ⟨transfer c (Subset.refl S) (c.many.trans_le (encard_mono
    (fun _ hx => ⟨hx.1,hx.2.1⟩))) h,c⟩

theorem shared (c : Core S (cost r n) (cap r n L.card) A) (p : Fin n → Space) :
    ∃ (K : Type) (_ : Field K) (φ : Poly →+* K), (∀ G, φ G = 0 ↔ A ∣ G) ∧
      ∀ T ⊆ S, (cap r n L.card : ℕ∞) < (T ∩ zeroSet A).encard →
      ∀ (u : Finset (Fin n)) (U V : Poly), Law T p u U V r →
        φ V ≠ 0 ∧ (φ U / φ V)^2 = ∏ j ∈ u, φ (radial (p j)) := by
  obtain ⟨K,field,φ,ker⟩ := model c.irr
  exact ⟨K,field,φ,ker,fun _ sub many _ _ _ law => fraction φ ker (transfer c sub many law)⟩

theorem count {t : Finset (Fin n)} {U V : Poly} (ev : Population p q L S)
    (in1 : Set.InjOn p s) (in2 : Set.InjOn p t) (hs : s.Nonempty) (ht : t.Nonempty)
    (left : Law S p s P Q r) (right : Law S p t U V r)
    (cop : IsRelPrime (cleared p s P Q) (cleared p t U V)) :
    S.encard ≤ cap r n L.card := by
  rcases S.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  exact HeightApolloniusCoprime.mixed (equation in1 hs ne left) (equation in2 ht ne right) cop ev

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProducts
