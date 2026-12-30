import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusProducts

/-! # One field even for products taken at different sites

The retained component belongs to the original physical population.
Subsequent tests may use arbitrary other positions, including repeated
labels and the empty support. Only the support cardinality enters the
degree check. The test may choose new observations on that component.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusUniversal

open HeightApolloniusJet HeightApolloniusSquare HeightApolloniusRestriction
open HeightApolloniusFactors HeightApolloniusCore HeightApolloniusRatio
open HeightApolloniusIdentity Set

set_option autoImplicit false
noncomputable section

variable {d B : ℕ} {S : Set Space} {A : Poly}

theorem universal (c : Core S d B A) :
    ∃ (K : Type) (_ : Field K) (φ : Poly →+* K), (∀ G, φ G = 0 ↔ A ∣ G) ∧
      ∀ T ⊆ S, (B : ℕ∞) < (T ∩ zeroSet A).encard →
      ∀ (n r : ℕ) (p : Fin n → Space) (s : Finset (Fin n)) (U V : Poly),
        cost r s.card ≤ d → Law T p s U V r →
        Identity A p s U V ∧ φ V ≠ 0 ∧ (φ U / φ V)^2 = ∏ j ∈ s, φ (radial (p j)) := by
  obtain ⟨K,field,φ,ker⟩ := model c.irr
  refine ⟨K,field,φ,ker,?_⟩
  intro T sub many n r p s U V deg law
  have id : Identity A p s U V := by
    constructor
    · rintro ⟨F,rfl⟩
      have ne : (T ∩ zeroSet A).Nonempty := by
        by_contra! bad
        simp [bad] at many
      obtain ⟨x,hx,eq⟩ := ne
      exact law.live x hx (by rw [map_mul,show read x A = 0 from eq,zero_mul])
    refine c.test _ ((low p s law.num law.den).trans deg) (many.trans_le (encard_mono ?_))
    exact fun x hx => ⟨⟨sub hx.1,hx.2⟩,(relation p s U V x).mpr (law.holds x hx.1)⟩
  exact ⟨id,fraction φ ker id⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusUniversal
