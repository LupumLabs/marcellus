import Max.Hypotheses.PolyMax.Annulus.Matching
import Max.Hypotheses.PolyMax.Annulus.Variation

/-! # One low-crossing ordering for every complex observation point -/

namespace Max.Hypotheses.PolyMax.Annulus

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

/-- One ordering for every strict quartic sign test on the site set. -/
def QuarticOrder {n : ℕ} (p : Fin n → Space) (e : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ s ∈ quartics p, Path.crossings (e ⁻¹' s) ≤ k

theorem QuarticOrder.ordered {n k : ℕ} {p : Fin n → Space} {e : Equiv.Perm (Fin n)}
    (h : QuarticOrder p e k) : Ordered p e k :=
  fun s hs => h s (Cuts.test p s hs)

theorem quartic_ordering :
    ∃ K : ℕ, ∀ n : ℕ, ∀ p : Fin n → Space,
      ∃ (e : Equiv.Perm (Fin n)) (k : ℕ), k^3 ≤ K*n^2 ∧ QuarticOrder p e k := by
  classical
  obtain ⟨K,hK⟩ := Matching.path (8^3)
  refine ⟨K,fun n p => ?_⟩
  obtain ⟨e,he⟩ := hK n _ (quartics_cubic p)
  let T := (quartics p).toFinite.toFinset
  have mem (s) : s ∈ T ↔ s ∈ quartics p := Set.Finite.mem_toFinset _
  have ne : T.Nonempty := ⟨_,(mem _).mpr (Cuts.test p _ ⟨0,0,rfl⟩)⟩
  obtain ⟨s,hs,largest⟩ := Finset.exists_max_image T (fun s => Path.crossings (e ⁻¹' s)) ne
  exact ⟨e,_,he s ((mem _).mp hs),fun t ht => largest t ((mem _).mpr ht)⟩

theorem ordering :
    ∃ K : ℕ, ∀ n : ℕ, ∀ p : Fin n → Space,
      ∃ (e : Equiv.Perm (Fin n)) (k : ℕ), k^3 ≤ K*n^2 ∧ Ordered p e k := by
  obtain ⟨K,hK⟩ := quartic_ordering
  refine ⟨K,fun n p => ?_⟩
  obtain ⟨e,k,le,ord⟩ := hK n p
  exact ⟨e,k,le,ord.ordered⟩

end
end Max.Hypotheses.PolyMax.Annulus
