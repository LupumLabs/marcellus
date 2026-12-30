import Max.Hypotheses.PolyMax.ComplexDegree.Site
import Max.Hypotheses.PolyMax.ComplexDegree.Cut

/-! # Grouping limiting solutions by chart rank -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Seed

open Finset

variable {n : ℕ} {p : Fin n → Space} {j : Fin n}

private theorem pieces {c : Chart n} {m : ℕ} {X : Finset (Lift.Point n)}
    (count : X.card = m) (ok : ∀ z ∈ X, Valid p j ⟨c,z⟩)
    (full : ∀ z, (c.frame p j 0 0).system z = 0 → (∀ i, invDist z i ≠ 0) → z ∈ X) :
    ∃ F : Finset (Seed n), F.card = m ∧
      ∀ s, s ∈ F ↔ s.chart = c ∧ Valid p j s := by
  classical
  let mark (z) : Seed n := ⟨c,z⟩
  have inj : Function.Injective mark := fun _ _ e => congrArg point e
  refine ⟨X.image mark, (card_image_of_injective _ inj).trans count, ?_⟩
  rintro ⟨d,z⟩
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := mem_image.mp h
    rw [← e]
    exact ⟨rfl,ok w hw⟩
  · rintro ⟨e,h⟩
    change d = c at e
    subst d
    exact mem_image.mpr ⟨z,full z h.simple.root h.nz,rfl⟩

theorem sites (hp : Function.Injective p) (j : Fin n) :
    ∃ F : Finset (Seed n), F.card = (n-1) * (4 * 2^(n-1)) ∧
      ∀ s, s ∈ F ↔ (∃ i, i ≠ j ∧ s.chart = .site i) ∧ Valid p j s := by
  have h := enumerate (univ.erase j) (4 * 2^(n-1)) Chart.site chart
    (Valid p j) (fun _ _ e => Chart.site.inj e) (by
      intro i hi
      obtain ⟨X,ct,ok,full⟩ := Site.count hp (mem_erase.mp hi).1.symm
      exact pieces ct ok (fun z hz _ => full z hz))
  simpa using h

theorem cuts (gp : General p) (j : Fin n) {k : ℕ} (lo : 2 ≤ k) (hs : k ≤ 3) :
    ∃ F : Finset (Seed n), F.card = (n-1).choose k * (2 * (3^k * 2^(n-k))) ∧
      ∀ r, r ∈ F ↔ (∃ s, j ∉ s ∧ s.card = k ∧ r.chart = .cut s) ∧ Valid p j r := by
  have h := enumerate (powersetCard k (univ.erase j)) (2 * (3^k * 2^(n-k))) Chart.cut chart
    (Valid p j) (fun _ _ e => Chart.cut.inj e) (by
      intro s h
      obtain ⟨sub,card⟩ := mem_powersetCard.mp h
      have weak : j ∉ s := fun hj => notMem_erase _ _ (sub hj)
      obtain ⟨X,ct,ok,full⟩ := Cut.count gp weak (by omega) (by omega)
      rw [card] at ct
      exact pieces ct ok full)
  have weak (s : Finset (Fin n)) : s ⊆ univ.erase j ↔ j ∉ s := by
    constructor
    · exact fun sub h => notMem_erase _ _ (sub h)
    · intro hn i hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
  simpa [card_powersetCard, mem_powersetCard, weak, and_assoc] using h

end Seed

end
end Max.Hypotheses.PolyMax.ComplexDegree
