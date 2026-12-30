import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Pieces
import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Counting
import Max.Hypotheses.PolyMax.ComplexDegree.Degree

/-! # The generic lower bound from the one-anchor degeneration -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n B : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}

namespace Seed

/-- A finite list of the required size, with every member a simple
limiting solution. The last two fields certify that all possible
limits in the admissible charts are listed. -/
structure Catalog (p : Fin n → Space) (j : Fin n) (S : Finset (Seed n)) : Prop where
  count : S.card = degree n
  valid : ∀ r ∈ S, Valid p j r
  site : ∀ i, i ≠ j → ∀ z, (Site.model p j i).system z = 0 → ⟨.site i,z⟩ ∈ S
  cut : ∀ s : Finset (Fin n), j ∉ s → 2 ≤ s.card → s.card ≤ 3 →
    ∀ z, (Cut.model p j s).system z = 0 → (∀ i, invDist z i ≠ 0) → ⟨.cut s,z⟩ ∈ S

theorem catalog (gp : General p) (j : Fin n) : ∃ S : Finset (Seed n), Catalog p j S := by
  classical
  obtain ⟨A,a₁,a₂⟩ := sites gp.injective j
  obtain ⟨B,b₁,b₂⟩ := cuts gp j (k := 2) (by decide) (by decide)
  obtain ⟨C,c₁,c₂⟩ := cuts gp j (k := 3) (by decide) (by decide)
  have ab : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun r ha hb => ?_
    obtain ⟨i,_,e⟩ := ((a₂ r).mp ha).1
    obtain ⟨s,_,_,d⟩ := ((b₂ r).mp hb).1
    rw [e] at d
    contradiction
  have abc : Disjoint (A ∪ B) C := by
    refine Finset.disjoint_left.mpr fun r hr hc => ?_
    obtain ⟨t,_,ct,d⟩ := ((c₂ r).mp hc).1
    rcases Finset.mem_union.mp hr with ha | hb
    · obtain ⟨i,_,e⟩ := ((a₂ r).mp ha).1
      rw [e] at d
      contradiction
    obtain ⟨s,_,cs,e⟩ := ((b₂ r).mp hb).1
    have eq := Chart.cut.inj (e.symm.trans d)
    rw [eq,ct] at cs
    contradiction
  refine ⟨A ∪ B ∪ C, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint abc, Finset.card_union_of_disjoint ab,
      a₁,b₁,c₁,degree]
    ring
  · intro r hr
    simp only [Finset.mem_union,a₂,b₂,c₂] at hr
    exact hr.elim (fun h => h.elim And.right And.right) And.right
  · intro i ne z hz
    obtain ⟨X,_,valid,full⟩ := Site.count gp.injective ne.symm
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      ((a₂ _).mpr ⟨⟨i,ne,rfl⟩,valid z (full z hz)⟩))
  intro s weak lo hs z root nz
  have good := Cut.valid gp weak lo hs ((Cut.root_iff weak).mp ⟨root,nz⟩)
  rcases show s.card = 2 ∨ s.card = 3 by omega with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      ((b₂ _).mpr ⟨⟨s,weak,h,rfl⟩,good⟩))
  exact Finset.mem_union_right _ ((c₂ _).mpr ⟨⟨s,weak,h,rfl⟩,good⟩)

end Seed

/-- Every maximal simple fiber of the complex inverse-distance lift
has at least the sum of the site, pair and triple contributions. -/
theorem generic_lower (gp : General p) (h : Bounded (Lift.system p) B)
    (ha : a ∈ h.good) : degree n ≤ (h.fiber a).card := by
  rcases n with _ | n
  · simp [degree]
  obtain ⟨S, hS⟩ := Seed.catalog gp 0
  rw [← hS.count]
  exact Seed.lower hS.valid h ha

end
end Max.Hypotheses.PolyMax.ComplexDegree
