import Max.Hypotheses.PolyMax.ComplexDegree.Branch.Counting
import Max.Hypotheses.PolyMax.ComplexDegree.Site

/-! # An exponential lower bound on the full lift at every injective array -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {n B : ℕ} {p : Fin n → Space} {a : Fin n → ℂ}

/-- The weak-site branches alone suffice. There is no genericity
requirement on the positions beyond distinctness. -/
theorem site_lower (hp : Function.Injective p) (h : Bounded (Lift.system p) B)
    (ha : a ∈ h.good) :
    (n-1) * (4 * 2^(n-1)) ≤ (h.fiber a).card := by
  classical
  rcases n with _|n
  · simp
  let j : Fin (n+1) := 0
  let I := Finset.univ.erase j
  choose! S size valid _ using fun i (_hi : i ∈ I) => Site.count hp (mem_erase.mp _hi).1.symm
  let F (i) := (S i).image (fun z => (⟨.site i,z⟩ : Seed (n+1)))
  have disjoint : (I : Set (Fin (n+1))).PairwiseDisjoint F := by
    intro i _ k _ ne
    refine Finset.disjoint_left.mpr ?_
    intro z hi hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,eq⟩ := mem_image.mp hk
    exact ne (Chart.site.inj (congrArg Seed.chart eq).symm)
  have ok : ∀ s ∈ I.biUnion F, Seed.Valid p j s := by
    intro s hs
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hf
    exact valid i hi z hz
  refine le_trans (le_of_eq ?_) (Seed.lower ok h ha)
  rw [card_biUnion disjoint]
  have eq (i) (hi : i ∈ I) : (F i).card = 4 * 2^(n+1-1) := by
    unfold F
    rw [card_image_of_injective _ (fun _ _ e => congrArg Seed.point e),size i hi]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,smul_eq_mul]
  simp [I]

end
end Max.Hypotheses.PolyMax.ComplexDegree
