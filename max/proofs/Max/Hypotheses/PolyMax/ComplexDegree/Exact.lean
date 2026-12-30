import Max.Hypotheses.PolyMax.ComplexDegree.Lower
import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Cut
import Max.Hypotheses.PolyMax.ComplexDegree.Finite.Site
import Max.Hypotheses.PolyMax.Annulus.Degree

/-! # The exact maximal number of simple complex lifts -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

variable {n B : ℕ} {p : Fin n → Space} {j : Fin n} {a : Fin n → ℂ}

/-- The charts on the finite list exhaust all limiting positions,
including limits of singular roots. -/
theorem Seed.Catalog.covers {S : Finset (Seed n)} (list : Catalog p j S)
    (gp : General p) (a : Fin n → ℂ) : Covers p j a S := by
  intro u hu z hz
  have flow : Flow p j a u z := ⟨hu,hz⟩
  obtain ⟨x,hx⟩ := flow.position gp
  by_cases away : ∀ i, x ≠ embed (p i)
  · obtain ⟨weak,lo,r,nz,lim⟩ := flow.cut_limit gp hx away
    have root := flow.root_of_limit (c := .cut (nulls p x)) weak lim
    exact ⟨_,list.cut _ weak lo (gp.nulls_bound x) r root nz,lim⟩
  push Not at away
  obtain ⟨i,rfl⟩ := away
  obtain ⟨ne,r,lim⟩ := flow.site_limit gp.injective hx
  have weak : j ∉ (Chart.site i).support := by simpa [Chart.support] using ne.symm
  exact ⟨_,list.site _ ne r (flow.root_of_limit weak lim),lim⟩

private theorem empty {p : Fin 0 → Space} {a : Fin 0 → ℂ} (z : Lift.Point 0) :
    ¬ Simple (Lift.system p a) z := by
  intro hz
  have eq : Lift.system p a = fun _ => 0 := by
    funext x i
    rcases i with i|i
    · simp [Lift.system]
    · exact Fin.elim0 i
  have e : (0 : Lift.Point 0) = 1 := hz.regular (by rw [eq]; simp)
  exact zero_ne_one (congrFun e (.inl 0))

/-- On a general-position array every maximal simple fiber of the
complex inverse-distance system has exactly the stated degree. -/
theorem generic_eq (gp : General p) (h : Bounded (Lift.system p) B)
    (ha : a ∈ h.good) : (h.fiber a).card = degree n := by
  apply le_antisymm _ (generic_lower gp h ha)
  rcases n with _ | n
  · have emp : h.fiber a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun z hz => empty z (h.mem.mp hz)
    rw [emp,Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨S,list⟩ := Seed.catalog gp 0
  rw [← list.count]
  exact Seed.upper list.valid (list.covers gp a) h ha

/-- The initial Bézout bound supplies finiteness of the maximum.
The computed degree gives the sharp bound on every simple fiber. -/
theorem bounded (gp : General p) : Bounded (Lift.system p) (degree n) := by
  have h : Bounded (Lift.system p) (2^n * (1 + 9*n + 27*n.choose 2 + 27*n.choose 3)) := by
    intro b S hs
    simpa only [Fintype.card_coe] using Lift.count_exact (p := p) (a := b)
      (z := fun z : S => z.val) Subtype.val_injective (fun z => hs z z.property)
  obtain ⟨a,ha⟩ := h.good_nonempty
  intro b S hs
  have sub : S ⊆ h.fiber b := fun z hz => h.mem.mpr (hs z hz)
  exact (Finset.card_le_card sub).trans ((ha b).trans_eq (generic_eq gp h ha))

end
end Max.Hypotheses.PolyMax.ComplexDegree
