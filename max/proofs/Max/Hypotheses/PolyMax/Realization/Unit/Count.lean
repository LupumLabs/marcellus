import Max.Hypotheses.PolyMax.Realization.Unit.Regular

/-! # Additional roots forced by neutrality

Both clusters have the same orientation excess. A regular system with
balanced unit signs and nonzero dipole has zero total excess.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

def unitCount (D : ℕ) := 2 * (clusterSize D + HarmonicJet.δ D)

variable {D N L M : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {U V : Set Space}

private theorem Cluster.positive_subset (cl : Cluster p q D U) :
    ∃ s : Finset Space, 2 * s.card = clusterSize D + HarmonicJet.δ D ∧
      ∀ y ∈ s, y ∈ U ∧ Equilibrium p q y ∧ 0 < (fderiv ℝ (field p q) y).det := by
  obtain ⟨x, xi, good, signs⟩ := cl
  let plus (j) := 0 < (fderiv ℝ (field p q) (x j)).det
  refine ⟨(univ.filter plus).image x, ?_, ?_⟩
  · rw [card_image_of_injective _ xi, card_filter]
    exact signs
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact ⟨(good j).1, (good j).2.1, (mem_filter.mp hj).2⟩

theorem Cluster.balanced_count (left : Cluster p q D U) (right : Cluster p q D V)
    (sep : Disjoint U V) (inj : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (mass : ∑ i, q i = 0) (balanced : ∑ i, Index.orientation (q i) = 0)
    (dipole : (∑ i, q i • p i) ≠ 0)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) :
    unitCount D ≤ {x | Equilibrium p q x}.ncard := by
  obtain ⟨s, all, count⟩ := Index.balanced_count inj nz mass balanced dipole reg
  obtain ⟨a, ha, sa⟩ := left.positive_subset
  obtain ⟨b, hb, sb⟩ := right.positive_subset
  have dis : Disjoint a b := disjoint_left.mpr fun _ h k =>
    Set.disjoint_left.mp sep (sa _ h).1 (sb _ k).1
  have le : (a ∪ b).card ≤ (s.filter fun x => 0 < (fderiv ℝ (field p q) x).det).card := by
    apply card_le_card
    intro y hy
    have hit : Equilibrium p q y ∧ 0 < (fderiv ℝ (field p q) y).det :=
      (mem_union.mp hy).elim (fun h => (sa _ h).2) (fun h => (sb _ h).2)
    exact mem_filter.mpr ⟨(all _).mpr hit.1, hit.2⟩
  rw [card_union_of_disjoint dis] at le
  have eq : {x | Equilibrium p q x} = (s : Set Space) := Set.ext fun y => (all y).symm
  rw [eq, Set.ncard_coe_finset, unitCount]
  omega

namespace UnitCharges

variable {σ : Split N L M}

theorem balanced (σ : Split N L M) : ∑ i, Index.orientation (signs σ i) = 0 := by
  refine (sum_congr rfl ?_).trans (neutral σ)
  intro i _
  rcases sq_eq_one_iff.mp (square σ i) with h | h <;> norm_num [h, Index.orientation]

theorem RegularPlacement.count (r : RegularPlacement σ p) (left : Cluster p (signs σ) D U)
    (right : Cluster p (signs σ) D V) (sep : Disjoint U V) :
    unitCount D ≤ {x | Equilibrium p (signs σ) x}.ncard :=
  left.balanced_count right sep r.inj (nonzero σ) (neutral σ) (balanced σ) r.dipole r.regular

end UnitCharges
end
end Max.Hypotheses.PolyMax.Realization
