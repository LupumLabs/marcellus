import Max.Hypotheses.PolyMax.Scratch.SignSpread.Retain
import Max.Hypotheses.PolyMax.Scratch.SignSpread.TubePopulation
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Local

/-! # Keep a common sample with crowded terminal components

At each fixed label choose the physical endpoint for each original
row. Delete sparse component classes until all remaining rows have
many distinct terminal positions in their own component, at every
label. Endpoints from deleted rows do not count as companions.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeRows

open Finset Electrostatics Cube EndMap FoldCap EventTube TubePopulation

set_option autoImplicit false
noncomputable section

open scoped Classical

theorem dense :
    ∃ C : ℕ, ∀ {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {T : Finset Space}
      {L : Vertex n}, Prepared.Data p q → (∀ x ∈ T, ∀ i ∈ L, ∃ t, Hits p q i t x) →
        ∀ B k : ℕ, ∃ U ⊆ T, T.card ≤ U.card + 2*k*(C*n*(B+1)^3 * L.card) ∧
          ∀ x ∈ U, ∀ i ∈ L, ∃ t z, Ends p q i x t z ∧ Crowd p q i B k U z := by
  obtain ⟨C,bound⟩ := TubePopulation.image
  refine ⟨C,?_⟩
  intro n p q T L data all B k
  have reach (i) (hi : i ∈ L) (x) (hx : x ∈ T) : ∃ z, EndsAt p q i x z := by
    obtain ⟨t,h⟩ := all _ hx _ hi
    obtain ⟨z,e⟩ := lift h
    exact ⟨z,t,e⟩
  choose! f arrive using reach
  let label := fun i x => cell p q i B (f i x)
  have pay := Retain.price label L T (C*n*(B+1)^3)
    (fun i hi => bound (data.active i) (arrive i hi))
  obtain ⟨U,sub,cost,many⟩ := Retain.retain label L (2*k) T
  refine ⟨U,sub,cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ pay) _),?_⟩
  intro x hx i hi
  have a (y) (hy : y ∈ U) := arrive i hi y (sub hy)
  obtain ⟨t,ht⟩ := a x hx
  exact ⟨t,f i x,ht,crowd data a (many x hx i hi)⟩

open Resolution.Component Conditioned

theorem cluster :
    ∃ C : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ},
      (∃ i, q i ≠ 0) → ∀ {T : Finset Space}, (∀ x ∈ T, Equilibrium p q x) →
      ∀ j k : ℕ, C*n*(2^j+1)^3*k < T.card →
      ∃ U ⊆ T, k < U.card ∧ Local.Together p q U j := by
  obtain ⟨C,bd⟩ := Resolution.Component.bound
  refine ⟨C,?_⟩
  intro n _ p q live T h j k many
  let Z := nodes p live (T : Set Space) j
  let f (x : Space) := connectedComponentIn (smallField p q (tau j)) x
  have mem (x) (hx : x ∈ T) : f x ∈ Z :=
    (Resolution.Component.member p live _).mpr ⟨x,⟨hx,root_core live (h x hx)⟩,rfl⟩
  have card : Z.card ≤ C*n*(2^j+1)^3 := by
    have le := bd p live (T : Set Space) j
    rw [(Resolution.Component.finite p live _ _).encard_eq_coe_toFinset_card,
      ENat.coe_le_coe] at le
    exact le
  obtain ⟨A,_,size⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    mem ((Nat.mul_le_mul_right _ card).trans_lt many)
  refine ⟨_,filter_subset ..,size,?_⟩
  intro x hx y hy
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  change y ∈ f x
  rw [(mem_filter.mp hx).2,← ey]
  exact mem_connectedComponentIn (core_small live (root_core live (h y hy)))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TubeRows
