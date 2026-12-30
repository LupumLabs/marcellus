import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEnds

/-! # A connection cannot escape between two other ends

A compact lift has a locally injective real coordinate, also
separating it from nearby points of a physical connection. If the
first physical end falls strictly between two other lifted ends,
the whole physical connection stays in this interval. It may land
on one of the two cuts. Minimality handles that case too.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTrap

open Set Topology Filter JointMixedContinuum JointMixedEnds

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
  {K C S : Set X} {x y a b : X} {f : X → ℝ}

theorem ordered (cp : IsCompact K) (pc : IsPreconnected K) (ct : Continuous f)
    (sub : K ⊆ S) (coord : ∀ z ∈ K, Coordinate S z f) : InjOn f K := by
  apply JointMixedEnds.ordered cp pc ct
  intro z hz
  obtain ⟨U,hu,inj⟩ := (coord z hz).2
  exact ⟨ct,U,hu,inj.mono (inter_subset_inter sub Subset.rfl)⟩

theorem trap (m : MinimalJoin x y C) (cp : IsCompact K) (pc : IsPreconnected K)
    (ct : Continuous f) (sub : K ⊆ S) (phys : C ⊆ S) (coord : ∀ z ∈ K, Coordinate S z f)
    (hx : x ∈ K) (ha : a ∈ K) (hb : b ∈ K) (lo : f a < f x) (hi : f x < f b)
    (left : a ∈ C → a = y) (right : b ∈ C → b = y) : C ⊆ K := by
  have inj := ordered cp pc ct sub coord
  let D := K ∩ f ⁻¹' Icc (f a) (f b)
  let A := closure (C \ D)
  have dx : x ∈ D := ⟨hx,lo.le,hi.le⟩
  have closed : IsClosed D := cp.isClosed.inter (isClosed_Icc.preimage ct)
  have cover : C ⊆ A ∪ D := fun z hz =>
    or_iff_not_imp_right.mpr fun no => subset_closure ⟨hz,no⟩
  have touch (z : X) (hz : z ∈ C) (az : z ∈ A) (dz : z ∈ D) : z = y := by
    obtain ⟨kz,le,ge⟩ := dz
    rcases le.eq_or_lt with eq|lt
    · have e := inj ha kz eq
      exact e.symm.trans (left (e.symm ▸ hz))
    rcases ge.eq_or_lt with eq|gt
    · have e := inj kz hb eq
      exact e.trans (right (e ▸ hz))
    obtain ⟨U,hu,loc⟩ := (coord z kz).2
    have cl : IsClosed (f '' (K ∩ (interior U)ᶜ)) :=
      ((cp.inter_right isOpen_interior.isClosed_compl).image ct).isClosed
    have miss : f z ∉ f '' (K ∩ (interior U)ᶜ) := by
      rintro ⟨u,⟨ku,no⟩,same⟩
      exact no ((inj ku kz same).symm ▸ mem_interior_iff_mem_nhds.mpr hu)
    have openD : ∀ᶠ u in 𝓝 z, u ∈ C → u ∈ D := by
      filter_upwards [hu,ct.continuousAt (cl.isOpen_compl.mem_nhds miss),
        ct.continuousAt (Ioo_mem_nhds lt gt)] with u near outside inside cu
      have hit : f u ∈ Icc (f a) (f b) := Ioo_subset_Icc_self inside
      obtain ⟨v,kv,eq⟩ := pc.intermediate_value ha hb ct.continuousOn hit
      have uv : v ∈ interior U := by_contra fun no => outside ⟨v,⟨kv,no⟩,eq⟩
      exact ⟨(loc ⟨sub kv,interior_subset uv⟩ ⟨phys cu,near⟩ eq) ▸ kv,hit⟩
    obtain ⟨u,⟨cu,no⟩,yes⟩ := ((mem_closure_iff_frequently.mp az).and_eventually openD).exists
    exact (no (yes cu)).elim
  have dy : y ∈ D := by
    by_contra bad
    have empty : C ∩ (A ∩ D) = ∅ := eq_empty_of_forall_notMem fun z hz =>
      bad (touch z hz.1 hz.2.1 hz.2.2 ▸ hz.2.2)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp m.con _ _ isClosed_closure closed cover
        empty with side|side
    · exact bad (touch x m.first (side m.first) dx ▸ dx)
    exact bad (side m.last)
  exact (m.keep isClosed_closure closed cover
    (fun z hz u hu => (touch z hz.1 hz.2.1 hz.2.2).trans (touch u hu.1 hu.2.1 hu.2.2).symm)
    dx dy).trans inter_subset_left

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointOrderTrap
