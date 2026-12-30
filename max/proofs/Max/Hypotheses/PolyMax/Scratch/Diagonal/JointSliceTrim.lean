import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceChange

/-! # Trim only the set to be covered by the detector

Select one arbitrary positive observation per trajectory. A common
closed interval contains them all and avoids both endpoint times.
The connectivity argument still uses the original whole trajectories.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTrim

open Set JointSliceNetwork JointSlicePanel JointSliceCharge JointSliceChange
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {X α : Type*} [TopologicalSpace X] {C : α → Region X} {T : Finset α}
  {A : Region X} {Y : ℝ → Set X} {k : ℕ}

theorem trim (ne : T.Nonempty) (compact : ∀ a ∈ T, IsCompact (C a))
    (con : ∀ a ∈ T, IsPreconnected (C a)) (start : ∀ a ∈ T, ∃ x, (0,x) ∈ C a)
    (low : ∀ a ∈ T, window (C a) OpenTime ⊆ A)
    (inside : ∀ t ∈ OpenTime, fiber A t ⊆ Y t)
    (few : ∀ a ∈ T, ∃ w ∈ C a, w.1 ∈ OpenTime ∧ population T C Y w ≤ k) :
    ∃ (J : Set ℝ) (S : Region X) (w : α → ℝ × X), J ⊆ OpenTime ∧ Convex ℝ J ∧
      IsCompact S ∧ S ⊆ A ∧ Observations T C w S Y J k := by
  obtain ⟨x,_⟩ := start ne.choose ne.choose_spec
  letI : Nonempty (ℝ × X) := ⟨(0,x)⟩
  choose! w hw ht h using few
  obtain ⟨a,ha,lo⟩ := T.exists_min_image (fun u => (w u).1) ne
  obtain ⟨b,hb,hi⟩ := T.exists_max_image (fun u => (w u).1) ne
  let J := Icc (w a).1 (w b).1
  let S := ⋃ u ∈ T, window (C u) J
  have sub : J ⊆ OpenTime := Icc_subset_Ioo (ht a ha).1 (ht b hb).2
  have cp : IsCompact S := T.finite_toSet.isCompact_biUnion fun u hu =>
    (compact u hu).inter_right (isClosed_Icc.preimage continuous_fst)
  have sa : S ⊆ A := by
    intro z hz
    obtain ⟨u,hu,hit⟩ := mem_iUnion₂.mp hz
    exact low u hu ⟨hit.1,sub hit.2⟩
  refine ⟨J,S,w,sub,convex_Icc ..,cp,sa,con,?_,fun u hu _ hz => mem_iUnion₂.mpr ⟨u,hu,hz⟩,
    fun t ts _ hz => inside t (sub ts) (sa hz),fun u hu => ⟨lo u hu,hi u hu⟩,hw,h⟩
  intro u hu
  obtain ⟨z,hz⟩ := start u hu
  exact ⟨(0,z),hz,fun t ts => (sub ts).1⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceTrim
