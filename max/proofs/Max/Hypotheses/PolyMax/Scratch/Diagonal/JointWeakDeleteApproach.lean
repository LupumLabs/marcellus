import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteArrival

/-! # The whole open branch converges to its first obstruction

Compactness and uniqueness of the fiber turn
a subsequential hit into convergence. A finite collection ending there can thus be
compared on every sufficiently late regular slice before that time.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteApproach

open Electrostatics Set Topology Filter
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips
open JointWeakDeleteFirst JointWeakDeleteGeneric JointWeakDeleteArrival

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x y : Space}
  {h : Nondegenerate p q x} {t : unitInterval}

theorem near (r : Ready p q) (d : Directed q i j) (f : First h (merge q i j) t y)
    {U : Set Space} (hu : U ∈ 𝓝 y) :
    ∀ᶠ s in 𝓝 t, ∀ z, (s,z) ∈ closure (arc h (merge q i j)) → z ∈ U := by
  let A := closure (arc h (merge q i j))
  have cp : IsCompact A :=
    JointWeakDeleteRoute.compact r.prepared.inj r.prepared.active r.net d h
  have small := cp.inter_right (isOpen_interior.isClosed_compl.preimage
    (continuous_snd : Continuous (Prod.snd : unitInterval × Space → Space))
    (t := (interior U)ᶜ))
  have miss : t ∉ Prod.fst '' (A ∩ Prod.snd ⁻¹' (interior U)ᶜ) := by
    rintro ⟨⟨s,z⟩,⟨hit,out⟩,eq⟩
    change s = t at eq
    subst s
    have same := equal r d f ⟨hit,f.2⟩
    exact out (show z ∈ interior U from same ▸ mem_interior_iff_mem_nhds.mpr hu)
  filter_upwards [(small.image continuous_fst).isClosed.isOpen_compl.mem_nhds miss] with s hs z hz
  by_contra out
  exact hs ⟨(s,z),⟨hz,fun inside => out (interior_subset inside)⟩,rfl⟩

theorem before (r : Ready p q) (d : Directed q i j) (f : First h (merge q i j) t y)
    {U : Set Space} (hu : U ∈ 𝓝 y) :
    ∀ᶠ s in 𝓝[<] t, ∃ z ∈ U, (s,z) ∈ arc h (merge q i j) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (near r d f hu),self_mem_nhdsWithin] with s hs lt
  obtain ⟨⟨u,z⟩,on,eq⟩ := reach f.1 (show s < t from lt)
  change u = s at eq
  subst u
  exact ⟨z,hs _ (subset_closure on),on⟩

theorem together (r : Ready p q) (d : Directed q i j)
    {A : Finset Space} (hits : ∀ v ∈ A, ∃ hv : Nondegenerate p q v,
      First hv (merge q i j) t y) {U : Set Space} (hu : U ∈ 𝓝 y) :
    ∀ᶠ s in 𝓝[<] t, ∃ f : A → Space, Function.Injective f ∧
      ∀ v, f v ∈ U ∧ ∃ hv : Nondegenerate p q v.val, (s,f v) ∈ arc hv (merge q i j) := by
  choose h endpt using fun a : A => hits a a.property
  filter_upwards [eventually_all.mpr fun a => before r d (endpt a) hu] with s good
  choose f inside points using good
  refine ⟨f,?_,fun a => ⟨inside a,h a,points a⟩⟩
  intro a b same
  apply Subtype.ext
  apply separate (points a) (h := h a) (g := h b)
  rw [same]
  exact points b

theorem bill (r : Ready p q) (d : Directed q i j) (ht : 0 < t)
    {A : Finset Space} (hits : ∀ v ∈ A, ∃ hv : Nondegenerate p q v,
      First hv (merge q i j) t y) {U : Set Space} (hu : U ∈ 𝓝 y) {k : ℕ}
    (cap : ∀ᶠ s in 𝓝[<] t, {z ∈ U | Equilibrium p (w q (merge q i j) s) z}.encard ≤ k) :
    A.card ≤ k := by
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,⟨f,inj,ok⟩,le⟩ := ((together r d hits hu).and cap).exists
  have maps : MapsTo f univ {z ∈ U | Equilibrium p (w q (merge q i j) s) z} := by
    intro v _
    obtain ⟨inside,_,on⟩ := ok v
    exact ⟨inside,(JointWeakDeleteRoute.regular on).1⟩
  have bound := (encard_le_encard_of_injOn maps inj.injOn).trans le
  rw [encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_coe] at bound
  exact_mod_cast bound

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteApproach
