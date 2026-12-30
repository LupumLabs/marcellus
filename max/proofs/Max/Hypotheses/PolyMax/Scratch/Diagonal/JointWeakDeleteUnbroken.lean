import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContinuation

/-! # Exactly which initial labels persist at a fixed time

This records only the trajectories continuing regularly from the
initial slice. The list decreases by the actual first arrivals, with
no debit for components born later.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteUnbroken

open Electrostatics SignSpread Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteFirst JointWeakDeleteMerge
open JointWeakDeleteSafe JointWeakDeleteGeneric JointWeakDeleteArrival
open JointWeakDeleteIndex JointWeakDeleteMultiplicity JointWeakDeleteInventory
open JointWeakDeleteTips JointWeakDeleteEarliest JointWeakDeleteStops
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n}
  {r : Ready p q} {d : Directed q i j} {t s : unitInterval} {x y : Space}

def list (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (t : unitInterval) :=
  (all p q).filter fun x => ∃ z, At p q i j t x z

theorem at_time (r : Ready p q) :
    x ∈ list p q i j t ↔ ∃ z, At p q i j t x z := by
  rw [list,Finset.mem_filter]
  exact and_iff_right_of_imp fun h =>
    (JointWeakDeletePartition.member r.prepared.initial).mpr h.choose_spec.choose.1

theorem alive (r : Ready p q) (d : Directed q i j) :
    x ∈ list p q i j t ↔ x ∈ all p q ∧ ¬ ∃ u z, u ≤ t ∧ Hits p q i j u z x := by
  rw [at_time r,JointWeakDeletePartition.member r.prepared.initial]
  constructor
  · rintro ⟨z,h,on⟩
    refine ⟨h.1,?_⟩
    rintro ⟨u,_,le,_,f⟩
    have v : t ∈ Prod.fst '' arc h (merge q i j) := ⟨_,on,rfl⟩
    rw [f.2] at v
    exact le.not_gt v
  rintro ⟨eq,no⟩
  have h := r.prepared.initial x eq
  rcases classify h (compact r.prepared.inj r.prepared.active r.net d h) with ⟨z,on⟩|⟨u,z,f⟩
  · rcases (unitInterval.le_one t).eq_or_lt with one|lt
    · have eq : t = 1 := Subtype.ext one
      subst t
      exact ⟨z,h,on⟩
    obtain ⟨⟨a,b⟩,hb,ea⟩ := reach (subset_closure on) lt
    change a = t at ea
    exact ⟨b,h,ea ▸ hb⟩
  have lt : t < u := lt_of_not_ge fun le => no ⟨u,z,le,h,f⟩
  obtain ⟨⟨a,b⟩,hb,ea⟩ := reach f.1 lt
  change a = t at ea
  exact ⟨b,h,ea ▸ hb⟩

theorem right (r : Ready p q) (d : Directed q i j) (t : unitInterval) :
    ∀ᶠ s in 𝓝[≥] t, list p q i j s = list p q i j t := by
  have keep (x : list p q i j t) : ∀ᶠ s in 𝓝 t, x.val ∈ list p q i j s := by
    obtain ⟨_,h⟩ := (at_time r).mp x.property
    exact (JointWeakDeleteContinuation.persists h).mono fun _ ok => (at_time r).mpr ok
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_all.mpr keep),self_mem_nhdsWithin]
    with s good le
  refine Finset.Subset.antisymm ?_ (fun x hx => good ⟨x,hx⟩)
  intro x hx
  obtain ⟨old,no⟩ := (alive r d).mp hx
  refine (alive r d).mpr ⟨old,?_⟩
  rintro ⟨u,z,ut,h⟩
  exact no ⟨u,z,ut.trans le,h⟩

theorem first (f : Earliest r d t y) :
    list p q i j t = all p q \ incoming p q i j (t,y) := by
  ext x
  rw [alive r d,Finset.mem_sdiff,hit r]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨s,z,le,h,g⟩
    rcases place r d g with e|⟨rfl,_⟩
    · have eq := times r d ((mem r d (u := (s,z))).mpr ⟨e,x,h,g⟩) f.1
        (le_antisymm le (f.2 (s,z) ((mem r d).mpr ⟨e,x,h,g⟩)))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨h,g⟩
    exact (le.not_gt ((mem r d).mp f.1).1.1.2).elim
  exact fun h => ⟨t,y,le_rfl,h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteUnbroken
