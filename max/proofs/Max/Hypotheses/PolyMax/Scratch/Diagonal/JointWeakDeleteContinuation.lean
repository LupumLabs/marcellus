import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCompact

/-! # Regular roots at the first singular slice come from old starts

Proximity to a point on a regular component determines membership in
that component for any nearby equilibrium. Time openness gives both
a backward extension from a regular root and a forward continuation
of a surviving initial label.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContinuation

open Electrostatics SignSpread Graph Set Filter Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSafe
open JointWeakDeleteGeneric JointWeakDeleteEarliest JointWeakDeleteStops

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n}
  {r : Ready p q} {d : Directed q i j} {t : unitInterval} {x y z : Space}

theorem regular (reg : Nondegenerate p (w q Q t) y) :
    ∀ᶠ a : unitInterval × Space in 𝓝 (t,y),
      Equilibrium p (w q Q a.1) a.2 → Nondegenerate p (w q Q a.1) a.2 := by
  obtain ⟨g,_,_,stay,uniq⟩ := JetPersistence.persistence_unique_at
    (F := field p) (Transport.smooth _ reg.1.1) reg.1.2 reg.2
  have ct : Continuous (fun a : unitInterval × Space => w q Q a.1) :=
    (JointWeakDeleteRoute.cont q Q).comp continuous_fst
  filter_upwards [ct.continuousAt.eventually stay,
    (ct.prodMk continuous_snd).continuousAt.eventually uniq] with a ok hit root
  exact ⟨root,by rw [← hit.mp root.2]; exact ok.2⟩

theorem nearby (on : At p q i j t x y) :
    ∀ᶠ a : unitInterval × Space in 𝓝 (t,y),
      Equilibrium p (w q (merge q i j) a.1) a.2 → At p q i j a.1 x a.2 := by
  obtain ⟨h,point⟩ := on
  have ch := chart (p := p) (JointWeakDeleteRoute.cont q (merge q i j))
  obtain ⟨U,op,eq⟩ := isOpen_induced_iff.mp (Interval.components ch (base h (merge q i j)))
  have inside : (t,y) ∈ U := by
    obtain ⟨a,ha,hit⟩ := point
    rw [← eq] at ha
    exact hit ▸ (show a.val ∈ U from ha)
  filter_upwards [op.mem_nhds inside,regular (JointWeakDeleteRoute.regular point)]
    with a mem good root
  exact ⟨h,⟨a,good root⟩,by rw [← eq]; exact mem,rfl⟩

theorem persists (on : At p q i j t x y) :
    ∀ᶠ s in 𝓝 t, ∃ u, At p q i j s x u := by
  obtain ⟨h,a,ha,eq⟩ := on
  have ch := chart (p := p) (JointWeakDeleteRoute.cont q (merge q i j))
  have near := (ch.isOpenMap _ (Interval.components ch (base h (merge q i j)))).mem_nhds
    (show t ∈ time '' connectedComponent (base h (merge q i j)) from
      ⟨a,ha,congrArg Prod.fst eq⟩)
  filter_upwards [near] with s hit
  obtain ⟨b,hb,rfl⟩ := hit
  exact ⟨b.val.2,h,b,hb,rfl⟩

theorem old (f : Earliest r d t y) (full : DeleteStart.Full p q)
    (reg : Nondegenerate p (w q (merge q i j) t) z) : ∃ x, At p q i j t x z := by
  let Q := merge q i j
  let a : solutions p (w q Q) := ⟨(t,z),reg⟩
  have ch := chart (p := p) (JointWeakDeleteRoute.cont q Q)
  have near := (ch.isOpenMap _ (Interval.components ch a)).mem_nhds
    (show t ∈ time '' connectedComponent a from ⟨a,mem_connectedComponent,rfl⟩)
  haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,((mem r d).mp f.1).1.1.1⟩
  obtain ⟨s,⟨b,hb,rfl⟩,lt⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds near)
    (self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t))
  obtain ⟨x,h,c,hc,hit⟩ := (slice (earlier f lt) full).2 b.val.2 b.property.1
  have eq : c = b := Subtype.ext hit
  subst c
  refine ⟨x,h,a,?_,rfl⟩
  rw [connectedComponent_eq hc,← connectedComponent_eq hb]
  exact mem_connectedComponent

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteContinuation
