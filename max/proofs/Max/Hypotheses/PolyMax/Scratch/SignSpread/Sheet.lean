import Max.Hypotheses.PolyMax.Scratch.SignSpread.Interval

/-! # A local homeomorphism to a real interval is one-to-one on components

Overlapping connected charts glue because the two inverse sections
agree at one point of the overlap of their time intervals. That
intersection is itself an interval. The maximal chart through one
point is therefore both open and closed. No compactness assumption
on the domain or the component is needed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Sheet

open Set Topology Function

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] {f : X → unitInterval} {U V : Set X} {x y z : X}

structure Patch (f : X → unitInterval) (U : Set X) : Prop where
  op : IsOpen U
  con : IsPreconnected U
  inj : InjOn f U

theorem around (map : IsLocalHomeomorph f) (x : X) : ∃ U, Patch f U ∧ x ∈ U := by
  obtain ⟨e,mem,eq⟩ := map x
  let a : e.source := ⟨x,mem⟩
  have chart : IsLocalHomeomorph (e.source.restrict f) :=
    map.comp e.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let C := connectedComponent a
  have op : IsOpen C := Interval.components chart a
  refine ⟨Subtype.val '' C,⟨e.open_source.isOpenMap_subtype_val _ op,
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_⟩,
    ⟨a,mem_connectedComponent,rfl⟩⟩
  rw [eq]
  exact e.injOn.mono fun _ h => by obtain ⟨u,_,rfl⟩ := h; exact u.property

theorem inverse [Nonempty X] (map : IsLocalHomeomorph f) (h : Patch f U) :
    ContinuousOn (invFunOn f U) (f '' U) :=
  IsOpenMap.continuousOn_image_of_leftInvOn
    (show IsOpenMap (U.restrict f) from map.isOpenMap.comp h.op.isOpenMap_subtype_val)
    h.inj.leftInvOn_invFunOn

variable [T2Space X]

theorem cross (map : IsLocalHomeomorph f) (a : Patch f U) (b : Patch f V)
    (ux : x ∈ U) (vx : x ∈ V) (uy : y ∈ U) (vz : z ∈ V) (eq : f y = f z) : y = z := by
  letI : Nonempty X := ⟨x⟩
  have con := ((a.con.image _ map.continuous.continuousOn).ordConnected.inter
    (b.con.image _ map.continuous.continuousOn).ordConnected).isPreconnected
  have same : EqOn (invFunOn f U) (invFunOn f V) ((f '' U) ∩ (f '' V)) := by
    refine (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn map.isLocallyInjective con
      ((inverse map a).mono inter_subset_left) ((inverse map b).mono inter_subset_right) ?_
      (a := f x) ⟨mem_image_of_mem _ ux,mem_image_of_mem _ vx⟩ ?_
    · exact fun _ ht => (invFunOn_eq ht.1).trans (invFunOn_eq ht.2).symm
    exact (a.inj.leftInvOn_invFunOn ux).trans (b.inj.leftInvOn_invFunOn vx).symm
  have atY := same (show f y ∈ (f '' U) ∩ (f '' V) from
    ⟨mem_image_of_mem _ uy,⟨z,vz,eq.symm⟩⟩)
  rwa [a.inj.leftInvOn_invFunOn uy,eq,b.inj.leftInvOn_invFunOn vz] at atY

theorem glue (map : IsLocalHomeomorph f) (a : Patch f U) (b : Patch f V)
    (ux : x ∈ U) (vx : x ∈ V) : Patch f (U ∪ V) := by
  refine ⟨a.op.union b.op,IsPreconnected.union x ux vx a.con b.con,?_⟩
  rintro y (yU|yV) z (zU|zV) eq
  · exact a.inj yU zU eq
  · exact cross map a b ux vx yU zV eq
  · exact cross map b a vx ux yV zU eq
  exact b.inj yV zV eq

def reach (f : X → unitInterval) (x : X) := {y | ∃ U, Patch f U ∧ x ∈ U ∧ y ∈ U}

theorem covers (map : IsLocalHomeomorph f) (x : X) :
    connectedComponent x ⊆ reach f x := by
  have op : IsOpen (reach f x) := by
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨U,h,ux,uy⟩
    exact ⟨U,fun _ u => ⟨U,h,ux,u⟩,h.op,uy⟩
  have co : IsOpen (reach f x)ᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U,h,uy⟩ := around map y
    refine ⟨U,?_,h.op,uy⟩
    rintro z uz ⟨V,g,vx,vz⟩
    exact hy ⟨U ∪ V,glue map h g uz vz,.inr vx,.inl uy⟩
  obtain ⟨U,h,ux⟩ := around map x
  have both : IsClopen (reach f x) := ⟨isOpen_compl_iff.mp co,op⟩
  exact both.connectedComponent_subset ⟨U,h,ux,ux⟩

theorem injective (map : IsLocalHomeomorph f) (x : X) :
    InjOn f (connectedComponent x) := by
  intro y ay z az eq
  obtain ⟨U,a,ux,uy⟩ := covers map x ay
  obtain ⟨V,b,vx,vz⟩ := covers map x az
  exact cross map a b ux vx uy vz eq

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Sheet
