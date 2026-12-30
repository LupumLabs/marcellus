import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedContinuum

/-! # Two ends exhaust a connected component with local real coordinates

Only local injectivity into the real line is needed. Inside a minimal
compact connection, a small coordinate interval about any point other
than the two designated ends must meet the connection at *both* cuts.
Otherwise the interval could be excised. At the ends, connectedness
alone fills the one available side. The connection is therefore open
as well as closed in the ambient locus.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEnds

open Set Topology Filter JointMixedContinuum

set_option autoImplicit false
noncomputable section

variable {X : Type*} [TopologicalSpace X] {S K U : Set X} {a b x : X} {f : X → ℝ}

def Coordinate (S : Set X) (x : X) (f : X → ℝ) :=
  Continuous f ∧ ∃ U ∈ 𝓝 x, InjOn f (S ∩ U)

def Tip (S : Set X) (x : X) :=
  ∃ f, Coordinate S x f ∧ ∀ y ∈ S, f x ≤ f y

variable [T2Space X] [RegularSpace X]

private theorem window (ne : a ≠ b) (m : MinimalJoin a b K) (hx : x ∈ K)
    (ct : Continuous f) (hu : U ∈ 𝓝 x) (inj : InjOn f (K ∩ U)) :
    ∃ l r : ℝ, l < f x ∧ f x < r ∧
      ∀ u ∈ Ioo l (f x), ∀ v ∈ Ioo (f x) r,
        (u ∈ f '' (K ∩ U) ∨ v ∈ f '' (K ∩ U)) ∧
        (x ≠ a → x ≠ b → u ∈ f '' (K ∩ U) ∧ v ∈ f '' (K ∩ U)) := by
  have avoid (y : X) : {z | z = y → x = y} ∈ 𝓝 x := by
    by_cases h : x = y
    · exact Eventually.of_forall fun _ _ => h
    exact (eventually_ne_nhds h).mono fun _ no eq => (no eq).elim
  obtain ⟨B,hB,cl,sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hu (inter_mem (avoid a) (avoid b)))
  have bu : B ⊆ U := fun _ h => (sub h).1
  have here : x ∈ interior B := mem_interior_iff_mem_nhds.mpr hB
  have out : f x ∉ f '' (K ∩ (B \ interior B)) := by
    rintro ⟨y,⟨hy,h,off⟩,eq⟩
    have same := inj ⟨hy,bu h⟩ ⟨hx,mem_of_mem_nhds hu⟩ eq
    exact off (same.symm ▸ here)
  have cp : IsCompact (f '' (K ∩ (B \ interior B))) :=
    (m.compact.inter_right (cl.sdiff isOpen_interior)).image ct
  obtain ⟨l,r,⟨lo,hi⟩,miss⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (cp.isClosed.isOpen_compl.mem_nhds out)
  refine ⟨l,r,lo,hi,?_⟩
  intro u hu' v hv'
  let A := B ∩ f ⁻¹' Icc u v
  let D := (interior B ∩ f ⁻¹' Ioo u v)ᶜ
  have ca : IsClosed A := cl.inter (isClosed_Icc.preimage ct)
  have cd : IsClosed D := (isOpen_interior.inter (isOpen_Ioo.preimage ct)).isClosed_compl
  have cover : K ⊆ A ∪ D := fun y _ => or_iff_not_imp_right.mpr fun h =>
    let hy := not_not.mp (show ¬ y ∉ interior B ∩ f ⁻¹' Ioo u v from h)
    ⟨interior_subset hy.1,Ioo_subset_Icc_self hy.2⟩
  have ax : x ∈ A := ⟨interior_subset here,hu'.2.le,hv'.1.le⟩
  have dx : x ∉ D := fun h => h ⟨here,hu'.2,hv'.1⟩
  have da (h : x ≠ a) : a ∈ D := fun y => h ((sub (interior_subset y.1)).2.1 rfl)
  have db (h : x ≠ b) : b ∈ D := fun y => h ((sub (interior_subset y.1)).2.2 rfl)
  have edge (y) (hy : y ∈ K ∩ (A ∩ D)) : y ∈ K ∩ U ∧ (f y = u ∨ f y = v) := by
    obtain ⟨k,⟨hy,le,ge⟩,no⟩ := hy
    have int : y ∈ interior B := by
      by_contra bad
      exact miss (show f y ∈ Ioo l r from ⟨hu'.1.trans_le le,ge.trans_lt hv'.2⟩)
        ⟨y,⟨k,hy,bad⟩,rfl⟩
    exact ⟨⟨k,bu hy⟩,or_iff_not_imp_left.mpr fun e =>
      ge.eq_or_lt.resolve_right fun lt => no ⟨int,lt_of_le_of_ne le (Ne.symm e),lt⟩⟩
  have other : (K ∩ D).Nonempty := by
    by_cases ha : x = a
    · exact ⟨_,m.last,db (ha ▸ ne)⟩
    exact ⟨_,m.first,da ha⟩
  obtain ⟨z,hz⟩ := isPreconnected_closed_iff.mp m.con A D ca cd cover ⟨_,hx,ax⟩ other
  constructor
  · rcases edge z hz with ⟨inU,h|h⟩
    · exact .inl ⟨z,inU,h⟩
    exact .inr ⟨z,inU,h⟩
  intro ha hb
  have rich : ¬ (K ∩ (A ∩ D)).Subsingleton :=
    fun small => dx (m.keep ca cd cover small (da ha) (db hb) hx)
  have hit (t w : ℝ) (ends : ∀ y ∈ K ∩ (A ∩ D), f y = t ∨ f y = w) :
      t ∈ f '' (K ∩ U) := by
    by_contra missing
    have forced (y) (hy : y ∈ K ∩ (A ∩ D)) : f y = w :=
      (ends y hy).resolve_left fun e => missing ⟨y,(edge _ hy).1,e⟩
    exact rich fun _ hy _ hz' =>
      inj (edge _ hy).1 (edge _ hz').1 ((forced _ hy).trans (forced _ hz').symm)
  exact ⟨hit u v fun _ h => (edge _ h).2,hit v u fun _ h => (edge _ h).2.symm⟩

private theorem interior_point (ne : a ≠ b) (m : MinimalJoin a b K) (sub : K ⊆ S)
    (hx : x ∈ K) (ha : x ≠ a) (hb : x ≠ b) (localize : ∃ f, Coordinate S x f) :
    (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ K) ∧ ¬ Tip S x := by
  have test {g} (c : Coordinate S x g) :
      (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ K) ∧ ∃ y ∈ S, g y < g x := by
    obtain ⟨ct,U,hu,inj⟩ := c
    obtain ⟨l,r,lo,hi,h⟩ := window ne m hx ct hu (inj.mono (inter_subset_inter sub Subset.rfl))
    obtain ⟨u,lu,ux⟩ := exists_between lo
    obtain ⟨v,xv,vr⟩ := exists_between hi
    obtain ⟨w,hw,eq⟩ := ((h u ⟨lu,ux⟩ v ⟨xv,vr⟩).2 ha hb).1
    refine ⟨?_,w,sub hw.1,eq.trans_lt ux⟩
    filter_upwards [hu,ct.continuousAt.eventually (Ioo_mem_nhds lo hi)] with y hy h' sy
    have image : g y ∈ g '' (K ∩ U) := by
      rcases lt_trichotomy (g y) (g x) with lt|same|gt
      · exact ((h _ ⟨h'.1,lt⟩ _ ⟨xv,vr⟩).2 ha hb).1
      · exact ⟨_,⟨hx,mem_of_mem_nhds hu⟩,same.symm⟩
      exact ((h _ ⟨lu,ux⟩ _ ⟨gt,h'.2⟩).2 ha hb).2
    obtain ⟨z,hz,e⟩ := image
    exact (inj ⟨sub hz.1,hz.2⟩ ⟨sy,hy⟩ e) ▸ hz.1
  refine ⟨(test localize.choose_spec).1,?_⟩
  rintro ⟨g,c,bottom⟩
  obtain ⟨y,sy,lt⟩ := (test c).2
  exact lt.not_ge (bottom _ sy)

private theorem boundary_point (ne : a ≠ b) (m : MinimalJoin a b K) (sub : K ⊆ S)
    (hx : x ∈ K) (tip : Tip S x) : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ K := by
  obtain ⟨f,⟨ct,U,hu,inj⟩,low⟩ := tip
  obtain ⟨l,r,lo,hi,h⟩ := window ne m hx ct hu (inj.mono (inter_subset_inter sub Subset.rfl))
  obtain ⟨u,lu,ux⟩ := exists_between lo
  have miss : u ∉ f '' (K ∩ U) := by
    rintro ⟨w,hw,rfl⟩
    exact ux.not_ge (low w (sub hw.1))
  filter_upwards [hu,ct.continuousAt.eventually (gt_mem_nhds hi)] with y hy lt sy
  rcases (low y sy).eq_or_lt with eq|gt
  · exact (inj ⟨sub hx,mem_of_mem_nhds hu⟩ ⟨sy,hy⟩ eq) ▸ hx
  obtain ⟨z,hz,e⟩ := (h u ⟨lu,ux⟩ _ ⟨gt,lt⟩).1.resolve_left miss
  exact (inj ⟨sub hz.1,hz.2⟩ ⟨sy,hy⟩ e) ▸ hz.1

/-- When the same real coordinate works everywhere on a compact
connection, it orders the entire connection. -/
theorem ordered [NormalSpace X] (cp : IsCompact K) (pc : IsPreconnected K) (ct : Continuous f)
    (coord : ∀ x ∈ K, Coordinate K x f) : InjOn f K := by
  intro a ha b hb eq
  by_contra ne
  obtain ⟨T,sub,m⟩ := extract cp pc ha hb
  have span (x : X) (hx : x ∈ T) :
      (∃ y ∈ T, f y < f x) ∨ (∃ y ∈ T, f x < f y) := by
    obtain ⟨U,hu,inj⟩ := (coord x (sub hx)).2
    obtain ⟨l,r,left,right,win⟩ := window ne m hx ct hu
      (inj.mono (inter_subset_inter sub Subset.rfl))
    obtain ⟨u,lu,ux⟩ := exists_between left
    obtain ⟨v,xv,vr⟩ := exists_between right
    rcases (win u ⟨lu,ux⟩ v ⟨xv,vr⟩).1 with ⟨y,h,rfl⟩|⟨y,h,rfl⟩
    · exact .inl ⟨y,h.1,ux⟩
    exact .inr ⟨y,h.1,xv⟩
  have interior (x : X) (hx : x ∈ T) (diff : f x ≠ f a) :
      (∃ y ∈ T, f y < f x) ∧ (∃ y ∈ T, f x < f y) := by
    obtain ⟨U,hu,inj⟩ := (coord x (sub hx)).2
    obtain ⟨l,r,left,right,win⟩ := window ne m hx ct hu
      (inj.mono (inter_subset_inter sub Subset.rfl))
    obtain ⟨u,lu,ux⟩ := exists_between left
    obtain ⟨v,xv,vr⟩ := exists_between right
    obtain ⟨⟨y,hy,rfl⟩,z,hz,rfl⟩ := (win u ⟨lu,ux⟩ v ⟨xv,vr⟩).2
      (fun h => diff (congrArg f h)) (fun h => diff ((congrArg f h).trans eq.symm))
    exact ⟨⟨y,hy.1,ux⟩,z,hz.1,xv⟩
  rcases span a m.first with ⟨x,hx,low⟩|⟨x,hx,high⟩
  · obtain ⟨y,hy,least⟩ := m.compact.exists_isMinOn ⟨x,hx⟩ ct.continuousOn
    obtain ⟨z,hz,lt⟩ := (interior y hy ((least hx).trans_lt low).ne).1
    exact lt.not_ge (least hz)
  obtain ⟨y,hy,great⟩ := m.compact.exists_isMaxOn ⟨x,hx⟩ ct.continuousOn
  obtain ⟨z,hz,gt⟩ := (interior y hy (high.trans_le (great hx)).ne').2
  exact gt.not_ge (great hz)

/-- A compact connection between distinct ends fills their component.
Even an end at the other boundary of a time interval is excluded. -/
theorem pair [NormalSpace X] (coords : ∀ y ∈ S, ∃ f, Coordinate S y f) (ne : a ≠ b)
    (ta : Tip S a) (tb : Tip S b) (sub : K ⊆ S) (cp : IsCompact K)
    (con : IsConnected K) (ha : a ∈ K) (hb : b ∈ K) :
    K = connectedComponentIn S a ∧ (∀ y ∈ K, Tip S y → y = a ∨ y = b) ∧
      Disjoint K (closure (S \ K)) := by
  obtain ⟨T,st,m⟩ := extract cp con.2 ha hb
  have ts := st.trans sub
  have obs (y) (hy : y ∈ T) : (∀ᶠ z in 𝓝 y, z ∈ S → z ∈ T) ∧ (Tip S y → y = a ∨ y = b) := by
    by_cases left : y = a
    · exact ⟨boundary_point ne m ts hy (left.symm ▸ ta),fun _ => .inl left⟩
    by_cases right : y = b
    · exact ⟨boundary_point ne m ts hy (right.symm ▸ tb),fun _ => .inr right⟩
    have ht := interior_point ne m ts hy left right (coords y (ts hy))
    exact ⟨ht.1,fun h => (ht.2 h).elim⟩
  have apart : Disjoint T (closure (S \ T)) := by
    apply disjoint_left.mpr
    intro y hy touch
    obtain ⟨z,⟨sz,no⟩,keep⟩ :=
      ((mem_closure_iff_frequently.mp touch).and_eventually (obs y hy).1).exists
    exact no (keep sz)
  have all : connectedComponentIn S a ⊆ T := by
    have cover : connectedComponentIn S a ⊆ T ∪ closure (S \ T) := by
      intro y hy
      exact or_iff_not_imp_left.mpr fun h => subset_closure ⟨connectedComponentIn_subset _ _ hy,h⟩
    exact (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      _ _ m.compact.isClosed isClosed_closure cover (by rw [apart.inter_eq,inter_empty])).resolve_right
      fun bad => disjoint_left.mp apart m.first (bad (mem_connectedComponentIn (sub ha)))
  have inK := con.2.subset_connectedComponentIn ha sub
  exact ⟨inK.antisymm (all.trans st),fun y hy => (obs y (all (inK hy))).2,
    (st.antisymm (inK.trans all)) ▸ apart⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedEnds
