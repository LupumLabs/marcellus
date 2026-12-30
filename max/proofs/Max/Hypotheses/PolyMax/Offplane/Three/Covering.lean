import Mathlib.Topology.Homotopy.Lifting

/-! # Injectivity from a covering of a simply connected set

A map F that is a covering over a set A of its codomain, with A simply
connected and locally path connected and the source Hausdorff, is
injective on every preconnected set S that it maps into A
(`Covering.injOn`). The inclusion of A lifts through any point x of S
to a continuous section σ of F over A with σ (F x) = x. The points e of
S with σ (F e) = e form a set that is closed in S, as the source is
Hausdorff, and open in S, as F is injective near each point. It holds
x, so it is all of S, and two points of S with one image are both the
value of σ there.

Two ways to get a covering. A closed map with finite fibres over A that
is a homeomorphism near each point of the preimage of A is a covering
over A (`Covering.injOn_of_closed`). Let F be continuous on a compact
set K of a Hausdorff space, into a Hausdorff space, and let the points
of K that F maps into A form an open set, near each point of which F
agrees with a homeomorphism. Then the restriction of F to K is a
covering over A, and F is injective on each preconnected set of such
points (`Covering.injOn_of_isCompact`). Outside K the map is free.

For a continuous map on a compact space, into a Hausdorff space, that
is a homeomorphism near each point of a set K, a preconnected set C of
the codomain that misses the image of the complement of K and holds one
point outside the range of F misses the image of K
(`Covering.disjoint_image`): the range is closed, as the codomain is
Hausdorff, and within C it is open.

The two combine (`Covering.injOn_of_frontier`). Let K be an open set
with compact closure in a Hausdorff space, and F continuous on the
closure, into a Hausdorff space, and near each point of K equal to a
homeomorphism. Let C be a preconnected set of the codomain that misses
the image of the frontier of K, holds a point outside the image of the
closure of K, and has the image of the frontier in its closure. If the
complement of the closure of C is simply connected and locally path
connected, F is injective on each preconnected subset of K. Here C plays
the outside of the image of the frontier and the complement of its
closure the inside. That such a C exists is a hypothesis.

With no connectedness of the source, one point of A with a single point
over it suffices. Let F be a covering over a simply connected, locally
path connected set A, with at most one point over some point a of A.
Then F is injective on the preimage of A
(`Covering.injOn_of_subsingleton`), with no Hausdorff condition on the
source: the sections of F over A through two points with one image both
pass through the point over a, so they are one section by uniqueness of
lifts. Let F be continuous on a compact set K of a Hausdorff space, into
a Hausdorff space, let the points of K that F maps into A form an open
set, near each point of which F agrees with a homeomorphism, and let A
be simply connected and locally path connected. If K has at most one
point over some point of A, then F is injective on the points of K that
it maps into A (`Covering.injOn_of_isCompact_subsingleton`).
-/

namespace Max.Hypotheses.PolyMax.Offplane.Covering

open Set Topology

set_option autoImplicit false

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {F : E → X} {A : Set X}

/-- A map that is a covering over a simply connected, locally path connected set A, from a
Hausdorff space, is injective on each preconnected set that it maps into A. -/
theorem injOn [T2Space E] (cov : IsCoveringMapOn F A) [SimplyConnectedSpace A]
    [LocPathConnectedSpace A] {S : Set E} (conn : IsPreconnected S) (sub : S ⊆ F ⁻¹' A) :
    InjOn F S := by
  intro x hx y hy e
  obtain ⟨σ,⟨hσ,lift⟩,-⟩ := cov.existsUnique_continuousMap_lifts
    (⟨Subtype.val,continuous_subtype_val⟩ : C(A, X)) (a₀ := ⟨F x,sub hx⟩) (e₀ := x) rfl
    fun a => a.2
  have val (a : A) : F (σ a) = a := congrFun lift a
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp conn
  have cF : Continuous fun e : S => (⟨F e,sub e.2⟩ : A) :=
    (continuousOn_iff_continuous_restrict.mp (cov.continuousOn.mono sub)).subtype_mk _
  have cg : Continuous fun e : S => σ ⟨F e,sub e.2⟩ := σ.continuous.comp cF
  have clopen : IsClopen {e : S | σ ⟨F e,sub e.2⟩ = e} := by
    refine ⟨isClosed_eq cg continuous_subtype_val,isOpen_iff_mem_nhds.mpr fun e₀ he₀ => ?_⟩
    obtain ⟨φ,hφ,eq⟩ := cov.isLocalHomeomorphOn e₀ (sub e₀.2)
    have fix : σ ⟨F e₀,sub e₀.2⟩ = e₀ := he₀
    have h1 : ∀ᶠ e : S in 𝓝 e₀, σ ⟨F e,sub e.2⟩ ∈ φ.source :=
      cg.continuousAt.eventually
        (φ.open_source.mem_nhds (show σ ⟨F e₀,sub e₀.2⟩ ∈ φ.source by rw [fix]; exact hφ))
    have h2 : ∀ᶠ e : S in 𝓝 e₀, (e : E) ∈ φ.source :=
      continuous_subtype_val.continuousAt.eventually (φ.open_source.mem_nhds hφ)
    filter_upwards [h1,h2] with e m1 m2
    refine φ.injOn m1 m2 ?_
    rw [← eq,val]
  have all := clopen.eq_univ ⟨⟨x,hx⟩,hσ⟩
  have hy' : σ ⟨F y,sub hy⟩ = y := (Set.ext_iff.mp all ⟨y,hy⟩).mpr trivial
  rw [← hy',← hσ]
  exact congrArg σ (Subtype.ext e)

/-- A closed map with finite fibres over A that is a homeomorphism near each point of the
preimage of A, from a Hausdorff space, is injective on each preconnected set that it maps
into A, when A is simply connected and locally path connected. -/
theorem injOn_of_closed [T2Space E] (closed : IsClosedMap F)
    (fin : ∀ a ∈ A, (F ⁻¹' {a}).Finite)
    (loc : ∀ e ∈ F ⁻¹' A, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧ φ = F)
    [SimplyConnectedSpace A] [LocPathConnectedSpace A] {S : Set E} (conn : IsPreconnected S)
    (sub : S ⊆ F ⁻¹' A) : InjOn F S :=
  injOn (closed.isCoveringMapOn_of_openPartialHomeomorph fin loc) conn sub

/-- An open partial homeomorphism with source in K, as one of the subtype K whose map is a
given map G that agrees with it on the source. -/
private noncomputable def lift {K : Set E} (φ : OpenPartialHomeomorph E X)
    (sub : φ.source ⊆ K) (k₀ : K) (G : K → X) (eq : ∀ k : K, (k : E) ∈ φ.source → φ k = G k) :
    OpenPartialHomeomorph K X where
  toFun := G
  invFun P := open Classical in if h : φ.symm P ∈ K then ⟨φ.symm P,h⟩ else k₀
  source := Subtype.val ⁻¹' φ.source
  target := φ.target
  map_source' k hk := by
    rw [← eq k hk]
    exact φ.map_source hk
  map_target' P hP := by
    rw [dif_pos (sub (φ.map_target hP))]
    exact φ.map_target hP
  left_inv' k hk := by
    have e : φ.symm (G k) = k := by
      rw [← eq k hk]
      exact φ.left_inv hk
    rw [dif_pos (e ▸ k.2)]
    exact Subtype.ext e
  right_inv' P hP := by
    rw [dif_pos (sub (φ.map_target hP)),← eq _ (φ.map_target hP)]
    exact φ.right_inv hP
  open_source := φ.open_source.preimage continuous_subtype_val
  open_target := φ.open_target
  continuousOn_toFun :=
    (φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h).congr
      fun k hk => (eq k hk).symm
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine φ.continuousOn_symm.congr fun P hP => ?_
    simp only [Function.comp_apply]
    rw [dif_pos (sub (φ.map_target hP))]

/-- Let F be continuous on a compact set K of a Hausdorff space, into a Hausdorff space. If the
points of K that F maps into A form an open set, and near each of them F agrees with an open
partial homeomorphism on its source, then the restriction of F to K is a covering over A. -/
private theorem isCoveringMapOn_restrict [T2Space E] [T2Space X] {K : Set E}
    (compact : IsCompact K) (cont : ContinuousOn F K) (opn : IsOpen (K ∩ F ⁻¹' A))
    (loc : ∀ e ∈ K ∩ F ⁻¹' A, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧
      EqOn φ F φ.source) :
    IsCoveringMapOn (K.restrict F) A := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have cG : Continuous (K.restrict F) := continuousOn_iff_continuous_restrict.mp cont
  refine .of_openPartialHomeomorph cG fun k hk => ?_
  obtain ⟨φ,hφ,eq⟩ := loc k ⟨k.2,hk⟩
  exact ⟨lift (φ.restrOpen (K ∩ F ⁻¹' A) opn) (fun e he => he.2.1) k (K.restrict F)
    fun j hj => eq hj.1,⟨hφ,k.2,hk⟩,rfl⟩

/-- Let F be continuous on a compact set K of a Hausdorff space, into a Hausdorff space, and
let A be simply connected and locally path connected. Suppose the points of K that F maps
into A form an open set, and near each of them F agrees with an open partial homeomorphism
on its source. Then F is injective on each preconnected set of such points. -/
theorem injOn_of_isCompact [T2Space E] [T2Space X] {K S : Set E} (compact : IsCompact K)
    (cont : ContinuousOn F K) (opn : IsOpen (K ∩ F ⁻¹' A))
    (loc : ∀ e ∈ K ∩ F ⁻¹' A, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧
      EqOn φ F φ.source)
    [SimplyConnectedSpace A] [LocPathConnectedSpace A] (conn : IsPreconnected S)
    (sub : S ⊆ K ∩ F ⁻¹' A) : InjOn F S := by
  have cov := isCoveringMapOn_restrict compact cont opn loc
  have conn' : IsPreconnected ((↑) ⁻¹' S : Set K) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,
      inter_eq_right.mpr (sub.trans inter_subset_left)]
    exact conn
  have inj := injOn cov conn' fun k hk => (sub hk).2
  intro x hx y hy e
  exact congrArg Subtype.val (@inj ⟨x,(sub hx).1⟩ hx ⟨y,(sub hy).1⟩ hy e)

/-- Let F be continuous on a compact space into a Hausdorff space and a homeomorphism near
each point of K. A preconnected set C that misses the image of the complement of K and holds
a point outside the range of F misses the image of K. -/
theorem disjoint_image [T2Space X] [CompactSpace E] (hF : Continuous F) {K : Set E}
    (loc : ∀ e ∈ K, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧ φ = F) {C : Set X}
    (conn : IsPreconnected C) (miss : Disjoint C (F '' Kᶜ)) {c : X} (hc : c ∈ C)
    (out : c ∉ range F) : Disjoint C (F '' K) := by
  have closed : IsClosed (range F) := (isCompact_range hF).isClosed
  have opn : IsOpen (⋃ φ ∈ {φ : OpenPartialHomeomorph E X | (φ : E → X) = F}, φ.target) :=
    isOpen_biUnion fun φ _ => φ.open_target
  have sub : (⋃ φ ∈ {φ : OpenPartialHomeomorph E X | (φ : E → X) = F}, φ.target) ⊆ range F := by
    intro P hP
    obtain ⟨φ,hφ,m⟩ := mem_iUnion₂.mp hP
    exact ⟨φ.symm P,by rw [← hφ,φ.right_inv m]⟩
  have cover : C ⊆ (range F)ᶜ ∪
      ⋃ φ ∈ {φ : OpenPartialHomeomorph E X | (φ : E → X) = F}, φ.target := by
    intro P hP
    by_cases r : P ∈ range F
    · obtain ⟨e,rfl⟩ := r
      have eK : e ∈ K := by
        by_contra no
        exact disjoint_left.mp miss hP ⟨e,no,rfl⟩
      obtain ⟨φ,hφ,eq⟩ := loc e eK
      exact Or.inr (mem_iUnion₂.mpr ⟨φ,eq,by rw [← eq]; exact φ.map_source hφ⟩)
    · exact Or.inl r
  have left := conn.subset_left_of_subset_union closed.isOpen_compl opn
    (disjoint_compl_left.mono_right sub) cover ⟨c,hc,out⟩
  exact disjoint_left.mpr fun P hP ⟨e,_,he⟩ => left hP ⟨e,he⟩

/-- Let K be open with compact closure in a Hausdorff space, and let F be continuous on the
closure of K, into a Hausdorff space, and agree near each point of K with an open partial
homeomorphism on its source. Let C be preconnected, miss the image of the frontier of K,
hold a point outside the image of the closure of K, and have the image of the frontier of K
in its closure. If the complement of the closure of C is simply connected and locally path
connected, then F is injective on each preconnected subset of K. -/
theorem injOn_of_frontier [T2Space E] [T2Space X] {K S : Set E} (opn : IsOpen K)
    (compact : IsCompact (closure K)) (cont : ContinuousOn F (closure K))
    (loc : ∀ e ∈ K, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧ EqOn φ F φ.source)
    {C : Set X} (conn : IsPreconnected C) (miss : Disjoint C (F '' frontier K)) {c : X}
    (hc : c ∈ C) (out : c ∉ F '' closure K) (edge : F '' frontier K ⊆ closure C)
    [SimplyConnectedSpace ↥(closure C)ᶜ] [LocPathConnectedSpace ↥(closure C)ᶜ]
    (hS : IsPreconnected S) (sub : S ⊆ K) : InjOn F S := by
  have closed : IsClosed (F '' closure K) := (compact.image_of_continuousOn cont).isClosed
  have open' : IsOpen (F '' K) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨φ,hφ,eq⟩ := loc e he
    have o : IsOpen (φ '' (φ.source ∩ K)) :=
      φ.isOpen_image_of_subset_source (φ.open_source.inter opn) inter_subset_left
    refine Filter.mem_of_superset (o.mem_nhds ⟨e,⟨hφ,he⟩,eq hφ⟩) ?_
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨d,hd.2,(eq hd.1).symm⟩
  have split {e : E} (he : e ∈ closure K) (hK : e ∉ K) : e ∈ frontier K := by
    rw [frontier,opn.interior_eq]
    exact ⟨he,hK⟩
  have cover : C ⊆ (F '' closure K)ᶜ ∪ F '' K := by
    intro P hP
    by_cases r : P ∈ F '' closure K
    · obtain ⟨e,he,rfl⟩ := r
      by_cases hK : e ∈ K
      · exact Or.inr ⟨e,hK,rfl⟩
      · exact (disjoint_left.mp miss hP ⟨e,split he hK,rfl⟩).elim
    · exact Or.inl r
  have left := conn.subset_left_of_subset_union closed.isOpen_compl open'
    (disjoint_compl_left.mono_right (image_mono subset_closure)) cover ⟨c,hc,out⟩
  have apart : Disjoint (closure C) (F '' K) := by
    refine Disjoint.closure_left (disjoint_left.mpr fun P hP h => ?_) open'
    obtain ⟨e,he,eq⟩ := h
    exact left hP ⟨e,subset_closure he,eq⟩
  have pre : closure K ∩ F ⁻¹' (closure C)ᶜ = K := by
    ext e
    constructor
    · rintro ⟨he,hA⟩
      by_contra hK
      exact hA (edge ⟨e,split he hK,rfl⟩)
    · exact fun he => ⟨subset_closure he,fun h => disjoint_left.mp apart h ⟨e,he,rfl⟩⟩
  exact injOn_of_isCompact (A := (closure C)ᶜ) compact cont (by rw [pre]; exact opn)
    (fun e he => loc e (by rwa [pre] at he)) hS (by rwa [pre])

/-- A map that is a covering over a simply connected, locally path connected set A, with at
most one point over some point of A, is injective on the preimage of A. -/
theorem injOn_of_subsingleton (cov : IsCoveringMapOn F A) [SimplyConnectedSpace A]
    [LocPathConnectedSpace A] {a : X} (ha : a ∈ A) (one : (F ⁻¹' {a}).Subsingleton) :
    InjOn F (F ⁻¹' A) := by
  intro x hx y hy e
  let ι : C(A, X) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨σ,⟨hσ,lσ⟩,-⟩ := cov.existsUnique_continuousMap_lifts ι (a₀ := ⟨F x,hx⟩) (e₀ := x)
    rfl fun b => b.2
  obtain ⟨τ,⟨hτ,lτ⟩,-⟩ := cov.existsUnique_continuousMap_lifts ι (a₀ := ⟨F x,hx⟩) (e₀ := y)
    e.symm fun b => b.2
  have over : σ ⟨a,ha⟩ = τ ⟨a,ha⟩ := one (congrFun lσ ⟨a,ha⟩) (congrFun lτ ⟨a,ha⟩)
  obtain ⟨ρ,-,uniq⟩ := cov.existsUnique_continuousMap_lifts ι (a₀ := ⟨a,ha⟩)
    (e₀ := σ ⟨a,ha⟩) (congrFun lσ ⟨a,ha⟩) fun b => b.2
  have same : σ = τ := (uniq σ ⟨rfl,lσ⟩).trans (uniq τ ⟨over.symm,lτ⟩).symm
  rw [← hσ,← hτ,same]

/-- Let F be continuous on a compact set K of a Hausdorff space, into a Hausdorff space, and
let A be simply connected and locally path connected. Suppose the points of K that F maps
into A form an open set, near each of them F agrees with an open partial homeomorphism on its
source, and K has at most one point over some point of A. Then F is injective on the points
of K that it maps into A. -/
theorem injOn_of_isCompact_subsingleton [T2Space E] [T2Space X] {K : Set E}
    (compact : IsCompact K) (cont : ContinuousOn F K) (opn : IsOpen (K ∩ F ⁻¹' A))
    (loc : ∀ e ∈ K ∩ F ⁻¹' A, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧
      EqOn φ F φ.source)
    [SimplyConnectedSpace A] [LocPathConnectedSpace A] {a : X} (ha : a ∈ A)
    (one : (K ∩ F ⁻¹' {a}).Subsingleton) : InjOn F (K ∩ F ⁻¹' A) := by
  have cov := isCoveringMapOn_restrict compact cont opn loc
  have inj := injOn_of_subsingleton cov ha fun k hk j hj => Subtype.ext (one ⟨k.2,hk⟩ ⟨j.2,hj⟩)
  intro x hx y hy e
  exact congrArg Subtype.val (@inj ⟨x,hx.1⟩ hx.2 ⟨y,hy.1⟩ hy.2 e)

end Max.Hypotheses.PolyMax.Offplane.Covering
