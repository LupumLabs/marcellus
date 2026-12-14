import Max.Remeshing.MovingPlanar
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-! Interior multiplicities of a finite piecewise-affine map of a planar disk. -/

namespace Max.MovingPlanar.PlanarMesh

open Set Filter
open scoped Topology

set_option autoImplicit false

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Target values with two distinct preimages in a given carrier. -/
def multipleValues (g : X → Y) (s : Set X) : Set Y :=
  {p | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ g x = p ∧ g y = p}

private theorem open_image_interior {s : Set X} {g : X → Y}
    (h : ∀ {x : X}, x ∈ interior s → ∀ {u : Set X}, u ∈ 𝓝 x →
      g '' (u ∩ s) ∈ 𝓝 (g x)) : IsOpen (g '' interior s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  simpa only [inter_eq_left.mpr (interior_subset : interior s ⊆ s)] using
    h hx (isOpen_interior.mem_nhds hx)

/-- The image of a compact carrier is closed. On a connected subset of the
complement of its boundary image, the image of its interior is both open and
closed relative to that subset. In particular, it cannot meet a component
extending past the compact image. -/
theorem disjoint_interior_image_of_exterior [T2Space Y] {s : Set X} {g : X → Y} {e : Set Y}
    (compact : IsCompact s) (continuous : ContinuousOn g s)
    (openImage : IsOpen (g '' interior s)) (connected : IsPreconnected e)
    (off : Disjoint e (g '' frontier s)) (past : ¬ e ⊆ g '' s) :
    Disjoint (g '' interior s) (closure e) := by
  have closedImage := (compact.image_of_continuousOn continuous).isClosed
  have cover : e ⊆ g '' interior s ∪ (g '' s)ᶜ := by
    intro p hp
    by_cases hs : p ∈ g '' s
    · obtain ⟨x, hx, rfl⟩ := hs
      left
      refine ⟨x, ?_, rfl⟩
      by_contra h
      exact disjoint_left.mp off hp ⟨x, ⟨subset_closure hx, h⟩, rfl⟩
    · exact Or.inr hs
  have sep : Disjoint (g '' interior s) (g '' s)ᶜ :=
    disjoint_compl_right.mono_left (image_mono interior_subset)
  obtain h | h := connected.subset_or_subset openImage closedImage.isOpen_compl sep cover
  · exact (past (h.trans (image_mono interior_subset))).elim
  · apply Disjoint.closure_right _ openImage
    exact sep.mono_right h

/-- Two distinct interior preimages persist for all sufficiently close target
values, by choosing disjoint source neighborhoods. -/
private theorem mem_interior_multiple_of_interior [T2Space X] {s : Set X} {g : X → Y}
    (interiorImage : ∀ {x : X}, x ∈ interior s → ∀ {u : Set X}, u ∈ 𝓝 x →
      g '' (u ∩ s) ∈ 𝓝 (g x)) {x y : X} (hx : x ∈ interior s) (hy : y ∈ interior s)
    (ne : x ≠ y) (same : g x = g y) : g x ∈ interior (multipleValues g s) := by
  obtain ⟨u, v, ou, ov, xu, yv, sep⟩ := t2_separation ne
  have hu := interiorImage hx (ou.mem_nhds xu)
  have hv := interiorImage hy (ov.mem_nhds yv)
  rw [← same] at hv
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hu, hv] with p hp hq
  obtain ⟨a, ⟨au, as⟩, ap⟩ := hp
  obtain ⟨b, ⟨bv, bs⟩, bp⟩ := hq
  exact ⟨a, as, b, bs, fun hab => disjoint_left.mp sep au (hab ▸ bv), ap, bp⟩

/-- If all preimages of one value lie in a single injective chart, compactness
keeps all preimages of nearby values in that chart as well. -/
private theorem mem_interior_single_of_chart [T2Space Y] {s u : Set X} {g : X → Y} {p : Y}
    (compact : IsCompact s) (continuous : ContinuousOn g s) (openChart : IsOpen u)
    (fiber : ∀ x ∈ s, g x = p → x ∈ u) (chart : InjOn g (u ∩ s)) :
    p ∈ interior (multipleValues g s)ᶜ := by
  let k := g '' (s \ u)
  have closed : IsClosed k :=
    ((compact.diff openChart).image_of_continuousOn (continuous.mono sdiff_subset)).isClosed
  have outside : p ∈ kᶜ := by
    rintro ⟨x, ⟨hx, nx⟩, eq⟩
    exact nx (fiber x hx eq)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [closed.isOpen_compl.mem_nhds outside] with q hq
  rintro ⟨a, as, b, bs, ne, aq, bq⟩
  have inside (z : X) (zs : z ∈ s) (zq : g z = q) : z ∈ u := by
    by_contra hz
    exact hq ⟨z, ⟨zs, hz⟩, zq⟩
  exact ne (chart ⟨inside a as aq, as⟩ ⟨inside b bs bq, bs⟩ (aq.trans bq.symm))

/-- A dense subset of an open connected region stays connected if it is
connected in a sufficiently small neighborhood of every point of the region. -/
private theorem preconnected_dense_part {o d : Set X} (openRegion : IsOpen o)
    (connected : IsPreconnected o) (dense : Dense d)
    (localParts : ∀ x ∈ o, ∃ u ∈ 𝓝 x, u ⊆ o ∧ IsPreconnected (u ∩ d)) :
    IsPreconnected (o ∩ d) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro a b oa ob cover separate
  let whole := o ∩ d
  let ra := (closure (whole ∩ b))ᶜ
  let rb := (closure (whole ∩ a))ᶜ
  have ora : IsOpen ra := isClosed_closure.isOpen_compl
  have orb : IsOpen rb := isClosed_closure.isOpen_compl
  have apart {z : X} (hz : z ∈ whole) (za : z ∈ a) (zb : z ∈ b) : False :=
    eq_empty_iff_forall_notMem.mp separate z ⟨hz, za, zb⟩
  have coverAll : o ⊆ ra ∪ rb := by
    intro x hx
    obtain ⟨u, hu, uo, connectedNear⟩ := localParts x hx
    have hsub : u ∩ d ⊆ whole := inter_subset_inter_left _ uo
    have localSep : (u ∩ d) ∩ (a ∩ b) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, ha, hb⟩
      exact apart (hsub hz) ha hb
    rcases isPreconnected_iff_subset_of_disjoint.mp connectedNear a b oa ob
        (hsub.trans cover) localSep with ua | ub
    · left
      intro h
      obtain ⟨z, zu, hz, zb⟩ := mem_closure_iff_nhds.mp h u hu
      exact apart hz (ua ⟨zu, hz.2⟩) zb
    · right
      intro h
      obtain ⟨z, zu, hz, za⟩ := mem_closure_iff_nhds.mp h u hu
      exact apart hz za (ub ⟨zu, hz.2⟩)
  have separateAll : o ∩ (ra ∩ rb) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨xo, xa, xb⟩
    obtain ⟨z, ⟨zo, za, zb⟩, zd⟩ := mem_closure_iff_nhds.mp (dense x) _
      (inter_mem (openRegion.mem_nhds xo) (inter_mem (ora.mem_nhds xa) (orb.mem_nhds xb)))
    rcases cover ⟨zo, zd⟩ with h | h
    · exact zb (subset_closure ⟨⟨zo, zd⟩, h⟩)
    · exact za (subset_closure ⟨⟨zo, zd⟩, h⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp connected ra rb ora orb coverAll separateAll
      with ha | hb
  · left
    intro z hz
    exact (cover hz).resolve_right fun h => ha hz.1 (subset_closure ⟨hz, h⟩)
  · right
    intro z hz
    exact (cover hz).resolve_left fun h => hb hz.1 (subset_closure ⟨hz, h⟩)

end Topology

/-- Removing countably many values from a connected open planar region
preserves connectedness. Each open ball is homeomorphic to the entire plane. -/
theorem preconnected_planar_region_sdiff {o k : Set (Point ℝ)}
    (openRegion : IsOpen o) (region : IsPreconnected o) (countable : k.Countable) :
    IsPreconnected (o \ k) := by
  apply preconnected_dense_part openRegion region (countable.dense_compl ℝ)
  intro x hx
  obtain ⟨r, hr, within⟩ := Metric.mem_nhds_iff.mp (openRegion.mem_nhds hx)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, within, ?_⟩
  let φ : OpenPartialHomeomorph (Point ℝ) (Point ℝ) := .univBall x r
  have src : φ.source = univ := OpenPartialHomeomorph.univBall_source x r
  have inj : Function.Injective φ := injOn_univ.mp (src ▸ φ.injOn)
  have ran : range φ = Metric.ball x r := by
    rw [← OpenPartialHomeomorph.univBall_target x hr, ← φ.image_source_eq_target, src,
      image_univ]
  have rank : 1 < Module.rank ℝ (Point ℝ) := by
    change 1 < Module.rank ℝ (ℝ × ℝ)
    simp [one_add_one_eq_two]
  have pc := (countable.preimage inj).isConnected_compl_of_one_lt_rank rank
  have im := pc.isPreconnected.image φ (OpenPartialHomeomorph.continuous_univBall x r).continuousOn
  rw [← preimage_compl, image_preimage_eq_inter_range, ran, inter_comm] at im
  exact im

private theorem image_interior_subset_jordan_inside {X : Type*} [TopologicalSpace X]
    {s : Set X} {g : X → Point ℝ} {inside outside : Set (Point ℝ)}
    (compact : IsCompact s) (continuous : ContinuousOn g s) (openImage : IsOpen (g '' interior s))
    (connectedOutside : IsPreconnected outside) (unbounded : ¬ Bornology.IsBounded outside)
    (partition : (g '' frontier s)ᶜ = inside ∪ outside)
    (outsideLimit : g '' frontier s ⊆ closure outside) : g '' interior s ⊆ inside := by
  have outsideOff : outside ⊆ (g '' frontier s)ᶜ := partition ▸ subset_union_right
  have past : ¬ outside ⊆ g '' s :=
    fun h => unbounded ((compact.image_of_continuousOn continuous).isBounded.subset h)
  have far := disjoint_interior_image_of_exterior compact continuous openImage
    connectedOutside (disjoint_left.mpr fun p hp => outsideOff hp) past
  intro p hp
  have off : p ∈ (g '' frontier s)ᶜ := disjoint_left.mp (far.mono_right outsideLimit) hp
  rw [partition] at off
  exact off.resolve_right fun he => disjoint_left.mp far hp (subset_closure he)

/-- The image of the interior fills the bounded Jordan component. Its relative
closedness there follows from compactness of the full image and exclusion of
the boundary trace. The entire carrier fills the closure of that component. -/
theorem images_of_jordan_components {X : Type*} [TopologicalSpace X]
    {s : Set X} {g : X → Point ℝ} {inside outside : Set (Point ℝ)}
    (compact : IsCompact s) (continuous : ContinuousOn g s) (inhabited : (interior s).Nonempty)
    (interiorImage : ∀ {x : X}, x ∈ interior s → ∀ {u : Set X}, u ∈ 𝓝 x →
      g '' (u ∩ s) ∈ 𝓝 (g x))
    (connectedInside : IsPreconnected inside) (connectedOutside : IsPreconnected outside)
    (unbounded : ¬ Bornology.IsBounded outside) (partition : (g '' frontier s)ᶜ = inside ∪ outside)
    (insideLimit : g '' frontier s ⊆ closure inside) (outsideLimit : g '' frontier s ⊆ closure outside) :
    g '' interior s = inside ∧ g '' s = closure inside := by
  have openImage := open_image_interior interiorImage
  have into := image_interior_subset_jordan_inside compact continuous openImage
    connectedOutside unbounded partition outsideLimit
  have insideOff : inside ⊆ (g '' frontier s)ᶜ := partition ▸ subset_union_left
  have closed := (compact.image_of_continuousOn continuous).isClosed
  have approach : closure (g '' interior s) ⊆ g '' s :=
    closure_minimal (image_mono interior_subset) closed
  obtain ⟨x, hx⟩ := inhabited
  have onto : inside ⊆ g '' interior s := by
    apply connectedInside.subset_of_closure_inter_subset openImage
      ⟨g x, into ⟨x, hx, rfl⟩, x, hx, rfl⟩
    rintro p ⟨near, hp⟩
    obtain ⟨a, ha, rfl⟩ := approach near
    refine ⟨a, ?_, rfl⟩
    by_contra h
    exact insideOff hp ⟨a, ⟨subset_closure ha, h⟩, rfl⟩
  refine ⟨subset_antisymm into onto, subset_antisymm ?_
    (closure_minimal (onto.trans (image_mono interior_subset)) closed)⟩
  rintro _ ⟨a, ha, rfl⟩
  by_cases h : a ∈ interior s
  · exact subset_closure (into ⟨a, h, rfl⟩)
  · exact insideLimit ⟨a, ⟨subset_closure ha, h⟩, rfl⟩

/-- Global univalence from the two components of a simple boundary curve.
Compactness and interior openness exclude the exterior and every boundary value
from the interior image. On the inside away from the exceptional values, both
the multiple-value locus and its complement are locally open. One injective
boundary chart determines which of these contains the punctured inside. -/
theorem injOn_of_jordan_components {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} {g : X → Point ℝ} {inside outside exceptional : Set (Point ℝ)}
    (compact : IsCompact s) (continuous : ContinuousOn g s)
    (interiorImage : ∀ {x : X}, x ∈ interior s → ∀ {u : Set X}, u ∈ 𝓝 x →
      g '' (u ∩ s) ∈ 𝓝 (g x))
    (boundary : InjOn g (frontier s)) (countable : exceptional.Countable)
    (regularChart : ∀ x ∈ interior s, g x ∉ exceptional →
      ∃ u, IsOpen u ∧ x ∈ u ∧ InjOn g (u ∩ s))
    (boundaryChart : ∃ x ∈ frontier s, ∃ u, IsOpen u ∧ x ∈ u ∧ InjOn g (u ∩ s))
    (openInside : IsOpen inside) (connectedInside : IsPreconnected inside)
    (connectedOutside : IsPreconnected outside) (unbounded : ¬ Bornology.IsBounded outside)
    (partition : (g '' frontier s)ᶜ = inside ∪ outside)
    (insideLimit : g '' frontier s ⊆ closure inside)
    (outsideLimit : g '' frontier s ⊆ closure outside) : InjOn g s := by
  let curve := g '' frontier s
  let mult := multipleValues g s
  have insideOff : inside ⊆ curveᶜ := partition ▸ subset_union_left
  have insideImage := image_interior_subset_jordan_inside compact continuous
    (open_image_interior interiorImage) connectedOutside unbounded partition outsideLimit
  have distinct : Disjoint (g '' interior s) curve :=
    disjoint_left.mpr fun _ hp => insideOff (insideImage hp)
  have interiorFiber {x : X} (hx : x ∈ s) (hi : g x ∈ inside) : x ∈ interior s := by
    by_contra h
    exact insideOff hi ⟨x, ⟨subset_closure hx, h⟩, rfl⟩
  have cover : inside \ exceptional ⊆ interior multᶜ ∪ interior mult := by
    rintro p ⟨hp, generic⟩
    by_cases multi : p ∈ mult
    · right
      obtain ⟨a, ha, b, hb, ne, ap, bp⟩ := multi
      rw [← ap]
      exact mem_interior_multiple_of_interior interiorImage
        (interiorFiber ha (ap.symm ▸ hp)) (interiorFiber hb (bp.symm ▸ hp)) ne
        (ap.trans bp.symm)
    · left
      by_cases lifted : p ∈ g '' s
      · obtain ⟨a, ha, rfl⟩ := lifted
        obtain ⟨u, ou, au, chart⟩ := regularChart a (interiorFiber ha hp) generic
        refine mem_interior_single_of_chart compact continuous ou (fun z hz same => ?_) chart
        by_contra zu
        have ne : z ≠ a := fun h => zu (h ▸ au)
        exact multi ⟨z, hz, a, ha, ne, same, rfl⟩
      · apply mem_interior_single_of_chart (u := ∅) compact continuous isOpen_empty
        · exact fun x hx eq => (lifted ⟨x, hx, eq⟩).elim
        · simp
  obtain ⟨a, ha, u, ou, au, chart⟩ := boundaryChart
  have onCurve : g a ∈ curve := ⟨a, ha, rfl⟩
  have seed : g a ∈ interior multᶜ := by
    refine mem_interior_single_of_chart compact continuous ou (fun z hz h => ?_) chart
    have nz : z ∉ interior s := fun iz =>
      disjoint_left.mp distinct (mem_image_of_mem g iz) (h.symm ▸ onCurve)
    exact (boundary ⟨subset_closure hz, nz⟩ ha h) ▸ au
  obtain ⟨z, zs, zi⟩ := mem_closure_iff_nhds.mp (insideLimit onCurve) _
    (isOpen_interior.mem_nhds seed)
  obtain ⟨q, ⟨qi, qs⟩, qg⟩ := mem_closure_iff_nhds.mp (countable.dense_compl ℝ z) _
    (inter_mem (openInside.mem_nhds zi) (isOpen_interior.mem_nhds zs))
  have disj : Disjoint (interior multᶜ) (interior mult) :=
    disjoint_compl_left.mono interior_subset interior_subset
  have single := (preconnected_planar_region_sdiff openInside connectedInside countable)
    |>.subset_left_of_subset_union isOpen_interior isOpen_interior disj cover ⟨q, ⟨qi, qg⟩, qs⟩
  intro x hx y hy same
  by_cases xi : x ∈ interior s
  · have gx : g x ∈ inside := insideImage (mem_image_of_mem g xi)
    have yi := interiorFiber hy (same ▸ gx)
    by_contra ne
    have collision := mem_interior_multiple_of_interior interiorImage xi yi ne same
    obtain ⟨p, ⟨pi, pm⟩, pg⟩ := mem_closure_iff_nhds.mp (countable.dense_compl ℝ (g x)) _
      (inter_mem (openInside.mem_nhds gx) (isOpen_interior.mem_nhds collision))
    exact disjoint_left.mp disj (single ⟨pi, pg⟩) pm
  · have xf : x ∈ frontier s := ⟨subset_closure hx, xi⟩
    have yi : y ∉ interior s := fun h =>
      disjoint_left.mp distinct (mem_image_of_mem g h) ⟨x, xf, same⟩
    exact boundary xf ⟨subset_closure hy, yi⟩ same

end Max.MovingPlanar.PlanarMesh
