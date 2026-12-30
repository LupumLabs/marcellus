import Max.Hypotheses.PolyMax.Offplane.Three.Covering
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Beyond
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Far
import Max.Hypotheses.PolyMax.Offplane.Three.Disc.Zero
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # The map of a triangle to the disc: the lobe

Let the sites p not be on one line and write Ξ = `Disc.map p`. The far region (`Disc.far`)
holds the parameters with weights λ₀ > 0, λ₁ > 0, λ₂ < 0 and power Π < 0. At its parameters
the point is no site, so Ξ is continuous on it (`Disc.continuousOn_far`). The lobe
(`Disc.lobe`) is the set of its parameters with ‖Ξ‖ < 1/3, an open set (`Disc.lobe_open`).
Write K for the set of parameters of the far region with ‖Ξ‖ ≤ 1/3: it is compact
(`Disc.far_compact`), and Ξ is a local homeomorphism at each of its points (`Disc.local_far`).

Ξ is injective on K (`Disc.injOn_far`). On the lobe first: the points of K that Ξ maps into the
open disc of radius 1/3 form the lobe, the disc is simply connected and locally path connected,
and at most one point of K lies over 0 (`Disc.zero_unique`), so
`Covering.injOn_of_isCompact_subsingleton` applies. Let x ≠ y in K have one image w. They have
disjoint open neighbourhoods U and V, and the images under Ξ of the points of the far region in
U and in V are neighbourhoods of w, which lies in the closed disc of radius 1/3. So some point
of the open disc is the image of a point of the lobe in U and of a point of the lobe in V, and
these two points are one, by injectivity on the lobe.

For a point x of K and an open set N holding x, the images of the points of the far region in
N form a neighbourhood of Ξ x, which meets the open disc of radius 1/3; so x lies in the closure
of the lobe. K is compact, hence closed, so the closure of the lobe is K (`Disc.lobe_closure`)
and is compact (`Disc.lobe_compact`); the frontier of the lobe is the set of parameters of the
far region with ‖Ξ‖ = 1/3 (`Disc.lobe_frontier`).

Let the lobe not be empty. Its image is open, and it is the part in the open disc of radius 1/3
of the image of K, which is closed. The disc is connected, so Ξ maps the lobe onto the open disc
of radius 1/3 (`Disc.image_lobe`). The image of K is closed and holds that disc, so Ξ maps K
onto the closed disc of radius 1/3 (`Disc.image_far`). Neither holds for an empty lobe, since K
then is empty too.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Disc

open Set Metric Topology

set_option autoImplicit false
noncomputable section

variable {p : Fin 3 → ℂ}

/-- The lobe: the parameters of the far region at which the map has norm less than 1/3. -/
def lobe (p : Fin 3 → ℂ) : Set (ℝ × ℝ) := {x | x ∈ far p ∧ ‖map p x‖ < 1 / 3}

/-- For sites not on one line, the point of a parameter of the far region is no site. -/
private theorem off_far (line : area p ≠ 0) {x : ℝ × ℝ} (hx : x ∈ far p) :
    ∀ i, point p x ≠ p i :=
  off_of_ne line fun i => by
    fin_cases i
    exacts [hx.1.ne',hx.2.1.ne',hx.2.2.1.ne]

/-- For sites not on one line, the map is continuous on the far region. -/
theorem continuousOn_far (line : area p ≠ 0) : ContinuousOn (map p) (far p) :=
  fun _ hx => (continuousAt_of_ne (off_far line hx)).continuousWithinAt

/-- The lobe is the far region intersected with the preimage of the open disc of radius
1/3. -/
private theorem lobe_eq (p : Fin 3 → ℂ) : lobe p = far p ∩ map p ⁻¹' ball 0 (1 / 3) := by
  ext x
  simp only [lobe,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_ball_zero_iff]

/-- The lobe lies in the set of parameters of the far region at which the map has norm at most
1/3. -/
private theorem lobe_sub (p : Fin 3 → ℂ) : lobe p ⊆ {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} :=
  fun _ hx => ⟨hx.1,hx.2.le⟩

/-- For sites not on one line, the lobe is open. -/
theorem lobe_open (line : area p ≠ 0) : IsOpen (lobe p) := by
  rw [lobe_eq]
  exact (continuousOn_far line).isOpen_inter_preimage (far_open p) isOpen_ball

/-- For sites not on one line, the parameters of the far region at which the map has norm at
most 1/3 form a compact set. -/
private theorem compact_far (line : area p ≠ 0) :
    IsCompact {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} :=
  far_compact line (by norm_num)

/-- For sites not on one line, the image of the parameters of the far region at which the map
has norm at most 1/3 is closed. -/
private theorem closed_image (line : area p ≠ 0) :
    IsClosed (map p '' {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3}) :=
  ((compact_far line).image_of_continuousOn
    ((continuousOn_far line).mono fun _ hx => hx.1)).isClosed

/-- For sites not on one line, the map is a local homeomorphism at each parameter of the far
region at which it has norm at most 1/3. -/
private theorem local_le (line : area p ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3}) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) ℂ, x ∈ φ.source ∧ (φ : ℝ × ℝ → ℂ) = map p :=
  local_far line hx.1.1 hx.1.2.1 hx.1.2.2.1 hx.1.2.2.2 hx.2

/-- For sites not on one line, the map is injective on the lobe. -/
private theorem injOn_lobe (line : area p ≠ 0) : InjOn (map p) (lobe p) := by
  have KA : {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} ∩ map p ⁻¹' ball 0 (1 / 3) = lobe p := by
    rw [lobe_eq]
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage,mem_ball_zero_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  haveI : ContractibleSpace (ball (0 : ℂ) (1 / 3)) :=
    (convex_ball (0 : ℂ) (1 / 3)).contractibleSpace ⟨0,mem_ball_self (by norm_num)⟩
  haveI : LocPathConnectedSpace (ball (0 : ℂ) (1 / 3)) := isOpen_ball.locPathConnectedSpace
  rw [← KA]
  refine Covering.injOn_of_isCompact_subsingleton (compact_far line)
    ((continuousOn_far line).mono fun _ hx => hx.1) (by rw [KA]; exact lobe_open line)
    (fun x hx => ?_) (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 3)) ?_
  · obtain ⟨φ,hφ,eq⟩ := local_le line hx.1
    exact ⟨φ,hφ,fun _ _ => by rw [eq]⟩
  · intro x hx y hy
    exact zero_unique line hx.1.1.1 hx.1.1.2.1 hx.1.1.2.2.1 hx.1.1.2.2.2
      hy.1.1.1 hy.1.1.2.1 hy.1.1.2.2.1 hy.1.1.2.2.2 hx.2 hy.2

/-- For sites not on one line, a parameter x of the far region at which the map has norm at
most 1/3 and an open set N holding x, the image of the points of the far region in N is a
neighbourhood of the image of x. -/
private theorem image_mem_nhds (line : area p ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3}) {N : Set (ℝ × ℝ)} (hN : IsOpen N)
    (xN : x ∈ N) : map p '' (N ∩ far p) ∈ 𝓝 (map p x) := by
  obtain ⟨φ,hφ,eq⟩ := local_le line hx
  have opn : IsOpen (φ '' (φ.source ∩ (N ∩ far p))) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter (hN.inter (far_open p)))
      inter_subset_left
  refine Filter.mem_of_superset (opn.mem_nhds ⟨x,⟨hφ,xN,hx.1⟩,by rw [eq]⟩) ?_
  rintro _ ⟨e,he,rfl⟩
  exact ⟨e,he.2,by rw [eq]⟩

/-- Every neighbourhood of a point of the closed disc of radius 1/3 meets the open disc. -/
private theorem meets {w : ℂ} (hw : ‖w‖ ≤ 1 / 3) {t : Set ℂ} (ht : t ∈ 𝓝 w) :
    (t ∩ ball 0 (1 / 3)).Nonempty := by
  have mem : w ∈ closure (ball (0 : ℂ) (1 / 3)) := by
    rw [closure_ball 0 (by norm_num)]
    exact mem_closedBall_zero_iff.mpr hw
  exact mem_closure_iff_nhds.mp mem t ht

/-- For sites not on one line, the map is injective on the parameters of the far region at
which it has norm at most 1/3. -/
theorem injOn_far (line : area p ≠ 0) :
    InjOn (map p) {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} := by
  intro x hx y hy e
  by_contra ne
  obtain ⟨U,V,hU,hV,xU,yV,UV⟩ := t2_separation ne
  have both : map p '' (U ∩ far p) ∩ map p '' (V ∩ far p) ∈ 𝓝 (map p x) :=
    Filter.inter_mem (image_mem_nhds line hx hU xU)
      (by rw [e]; exact image_mem_nhds line hy hV yV)
  obtain ⟨_,⟨⟨a,ha,rfl⟩,⟨b,hb,ab⟩⟩,v⟩ := meets hx.2 both
  have v' := mem_ball_zero_iff.mp v
  have ba : b = a := injOn_lobe line ⟨hb.2,by rw [ab]; exact v'⟩ ⟨ha.2,v'⟩ ab
  exact disjoint_left.mp UV ha.1 (by rw [← ba]; exact hb.1)

/-- For sites not on one line, the closure of the lobe is the set of parameters of the far
region at which the map has norm at most 1/3. -/
theorem lobe_closure (line : area p ≠ 0) :
    closure (lobe p) = {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} := by
  refine Subset.antisymm
    (closure_minimal (lobe_sub p) (compact_far line).isClosed) ?_
  intro x hx
  refine mem_closure_iff_nhds.mpr fun t ht => ?_
  obtain ⟨N,Nt,hN,xN⟩ := _root_.mem_nhds_iff.mp ht
  obtain ⟨_,⟨a,ha,rfl⟩,v⟩ := meets hx.2 (image_mem_nhds line hx hN xN)
  exact ⟨a,Nt ha.1,ha.2,mem_ball_zero_iff.mp v⟩

/-- For sites not on one line, the frontier of the lobe is the set of parameters of the far
region at which the map has norm 1/3. -/
theorem lobe_frontier (line : area p ≠ 0) :
    frontier (lobe p) = {x | x ∈ far p ∧ ‖map p x‖ = 1 / 3} := by
  rw [(lobe_open line).frontier_eq,lobe_closure line]
  ext x
  simp only [lobe,mem_sdiff,mem_setOf_eq,not_and,not_lt]
  exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 (h.2 h.1.1)⟩,
    fun h => ⟨⟨h.1,h.2.le⟩,fun _ => h.2.ge⟩⟩

/-- For sites not on one line, the closure of the lobe is compact. -/
theorem lobe_compact (line : area p ≠ 0) : IsCompact (closure (lobe p)) := by
  rw [lobe_closure line]
  exact compact_far line

/-- For sites not on one line and a nonempty lobe, the map takes the lobe onto the open disc of
radius 1/3. -/
theorem image_lobe (line : area p ≠ 0) (ne : (lobe p).Nonempty) :
    map p '' lobe p = ball 0 (1 / 3) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_ball_zero_iff.mpr hx.2
  have opn : IsOpen (map p '' lobe p) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact Filter.mem_of_superset (image_mem_nhds line (lobe_sub p hx) (lobe_open line) hx)
      (image_mono inter_subset_left)
  refine (convex_ball (0 : ℂ) (1 / 3)).isPreconnected.subset_left_of_subset_union opn
    (closed_image line).isOpen_compl
    (disjoint_compl_right.mono_left (image_mono (lobe_sub p))) (fun w hw => ?_) ?_
  · by_cases h : w ∈ map p '' {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3}
    · obtain ⟨x,hx,rfl⟩ := h
      exact Or.inl ⟨x,⟨hx.1,mem_ball_zero_iff.mp hw⟩,rfl⟩
    · exact Or.inr h
  · obtain ⟨x,hx⟩ := ne
    exact ⟨map p x,mem_ball_zero_iff.mpr hx.2,x,hx,rfl⟩

/-- For sites not on one line and a nonempty lobe, the map takes the parameters of the far
region at which it has norm at most 1/3 onto the closed disc of radius 1/3. -/
theorem image_far (line : area p ≠ 0) (ne : (lobe p).Nonempty) :
    map p '' {x | x ∈ far p ∧ ‖map p x‖ ≤ 1 / 3} = closedBall 0 (1 / 3) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall_zero_iff.mpr hx.2
  rw [← closure_ball 0 (by norm_num : (1 / 3 : ℝ) ≠ 0),← image_lobe line ne]
  exact closure_minimal (image_mono (lobe_sub p)) (closed_image line)

end

end Max.Hypotheses.PolyMax.Offplane.Disc
