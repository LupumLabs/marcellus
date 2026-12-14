import Max.Remeshing.MovingPlanarBoundaryEmbedding
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyFinite

/-! A triangulated planar disk and its authenticated moving boundary.

The source carrier is the union of the original closed triangles. The boundary
registration covers its topological frontier using the same vertex identities
and affine segment parameters as the moving edge checker.
-/

namespace Max.MovingPlanar

open Set

set_option autoImplicit false

variable {V F E : Type*}

/-- Reference coordinates and ordered triples of original vertex identities. -/
structure PlanarMesh (V F : Type*) where
  reference : V → Point ℝ
  face : F → V × V × V

namespace PlanarMesh

def vertices (m : PlanarMesh V F) (f : F) : Set V :=
  {(m.face f).1, (m.face f).2.1, (m.face f).2.2}

def triangle (m : PlanarMesh V F) (f : F) : Set (Point ℝ) :=
  convexHull ℝ (m.reference '' m.vertices f)

def carrier (m : PlanarMesh V F) : Set (Point ℝ) := ⋃ f, m.triangle f

def faceOrientation (m : PlanarMesh V F) (position : V → Point ℝ) (f : F) : ℝ :=
  orientation (position (m.face f).1) (position (m.face f).2.1) (position (m.face f).2.2)

/-- A finite embedded straight-line triangulation of a disk. Intersections glue
along shared vertex identities. The model disk is the closed unit ball of the
real coordinate plane with its product norm. -/
structure IsTriangulatedDisk (m : PlanarMesh V F) : Prop where
  finiteFaces : Finite F
  distinctVertices : Function.Injective m.reference
  vertexUsed : ∀ v, ∃ f, v ∈ m.vertices f
  distinctFaces : Function.Injective m.vertices
  oriented : ∀ f, 0 < m.faceOrientation m.reference f
  glue : ∀ f g, m.triangle f ∩ m.triangle g ⊆
    convexHull ℝ (m.reference '' (m.vertices f ∩ m.vertices g))
  disk : Nonempty (m.carrier ≃ₜ Metric.closedBall (0 : Point ℝ) 1)

theorem vertex_mem_triangle (m : PlanarMesh V F) {f : F} {v : V} (hv : v ∈ m.vertices f) :
    m.reference v ∈ m.triangle f :=
  subset_convexHull ℝ _ ⟨v, hv, rfl⟩

theorem triangle_compact (m : PlanarMesh V F) (f : F) : IsCompact (m.triangle f) := by
  have finite : (m.vertices f).Finite := by simp [vertices]
  exact (finite.image m.reference).isCompact_convexHull ℝ

/-- A map on the carrier may be represented by any extension to the plane.
Its affine restrictions are required only on the closed source triangles. -/
def AffineOnFaces (m : PlanarMesh V F) (g : Point ℝ → Point ℝ) : Prop :=
  ∀ f, ∃ L : Point ℝ →ᵃ[ℝ] Point ℝ, EqOn g L (m.triangle f)

/-- Each original face uses one affine map with the prescribed images of its
three vertices. The common map gives a single value wherever triangles meet. -/
def Interpolates (m : PlanarMesh V F) (position : V → Point ℝ) (g : Point ℝ → Point ℝ) : Prop :=
  ∀ f, ∃ L : Point ℝ →ᵃ[ℝ] Point ℝ, EqOn g L (m.triangle f) ∧
    ∀ v ∈ m.vertices f, L (m.reference v) = position v

theorem Interpolates.affineOnFaces {m : PlanarMesh V F} {position : V → Point ℝ}
    {g : Point ℝ → Point ℝ} (h : m.Interpolates position g) : m.AffineOnFaces g := by
  intro f
  obtain ⟨L, agrees, _⟩ := h f
  exact ⟨L, agrees⟩

theorem AffineOnFaces.continuousOn [Finite F] {m : PlanarMesh V F} {g : Point ℝ → Point ℝ}
    (h : m.AffineOnFaces g) : ContinuousOn g m.carrier := by
  apply (locallyFinite_of_finite m.triangle).continuousOn_iUnion
    (fun f => (m.triangle_compact f).isClosed)
  intro f
  obtain ⟨L, agrees⟩ := h f
  exact L.continuous_of_finiteDimensional.continuousOn.congr agrees

theorem Interpolates.at_vertex {m : PlanarMesh V F} {position : V → Point ℝ} {g : Point ℝ → Point ℝ}
    (h : m.Interpolates position g) {v : V} {f : F} (hv : v ∈ m.vertices f) :
    g (m.reference v) = position v := by
  obtain ⟨L, agrees, vertex⟩ := h f
  exact (agrees (m.vertex_mem_triangle hv)).trans (vertex v hv)

end PlanarMesh

theorem segmentPoint_eq_lineMap (a b : Point ℝ) (s : ℝ) :
    segmentPoint a b s = AffineMap.lineMap a b s := by
  rw [AffineMap.lineMap_apply_module']
  exact Prod.ext (add_comm _ _) (add_comm _ _)

/-- The canonical realization of the graph in its source coordinates. -/
noncomputable def BoundaryLocation.realize {ends : E → V × V}
    (reference : V → Point ℝ) : BoundaryLocation ends → Point ℝ
  | .vertex v _ => reference v
  | .interior e s _ _ => segmentPoint (reference (ends e).1) (reference (ends e).2) s

/-- The canonical locations cover exactly the union of the closed source edges. -/
theorem BoundaryLocation.mem_range_realize_iff (reference : V → Point ℝ) (ends : E → V × V)
    (p : Point ℝ) : p ∈ range (BoundaryLocation.realize (ends := ends) reference) ↔
      ∃ e, OnSegment (reference (ends e).1) (reference (ends e).2) p := by
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | vertex v incident =>
      obtain ⟨e, h | h⟩ := incident
      · exact ⟨e, 0, le_rfl, zero_le_one, (segmentPoint_zero _ _).trans (congrArg reference h.symm)⟩
      · exact ⟨e, 1, zero_le_one, le_rfl, (segmentPoint_one _ _).trans (congrArg reference h.symm)⟩
    | interior e s low high => exact ⟨e, s, low.le, high.le, rfl⟩
  · rintro ⟨e, s, low, high, rfl⟩
    rcases low.eq_or_lt with h | low
    · subst s
      exact ⟨.vertex (ends e).1 ⟨e, Or.inl rfl⟩, (segmentPoint_zero _ _).symm⟩
    rcases high.eq_or_lt with h | high
    · subst s
      exact ⟨.vertex (ends e).2 ⟨e, Or.inr rfl⟩, (segmentPoint_one _ _).symm⟩
    exact ⟨.interior e s low high, rfl⟩

namespace PlanarMesh

/-- Each registered edge belongs to a unique original triangle, and the
canonical source realization covers exactly the frontier of the mesh carrier. -/
structure FullBoundary (m : PlanarMesh V F) (ends : E → V × V) : Prop where
  incident : ∀ e, ∃! f, (ends e).1 ∈ m.vertices f ∧ (ends e).2 ∈ m.vertices f
  range_eq_frontier : range (BoundaryLocation.realize (ends := ends) m.reference) = frontier m.carrier

theorem Interpolates.on_segment {m : PlanarMesh V F} {position : V → Point ℝ}
    {g : Point ℝ → Point ℝ} (h : m.Interpolates position g) {f : F} {a b : V}
    (ha : a ∈ m.vertices f) (hb : b ∈ m.vertices f) {s : ℝ} (hs : s ∈ Icc 0 1) :
    g (segmentPoint (m.reference a) (m.reference b) s) = segmentPoint (position a) (position b) s := by
  obtain ⟨L, agrees, vertex⟩ := h f
  rw [segmentPoint_eq_lineMap, segmentPoint_eq_lineMap]
  rw [agrees ((convex_convexHull ℝ _).lineMap_mem (m.vertex_mem_triangle ha) (m.vertex_mem_triangle hb) hs),
    L.apply_lineMap, vertex a ha, vertex b hb]

/-- The trace on each canonical location follows from its actual incident face. -/
theorem Interpolates.boundary_trace {m : PlanarMesh V F} {ends : E → V × V} {motion : V → Trajectory}
    {g : Point ℝ → Point ℝ} {t : ℝ} (h : m.Interpolates (fun v => (motion v).position t) g)
    (boundary : m.FullBoundary ends) (x : BoundaryLocation ends) :
    g (x.realize m.reference) = x.eval motion t := by
  cases x with
  | vertex v incident =>
    obtain ⟨e, hv⟩ := incident
    obtain ⟨f, ha, hb⟩ := (boundary.incident e).exists
    rcases hv with rfl | rfl
    · exact h.at_vertex ha
    · exact h.at_vertex hb
  | interior e s low high =>
    obtain ⟨f, ha, hb⟩ := (boundary.incident e).exists
    exact h.on_segment ha hb ⟨low.le, high.le⟩

/-- Checked injectivity on graph locations gives injectivity of the map
restricted to the actual topological frontier of its source. -/
theorem FullBoundary.injOn_frontier [DecidableEq V] [DecidableEq E] [Fintype E]
    {m : PlanarMesh V F} {ends : E → V × V} (boundary : m.FullBoundary ends)
    {motion : V → Trajectory} {group : EdgeGroup E} {proof : Coverage PairEvidence}
    (checked : checkBoundary ends motion group proof = true) {t : ℝ} (ht : t ∈ Icc 0 1)
    {g : Point ℝ → Point ℝ} (h : m.Interpolates (fun v => (motion v).position t) g) :
    InjOn g (frontier m.carrier) := by
  rw [← boundary.range_eq_frontier]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ same
  have equal := checkBoundary_injective ends motion group proof checked t ht.1 ht.2
    ((h.boundary_trace boundary a).symm.trans (same.trans (h.boundary_trace boundary b)))
  exact congrArg (BoundaryLocation.realize m.reference) equal

/-- Check the determinant of every original face on the entire closed unit step. -/
def checkFaces [Fintype F] (m : PlanarMesh V F) (motion : V → Trajectory) : Bool :=
  decide (∀ f, checkFaceOn (motion (m.face f).1) (motion (m.face f).2.1) (motion (m.face f).2.2) 0 1 = true)

theorem checkFaces_eq_true_iff [Fintype F] (m : PlanarMesh V F) (motion : V → Trajectory) :
    m.checkFaces motion = true ↔
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ f, 0 < m.faceOrientation (fun v => (motion v).position t) f := by
  simp only [checkFaces, decide_eq_true_eq, checkFaceOn_eq_true_iff, Rat.cast_zero, Rat.cast_one,
    zero_le_one, true_and, mem_Icc, faceOrientation]
  exact ⟨fun h t ht f => h f t ht.1 ht.2, fun h f t lo hi => h t ⟨lo, hi⟩ f⟩

/-- The injectivity conclusion of the static disk inversion theorem. Its
argument is any map of this mesh, with no time, motion or checker parameters. -/
def StaticDiskInversion (m : PlanarMesh V F) : Prop :=
  m.IsTriangulatedDisk → ∀ g : Point ℝ → Point ℝ, ContinuousOn g m.carrier → m.AffineOnFaces g →
    (∀ f, 0 < m.faceOrientation (g ∘ m.reference) f) → InjOn g (frontier m.carrier) → InjOn g m.carrier

end PlanarMesh
end Max.MovingPlanar
