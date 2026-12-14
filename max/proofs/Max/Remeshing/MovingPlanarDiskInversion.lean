import Max.Remeshing.MovingPlanarStaticDegree
import Max.Remeshing.MovingPlanarStaticJordan
import Max.Remeshing.MovingPlanarStaticLocalStrata

/-! Static inversion for an oriented affine triangulation of a planar disk. -/

namespace Max.MovingPlanar.PlanarMesh

open Set

set_option autoImplicit false

variable {V F E : Type*}

/-- Positive affine faces and an injective trace on the frontier imply injectivity
on the entire closed disk, including its interior edges and original vertices. -/
theorem staticDiskInversion (m : PlanarMesh V F) : m.StaticDiskInversion := by
  intro disk g continuous affine positive boundary
  letI : Finite F := disk.finiteFaces
  have compact : IsCompact m.carrier := isCompact_iUnion m.triangle_compact
  obtain ⟨jordan⟩ := jordanSeparation_of_disk disk.disk continuous boundary
  apply injOn_of_jordan_components (inside := jordan.inside) (outside := jordan.outside)
    (exceptional := g '' range m.reference) compact continuous
    (fun {_} hx {_} hu => image_mem_nhds_of_interior disk affine positive hx hu)
    boundary ((reference_range_finite disk).image g).countable
  · intro x hx off
    exact injOn_near_nonvertex disk affine positive (interior_subset hx)
      (fun hv => off (mem_image_of_mem g hv))
  · obtain ⟨x, hx, off⟩ := exists_frontier_off_vertices disk
    exact ⟨x, hx, injOn_near_nonvertex disk affine positive (compact.isClosed.frontier_subset hx) off⟩
  · exact jordan.insideOpen
  · exact jordan.insideConnected.isPreconnected
  · exact jordan.outsideConnected.isPreconnected
  · exact jordan.outsideUnbounded
  · exact jordan.union_eq.symm
  · exact jordan.frontier_inside.symm.subset.trans frontier_subset_closure
  · exact jordan.frontier_outside.symm.subset.trans frontier_subset_closure

/-- The affine map is a homeomorphism onto the closed bounded Jordan region.
It carries the source interior onto the bounded complementary component. -/
theorem exists_static_disk_homeomorph {m : PlanarMesh V F} {g : Point ℝ → Point ℝ}
    (disk : m.IsTriangulatedDisk) (continuous : ContinuousOn g m.carrier)
    (affine : m.AffineOnFaces g) (positive : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    (boundary : InjOn g (frontier m.carrier)) :
    ∃ j : JordanSeparation (g '' frontier m.carrier),
      g '' interior m.carrier = j.inside ∧
      ∃ e : m.carrier ≃ₜ closure j.inside, ∀ x : m.carrier, (e x : Point ℝ) = g x := by
  letI : Finite F := disk.finiteFaces
  have compact : IsCompact m.carrier := isCompact_iUnion m.triangle_compact
  letI : CompactSpace m.carrier := isCompact_iff_compactSpace.mp compact
  obtain ⟨x, hx, _⟩ := exists_frontier_off_vertices disk
  obtain ⟨f, _⟩ := mem_iUnion.mp (compact.isClosed.frontier_subset hx)
  obtain ⟨z, hz⟩ := triangle_interior_nonempty disk f
  have inhabited : (interior m.carrier).Nonempty :=
    ⟨z, interior_mono (subset_iUnion m.triangle f) hz⟩
  obtain ⟨j⟩ := jordanSeparation_of_disk disk.disk continuous boundary
  obtain ⟨innerImage, fullImage⟩ := images_of_jordan_components compact continuous inhabited
    (fun {_} hi {_} hu => image_mem_nhds_of_interior disk affine positive hi hu)
    j.insideConnected.isPreconnected j.outsideConnected.isPreconnected j.outsideUnbounded
    j.union_eq.symm (j.frontier_inside.symm.subset.trans frontier_subset_closure)
    (j.frontier_outside.symm.subset.trans frontier_subset_closure)
  have injective := m.staticDiskInversion disk g continuous affine positive boundary
  have embedding := (continuous.restrict.isClosedEmbedding injective.injective).isEmbedding
  exact ⟨j, innerImage, embedding.toHomeomorph.trans
    (.setCongr ((range_restrict g m.carrier).trans fullImage)), fun _ => rfl⟩

/-- Apply static inversion at every real time of the closed step. Face signs
and boundary injectivity both concern the same piecewise-affine map. -/
theorem checked_injOn_disk [Fintype F] [DecidableEq V] [DecidableEq E] [Fintype E]
    {m : PlanarMesh V F} (disk : m.IsTriangulatedDisk)
    {ends : E → V × V} (boundary : m.FullBoundary ends) {motion : V → Trajectory}
    (faces : m.checkFaces motion = true) {group : EdgeGroup E} {proof : Coverage PairEvidence}
    (edges : checkBoundary ends motion group proof = true) {map : ℝ → Point ℝ → Point ℝ}
    (interpolation : ∀ t ∈ Icc (0 : ℝ) 1, m.Interpolates (fun v => (motion v).position t) (map t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, InjOn (map t) m.carrier := by
  intro t ht
  have h := interpolation t ht
  apply m.staticDiskInversion disk (map t) h.affineOnFaces.continuousOn h.affineOnFaces
  · have vertices : map t ∘ m.reference = fun v => (motion v).position t := by
      funext v
      obtain ⟨f, hv⟩ := disk.vertexUsed v
      exact h.at_vertex hv
    rw [vertices]
    exact (m.checkFaces_eq_true_iff motion).mp faces t ht
  · exact boundary.injOn_frontier edges ht h

end Max.MovingPlanar.PlanarMesh
