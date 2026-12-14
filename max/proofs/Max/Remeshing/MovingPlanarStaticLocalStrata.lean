import Max.Remeshing.MovingPlanarStaticLocal
import Max.Remeshing.MovingPlanarStaticEdges

/-! Identification of the original vertex identities in local radial preimages. -/

namespace Max.MovingPlanar.PlanarMesh

open Set Filter Topology

set_option autoImplicit false

variable {V F : Type*} {m : PlanarMesh V F} {g : Point ℝ → Point ℝ}

/-- A source vertex belonging geometrically to a closed triangle is one of its three registered
vertices. Gluing and the noncollinearity of a face using that vertex identify the corner. -/
theorem vertex_mem_of_reference_mem (disk : m.IsTriangulatedDisk) {v : V} {f : F}
    (hf : m.reference v ∈ m.triangle f) : v ∈ m.vertices f := by
  obtain ⟨k, hv⟩ := disk.vertexUsed v
  have href := m.vertex_mem_triangle hv
  let a := (m.face k).1
  let b := (m.face k).2.1
  let c := (m.face k).2.2
  have orient : orientation (m.reference a) (m.reference b) (m.reference c) ≠ 0 := (disk.oriented k).ne'
  have orient' : orientation (m.reference b) (m.reference c) (m.reference a) ≠ 0 := by
    rw [← orientation_cycle]
    exact orient
  have orient'' : orientation (m.reference c) (m.reference a) (m.reference b) ≠ 0 := by
    rw [← orientation_cycle]
    exact orient'
  change v ∈ ({a, b, c} : Set V) at hv
  simp only [mem_insert_iff, mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact corner_mem_of_incident disk rfl href hf orient'
  · apply corner_mem_of_incident disk _ href hf orient''
    ext
    simp [vertices, a, b, c, or_comm, or_left_comm]
  · apply corner_mem_of_incident disk _ href hf orient
    ext
    simp [vertices, a, b, c, or_comm, or_left_comm]

/-- At an interior vertex every nearby target has a radial preimage in an original triangle
registered with that very vertex, including when several target sectors overlap. -/
theorem vertex_radial_preimages (disk : m.IsTriangulatedDisk) (aff : m.AffineOnFaces g)
    (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {v : V} (hv : m.reference v ∈ interior m.carrier)
    {N : Set (Point ℝ)} (hN : N ∈ 𝓝 (m.reference v)) :
    ∀ᶠ y in 𝓝 (g (m.reference v)), ∃ (f : F) (p : Point ℝ) (s : ℝ),
      v ∈ m.vertices f ∧ p ∈ m.triangle f ∧ p ∈ N ∧ s ∈ Icc 0 1 ∧
      AffineMap.lineMap (m.reference v) p s ∈ N ∧ g (AffineMap.lineMap (m.reference v) p s) = y := by
  filter_upwards [radial_preimages_of_interior disk aff pos hv hN] with y pre
  obtain ⟨f, p, s, hf, hp, pN, hs, qN, eq⟩ := pre
  exact ⟨f, p, s, vertex_mem_of_reference_mem disk hf, hp, pN, hs, qN, eq⟩

/-- On the open portion of an interior edge the radius giving the preimage lies in an original
face containing both registered endpoints of that edge. -/
theorem open_edge_radial_preimages (disk : m.IsTriangulatedDisk) (aff : m.AffineOnFaces g)
    (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {k : F} {a b c : V} (corners : m.vertices k = {a, b, c})
    (area : 0 < orientation (m.reference a) (m.reference b) (m.reference c))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : Point ℝ}
    (center : x = segmentPoint (m.reference a) (m.reference b) t) (hx : x ∈ interior m.carrier)
    {N : Set (Point ℝ)} (hN : N ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (g x), ∃ (f : F) (p : Point ℝ) (s : ℝ),
      a ∈ m.vertices f ∧ b ∈ m.vertices f ∧ p ∈ m.triangle f ∧ p ∈ N ∧ s ∈ Icc 0 1 ∧
      AffineMap.lineMap x p s ∈ N ∧ g (AffineMap.lineMap x p s) = y := by
  subst x
  filter_upwards [radial_preimages_of_interior disk aff pos hx hN] with y pre
  obtain ⟨f, p, s, hf, hp, pN, hs, qN, eq⟩ := pre
  obtain ⟨ha, hb⟩ := incident_endpoints_of_open_edge disk corners area ht hf
  exact ⟨f, p, s, ha, hb, hp, pN, hs, qN, eq⟩

end Max.MovingPlanar.PlanarMesh
