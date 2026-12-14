import Max.Remeshing.MovingPlanarDiskRegistration

/-! Positive affine coordinate changes on closed triangles. -/

namespace Max.MovingPlanar.PlanarMesh

open Set Filter Topology

set_option autoImplicit false

variable {V F : Type*} {m : PlanarMesh V F} {g : Point ℝ → Point ℝ}

noncomputable def chartDet (L : Point ℝ →ᵃ[ℝ] Point ℝ) : ℝ :=
  let u := L.linear (1, 0)
  let v := L.linear (0, 1)
  u.1 * v.2 - u.2 * v.1

private theorem chart_coordinates (L : Point ℝ →ᵃ[ℝ] Point ℝ) (x : Point ℝ) :
    L x = (x.1 • L.linear (1, 0) + x.2 • L.linear (0, 1)) + L 0 := by
  have h : x = x.1 • ((1, 0) : Point ℝ) + x.2 • ((0, 1) : Point ℝ) := by
    ext <;> simp
  calc
    L x = L.linear x + L 0 := congrFun L.decomp x
    _ = _ := by
      conv_lhs => rw [h, map_add, map_smul, map_smul]

theorem affine_det_orientation (L : Point ℝ →ᵃ[ℝ] Point ℝ) (a b c : Point ℝ) :
    orientation (L a) (L b) (L c) = chartDet L * orientation a b c := by
  rw [chart_coordinates L a, chart_coordinates L b, chart_coordinates L c]
  dsimp [orientation, chartDet]
  ring

theorem positive_chart (disk : m.IsTriangulatedDisk) (aff : m.AffineOnFaces g)
    (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f) (f : F) :
    ∃ L : Point ℝ →ᵃ[ℝ] Point ℝ, EqOn g L (m.triangle f) ∧ 0 < chartDet L := by
  obtain ⟨L, hL⟩ := aff f
  refine ⟨L, hL, ?_⟩
  have a := m.vertex_mem_triangle (f := f) (v := (m.face f).1) (by simp [vertices])
  have b := m.vertex_mem_triangle (f := f) (v := (m.face f).2.1) (by simp [vertices])
  have c := m.vertex_mem_triangle (f := f) (v := (m.face f).2.2) (by simp [vertices])
  have h := pos f
  simp only [faceOrientation, Function.comp_apply, hL a, hL b, hL c, affine_det_orientation] at h
  exact (mul_pos_iff_of_pos_right (disk.oriented f)).mp h

theorem chart_bijective {L : Point ℝ →ᵃ[ℝ] Point ℝ} (h : 0 < chartDet L) :
    Function.Bijective L := by
  have inj : Function.Injective L := by
    intro a b heq
    by_contra different
    let c : Point ℝ := (a.1 - (b.2 - a.2), a.2 + (b.1 - a.1))
    have nonzero : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
      by_contra! eq
      exact different (Prod.ext (sub_eq_zero.mp eq.1).symm (sub_eq_zero.mp eq.2).symm)
    have area : 0 < orientation a b c := by
      dsimp [orientation, c]
      rcases nonzero with h | h <;>
        nlinarith only [sq_pos_of_ne_zero h, sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have area' := (affine_det_orientation L a b c).symm ▸ mul_pos h area
    simp [heq, orientation] at area'
  exact ⟨inj, L.linear_surjective_iff.mp
    (LinearMap.injective_iff_surjective.mp (L.linear_injective_iff.mpr inj))⟩

theorem chart_isOpenMap {L : Point ℝ →ᵃ[ℝ] Point ℝ} (h : 0 < chartDet L) : IsOpenMap L :=
  (AffineEquiv.ofBijective (chart_bijective h)).toHomeomorphOfFiniteDimensional.isOpenMap

theorem injOn_triangle (disk : m.IsTriangulatedDisk) (aff : m.AffineOnFaces g)
    (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f) (f : F) : InjOn g (m.triangle f) := by
  obtain ⟨L, agrees, hL⟩ := positive_chart disk aff pos f
  intro x hx y hy eq
  exact (chart_bijective hL).1 ((agrees hx).symm.trans (eq.trans (agrees hy)))

/-- Finiteness and closed faces give a neighborhood meeting only faces incident to the center. -/
theorem eventually_incident [Finite F] (m : PlanarMesh V F) (x : Point ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ f, y ∈ m.triangle f → x ∈ m.triangle f := by
  apply eventually_all.mpr
  intro f
  by_cases hx : x ∈ m.triangle f
  · exact Eventually.of_forall fun _ _ => hx
  · filter_upwards [(m.triangle_compact f).isClosed.isOpen_compl.mem_nhds hx] with y hy h
    exact (hy h).elim

/-- At an interior point of an individual source triangle its whole affine inverse chart supplies
preimages in every requested source neighborhood. -/
theorem image_mem_nhds_of_triangle_interior (disk : m.IsTriangulatedDisk)
    (aff : m.AffineOnFaces g) (pos : ∀ f, 0 < m.faceOrientation (g ∘ m.reference) f)
    {f : F} {x : Point ℝ} (hx : x ∈ interior (m.triangle f)) {N : Set (Point ℝ)} (hN : N ∈ 𝓝 x) :
    g '' (N ∩ m.triangle f) ∈ 𝓝 (g x) := by
  obtain ⟨L, agrees, hL⟩ := positive_chart disk aff pos f
  rw [agrees (interior_subset hx), (agrees.mono inter_subset_right).image_eq]
  exact (chart_isOpenMap hL).image_mem_nhds (inter_mem hN (mem_interior_iff_mem_nhds.mp hx))

end Max.MovingPlanar.PlanarMesh
