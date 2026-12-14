import Max.Remeshing.MovingPlanarDiskInversion
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! A passing one-edge registration misses the opposite corner of a triangulated disk. -/

namespace Max.MovingPlanar.DiskControls

open Set

set_option autoImplicit false

private noncomputable def mesh : PlanarMesh (Fin 3) Unit where
  reference := ![(0, 0), (1, 0), (0, 1)]
  face := fun _ => (0, 1, 2)

private def coords : Fin 3 → Point ℚ := ![(0, 0), (1, 0), (0, 1)]
private def stationary (v : Fin 3) : Trajectory := ⟨coords v, coords v⟩
private def oneEdge (_ : Unit) : Fin 3 × Fin 3 := (0, 1)

private theorem all_vertices (v : Fin 3) : v ∈ mesh.vertices () := by
  fin_cases v <;> simp [mesh, PlanarMesh.vertices]

private theorem carrier_eq : mesh.carrier = mesh.triangle () := by
  refine Subset.antisymm ?_ (subset_iUnion mesh.triangle ())
  intro p hp
  obtain ⟨f, hf⟩ := mem_iUnion.mp hp
  cases f
  exact hf

private theorem mem_triangle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    (x, y) ∈ mesh.triangle () := by
  apply mem_convexHull_of_exists_fintype ![1 - x - y, x, y] mesh.reference
  · intro i
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_succ]
  · exact fun i => ⟨i, all_vertices i, rfl⟩
  · apply Prod.ext <;> simp [Fin.sum_univ_succ, mesh]

private theorem triangle_is_disk : mesh.IsTriangulatedDisk := by
  constructor
  · infer_instance
  · intro v w hw
    fin_cases v <;> fin_cases w <;> norm_num [mesh] at *
  · exact fun v => ⟨(), all_vertices v⟩
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro f
    change 0 < orientation (0, 0) (1, 0) (0, 1)
    norm_num [orientation]
  · intro f g
    cases f
    cases g
    simp [PlanarMesh.triangle]
  · rw [carrier_eq]
    have cover : Ioo (0 : ℝ) (1/2) ×ˢ Ioo (0 : ℝ) (1/2) ⊆ mesh.triangle () := by
      rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
      exact mem_triangle hx.le hy.le (by linarith)
    have inside : (interior (mesh.triangle ())).Nonempty :=
      ⟨(1/4, 1/4), interior_maximal cover (isOpen_Ioo.prod isOpen_Ioo) (by norm_num)⟩
    have compact := mesh.triangle_compact ()
    obtain ⟨e, _, closure_eq, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (convex_convexHull ℝ _) inside compact.isBounded
    change e '' closure (mesh.triangle ()) = _ at closure_eq
    rw [compact.isClosed.closure_eq] at closure_eq
    exact ⟨(e.image _).trans (Homeomorph.setCongr closure_eq)⟩

private theorem opposite_corner : (0, 1) ∈ frontier mesh.carrier := by
  have bound : mesh.carrier ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    rw [carrier_eq]
    apply convexHull_min _ ((convex_Ici _).prod convex_univ)
    rintro _ ⟨v, _, rfl⟩
    fin_cases v <;> norm_num [mesh]
  refine ⟨subset_closure (carrier_eq ▸ mem_triangle (by norm_num) (by norm_num) (by norm_num)), ?_⟩
  intro h
  have interior_bound := interior_mono bound h
  simp [interior_prod_eq] at interior_bound

/-- This one-face mesh is a disk. Its face sign and registered bottom edge pass
on the closed step, while its point (0,1) prevents full-boundary authentication. -/
theorem passing_singleton_cannot_register_disk :
    mesh.IsTriangulatedDisk ∧ mesh.checkFaces stationary = true ∧
    checkBoundary oneEdge stationary (.single ()) .empty = true ∧ ¬ mesh.FullBoundary oneEdge := by
  refine ⟨triangle_is_disk, by decide +kernel, by decide +kernel, ?_⟩
  intro registered
  have inRange := registered.range_eq_frontier.symm ▸ opposite_corner
  obtain ⟨e, s, _, _, same⟩ :=
    (BoundaryLocation.mem_range_realize_iff mesh.reference oneEdge (0, 1)).mp inRange
  have y := congrArg Prod.snd same
  norm_num [mesh, oneEdge, segmentPoint] at y

end Max.MovingPlanar.DiskControls
