import Max.Remeshing.MovingPlanarDiskInversion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Positive regression for the checked disk inversion theorem on a translated square.
Four triangles meet at the center. All four exterior edges are registered. -/

namespace Max.MovingPlanar.StaticInversionControls

open Set

set_option autoImplicit false

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four

private def coord {K : Type*} [Ring K] : Fin 5 → Point K :=
  ![(-1, -1), (1, -1), (1, 1), (-1, 1), (0, 0)]

def boundaryEdges : Fin 4 → Fin 5 × Fin 5 := ![(0, 1), (1, 2), (2, 3), (3, 0)]

noncomputable def mesh : PlanarMesh (Fin 5) (Fin 4) where
  reference := coord
  face f := (4, boundaryEdges f)

def motion (v : Fin 5) : Trajectory := ⟨coord v, coord v + (1, 0)⟩

noncomputable def translation (t : ℝ) : Point ℝ →ᵃ[ℝ] Point ℝ :=
  (AffineEquiv.constVAdd ℝ (Point ℝ) (t, 0)).toAffineMap

def boundaryGroup : EdgeGroup (Fin 4) :=
  .fork (.fork (.single 0) (.single 1)) (.fork (.single 2) (.single 3))

def boundaryReceipt : Coverage PairEvidence :=
  let adjacent := Coverage.evidence (.incident true false (.turning false))
  let opposite := Coverage.evidence (.sameSide true true)
  .withinSplit (.withinSplit .empty adjacent .empty)
    (.crossLeft (.crossRight opposite (.evidence (.incident false true (.turning true))))
      (.crossRight adjacent opposite))
    (.withinSplit .empty adjacent .empty)

theorem receipts_pass :
    mesh.checkFaces motion = true ∧ checkBoundary boundaryEdges motion boundaryGroup boundaryReceipt = true := by
  decide +kernel

private theorem positive_face (f : Fin 4) : 0 < mesh.faceOrientation mesh.reference f := by
  fin_cases f <;> norm_num [PlanarMesh.faceOrientation, mesh, boundaryEdges, coord, orientation]

/-- Bottom, right, top and left triangles in Cartesian coordinates. -/
private def sector (f : Fin 4) (x y : ℝ) : Prop :=
  ![(-1 ≤ y ∧ y ≤ x ∧ y ≤ -x), (x ≤ 1 ∧ y ≤ x ∧ -x ≤ y),
    (y ≤ 1 ∧ x ≤ y ∧ -x ≤ y), (-1 ≤ x ∧ x ≤ y ∧ y ≤ -x)] f

private theorem mem_face (f : Fin 4) (x y : ℝ) : (x, y) ∈ mesh.triangle f ↔ sector f x y := by
  rw [mesh.triangle_eq_hull, mem_triangle_hull_iff (positive_face f)]
  fin_cases f <;> norm_num [sector, mesh, coord, boundaryEdges, orientation] <;>
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem carrier_box :
    mesh.carrier = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨f, hf⟩ := mem_iUnion.mp h
    have hs := (mem_face f x y).mp hf
    fin_cases f <;> simp [sector] at hs <;> rcases hs with ⟨h₁, h₂, h₃⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨xl, xh⟩, yl, yh⟩
    apply mem_iUnion.mpr
    rcases le_total x y with xy | yx <;> rcases le_total x (-y) with xn | nx
    · exact ⟨3, (mem_face 3 x y).mpr ⟨xl, xy, by linarith⟩⟩
    · exact ⟨2, (mem_face 2 x y).mpr ⟨yh, xy, by linarith⟩⟩
    · exact ⟨0, (mem_face 0 x y).mpr ⟨yl, yx, by linarith⟩⟩
    · exact ⟨1, (mem_face 1 x y).mpr ⟨xh, yx, by linarith⟩⟩

/-- Adjacent sectors share their corner and the center. Opposite sectors share the center. -/
private def shared : Fin 4 → Fin 4 → Fin 5 :=
  ![![4, 1, 4, 0], ![1, 4, 2, 4], ![4, 2, 4, 3], ![0, 4, 3, 4]]

private theorem glue (f k : Fin 4) : mesh.triangle f ∩ mesh.triangle k ⊆
    convexHull ℝ (mesh.reference '' (mesh.vertices f ∩ mesh.vertices k)) := by
  by_cases eq : f = k
  · subst k
    simp [PlanarMesh.triangle]
  rintro ⟨x, y⟩ ⟨hf, hk⟩
  let v := shared f k
  let s := (mesh.reference v).1 * x
  have fi := (mem_face f x y).mp hf
  have ki := (mem_face k x y).mp hk
  have radial : 0 ≤ s ∧ s ≤ 1 ∧ s * (mesh.reference v).1 = x ∧ s * (mesh.reference v).2 = y := by
    dsimp only [s, v]
    fin_cases f <;> fin_cases k <;> try exact (eq rfl).elim
    all_goals
      norm_num [sector, shared, mesh, coord] at fi ki ⊢
      rcases fi with ⟨f₁, f₂, f₃⟩
      rcases ki with ⟨k₁, k₂, k₃⟩
      (repeat' apply And.intro) <;> linarith
  have common : ∀ i j : Fin 4, shared i j ∈ mesh.vertices i ∩ mesh.vertices j := by
    simp only [mem_inter_iff, PlanarMesh.vertices, mem_insert_iff, mem_singleton_iff]
    decide +kernel
  have center : ∀ i : Fin 4, (4 : Fin 5) ∈ mesh.vertices i := by
    simp only [PlanarMesh.vertices, mem_insert_iff, mem_singleton_iff]
    decide +kernel
  let points := mesh.reference '' (mesh.vertices f ∩ mesh.vertices k)
  have h0 : mesh.reference 4 ∈ convexHull ℝ points :=
    subset_convexHull ℝ _ ⟨4, ⟨center f, center k⟩, rfl⟩
  have hv : mesh.reference v ∈ convexHull ℝ points :=
    subset_convexHull ℝ _ ⟨v, common f k, rfl⟩
  have blend := (convex_convexHull ℝ points) h0 hv (sub_nonneg.mpr radial.2.1) radial.1
    (sub_add_cancel 1 s)
  have zero : mesh.reference 4 = 0 := rfl
  have point : s • mesh.reference v = ((x, y) : Point ℝ) := Prod.ext radial.2.2.1 radial.2.2.2
  simpa only [zero, smul_zero, zero_add, point] using blend

theorem triangulated_disk : mesh.IsTriangulatedDisk := by
  constructor
  · infer_instance
  · intro v w h
    fin_cases v <;> fin_cases w <;> norm_num [mesh, coord] at *
  · simp only [PlanarMesh.vertices, mem_insert_iff, mem_singleton_iff]
    decide +kernel
  · have distinct : ∀ f k, (∀ v, v ∈ mesh.vertices f ↔ v ∈ mesh.vertices k) → f = k := by
      simp only [PlanarMesh.vertices, mem_insert_iff, mem_singleton_iff]
      decide +kernel
    exact fun f k h => distinct f k (fun v => by rw [h])
  · exact positive_face
  · exact glue
  · apply Nonempty.intro
    apply Homeomorph.setCongr
    rw [carrier_box]
    ext ⟨x, y⟩
    simp [Metric.mem_closedBall, abs_le]
    tauto

private def perimeter (x y : ℝ) : Prop :=
  -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ (y = -1 ∨ x = 1 ∨ y = 1 ∨ x = -1)

private theorem frontier_iff (x y : ℝ) : (x,y) ∈ frontier mesh.carrier ↔ perimeter x y := by
  rw [carrier_box, frontier, (isClosed_Icc.prod isClosed_Icc).closure_eq, interior_prod_eq,
    interior_Icc]
  simp only [perimeter, mem_sdiff, mem_prod, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨xl, xh⟩, yl, yh⟩, outside⟩
    refine ⟨xl, xh, yl, yh, ?_⟩
    by_contra! ne
    exact outside ⟨⟨lt_of_le_of_ne xl ne.2.2.2.symm, lt_of_le_of_ne xh ne.2.1⟩,
      ⟨lt_of_le_of_ne yl ne.1.symm, lt_of_le_of_ne yh ne.2.2.1⟩⟩
  · rintro ⟨xl, xh, yl, yh, side⟩
    refine ⟨⟨⟨xl, xh⟩, yl, yh⟩, ?_⟩
    rintro ⟨⟨xl', xh'⟩, yl', yh'⟩
    rcases side with h | h | h | h <;> linarith

private theorem boundary_iff (x y : ℝ) :
    (∃ e, OnSegment (mesh.reference (boundaryEdges e).1) (mesh.reference (boundaryEdges e).2) (x,y)) ↔
      perimeter x y := by
  constructor
  · rintro ⟨e, s, sl, sh, point⟩
    have hx := congrArg Prod.fst point
    have hy := congrArg Prod.snd point
    fin_cases e <;> norm_num [boundaryEdges, mesh, coord, segmentPoint] at hx hy <;>
      refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    · exact Or.inl hy.symm
    · exact Or.inr (Or.inl hx.symm)
    · exact Or.inr (Or.inr (Or.inl hy.symm))
    · exact Or.inr (Or.inr (Or.inr hx.symm))
  · rintro ⟨xl, xh, yl, yh, side⟩
    rcases side with side | side | side | side
    · refine ⟨0, (x + 1) / 2, by linarith, by linarith, ?_⟩
      apply Prod.ext <;> norm_num [boundaryEdges, mesh, coord, segmentPoint]
      all_goals linarith
    · refine ⟨1, (y + 1) / 2, by linarith, by linarith, ?_⟩
      apply Prod.ext <;> norm_num [boundaryEdges, mesh, coord, segmentPoint]
      all_goals linarith
    · refine ⟨2, (1 - x) / 2, by linarith, by linarith, ?_⟩
      apply Prod.ext <;> norm_num [boundaryEdges, mesh, coord, segmentPoint]
      all_goals linarith
    · refine ⟨3, (1 - y) / 2, by linarith, by linarith, ?_⟩
      apply Prod.ext <;> norm_num [boundaryEdges, mesh, coord, segmentPoint]
      all_goals linarith

theorem full_boundary : mesh.FullBoundary boundaryEdges := by
  constructor
  · simp only [ExistsUnique, PlanarMesh.vertices, mem_insert_iff, mem_singleton_iff]
    decide +kernel
  · ext ⟨x,y⟩
    rw [BoundaryLocation.mem_range_realize_iff, boundary_iff, frontier_iff]

private theorem interpolates (t : ℝ) :
    mesh.Interpolates (fun v => (motion v).position t) (translation t) := by
  intro f
  refine ⟨translation t, fun _ _ => rfl, fun v _ => ?_⟩
  fin_cases v <;> ext <;> norm_num [translation, AffineEquiv.constVAdd, mesh, coord, motion,
    Trajectory.position, segmentPoint] <;> ring

/-- The ordinary checked entry point certifies the entire translated four-face disk at every
real time of the closed step. -/
theorem checked_square_fan : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (translation t) mesh.carrier :=
  PlanarMesh.checked_injOn_disk triangulated_disk full_boundary receipts_pass.1 receipts_pass.2
    (fun t _ => interpolates t)

/-- The center and the midpoint of the northeast spoke lie in the interior. At half time they are
the unique carrier preimages of two distinct exact targets. Only the right and top triangles
contain the midpoint. -/
theorem center_and_open_spoke_preimages :
    mesh.reference 4 = (0, 0) ∧
    (1/2 : ℝ) ∈ Ioo 0 1 ∧
    segmentPoint (mesh.reference 4) (mesh.reference 2) (1/2) = (1/2, 1/2) ∧
    (0, 0) ∈ interior mesh.carrier ∧ (1/2, 1/2) ∈ interior mesh.carrier ∧
    (∀ f, (1/2, 1/2) ∈ mesh.triangle f ↔ f = 1 ∨ f = 2) ∧
    mesh.carrier ∩ translation (1/2) ⁻¹' {(1/2, 0)} = {(0, 0)} ∧
    mesh.carrier ∩ translation (1/2) ⁻¹' {(1, 1/2)} = {(1/2, 1/2)} := by
  have inside : (0, 0) ∈ interior mesh.carrier ∧ (1/2, 1/2) ∈ interior mesh.carrier := by
    simp only [carrier_box, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
    norm_num
  have single {p w : Point ℝ} (hp : p ∈ mesh.carrier) (hw : translation (1/2) p = w) :
      mesh.carrier ∩ translation (1/2) ⁻¹' {w} = {p} := by
    ext q
    constructor
    · rintro ⟨hq, eq⟩
      exact checked_square_fan (1/2) (by norm_num) hq hp ((show translation (1/2) q = w from eq).trans hw.symm)
    · rintro rfl
      exact ⟨hp, hw⟩
  refine ⟨rfl, by norm_num, ?_, inside.1, inside.2, ?_, single (interior_subset inside.1) ?_,
    single (interior_subset inside.2) ?_⟩
  · norm_num [mesh, coord, segmentPoint]
  · intro f
    fin_cases f <;> norm_num [mem_face, sector] <;> decide
  · change ((1/2 : ℝ) + 0, (0 : ℝ) + 0) = (1/2, 0)
    norm_num
  · change ((1/2 : ℝ) + 1/2, (0 : ℝ) + 1/2) = (1, 1/2)
    norm_num

end Max.MovingPlanar.StaticInversionControls
