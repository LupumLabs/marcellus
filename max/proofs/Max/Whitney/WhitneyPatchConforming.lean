import Max.Whitney.WhitneyTetrahedralMoments
import Mathlib.Analysis.Convex.Combination

/-! Exact separating facets and face-to-face tetrahedral intersections. -/

namespace Max.WhitneyPatchConforming

open AffineTetrahedralOverlap MeasureTheory TetrahedronMoments WhitneyTetrahedralMoments

set_option autoImplicit false
set_option maxRecDepth 8192

/-- A separating facet of the first tetrahedron has only common vertices of
the second tetrahedron on its plane. The normalized signs agree with the
orientation-adjusted replacement determinants by `facet_orientation_eq_abs_det_mul`. -/
def ConformingFacet (a b : Tet) : Prop :=
  ∃ i : Fin 4, ∀ j : Fin 4, (facet a i).atQ (b.vertex j) ≤ 0 ∧
    ((facet a i).atQ (b.vertex j) = 0 → ∃ k : Fin 4, a.vertex k = b.vertex j)

instance (a b : Tet) : Decidable (ConformingFacet a b) := by
  unfold ConformingFacet
  infer_instance

/-- The bounded face-to-face admission check can use a facet of either cell. -/
def FaceToFace (a b : Tet) : Prop := ConformingFacet a b ∨ ConformingFacet b a

instance (a b : Tet) : Decidable (FaceToFace a b) := by
  unfold FaceToFace
  infer_instance

private theorem ConformingFacet.aeDisjoint {a b : Tet} (h : ConformingFacet a b) :
    AEDisjoint volume (carrier a) (carrier b) := by
  obtain ⟨i, hi⟩ := h
  exact separated a b (facet a i) ⟨a.vertex i, by simp [facet_normalized a i i]⟩
    (fun j => by rw [facet_normalized a i j]; split <;> decide) (fun j => (hi j).1)

/-- Admitted cells are disjoint up to a volume-null set. -/
theorem FaceToFace.aeDisjoint {a b : Tet} (h : FaceToFace a b) :
    AEDisjoint volume (carrier a) (carrier b) :=
  h.elim (fun h => h.aeDisjoint) (fun h => h.aeDisjoint.symm)

noncomputable section

/-- Physical points that appear as vertices of both tetrahedra. -/
def commonVertices (a b : Tet) : Set Point :=
  Set.range (fun i => cartesian (a.vertex i)) ∩ Set.range (fun i => cartesian (b.vertex i))

private theorem facet_at_cartesian (t : Tet) (i : Fin 4) (q : VecQ) :
    (facet t i).atPoint (cartesian q) = ((facet t i).atQ q : ℝ) := by
  change weight t i (cartesian q) = _
  rw [weight_eq_det_ratio, ← facet_atQ_eq_det_ratio]

private theorem facet_interpolate (a b : Tet) (i : Fin 4) (p : Point) :
    (facet a i).atPoint (physicalPoint b p) =
      ∑ j, barycentric p j * ((facet a i).atQ (b.vertex j) : ℝ) := by
  simp_rw [← facet_at_cartesian]
  simp only [Plane.atPoint, coord_physicalPoint]
  simp [Fin.sum_univ_three, Fin.sum_univ_four, coord, cartesian, barycentric, Matrix.cons_val]
  ring

private theorem barycentric_nonneg {p : Point} (hp : p ∈ reference) (j : Fin 4) :
    0 ≤ barycentric p j := by
  obtain ⟨_, _, _, _⟩ := hp
  fin_cases j <;> simp [barycentric, Matrix.cons_val] <;> linarith

private theorem barycentric_total (p : Point) : ∑ j, barycentric p j = 1 := by
  simp [barycentric, Fin.sum_univ_four, Matrix.cons_val]
  ring

private theorem point_sum (t : Tet) (p : Point) :
    physicalPoint t p = ∑ j, barycentric p j • cartesian (t.vertex j) := by
  apply Prod.ext
  · simpa [coord, cartesian, Fin.sum_univ_four, Matrix.cons_val, smul_eq_mul] using
      coord_physicalPoint t p 0
  · apply Prod.ext
    · simpa [coord, cartesian, Fin.sum_univ_four, Matrix.cons_val, smul_eq_mul] using
        coord_physicalPoint t p 1
    · simpa [coord, cartesian, Fin.sum_univ_four, Matrix.cons_val, smul_eq_mul] using
        coord_physicalPoint t p 2

private theorem reference_convex : Convex ℝ reference := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁, hx₂, hx₃, hxs⟩ := hx
  obtain ⟨hy₁, hy₂, hy₃, hys⟩ := hy
  refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁),
    add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂),
    add_nonneg (mul_nonneg ha hx₃) (mul_nonneg hb hy₃), ?_⟩
  change a * x.1 + b * y.1 + (a * x.2.1 + b * y.2.1) +
    (a * x.2.2 + b * y.2.2) ≤ 1
  nlinarith only [mul_le_mul_of_nonneg_left hxs ha, mul_le_mul_of_nonneg_left hys hb, hab]

private theorem carrier_convex (t : Tet) : Convex ℝ (carrier t) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨a • p + b • q, reference_convex hp hq ha hb hab, ?_⟩
  let base := cartesian (t.vertex 0)
  change chart t (a • p + b • q) + base = a • (chart t p + base) + b • (chart t q + base)
  simp only [map_add, map_smul, smul_add]
  calc
    _ = a • chart t p + b • chart t q + (a + b) • base := by rw [hab, one_smul]
    _ = _ := by rw [add_smul]; abel

private theorem vertex_mem (t : Tet) (j : Fin 4) :
    cartesian (t.vertex j) ∈ carrier t := by
  rw [mem_carrier_iff (facet_normalized t)]
  intro i
  rw [facet_at_cartesian, facet_normalized t i j]
  split <;> norm_num

private theorem ConformingFacet.inter_eq_convexHull {a b : Tet} (h : ConformingFacet a b) :
    carrier a ∩ carrier b = convexHull ℝ (commonVertices a b) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ha, ⟨p, hp, rfl⟩⟩
    obtain ⟨i, hi⟩ := h
    let tight := Finset.univ.filter (fun j : Fin 4 => (facet a i).atQ (b.vertex j) = 0)
    have term_nonpos (j : Fin 4) (_ : j ∈ Finset.univ) :
        barycentric p j * ((facet a i).atQ (b.vertex j) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (barycentric_nonneg hp j) (Rat.cast_nonpos.mpr (hi j).1)
    have sum_zero : ∑ j, barycentric p j * ((facet a i).atQ (b.vertex j) : ℝ) = 0 := by
      have hpos := (mem_carrier_iff (facet_normalized a) _).mp ha i
      rw [facet_interpolate] at hpos
      exact le_antisymm (Finset.sum_nonpos term_nonpos) hpos
    have off_facet (j : Fin 4) (hj : j ∉ tight) : barycentric p j = 0 := by
      have nz : (facet a i).atQ (b.vertex j) ≠ 0 := by simpa [tight] using hj
      have hprod := (Finset.sum_eq_zero_iff_of_nonpos term_nonpos).mp sum_zero j (by simp)
      exact (mul_eq_zero.mp hprod).resolve_right (Rat.cast_ne_zero.mpr nz)
    have total : ∑ j ∈ tight, barycentric p j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ tight) (fun j _ hj => off_facet j hj)]
      exact barycentric_total p
    have combine : ∑ j ∈ tight, barycentric p j • cartesian (b.vertex j) = physicalPoint b p := by
      rw [Finset.sum_subset (Finset.subset_univ tight) (fun j _ hj => by rw [off_facet j hj, zero_smul])]
      exact (point_sum b p).symm
    rw [← combine, ← tight.centerMass_eq_of_sum_1 _ total]
    refine tight.centerMass_mem_convexHull (fun j _ => barycentric_nonneg hp j)
      (by rw [total]; exact zero_lt_one) fun j hj => ?_
    obtain ⟨k, hk⟩ := (hi j).2 (Finset.mem_filter.mp hj).2
    exact ⟨⟨k, congrArg cartesian hk⟩, ⟨j, rfl⟩⟩
  · refine convexHull_min (fun x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ?_)
      ((carrier_convex a).inter (carrier_convex b))
    exact ⟨hi ▸ vertex_mem a i, hj ▸ vertex_mem b j⟩

/-- The closed intersection is the convex hull of precisely the common
vertices. This also covers empty intersections, shared vertices, and edges. -/
theorem FaceToFace.inter_eq_convexHull {a b : Tet} (h : FaceToFace a b) :
    carrier a ∩ carrier b = convexHull ℝ (commonVertices a b) := by
  rcases h with h | h
  · exact h.inter_eq_convexHull
  · have hs : commonVertices b a = commonVertices a b := Set.inter_comm _ _
    rw [Set.inter_comm (carrier a) (carrier b), ← hs]
    exact h.inter_eq_convexHull

end

namespace Standing

private def o : VecQ := ![0, 0, 0]
private def x : VecQ := ![2, 0, 0]
private def y : VecQ := ![0, 2, 0]
private def u : VecQ := ![0, 0, 2]
private def d : VecQ := ![0, 0, -2]
private def m : VecQ := ![1, 0, 0]

private def hangingVertices : Fin 2 → Vertices := ![![o,x,y,u], ![o,m,y,d]]
private def splitVertices : Fin 3 → Vertices := ![![o,m,y,u], ![m,x,y,u], ![o,m,y,d]]

def hanging (i : Fin 2) : Tet := ⟨hangingVertices i,
  (by decide +kernel : ∀ j, signedDetQ (hangingVertices j) ≠ 0) i⟩

private def splitMesh (i : Fin 3) : Tet := ⟨splitVertices i,
  (by decide +kernel : ∀ j, signedDetQ (splitVertices j) ≠ 0) i⟩

private def parent : Fin 3 → Fin 2 := ![0,0,1]

/-- Containment, disjointness and volume coverage hold for the hanging-face control. -/
theorem hanging_overlap_accepted : Certificate splitMesh hanging splitMesh id parent :=
  Certificate.ofFacetChecks (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The shared plane has a hanging vertex despite the accepted volume coverage. -/
theorem hanging_face_rejected : ¬ FaceToFace (hanging 0) (hanging 1) := by decide +kernel

end Standing

end Max.WhitneyPatchConforming
