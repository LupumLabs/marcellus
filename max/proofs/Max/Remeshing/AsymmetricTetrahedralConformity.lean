import Max.Remeshing.AsymmetricTetrahedralPartition
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Cellwise curl and tangential conformity of the registered asymmetric Whitney fields. -/

namespace Max.AsymmetricTetrahedralConformity

open AsymmetricTetrahedralGeometry AsymmetricTetrahedralPhysical AsymmetricTetrahedralPartition TetrahedronMoments
open scoped BigOperators

set_option autoImplicit false

noncomputable section

abbrev coordinatePoint := asPoint

private theorem physicalField_affine (s : Side) (c : Cell) (e : Circulation) (q : Point) :
    WithLp.ofLp (physicalField s c e q) =
      affineField s c e (fun i => barycentricWeight s c i (cartesianCoordinates q)) := by
  obtain ⟨p, rfl⟩ := physicalPoint_surjective s c q
  simp_rw [barycentricWeight_physicalPoint]
  change WithLp.ofLp (∑ i : Corner, barycentric ((cellChart s c).symm
    (physicalPoint s c p - coordinatePoint (cellPoint s c 0))) i • WithLp.toLp 2 (fieldVertex s c e i)) = _
  simp [physicalPoint, affineField, WithLp.ofLp_sum, WithLp.ofLp_smul]

theorem continuous_physicalField (s : Side) (c : Cell) (e : Circulation) :
    Continuous (physicalField s c e) := by
  change Continuous (fun q : Point => ∑ i : Corner, barycentric ((cellChart s c).symm
    (q - coordinatePoint (cellPoint s c 0))) i • WithLp.toLp 2 (fieldVertex s c e i))
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp (continuous_barycentric.comp
    ((cellChart s c).symm.continuous.comp (continuous_id.sub continuous_const)))).smul continuous_const

def fieldPartial (s : Side) (c : Cell) (e : Circulation) (a k : Fin 3) : ℝ :=
  ∑ i : Corner, barycentricGradient s c i a * fieldVertex s c e i k

theorem physicalField_derivative (s : Side) (c : Cell) (e : Circulation) (q : Point) (a k : Fin 3) :
    HasDerivAt (fun t : ℝ => physicalField s c e (q + t • coordinatePoint (Pi.single a 1)) k)
      (fieldPartial s c e a k) 0 := by
  have affine (t : ℝ) :
      physicalField s c e (q + t • coordinatePoint (Pi.single a 1)) k =
        physicalField s c e q k + t * fieldPartial s c e a k := by
    change WithLp.ofLp (physicalField s c e (q + t • coordinatePoint (Pi.single a 1))) k =
      WithLp.ofLp (physicalField s c e q) k + _
    simp only [physicalField_affine, affineField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      fieldPartial, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases a <;> simp [cartesianCoordinates, asPoint, barycentricWeight,
      pointDot, Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul] <;> ring
  simp_rw [affine]
  simpa only [one_mul, zero_add, id_eq] using
    HasDerivAt.fun_add (hasDerivAt_const (0 : ℝ) (physicalField s c e q k))
      (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (fieldPartial s c e a k))

def curlFromPartials (s : Side) (c : Cell) (e : Circulation) : PointVec :=
  ![fieldPartial s c e 1 2 - fieldPartial s c e 2 1,
    fieldPartial s c e 2 0 - fieldPartial s c e 0 2,
    fieldPartial s c e 0 1 - fieldPartial s c e 1 0]

theorem physicalCurl_eq_partials (s : Side) (c : Cell) (e : Circulation) (q : Point) :
    WithLp.ofLp (physicalCurl s c e q) = curlFromPartials s c e := by
  have partial_eq (a k : Fin 3) :
      fieldPartial s c e a k = affineField s c e (fun i => barycentricGradient s c i a) k := by
    simp [fieldPartial, affineField, Finset.sum_apply, smul_eq_mul]
  have component (a b : Fin 3) :
      fieldPartial s c e a b - fieldPartial s c e b a =
        ∑ r : Edge, e r * match orientedCellEdge s c r with
          | none => 0
          | some (i, j) => 2 * (barycentricGradient s c i a * barycentricGradient s c j b -
            barycentricGradient s c i b * barycentricGradient s c j a) := by
    simp only [partial_eq, affineField_edges, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases orientedCellEdge s c r with
    | none => simp
    | some edge => obtain ⟨i, j⟩ := edge; ring
  funext k
  change curlVector s c e k = curlFromPartials s c e k
  fin_cases k <;> simp [curlFromPartials, curlVector_edges, pointCross, component, Matrix.cons_val]
  all_goals
    refine Finset.sum_congr rfl fun r _ => ?_
    cases orientedCellEdge s c r with
    | none => rfl
    | some edge => obtain ⟨i, j⟩ := edge; rfl

/-- Affine point weights sum to one, and tangent weights sum to zero. -/
def faceVector (face : Fin 3 → Vertex) (w : Fin 3 → ℝ) : PointVec :=
  ∑ j, w j • vertex (face j)

private def faceWeight (face : Fin 3 → Vertex) (w : Fin 3 → ℝ) (v : Vertex) : ℝ :=
  ∑ j, if face j = v then w j else 0

private theorem faceGradient (s : Side) (c : Cell) (i : Corner) (face : Fin 3 → Vertex)
    (slots : Fin 3 → Corner) (fits : ∀ j, cellCorner s c (slots j) = face j) (w : Fin 3 → ℝ) :
    pointDot (faceVector face w) (barycentricGradient s c i) =
      faceWeight face w (cellCorner s c i) + (∑ j, w j) *
        (pointDot (cellPoint s c 0) (barycentricGradient s c i) - (if i = 0 then 1 else 0)) := by
  have atVertex (j : Fin 3) :
      pointDot (vertex (face j)) (barycentricGradient s c i) =
        (if face j = cellCorner s c i then 1 else 0) +
          (pointDot (cellPoint s c 0) (barycentricGradient s c i) - (if i = 0 then 1 else 0)) := by
    have h := barycentricWeight_corner s c i (slots j)
    have same : face j = cellCorner s c i ↔ i = slots j := by
      rw [← fits j, (cellCorner_injective s c).eq_iff, eq_comm]
    simp only [barycentricWeight, pointDot, Fin.sum_univ_three, Pi.sub_apply, cellPoint, fits j] at h
    simp only [pointDot, Fin.sum_univ_three, cellPoint, same]
    nlinarith only [h]
  calc
    _ = ∑ j, w j * pointDot (vertex (face j)) (barycentricGradient s c i) := by
      simp [faceVector, pointDot, Fin.sum_univ_three, smul_eq_mul]
      ring
    _ = _ := by simp_rw [atVertex, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_mul, faceWeight]

private theorem trace_evaluation (s : Side) (c : Cell) (e : Circulation) (face : Fin 3 → Vertex)
    (slots : Fin 3 → Corner) (fits : ∀ j, cellCorner s c (slots j) = face j)
    (w d : Fin 3 → ℝ) (hw : ∑ j, w j = 1) (hd : ∑ j, d j = 0) :
    pointDot (faceVector face d) (WithLp.ofLp (physicalField s c e (coordinatePoint (faceVector face w)))) =
      ∑ r : Edge, e r * (faceWeight face w (freeEdge r).1 * faceWeight face d (freeEdge r).2 -
        faceWeight face w (freeEdge r).2 * faceWeight face d (freeEdge r).1) := by
  have weights (i : Corner) : barycentricWeight s c i (faceVector face w) =
      faceWeight face w (cellCorner s c i) := by
    have h := faceGradient s c i face slots fits w
    simp only [hw, one_mul, pointDot, Fin.sum_univ_three] at h
    simp only [barycentricWeight, pointDot, Fin.sum_univ_three, Pi.sub_apply]
    nlinarith only [h]
  have tangent (i : Corner) : pointDot (faceVector face d) (barycentricGradient s c i) =
      faceWeight face d (cellCorner s c i) := by
    simpa [hd] using faceGradient s c i face slots fits d
  simp only [physicalField_affine, coordinates_asPoint, pointDot, affineField_edges, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases edge : orientedCellEdge s c r with
  | none =>
    rcases orientedCellEdge_none edge with h | h
    · have absent (j : Fin 3) : face j ≠ (freeEdge r).1 := fun eq => h (slots j) ((fits j).trans eq)
      simp [faceWeight, absent]
    · have absent (j : Fin 3) : face j ≠ (freeEdge r).2 := fun eq => h (slots j) ((fits j).trans eq)
      simp [faceWeight, absent]
  | some corners =>
    obtain ⟨i, j⟩ := corners
    obtain ⟨first, second⟩ := orientedCellEdge_some edge
    have factor (u : ℝ) (v : PointVec) :
        (∑ k, faceVector face d k * (e r * (u * v k))) = e r * u * pointDot (faceVector face d) v := by
      rw [pointDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [weights, mul_sub, Finset.sum_sub_distrib, factor, tangent, first, second]
    ring

theorem common_face_trace (s t : Side) (c b : Cell) (e : Circulation) (face : Fin 3 → Vertex)
    (left right : Fin 3 → Corner) (hl : ∀ j, cellCorner s c (left j) = face j)
    (hr : ∀ j, cellCorner t b (right j) = face j)
    (w d : Fin 3 → ℝ) (hw : ∑ j, w j = 1) (hd : ∑ j, d j = 0) :
    pointDot (faceVector face d) (WithLp.ofLp (physicalField s c e (coordinatePoint (faceVector face w)))) =
      pointDot (faceVector face d) (WithLp.ofLp (physicalField t b e (coordinatePoint (faceVector face w)))) :=
  (trace_evaluation s c e face left hl w d hw hd).trans (trace_evaluation t b e face right hr w d hw hd).symm

theorem boundary_face_trace (s : Side) (c : Cell) (e : Circulation) (face : Fin 3 → Vertex)
    (slots : Fin 3 → Corner) (fits : ∀ j, cellCorner s c (slots j) = face j)
    (boundary : isBoundaryFace face) (w d : Fin 3 → ℝ) (hw : ∑ j, w j = 1) (hd : ∑ j, d j = 0) :
    pointDot (faceVector face d) (WithLp.ofLp (physicalField s c e (coordinatePoint (faceVector face w)))) = 0 := by
  rw [trace_evaluation s c e face slots fits w d hw hd]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases tail : ∃ i, face i = (freeEdge r).1
  · by_cases head : ∃ j, face j = (freeEdge r).2
    · obtain ⟨i, a⟩ := tail
      obtain ⟨j, b⟩ := head
      have distinct : i ≠ j := fun h => (freeEdge_increasing r).ne (a.symm.trans (h ▸ b))
      have edge := isBoundaryFace_edge boundary distinct
      rw [a, b] at edge
      exact (((free_edge_inventory _ _).mp ⟨r, (Prod.eta _).symm⟩).2.2 edge).elim
    · simp [faceWeight, not_exists.mp head]
  · simp [faceWeight, not_exists.mp tail]

end

end Max.AsymmetricTetrahedralConformity
