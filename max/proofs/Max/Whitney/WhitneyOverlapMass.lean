import Max.Remeshing.AffineTriangleOverlap
import Max.Geometry.PlanarMeshAssembly

/-!
# Whitney overlap mass

For a mesh `m` of `WhitneyWriteHaloControlsGeometry`, `field m i` assembles, on the closed face
carriers, the affine Whitney pieces `whitney m.vertex (m.face k) (m.edge i)` of edge `i`.
`overlapMass A B child row col` is the rational sum over the children `k` of `affineMass` of the
vertex samples of the row piece of `A` and the column piece of `B` at the vertices of child `k`.
`AffineQ` is a planar affine field with rational coefficients, and `overlapLoad r A child row` is
the corresponding sum for `r` against the pieces of `A`.

`integral_field_dot`: if the faces of `A` and `B` and the children satisfy a `Certificate`, then
the Lebesgue integral over the union of the faces of `A` of `dot (field A i) (field B j)` is
`overlapMass A B child row col i j`. `integral_affine_field` is the same for an affine field `r`
against `field A i`. `domain_ae_eq_left` and `domain_ae_eq_right` show that both face unions are
almost everywhere the union of the children. The material tensor of a mesh plays no role.
-/

namespace Max.WhitneyOverlapMass

open MeasureTheory Set Matrix
open RemeshingWhitneyControls (Mat realMat)
open RemeshingWhitneyNoDwellGeometry (Point PointQ dot point affineInterpolation
  referenceBarycentric)
open WhitneyWriteHaloControlsGeometry (Mesh facePoints triangleDet whitney whitneyQ affineMass
  applyTensor chart chart_apply integral_affineMass whitney_interpolation barycentric gradient)
open AffineTriangleOverlap PlanarMeshAssembly

set_option autoImplicit false

/-- The faces of a mesh as rational triangles. -/
def faces {v e f : ℕ} (m : Mesh v e f) (h : ∀ k, triangleDet (facePoints m k) ≠ 0)
    (k : Fin f) : Tri :=
  ⟨facePoints m k, h k⟩

/-- A planar affine field `x ↦ base + linear x` with rational coefficients. -/
structure AffineQ where
  base : PointQ
  linear : Mat 2 2

/-- The value of an affine field at a rational point. -/
def AffineQ.evalQ (r : AffineQ) (p : PointQ) : PointQ := r.base + applyTensor r.linear p

/-- The rational sum of `affineMass` over the children, for the row pieces of `A` against the
column pieces of `B`. -/
def overlapMass {vA eA fA vB eB fB n : ℕ} (A : Mesh vA eA fA) (B : Mesh vB eB fB)
    (child : Fin n → Fin 3 → PointQ) (row : Fin n → Fin fA) (col : Fin n → Fin fB) :
    Mat eA eB :=
  of fun i j => ∑ k, affineMass (child k)
    (fun l => whitneyQ A.vertex (A.face (row k)) (A.edge i) (child k l))
    (fun l => whitneyQ B.vertex (B.face (col k)) (B.edge j) (child k l))

/-- The rational sum of `affineMass` over the children, for an affine field against the row
pieces of `A`. -/
def overlapLoad {vA eA fA n : ℕ} (r : AffineQ) (A : Mesh vA eA fA)
    (child : Fin n → Fin 3 → PointQ) (row : Fin n → Fin fA) (i : Fin eA) : ℚ :=
  ∑ k, affineMass (child k) (fun l => r.evalQ (child k l))
    (fun l => whitneyQ A.vertex (A.face (row k)) (A.edge i) (child k l))

noncomputable section

/-- The real affine field of `r`. -/
def AffineQ.eval (r : AffineQ) (x : Point) : Point :=
  point r.base + applyTensor (realMat r.linear) x

/-- Whitney field of edge `i` of `m`, assembled from its affine pieces on the face carriers. -/
def field {v e f : ℕ} (m : Mesh v e f) (i : Fin e) : Point → Point :=
  assemble (fun k => WhitneyWriteHaloControlsGeometry.carrier (facePoints m k))
    (fun k => whitney m.vertex (m.face k) (m.edge i))

theorem AffineQ.continuous (r : AffineQ) : Continuous r.eval := by
  unfold AffineQ.eval applyTensor
  fun_prop

theorem AffineQ.interpolation (r : AffineQ) (p : Fin 3 → PointQ) (x : Point) :
    r.eval (chart p x) = affineInterpolation (fun i => r.evalQ (p i)) x := by
  rw [chart_apply]
  ext <;> simp [AffineQ.eval, AffineQ.evalQ, affineInterpolation, applyTensor, realMat,
    referenceBarycentric, point, Fin.sum_univ_three, Matrix.cons_val] <;> ring

theorem continuous_whitney {v : ℕ} (vertex : Fin v → PointQ)
    (t : Fin 3 → Fin v) (edge : Fin v × Fin v) : Continuous (whitney vertex t edge) := by
  unfold whitney barycentric dot
  fun_prop

section Children

variable {I J : Type*} [DecidableEq I] [DecidableEq J] {n : ℕ}
  {left : I → Tri} {right : J → Tri} {child : Fin n → Tri} {row : Fin n → I} {col : Fin n → J}

private theorem labelled_union (owner : Fin n → I) :
    (⋃ i, ⋃ k ∈ Finset.univ.filter (fun k => owner k = i), carrier (child k)) =
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), carrier (child k) := by
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · rintro ⟨_, k, _, hx⟩
    exact ⟨k, hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨owner k, k, rfl, hx⟩

/-- The union of the row parents is almost everywhere the union of the children. -/
theorem domain_ae_eq_left [Fintype I] (h : Certificate left right child row col) :
    domain (fun i => carrier (left i)) =ᵐ[volume]
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), carrier (child k) := by
  have a := Filter.EventuallyEq.iUnion h.rowCover
  rwa [labelled_union] at a

/-- The union of the column parents is almost everywhere the union of the children. -/
theorem domain_ae_eq_right [Fintype J] (h : Certificate left right child row col) :
    domain (fun j => carrier (right j)) =ᵐ[volume]
      ⋃ k ∈ (Finset.univ : Finset (Fin n)), carrier (child k) := by
  have a := Filter.EventuallyEq.iUnion h.colCover
  rwa [labelled_union] at a

/-- The core identity: two fields that agree almost everywhere on each child with continuous
pieces interpolating rational vertex samples integrate to the sum of `affineMass`. -/
theorem integral_children_dot [Fintype I] (h : Certificate left right child row col)
    (F G : Point → Point) (f g : Fin n → Point → Point) (u w : Fin n → Fin 3 → PointQ)
    (fc : ∀ k, Continuous (f k)) (gc : ∀ k, Continuous (g k))
    (fu : ∀ k x, f k (chart (child k).vertex x) = affineInterpolation (u k) x)
    (gw : ∀ k x, g k (chart (child k).vertex x) = affineInterpolation (w k) x)
    (agreeF : ∀ k, F =ᵐ[volume.restrict (carrier (child k))] f k)
    (agreeG : ∀ k, G =ᵐ[volume.restrict (carrier (child k))] g k) :
    (∫ x in domain (fun i => carrier (left i)), dot (F x) (G x)) =
      ∑ k, (affineMass (child k).vertex (u k) (w k) : ℝ) := by
  have piece (k : Fin n) : (fun x => dot (F x) (G x)) =ᵐ[volume.restrict (carrier (child k))]
      fun x => dot (f k x) (g k x) := by
    filter_upwards [agreeF k, agreeG k] with x hf hg
    rw [hf, hg]
  have integrable (k : Fin n) : IntegrableOn (fun x => dot (F x) (G x)) (carrier (child k)) :=
    ((continuous_dot (fc k) (gc k)).continuousOn.integrableOn_compact
      (compact_carrier _)).congr (piece k).symm
  rw [setIntegral_congr_set (domain_ae_eq_left h),
    integral_children child h.disjoint _ _ integrable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_congr_ae (piece k)]
  exact integral_affineMass _ _ _ (child k).nondegenerate _ _ (fu k) (gw k)

end Children

section Meshes

variable {vA eA fA vB eB fB n : ℕ} {A : Mesh vA eA fA} {B : Mesh vB eB fB}
  {hA : ∀ k, triangleDet (facePoints A k) ≠ 0} {child : Fin n → Tri} {row : Fin n → Fin fA}

private theorem field_agrees {J : Type*} [DecidableEq J] {right : J → Tri} {col : Fin n → J}
    (h : Certificate (faces A hA) right child row col) (i : Fin eA) (k : Fin n) :
    field A i =ᵐ[volume.restrict (carrier (child k))]
      whitney A.vertex (A.face (row k)) (A.edge i) :=
  ae_restrict_of_ae_restrict_of_subset (h.insideRow k)
    (assemble_agrees (fun a => carrier (faces A hA a)) (fun _ => measurable_carrier _)
      h.leftDisjoint _ (row k))

private theorem field_agrees_right {I : Type*} [DecidableEq I] {left : I → Tri}
    {hB : ∀ k, triangleDet (facePoints B k) ≠ 0} {col : Fin n → Fin fB} {row' : Fin n → I}
    (h : Certificate left (faces B hB) child row' col) (j : Fin eB) (k : Fin n) :
    field B j =ᵐ[volume.restrict (carrier (child k))]
      whitney B.vertex (B.face (col k)) (B.edge j) :=
  ae_restrict_of_ae_restrict_of_subset (h.insideCol k)
    (assemble_agrees (fun a => carrier (faces B hB a)) (fun _ => measurable_carrier _)
      h.rightDisjoint _ (col k))

/-- The Lebesgue integral of the dot product of two assembled Whitney fields is the rational
overlap mass of any certificate. -/
theorem integral_field_dot {hB : ∀ k, triangleDet (facePoints B k) ≠ 0} {col : Fin n → Fin fB}
    (h : Certificate (faces A hA) (faces B hB) child row col) (i : Fin eA) (j : Fin eB) :
    (∫ x in domain (fun k => carrier (faces A hA k)), dot (field A i x) (field B j x)) =
      (overlapMass A B (fun k => (child k).vertex) row col i j : ℝ) := by
  rw [integral_children_dot h _ _ (fun k => whitney A.vertex (A.face (row k)) (A.edge i))
    (fun k => whitney B.vertex (B.face (col k)) (B.edge j)) _ _
    (fun _ => continuous_whitney _ _ _) (fun _ => continuous_whitney _ _ _)
    (fun _ => whitney_interpolation _ _ _ _) (fun _ => whitney_interpolation _ _ _ _)
    (field_agrees h i) (field_agrees_right h j)]
  simp only [overlapMass, of_apply, Rat.cast_sum]

/-- The Lebesgue integral of the dot product of an affine field with an assembled Whitney field
is the rational overlap load of any certificate. -/
theorem integral_affine_field {J : Type*} [DecidableEq J] {right : J → Tri} {col : Fin n → J}
    (h : Certificate (faces A hA) right child row col) (r : AffineQ) (i : Fin eA) :
    (∫ x in domain (fun k => carrier (faces A hA k)), dot (r.eval x) (field A i x)) =
      (overlapLoad r A (fun k => (child k).vertex) row i : ℝ) := by
  rw [integral_children_dot h _ _ (fun _ => r.eval)
    (fun k => whitney A.vertex (A.face (row k)) (A.edge i)) _ _ (fun _ => r.continuous)
    (fun _ => continuous_whitney _ _ _) (fun _ => r.interpolation _)
    (fun _ => whitney_interpolation _ _ _ _) (fun _ => Filter.EventuallyEq.rfl)
    (field_agrees h i)]
  simp only [overlapLoad, Rat.cast_sum]

end Meshes

end

end Max.WhitneyOverlapMass

/-- info: 'Max.WhitneyOverlapMass.integral_field_dot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyOverlapMass.integral_field_dot

/-- info: 'Max.WhitneyOverlapMass.integral_affine_field' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyOverlapMass.integral_affine_field
