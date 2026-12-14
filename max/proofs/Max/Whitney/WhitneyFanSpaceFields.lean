import Max.Whitney.WhitneyFanGeometry
import Max.Whitney.WhitneyFanSpaceChecks

/-!
# Whitney edge classes of the four fans

The 28 common exterior Whitney fields agree across the overlay triangles. On each child,
the exterior triangle and its vertices coincide, or the edge is absent from both faces.
The global fields are reconstructed on each face by checking their three vertex values and
interpolating the affine pieces. The sampled sum only needs the edges incident to that face.
-/

namespace Max.WhitneyFanSpace

open MeasureTheory Set Matrix
open RemeshingWhitneyNoDwellGeometry (Point PointQ point affineInterpolation)
open WhitneyWriteHaloControlsGeometry (facePoints whitney whitneyQ localBoundary edgeSign
  whitney_interpolation)
open AffineTriangleOverlap PlanarMeshAssembly PlanarL2 WhitneyOverlapMass AffinePieceField
  WhitneyFanGeometryData WhitneyFanGeometry

set_option autoImplicit false

/-- Square integrability of each assembled Whitney edge field on the common box. -/
theorem edge_square (i : Fin 4) (e : Fin 36) : Square box (field (fan i) e) :=
  (square_field (fan i) (fan_det i) (mesh_certificate i).leftDisjoint e).congr_set (domain_eq i)

/-- The class of the assembled Whitney field of oriented edge `e` of fan `i`. -/
noncomputable def edgeClass (i : Fin 4) (e : Fin 36) : Plane box := toPlane (edge_square i e)

theorem representative_eq_edgeClass (i : Fin 4) (k : Fin 5) :
    representative i k = edgeClass i (repEdge k) := rfl

private abbrev absent (f : Fin 20) (e : Fin 36) : Prop :=
  ∀ k : Fin 3, edgeSign ((fan 0).edge e) ((fan 0).face f (localBoundary k).1)
    ((fan 0).face f (localBoundary k).2) = 0

private theorem whitney_absent (i : Fin 4) (f : Fin 20) (e : Fin 36) (h : absent f e) :
    whitney (fan i).vertex ((fan i).face f) ((fan i).edge e) = 0 := by
  have hz : ∀ k : Fin 3, edgeSign ((fan i).edge e) ((fan i).face f (localBoundary k).1)
      ((fan i).face f (localBoundary k).2) = 0 := h
  funext x
  simp [whitney, hz]

/-- An overlay child either sees the same exterior triangle on both sides or lies
between two faces on which every exterior edge has zero Whitney form. -/
private abbrev exteriorMatch (i j : Fin 4) (r s : Fin 20) : Prop :=
  (r = s ∧ ∀ l, facePoints (fan i) r l = facePoints (fan j) s l) ∨
    ∀ a : Fin 28, absent r (extEdge a) ∧ absent s (extEdge a)

private theorem exterior_piece_eq (i j : Fin 4) (r s : Fin 20) (a : Fin 28)
    (h : exteriorMatch i j r s) :
    whitney (fan i).vertex ((fan i).face r) ((fan i).edge (extEdge a)) =
      whitney (fan j).vertex ((fan j).face s) ((fan j).edge (extEdge a)) := by
  rcases h with ⟨rfl, hv⟩ | hz
  · have hface : (fan i).vertex ∘ (fan i).face r = (fan j).vertex ∘ (fan j).face r := funext hv
    have h0 : (fan i).vertex ((fan i).face r 0) = (fan j).vertex ((fan j).face r 0) := hv 0
    funext x
    simp only [whitney, hface, h0]
    rfl
  · rw [whitney_absent _ _ _ (hz a).1, whitney_absent _ _ _ (hz a).2]

private theorem exterior_of_overlay {n : ℕ} {i j : Fin 4} {child : Fin n → Tri}
    {row col : Fin n → Fin 20} (h : Certificate (face i) (face j) child row col)
    (matchFaces : ∀ c, exteriorMatch i j (row c) (col c)) (a : Fin 28) :
    edgeClass i (extEdge a) = edgeClass j (extEdge a) := by
  apply toPlane_congr
  rw [← Measure.restrict_congr_set (domain_eq i), Filter.EventuallyEq,
    Measure.restrict_congr_set (domain_ae_eq_left h), ae_restrict_biUnion_finset_iff]
  intro c _
  exact (field_agrees_left h (extEdge a) c).trans
    ((Filter.EventuallyEq.of_eq (exterior_piece_eq i j _ _ a (matchFaces c))).trans
      (field_agrees_right h (extEdge a) c).symm)

/-- Every fan gives the same class for each of the 28 exterior edges. -/
theorem common_exterior (i : Fin 4) (a : Fin 28) :
    common (a.castAdd 3) = edgeClass i (extEdge a) := by
  rw [common_whitney]
  change edgeClass 0 (extEdge a) = edgeClass i (extEdge a)
  fin_cases i
  · rfl
  · exact (exterior_of_overlay c10_certificate (by decide +kernel) a).symm
  · exact (exterior_of_overlay c20_certificate (by decide +kernel) a).symm
  · exact exterior_of_overlay c03_certificate (by decide +kernel) a

private def incidentEdges (f : Fin 20) : Finset (Fin 36) :=
  Finset.univ.filter fun e => ¬ absent f e

private abbrev vertexReconstruction (i : Fin 4) (f : Fin 20) (g : Fin 3) (l : Fin 3) : Prop :=
  (globalAff g).evalQ (facePoints (fan i) f l) =
    ∑ e ∈ incidentEdges f, globalDof i g e •
      whitneyQ (fan i).vertex ((fan i).face f) ((fan i).edge e) (facePoints (fan i) f l)

private theorem global_samples (i : Fin 4) (f : Fin 20) (g : Fin 3) (l : Fin 3) :
    (globalAff g).evalQ (facePoints (fan i) f l) =
      ∑ e, globalDof i g e •
        whitneyQ (fan i).vertex ((fan i).face f) ((fan i).edge e) (facePoints (fan i) f l) := by
  have samples : vertexReconstruction i f g l := by
    revert f g l
    fin_cases i <;> decide +kernel
  refine samples.trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  intro e _ he
  have hz : ∀ k : Fin 3, edgeSign ((fan i).edge e) ((fan i).face f (localBoundary k).1)
      ((fan i).face f (localBoundary k).2) = 0 := by
    change absent f e
    simpa [incidentEdges] using he
  simp [whitneyQ, hz]

private theorem affineInterpolation_sum {ι : Type*} [Fintype ι] (c : ι → ℚ)
    (w : ι → Fin 3 → PointQ) (x : Point) :
    affineInterpolation (fun l => ∑ e, c e • w e l) x =
      ∑ e, (c e : ℝ) • affineInterpolation (w e) x := by
  have hp (l : Fin 3) : point (∑ e, c e • w e l) = ∑ e, (c e : ℝ) • point (w e l) := by
    ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]
  simp only [affineInterpolation, hp, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

private theorem global_ae (i : Fin 4) (g : Fin 3) :
    (globalAff g).eval =ᵐ[volume.restrict box]
      fun x => ∑ e, (globalDof i g e : ℝ) • field (fan i) e x := by
  rw [← Measure.restrict_congr_set (domain_eq i)]
  refine ae_eq_of_children (mesh_certificate i) (fun _ => (globalAff g).eval)
    (fun f x => ∑ e, (globalDof i g e : ℝ) •
      whitney (fan i).vertex ((fan i).face f) ((fan i).edge e) x)
    (fun f l => (globalAff g).evalQ (facePoints (fan i) f l))
    (fun _ _ => AffineQ.interpolation _ _ _) ?_ (fun _ => Filter.EventuallyEq.rfl) ?_
  · intro f x
    simp only [whitney_interpolation, ← affineInterpolation_sum]
    exact congrArg (fun u => affineInterpolation u x) (funext fun l => (global_samples i f g l).symm)
  · intro f
    filter_upwards [ae_all_iff.mpr fun e => field_agrees_left (mesh_certificate i) e f] with x hx
    exact Finset.sum_congr rfl fun e _ => congrArg ((globalDof i g e : ℝ) • ·) (hx e)

/-- Whitney interpolation on every fan reproduces each global affine field. -/
theorem global_edge_sum (i : Fin 4) (g : Fin 3) :
    toPlane (global_square g) = ∑ e, (globalDof i g e : ℝ) • edgeClass i e := by
  have hzero : Square box (fun _ => (0 : Point)) := ⟨MemLp.zero, MemLp.zero⟩
  have hz : toPlane hzero = 0 := by
    ext j : 1
    fin_cases j
    · exact MemLp.toLp_zero hzero.fst
    · exact MemLp.toLp_zero hzero.snd
  have h := toPlane_sub_sum (globalDof i g · : Fin 36 → ℝ) hzero (global_square g)
    (edge_square i) ((global_ae i g).mono fun x hx => (sub_eq_zero.mpr hx).symm)
  exact sub_eq_zero.mp (hz ▸ h.symm)

/-- The 31 common fields are assembled from the edge fields of each fan using the
exterior indicators and the oriented edge integrals of the three global fields. -/
theorem common_eq_edge_sum (i : Fin 4) (a : Fin 31) :
    common a = ∑ e, (commonDof i a e : ℝ) • edgeClass i e := by
  refine Fin.addCases (m := 28) (n := 3) ?_ ?_ a
  · intro b
    rw [common_exterior i b, Fintype.sum_eq_single (extEdge b)]
    · simp
    · intro e he
      simp [Ne.symm he]
  · intro g
    simpa only [commonDof_global, common_globalField] using global_edge_sum i g

end Max.WhitneyFanSpace

/-- info: 'Max.WhitneyFanSpace.representative_eq_edgeClass' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanSpace.representative_eq_edgeClass

/-- info: 'Max.WhitneyFanSpace.common_eq_edge_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanSpace.common_eq_edge_sum
