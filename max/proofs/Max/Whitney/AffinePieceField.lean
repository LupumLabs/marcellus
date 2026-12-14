import Max.Whitney.WhitneyOverlapMass
import Max.Geometry.PlanarL2

/-!
# Fields assembled from rational affine pieces

`rotation t` is the affine field `(a_x - b y, a_y + b x)` of a triple `t = (a_x, a_y, b)`
(`rotation_eval`).
`pieceField cell P` assembles the affine pieces `(P f).eval` on the carriers of the triangles
`cell f`. For a `Certificate` with rows `left` and columns `right`:

* `integral_pieceField_dot`: the Lebesgue integral over the union of the row triangles of
  `dot (pieceField left P) (pieceField right Q)` is `pieceMass child row col P Q`, the rational
  sum over the children of `affineMass` of the vertex samples of the row and column pieces;
* `ae_eq_of_children`: two fields that agree almost everywhere on each child with functions that
  interpolate the same rational vertex samples agree almost everywhere on that union;
* `pieceField_agrees_left`, `field_agrees_left` and their column forms: assembled fields agree
  almost everywhere on each child with the piece of its parent.

`pieceField_eq_field`: affine pieces with the vertex samples of the Whitney field of an edge give
that Whitney field. `pieceField_const` evaluates a field with one piece on every triangle.
`toPlane_congr` and `toPlane_sub_sum` relate classes in `Plane Ω` of fields that agree almost
everywhere on `Ω` with a linear combination.
-/

namespace Max.AffinePieceField

open MeasureTheory Set Matrix
open RemeshingWhitneyNoDwellGeometry (Point PointQ dot point affineInterpolation
  referenceBarycentric)
open WhitneyWriteHaloControlsGeometry (Mesh facePoints triangleDet whitney whitneyQ affineMass
  chart whitney_interpolation)
open AffineTriangleOverlap PlanarMeshAssembly PlanarL2 WhitneyOverlapMass

set_option autoImplicit false

/-- The affine field `(a_x - b y, a_y + b x)` of the triple `(a_x, a_y, b)` (`rotation_eval`). -/
def rotation (t : ℚ × ℚ × ℚ) : AffineQ := ⟨(t.1, t.2.1), !![0, -t.2.2; t.2.2, 0]⟩

/-- The rational sum over the children of `affineMass` of the vertex samples of the row pieces
`P` and the column pieces `Q`. -/
def pieceMass {n nI nJ : ℕ} (child : Fin n → Tri) (row : Fin n → Fin nI) (col : Fin n → Fin nJ)
    (P : Fin nI → AffineQ) (Q : Fin nJ → AffineQ) : ℚ :=
  ∑ k, affineMass (child k).vertex (fun l => (P (row k)).evalQ ((child k).vertex l))
    (fun l => (Q (col k)).evalQ ((child k).vertex l))

noncomputable section

theorem rotation_eval (t : ℚ × ℚ × ℚ) (x : Point) :
    (rotation t).eval x = ((t.1 : ℝ) - t.2.2 * x.2, (t.2.1 : ℝ) + t.2.2 * x.1) := by
  ext
  · simp [rotation, AffineQ.eval, WhitneyWriteHaloControlsGeometry.applyTensor,
      RemeshingWhitneyControls.realMat, point]
    ring
  · simp [rotation, AffineQ.eval, WhitneyWriteHaloControlsGeometry.applyTensor,
      RemeshingWhitneyControls.realMat, point]

/-- The affine pieces `(P f).eval` assembled on the carriers of the triangles `cell f`. -/
def pieceField {n : ℕ} (cell : Fin n → Tri) (P : Fin n → AffineQ) : Point → Point :=
  assemble (fun f => carrier (cell f)) (fun f => (P f).eval)

section Children

variable {nI nJ n : ℕ} {left : Fin nI → Tri} {right : Fin nJ → Tri} {child : Fin n → Tri}
  {row : Fin n → Fin nI} {col : Fin n → Fin nJ}

theorem pieceField_agrees_left (h : Certificate left right child row col) (P : Fin nI → AffineQ)
    (k : Fin n) :
    pieceField left P =ᵐ[volume.restrict (carrier (child k))] (P (row k)).eval :=
  ae_restrict_of_ae_restrict_of_subset (h.insideRow k)
    (assemble_agrees (fun a => carrier (left a)) (fun _ => measurable_carrier _) h.leftDisjoint _
      (row k))

theorem pieceField_agrees_right (h : Certificate left right child row col)
    (Q : Fin nJ → AffineQ) (k : Fin n) :
    pieceField right Q =ᵐ[volume.restrict (carrier (child k))] (Q (col k)).eval :=
  ae_restrict_of_ae_restrict_of_subset (h.insideCol k)
    (assemble_agrees (fun a => carrier (right a)) (fun _ => measurable_carrier _) h.rightDisjoint
      _ (col k))

/-- The integral of the dot product of two piece fields is the rational sum over the children. -/
theorem integral_pieceField_dot (h : Certificate left right child row col)
    (P : Fin nI → AffineQ) (Q : Fin nJ → AffineQ) :
    (∫ x in domain (fun i => carrier (left i)), dot (pieceField left P x) (pieceField right Q x)) =
      (pieceMass child row col P Q : ℝ) := by
  rw [integral_children_dot h _ _ (fun k => (P (row k)).eval) (fun k => (Q (col k)).eval) _ _
    (fun _ => AffineQ.continuous _) (fun _ => AffineQ.continuous _)
    (fun _ => AffineQ.interpolation _ _) (fun _ => AffineQ.interpolation _ _)
    (pieceField_agrees_left h P) (pieceField_agrees_right h Q), pieceMass, Rat.cast_sum]

/-- Two fields that agree on each child with interpolants of the same samples agree almost
everywhere on the union of the row triangles. -/
theorem ae_eq_of_children (h : Certificate left right child row col) {F G : Point → Point}
    (f g : Fin n → Point → Point) (u : Fin n → Fin 3 → PointQ)
    (fu : ∀ k x, f k (chart (child k).vertex x) = affineInterpolation (u k) x)
    (gu : ∀ k x, g k (chart (child k).vertex x) = affineInterpolation (u k) x)
    (agreeF : ∀ k, F =ᵐ[volume.restrict (carrier (child k))] f k)
    (agreeG : ∀ k, G =ᵐ[volume.restrict (carrier (child k))] g k) :
    F =ᵐ[volume.restrict (domain fun i => carrier (left i))] G := by
  rw [Filter.EventuallyEq, Measure.restrict_congr_set (domain_ae_eq_left h),
    ae_restrict_biUnion_finset_iff]
  intro k _
  filter_upwards [agreeF k, agreeG k, ae_restrict_mem (measurable_carrier (child k))]
    with x hF hG hx
  obtain ⟨y, -, rfl⟩ := hx
  rw [hF, hG, fu, gu]

end Children

section Meshes

variable {v e f nJ n : ℕ} {m : Mesh v e f} {hm : ∀ k, triangleDet (facePoints m k) ≠ 0}
  {right : Fin nJ → Tri} {child : Fin n → Tri} {row : Fin n → Fin f} {col : Fin n → Fin nJ}

theorem field_agrees_left (h : Certificate (faces m hm) right child row col) (i : Fin e)
    (k : Fin n) :
    field m i =ᵐ[volume.restrict (carrier (child k))]
      whitney m.vertex (m.face (row k)) (m.edge i) :=
  ae_restrict_of_ae_restrict_of_subset (h.insideRow k)
    (assemble_agrees (fun a => carrier (faces m hm a)) (fun _ => measurable_carrier _)
      h.leftDisjoint _ (row k))

theorem field_agrees_right {nI : ℕ} {left : Fin nI → Tri} {row' : Fin n → Fin nI}
    {col' : Fin n → Fin f} (h : Certificate left (faces m hm) child row' col') (i : Fin e)
    (k : Fin n) :
    field m i =ᵐ[volume.restrict (carrier (child k))]
      whitney m.vertex (m.face (col' k)) (m.edge i) :=
  ae_restrict_of_ae_restrict_of_subset (h.insideCol k)
    (assemble_agrees (fun a => carrier (faces m hm a)) (fun _ => measurable_carrier _)
      h.rightDisjoint _ (col' k))

/-- Affine pieces with the vertex samples of the Whitney field of edge `i` give that field. -/
theorem pieceField_eq_field (i : Fin e) (P : Fin f → AffineQ)
    (samples : ∀ k l, (P k).evalQ (facePoints m k l) =
      whitneyQ m.vertex (m.face k) (m.edge i) (facePoints m k l)) :
    pieceField (faces m hm) P = field m i := by
  have agree : ∀ k, ∀ x ∈ carrier (faces m hm k),
      (P k).eval x = whitney m.vertex (m.face k) (m.edge i) x := by
    intro k x hx
    obtain ⟨y, -, rfl⟩ := hx
    change (P k).eval (chart (facePoints m k) y) =
      whitney m.vertex (m.face k) (m.edge i) (chart (facePoints m k) y)
    rw [AffineQ.interpolation, whitney_interpolation]
    exact congrArg (fun u => affineInterpolation u y) (funext (samples k))
  funext x
  change assemble (fun a => carrier (faces m hm a)) _ x =
    assemble (fun a => carrier (faces m hm a)) _ x
  unfold assemble
  split_ifs with hx
  · exact agree _ _ (Classical.choose_spec (mem_iUnion.mp hx))
  · rfl

end Meshes

/-- A field with the piece `r` on every triangle is `r.eval` on the union of the triangles. -/
theorem pieceField_const {n : ℕ} (cell : Fin n → Tri) (r : AffineQ) {x : Point}
    (hx : x ∈ domain fun i => carrier (cell i)) : pieceField cell (fun _ => r) x = r.eval x := by
  unfold pieceField assemble
  rw [dif_pos hx]

theorem affineInterpolation_sub_sum {ι : Type*} (s : Finset ι) (u : Fin 3 → PointQ)
    (c : ι → ℚ) (w : ι → Fin 3 → PointQ) (x : Point) :
    affineInterpolation (fun l => u l - ∑ a ∈ s, c a • w a l) x =
      affineInterpolation u x - ∑ a ∈ s, (c a : ℝ) • affineInterpolation (w a) x := by
  have hp : ∀ l, point (u l - ∑ a ∈ s, c a • w a l) =
      point (u l) - ∑ a ∈ s, (c a : ℝ) • point (w a l) := by
    intro l
    ext <;> simp [point, Prod.fst_sum, Prod.snd_sum]
  simp only [affineInterpolation, hp, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm]

/-- Classes of fields that agree almost everywhere on `Ω` are equal. -/
theorem toPlane_congr {Ω : Set Point} {F G : Point → Point} (hF : Square Ω F) (hG : Square Ω G)
    (e : F =ᵐ[volume.restrict Ω] G) : toPlane hF = toPlane hG := by
  ext j : 1
  fin_cases j
  · exact MemLp.toLp_congr hF.fst hG.fst (e.mono fun _ h => congrArg Prod.fst h)
  · exact MemLp.toLp_congr hF.snd hG.snd (e.mono fun _ h => congrArg Prod.snd h)

private theorem coeFn_sum {Ω : Set Point} {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 (volume.restrict Ω)) :
    ⇑(∑ a ∈ s, g a) =ᵐ[volume.restrict Ω] fun x => ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ b ∈ s, g b), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private theorem plane_sum_apply {Ω : Set Point} {ι : Type*} (s : Finset ι)
    (g : ι → Plane Ω) (j : Fin 2) : (∑ a ∈ s, g a) j = ∑ a ∈ s, g a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- The class of a field equal almost everywhere on `Ω` to `R - ∑ a, c a • X a` is the same
combination of classes. -/
theorem toPlane_sub_sum {Ω : Set Point} {ι : Type*} [Fintype ι] {F R : Point → Point}
    {X : ι → Point → Point} (c : ι → ℝ) (hF : Square Ω F) (hR : Square Ω R)
    (hX : ∀ a, Square Ω (X a)) (e : F =ᵐ[volume.restrict Ω] fun x => R x - ∑ a, c a • X a x) :
    toPlane hF = toPlane hR - ∑ a, c a • toPlane (hX a) := by
  have each (π : Point →ₗ[ℝ] ℝ) (j : Fin 2)
      (hπF : MemLp (fun x => π (F x)) 2 (volume.restrict Ω))
      (hπR : MemLp (fun x => π (R x)) 2 (volume.restrict Ω))
      (hπX : ∀ a, MemLp (fun x => π (X a x)) 2 (volume.restrict Ω))
      (comp : (toPlane hF) j = hπF.toLp _ ∧ (toPlane hR) j = hπR.toLp _ ∧
        ∀ a, (toPlane (hX a)) j = (hπX a).toLp _) :
      (toPlane hF) j = (toPlane hR - ∑ a, c a • toPlane (hX a)) j := by
    rw [PiLp.sub_apply, plane_sum_apply]
    simp only [PiLp.smul_apply]
    rw [comp.1, comp.2.1]
    simp only [comp.2.2]
    apply Lp.ext
    filter_upwards [hπF.coeFn_toLp, hπR.coeFn_toLp,
      Lp.coeFn_sub (hπR.toLp _) (∑ a, c a • (hπX a).toLp _),
      coeFn_sum Finset.univ (fun a => c a • (hπX a).toLp _),
      ae_all_iff.mpr (fun a => (hπX a).coeFn_toLp),
      ae_all_iff.mpr (fun a => Lp.coeFn_smul (c a) ((hπX a).toLp _)), e] with
      x hFx hRx hsub hsum hXx hsmul hex
    rw [hFx, hsub, Pi.sub_apply, hRx, hsum, hex]
    simp only [map_sub, map_sum, map_smul, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmul a, Pi.smul_apply, hXx a, smul_eq_mul]
  ext j : 1
  fin_cases j
  · exact each (LinearMap.fst ℝ ℝ ℝ) 0 hF.fst hR.fst (fun a => (hX a).fst)
      ⟨rfl, rfl, fun _ => rfl⟩
  · exact each (LinearMap.snd ℝ ℝ ℝ) 1 hF.snd hR.snd (fun a => (hX a).snd)
      ⟨rfl, rfl, fun _ => rfl⟩

theorem square_pieceField {n : ℕ} (cell : Fin n → Tri)
    (disjoint : Pairwise fun a b => AEDisjoint volume (carrier (cell a)) (carrier (cell b)))
    (P : Fin n → AffineQ) : Square (domain fun f => carrier (cell f)) (pieceField cell P) :=
  ⟨memLp_assemble _ (fun f => compact_carrier (cell f)) disjoint _
      (fun _ => AffineQ.continuous _) Prod.fst continuous_fst,
    memLp_assemble _ (fun f => compact_carrier (cell f)) disjoint _
      (fun _ => AffineQ.continuous _) Prod.snd continuous_snd⟩

theorem square_field {v e f : ℕ} (m : Mesh v e f) (hm : ∀ k, triangleDet (facePoints m k) ≠ 0)
    (disjoint : Pairwise fun a b =>
      AEDisjoint volume (carrier (faces m hm a)) (carrier (faces m hm b))) (i : Fin e) :
    Square (domain fun k => carrier (faces m hm k)) (field m i) :=
  ⟨memLp_assemble (fun k => carrier (faces m hm k)) (fun _ => compact_carrier _) disjoint
      (fun k => whitney m.vertex (m.face k) (m.edge i)) (fun _ => continuous_whitney _ _ _)
      Prod.fst continuous_fst,
    memLp_assemble (fun k => carrier (faces m hm k)) (fun _ => compact_carrier _) disjoint
      (fun k => whitney m.vertex (m.face k) (m.edge i)) (fun _ => continuous_whitney _ _ _)
      Prod.snd continuous_snd⟩

end

end Max.AffinePieceField

/-- info: 'Max.AffinePieceField.integral_pieceField_dot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffinePieceField.integral_pieceField_dot

/-- info: 'Max.AffinePieceField.toPlane_sub_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.AffinePieceField.toPlane_sub_sum
