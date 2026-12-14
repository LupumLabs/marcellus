import Max.Whitney.WhitneyFanGeometryBlocks
import Max.Whitney.WhitneyFanGeometryOrthogonalLow
import Max.Whitney.WhitneyFanGeometryOrthogonalHigh
import Max.Whitney.FanCenterGain
import Max.Whitney.FanBridgeGain

/-!
# Square fan tables from the Whitney fields

`box` is the union of the twenty faces of fan `0` of `Max.WhitneyFanGeometryData`, and
`Plane box` is two copies of `L²` on it. `center_eq` lists the centers `(1/2, 1/2)`, `(1/4, 3/4)`,
`(1/4, 1/4)`, `(3/4, 3/4)`, `edge_oriented` the orientation of the edges, `repEdge_spec` the
edges `01`, `04`, `14`, `24`, `34`, and `extEdge_spec` the 28 edges with an endpoint off the unit
square. The common fields `common a` are the classes of the Whitney fields of those 28 edges on fan
`0` (`common_whitney`) and of `(1, 0)`, `(0, 1)` and `(-y, x)` (`common_globalField`,
`globalAff_eval`); `commonSpace` is their span. `representative i k` is the class of the Whitney
field of edge `repEdge k` of fan `i`, and `activeField i k` is `representative i k` minus
`∑ a, coef i k a • common a`. `read` is the class of `(x, 0)` (`readQ_eval`).

The certificates, the vertex samples and the rational sums of `Max.WhitneyFanGeometryCertificates`,
`Max.WhitneyFanGeometryTie`, `Max.WhitneyFanGeometryOrthogonalLow`,
`Max.WhitneyFanGeometryOrthogonalHigh` and `Max.WhitneyFanGeometryBlocks` are kernel-checked for
these `Fin`-indexed meshes. From them: `activeField_eq` writes `activeField i k` as the class of
an assembled field with rational affine pieces; `activeField_orthogonal` puts every active field in
the orthogonal complement of `commonSpace`; and `activeField_eq_projection` gives
`activeField i k = representative i k - commonSpace.starProjection (representative i k)`.
`tables : FanConstantOne.Tables middleGram middleLoad activeField read`, and `block_31_inner`
and `block_20_inner` give the blocks `(3, 1)` and `(2, 0)` of `middleGram`.

Instances, with `X = commonSpace`, `b = activeField` and `g = read`; finite dimension of
`commonSpace` is an instance here.
* `whitney_constant_one_fails` is `FanConstantOne.constant_one_fails`, and
  `whitney_bridge_constant_one_fails` is `FanBridgeGain.bridge_constant_one_fails`: `tables` and
  `activeField_orthogonal` are supplied, and the statements fix their words and inputs.
* `whitney_center_read_sq_le` is `FanCenterGain.center_read_sq_le`: `tables` is supplied; the
  letters of the word must be the three projections of that file and `x` must lie in the span of
  `activeField 0`. `whitney_center_sharp` is `FanCenterGain.center_sharp`: `tables` is supplied.
* `whitney_bridge_read_sq_le` and `whitney_bridge_read_sq_le_center` are
  `FanBridgeGain.bridge_read_sq_le` and `FanBridgeGain.bridge_read_sq_le_center`: `tables`,
  `block_31_inner` as `cross31` and `activeField_orthogonal` are supplied; the letters must be
  `0`, `1` or `3` (for the first, both `1` and `3` must occur), and `x` and `W x` must lie in the
  span of the fields of one center (center `0` for the second).

Controls: by `perturbed_refuted`, the inner product behind entry `(0, 0)` of block `(1, 0)` is
not that entry raised by `1 / 10 ^ 6`; by `wrong_children`, the faces of fan `1` do not all lie in
the faces of fan `0` with the same index.

`Max.WhitneyFanSpace.whitneySpace_eq` identifies `commonSpace ⊔ span (activeField i)` with the
span of the 36 Whitney fields of fan `i`. This gives the range of
`FanConstantOne.mesh commonSpace activeField i`. The corner tables and the diamond strip have
separate geometry obligations. A remeshing application requires matching its meshes, centers,
read and words to the certified data.
-/
namespace Max.WhitneyFanGeometry

open MeasureTheory Set Matrix
open RemeshingProjectionCycle (Projection wordMap loss)
open RemeshingWhitneyControls (realMat)
open RemeshingWhitneyNoDwellGeometry (Point PointQ dot point affineInterpolation)
open WhitneyWriteHaloControlsGeometry (facePoints triangleDet whitney whitneyQ chart
  whitney_interpolation applyTensor)
open AffineTriangleOverlap PlanarMeshAssembly PlanarL2 WhitneyOverlapMass AffinePieceField
  WhitneyFanGeometryData
open FanConstantOne (Tables block)
open FanConstantOneData (middleGram middleLoad)
open scoped InnerProductSpace

set_option autoImplicit false

theorem center_eq : WhitneyFanGeometryData.center =
    ![(1 / 2, 1 / 2), (1 / 4, 3 / 4), (1 / 4, 1 / 4), (3 / 4, 3 / 4)] := by
  decide +kernel

theorem edge_oriented : ∀ e : Fin 36, ((fan 0).edge e).1 < ((fan 0).edge e).2 := by
  decide +kernel

theorem repEdge_spec :
    ∀ k, (fan 0).edge (repEdge k) = ![(0, 1), (0, 4), (1, 4), (2, 4), (3, 4)] k := by
  decide +kernel

/-- The 28 edges `extEdge a` are distinct and are exactly the edges with an endpoint among the
vertices `5` to `16`, which lie off the closed unit square for every fan. The edges of every fan
are those of fan `0`. -/
theorem extEdge_spec :
    (∀ a b, extEdge a = extEdge b → a = b) ∧
      (∀ e : Fin 36, (∃ a, extEdge a = e) ↔ 5 ≤ ((fan 0).edge e).2.val) ∧
      ∀ i (v : Fin 17), 5 ≤ v.val →
        ¬ (0 ≤ (vertex i v).1 ∧ (vertex i v).1 ≤ 1 ∧ 0 ≤ (vertex i v).2 ∧ (vertex i v).2 ≤ 1) := by
  decide +kernel

theorem readQ_eval (x : Point) : readQ.eval x = (x.1, 0) := by
  simp [AffineQ.eval, readQ, applyTensor, realMat, point]

theorem globalAff_eval (x : Point) :
    (globalAff 0).eval x = (1, 0) ∧ (globalAff 1).eval x = (0, 1) ∧
      (globalAff 2).eval x = (-x.2, x.1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [AffineQ.eval, globalAff, globalTriple, rotation, applyTensor, realMat, point]

noncomputable section

/-- The active pieces of field `k` of center `i`, assembled on the faces of fan `i`. -/
def activeFun (i : Fin 4) (k : Fin 5) : Point → Point := pieceField (face i) (activeAff i k)

/-- The common pieces of field `a`, assembled on the faces of fan `0`. -/
def commonFun (a : Fin 31) : Point → Point := pieceField (face 0) (commonAff a)

theorem activeFun_square (i : Fin 4) (k : Fin 5) : Square box (activeFun i k) :=
  (square_pieceField (face i) (mesh_certificate i).leftDisjoint (activeAff i k)).congr_set
    (domain_eq i)

theorem commonFun_square (a : Fin 31) : Square box (commonFun a) :=
  square_pieceField (face 0) (mesh_certificate 0).leftDisjoint (commonAff a)

theorem representative_square (i : Fin 4) (k : Fin 5) :
    Square box (field (fan i) (repEdge k)) :=
  (square_field (fan i) (fan_det i) (mesh_certificate i).leftDisjoint (repEdge k)).congr_set
    (domain_eq i)

theorem ext_square (a : Fin 28) : Square box (field (fan 0) (extEdge a)) :=
  square_field (fan 0) (fan_det 0) (mesh_certificate 0).leftDisjoint (extEdge a)

theorem global_square (g : Fin 3) : Square box (globalAff g).eval :=
  Square.of_continuous compact_box (AffineQ.continuous _)

theorem read_square : Square box readQ.eval :=
  Square.of_continuous compact_box (AffineQ.continuous _)

/-- The common field `a`. -/
def common (a : Fin 31) : Plane box := toPlane (commonFun_square a)

/-- The span of the common fields. -/
def commonSpace : Submodule ℝ (Plane box) := Submodule.span ℝ (Set.range common)

instance : FiniteDimensional ℝ commonSpace :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The class of the Whitney field of edge `repEdge k` of fan `i`. -/
def representative (i : Fin 4) (k : Fin 5) : Plane box := toPlane (representative_square i k)

/-- The representative minus its combination of common fields with coefficients `coef i k`. -/
def activeField (i : Fin 4) (k : Fin 5) : Plane box :=
  representative i k - ∑ a, (coef i k a : ℝ) • common a

/-- The class of the read `(x, 0)`. -/
def read : Plane box := toPlane read_square

/-- The first 28 common fields are the Whitney fields of the edges off the unit square. -/
theorem common_whitney (a : Fin 28) : common (a.castAdd 3) = toPlane (ext_square a) :=
  toPlane_congr _ _ (Filter.EventuallyEq.of_eq
    (pieceField_eq_field (m := fan 0) (hm := fan_det 0) (extEdge a) (commonAff (a.castAdd 3))
      (common_samples a)))

private theorem const_ae (r : AffineQ) :
    pieceField (face 0) (fun _ => r) =ᵐ[volume.restrict box] r.eval :=
  (ae_restrict_mem compact_box.measurableSet).mono fun _ hx => pieceField_const _ _ hx

/-- The last three common fields are `(1, 0)`, `(0, 1)` and `(-y, x)`. -/
theorem common_globalField (g : Fin 3) : common (g.natAdd 28) = toPlane (global_square g) := by
  refine toPlane_congr _ _ ?_
  have e : commonFun (g.natAdd 28) = pieceField (face 0) (fun _ => globalAff g) := by
    unfold commonFun
    exact congrArg _ (funext (common_global g))
  rw [e]
  exact const_ae _

private theorem active_ae_left {n : ℕ} (i : Fin 4) {child : Fin n → Tri}
    {row col : Fin n → Fin 20} (h : Certificate (face i) (face 0) child row col) (k : Fin 5)
    (samples : ∀ c l, (activeAff i k (row c)).evalQ ((child c).vertex l) =
      whitneyQ (fan i).vertex ((fan i).face (row c)) ((fan i).edge (repEdge k))
          ((child c).vertex l) -
        ∑ a, coef i k a • (commonAff a (col c)).evalQ ((child c).vertex l)) :
    activeFun i k =ᵐ[volume.restrict box]
      fun x => field (fan i) (repEdge k) x - ∑ a, (coef i k a : ℝ) • commonFun a x := by
  rw [← Measure.restrict_congr_set (domain_eq i)]
  refine ae_eq_of_children h (fun c => (activeAff i k (row c)).eval)
    (fun c x => whitney (fan i).vertex ((fan i).face (row c)) ((fan i).edge (repEdge k)) x -
      ∑ a, (coef i k a : ℝ) • (commonAff a (col c)).eval x)
    (fun c l => (activeAff i k (row c)).evalQ ((child c).vertex l))
    (fun _ _ => AffineQ.interpolation _ _ _) ?_ (pieceField_agrees_left h _) ?_
  · intro c x
    simp only [whitney_interpolation, AffineQ.interpolation]
    rw [← affineInterpolation_sub_sum]
    exact congrArg (fun u => affineInterpolation u x) (funext fun l => (samples c l).symm)
  · intro c
    filter_upwards [field_agrees_left h (repEdge k) c,
      ae_all_iff.mpr fun a => pieceField_agrees_right h (commonAff a) c] with x h1 h2
    simp only [commonFun, h1, h2]

private theorem active_ae_right {n : ℕ} (i : Fin 4) {child : Fin n → Tri}
    {row col : Fin n → Fin 20} (h : Certificate (face 0) (face i) child row col) (k : Fin 5)
    (samples : ∀ c l, (activeAff i k (col c)).evalQ ((child c).vertex l) =
      whitneyQ (fan i).vertex ((fan i).face (col c)) ((fan i).edge (repEdge k))
          ((child c).vertex l) -
        ∑ a, coef i k a • (commonAff a (row c)).evalQ ((child c).vertex l)) :
    activeFun i k =ᵐ[volume.restrict box]
      fun x => field (fan i) (repEdge k) x - ∑ a, (coef i k a : ℝ) • commonFun a x := by
  refine ae_eq_of_children h (fun c => (activeAff i k (col c)).eval)
    (fun c x => whitney (fan i).vertex ((fan i).face (col c)) ((fan i).edge (repEdge k)) x -
      ∑ a, (coef i k a : ℝ) • (commonAff a (row c)).eval x)
    (fun c l => (activeAff i k (col c)).evalQ ((child c).vertex l))
    (fun _ _ => AffineQ.interpolation _ _ _) ?_ (pieceField_agrees_right h _) ?_
  · intro c x
    simp only [whitney_interpolation, AffineQ.interpolation]
    rw [← affineInterpolation_sub_sum]
    exact congrArg (fun u => affineInterpolation u x) (funext fun l => (samples c l).symm)
  · intro c
    filter_upwards [field_agrees_right h (repEdge k) c,
      ae_all_iff.mpr fun a => pieceField_agrees_left h (commonAff a) c] with x h1 h2
    simp only [commonFun, h1, h2]

private theorem active_ae (i : Fin 4) (k : Fin 5) :
    activeFun i k =ᵐ[volume.restrict box]
      fun x => field (fan i) (repEdge k) x - ∑ a, (coef i k a : ℝ) • commonFun a x := by
  fin_cases i
  · exact active_ae_left 0 (mesh_certificate 0) k fun c l => active_samples_0 c k l
  · exact active_ae_left 1 c10_certificate k fun c l => active_samples_1 c k l
  · exact active_ae_left 2 c20_certificate k fun c l => active_samples_2 c k l
  · exact active_ae_right 3 c03_certificate k fun c l => active_samples_3 c k l

/-- Each active field is the class of its assembled affine pieces. -/
theorem activeField_eq (i : Fin 4) (k : Fin 5) : activeField i k = toPlane (activeFun_square i k) :=
  (toPlane_sub_sum (fun a => (coef i k a : ℝ)) (activeFun_square i k)
    (representative_square i k) commonFun_square (active_ae i k)).symm

private theorem inner_active_common_0 (k : Fin 5) (a : Fin 31) :
    ⟪activeField 0 k, common a⟫_ℝ = 0 := by
  rw [activeField_eq, common, inner_toPlane, ← setIntegral_congr_set (domain_eq 0)]
  simp only [activeFun, commonFun]
  rw [integral_pieceField_dot (mesh_certificate 0)]
  have h : ∀ k, pieceMass (face 0) id id (activeAff 0 k) (commonAff a) = 0 := by
    intro k; fin_cases k
    exacts [orth_0_0 a, orth_0_1 a, orth_0_2 a, orth_0_3 a, orth_0_4 a]
  rw [h, Rat.cast_zero]

private theorem inner_active_common_1 (k : Fin 5) (a : Fin 31) :
    ⟪activeField 1 k, common a⟫_ℝ = 0 := by
  rw [activeField_eq, common, inner_toPlane, ← setIntegral_congr_set (domain_eq 1)]
  simp only [activeFun, commonFun]
  rw [integral_pieceField_dot c10_certificate]
  have h : ∀ k, pieceMass c10Tri c10Row c10Col (activeAff 1 k) (commonAff a) = 0 := by
    intro k; fin_cases k
    exacts [orth_1_0 a, orth_1_1 a, orth_1_2 a, orth_1_3 a, orth_1_4 a]
  rw [h, Rat.cast_zero]

private theorem inner_active_common_2 (k : Fin 5) (a : Fin 31) :
    ⟪activeField 2 k, common a⟫_ℝ = 0 := by
  rw [activeField_eq, common, inner_toPlane, ← setIntegral_congr_set (domain_eq 2)]
  simp only [activeFun, commonFun]
  rw [integral_pieceField_dot c20_certificate]
  have h : ∀ k, pieceMass c20Tri c20Row c20Col (activeAff 2 k) (commonAff a) = 0 := by
    intro k; fin_cases k
    exacts [orth_2_0 a, orth_2_1 a, orth_2_2 a, orth_2_3 a, orth_2_4 a]
  rw [h, Rat.cast_zero]

private theorem inner_active_common_3 (k : Fin 5) (a : Fin 31) :
    ⟪activeField 3 k, common a⟫_ℝ = 0 := by
  rw [real_inner_comm, activeField_eq, common, inner_toPlane,
    ← setIntegral_congr_set (domain_eq 0)]
  simp only [activeFun, commonFun]
  rw [integral_pieceField_dot c03_certificate]
  have h : ∀ k, pieceMass c03Tri c03Row c03Col (commonAff a) (activeAff 3 k) = 0 := by
    intro k; fin_cases k
    exacts [orth_3_0 a, orth_3_1 a, orth_3_2 a, orth_3_3 a, orth_3_4 a]
  rw [h, Rat.cast_zero]

private theorem inner_active_common (i : Fin 4) (k : Fin 5) (a : Fin 31) :
    ⟪activeField i k, common a⟫_ℝ = 0 := by
  fin_cases i
  exacts [inner_active_common_0 k a, inner_active_common_1 k a, inner_active_common_2 k a,
    inner_active_common_3 k a]

/-- Every active field is orthogonal to the common space. -/
theorem activeField_orthogonal (i : Fin 4) (k : Fin 5) : activeField i k ∈ commonSpaceᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction (fun z hz => ?_) (by simp)
    (fun u v _ _ hu hv => by rw [inner_add_left, hu, hv, add_zero])
    (fun r u _ hu => by rw [real_inner_smul_left, hu, mul_zero]) hu
  obtain ⟨a, rfl⟩ := hz
  rw [real_inner_comm]
  exact inner_active_common i k a

/-- Each active field is its representative minus the projection of the representative onto
the common space. -/
theorem activeField_eq_projection (i : Fin 4) (k : Fin 5) :
    activeField i k = representative i k - commonSpace.starProjection (representative i k) := by
  have mem : representative i k - activeField i k ∈ commonSpace := by
    rw [activeField, sub_sub_cancel]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have proj : commonSpace.starProjection (representative i k) =
      representative i k - activeField i k :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem fun w hw => by
      rw [sub_sub_cancel]
      exact Submodule.inner_left_of_mem_orthogonal hw (activeField_orthogonal i k)
  rw [proj, sub_sub_cancel]

private theorem inner_active (i j : Fin 4) {n : ℕ} {child : Fin n → Tri} {row col : Fin n → Fin 20}
    (h : Certificate (face i) (face j) child row col) (k l : Fin 5) :
    ⟪activeField i k, activeField j l⟫_ℝ =
      (pieceMass child row col (activeAff i k) (activeAff j l) : ℝ) := by
  rw [activeField_eq, activeField_eq, inner_toPlane, ← setIntegral_congr_set (domain_eq i)]
  simp only [activeFun]
  rw [integral_pieceField_dot h]

/-- The physical active fields realize the middle tables. -/
theorem tables : Tables middleGram middleLoad activeField read where
  gram i k l := by
    fin_cases i
    · exact (inner_active 0 0 (mesh_certificate 0) k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_00 k l))
    · exact (inner_active 1 1 (mesh_certificate 1) k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_11 k l))
    · exact (inner_active 2 2 (mesh_certificate 2) k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_22 k l))
    · exact (inner_active 3 3 (mesh_certificate 3) k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_33 k l))
  cross i k l := by
    fin_cases i
    · exact (inner_active 1 0 c10_certificate k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_10 k l))
    · exact (inner_active 2 1 c21_certificate k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_21 k l))
    · exact (inner_active 3 2 c32_certificate k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_32 k l))
    · exact (inner_active 0 3 c03_certificate k l).trans
        (congrArg (fun q : ℚ => (q : ℝ)) (block_03 k l))
  read k := by
    have e : read = toPlane (show Square box (pieceField (face 0) fun _ => readQ) from
        square_pieceField (face 0) (mesh_certificate 0).leftDisjoint (fun _ => readQ)) :=
      toPlane_congr _ _ (const_ae readQ).symm
    rw [e, activeField_eq, inner_toPlane, ← setIntegral_congr_set (domain_eq 0)]
    simp only [activeFun]
    rw [integral_pieceField_dot (mesh_certificate 0), load_table]

/-- The block `(3, 1)` of `middleGram`, which `Tables` does not carry. -/
theorem block_31_inner :
    ∀ k l, ⟪activeField 3 k, activeField 1 l⟫_ℝ = block middleGram 3 1 k l := fun k l => by
  rw [inner_active 3 1 c31_certificate, block_31]

/-- The block `(2, 0)` of `middleGram`, which `Tables` does not carry. -/
theorem block_20_inner :
    ∀ k l, ⟪activeField 2 k, activeField 0 l⟫_ℝ = block middleGram 2 0 k l := fun k l => by
  rw [inner_active 2 0 c20_certificate, block_20]

/-- `FanConstantOne.constant_one_fails` for the Whitney fields of the square fan. -/
theorem whitney_constant_one_fails :
    let x := ∑ k, (FanConstantOne.middleWitness k : ℝ) • activeField 0 k
    let w := FanConstantOne.middlePath.map (FanConstantOne.mesh commonSpace activeField)
    FanConstantOne.mesh commonSpace activeField 0 x = x ∧
      ‖(commonSpace ⊔ Submodule.span ℝ (Set.range (activeField 0))).starProjection read -
          commonSpace.starProjection read‖ * Real.sqrt (2 * loss w x) <
        |⟪read, wordMap w x - x⟫_ℝ| :=
  FanConstantOne.constant_one_fails commonSpace tables activeField_orthogonal

/-- `FanCenterGain.center_read_sq_le` for the Whitney fields of the square fan. -/
theorem whitney_center_read_sq_le (w : List (Projection (Plane box)))
    (members : ∀ r ∈ w, r = FanCenterGain.centerV activeField ∨
      r = FanCenterGain.centerY activeField ∨ r = FanCenterGain.centerY' activeField)
    (x : Plane box) (hx : x ∈ Submodule.span ℝ (Set.range (activeField 0))) :
    ⟪read, wordMap w x - x⟫_ℝ ^ 2 ≤
      12033 / 10285 * ‖(Submodule.span ℝ (Set.range (activeField 0))).starProjection read‖ ^ 2 *
        (2 * loss w x) :=
  FanCenterGain.center_read_sq_le tables w members x hx

/-- `FanCenterGain.center_sharp` for the Whitney fields of the square fan. -/
theorem whitney_center_sharp :
    ⟪read, wordMap [FanCenterGain.centerY activeField, FanCenterGain.centerY' activeField]
        (FanCenterGain.comb activeField 0 FanCenterGain.sharpY) -
        FanCenterGain.comb activeField 0 FanCenterGain.sharpY⟫_ℝ = 573 ∧
      2 * loss [FanCenterGain.centerY activeField, FanCenterGain.centerY' activeField]
        (FanCenterGain.comb activeField 0 FanCenterGain.sharpY) = 7185420 ∧
      ⟪read, wordMap [FanCenterGain.centerY' activeField, FanCenterGain.centerY activeField]
        (FanCenterGain.comb activeField 0 FanCenterGain.sharpZ) -
        FanCenterGain.comb activeField 0 FanCenterGain.sharpZ⟫_ℝ = 573 ∧
      2 * loss [FanCenterGain.centerY' activeField, FanCenterGain.centerY activeField]
        (FanCenterGain.comb activeField 0 FanCenterGain.sharpZ) = 7185420 ∧
      (573 : ℝ) ^ 2 = 12033 / 10285 *
        ‖(Submodule.span ℝ (Set.range (activeField 0))).starProjection read‖ ^ 2 * 7185420 :=
  FanCenterGain.center_sharp tables

/-- `FanBridgeGain.bridge_read_sq_le` for the Whitney fields of the square fan. -/
theorem whitney_bridge_read_sq_le (w : List (Fin 4)) (members : ∀ k ∈ w, k = 0 ∨ k = 1 ∨ k = 3)
    (has1 : (1 : Fin 4) ∈ w) (has3 : (3 : Fin 4) ∈ w) (s : Fin 4) (r x : Plane box)
    (hx : x ∈ Submodule.span ℝ (Set.range (activeField s)))
    (hWx : wordMap (w.map (FanConstantOne.mesh commonSpace activeField)) x ∈
      Submodule.span ℝ (Set.range (activeField s))) :
    ⟪r, wordMap (w.map (FanConstantOne.mesh commonSpace activeField)) x - x⟫_ℝ ^ 2 ≤
      23 / 3 * ‖(Submodule.span ℝ (Set.range (activeField s))).starProjection r‖ ^ 2 *
        (2 * loss (w.map (FanConstantOne.mesh commonSpace activeField)) x) :=
  FanBridgeGain.bridge_read_sq_le commonSpace tables block_31_inner activeField_orthogonal w
    members has1 has3 s r x hx hWx

/-- `FanBridgeGain.bridge_read_sq_le_center` for the Whitney fields of the square fan. -/
theorem whitney_bridge_read_sq_le_center (w : List (Fin 4))
    (members : ∀ k ∈ w, k = 0 ∨ k = 1 ∨ k = 3) (x : Plane box)
    (hx : x ∈ Submodule.span ℝ (Set.range (activeField 0)))
    (hWx : wordMap (w.map (FanConstantOne.mesh commonSpace activeField)) x ∈
      Submodule.span ℝ (Set.range (activeField 0))) :
    ⟪read, wordMap (w.map (FanConstantOne.mesh commonSpace activeField)) x - x⟫_ℝ ^ 2 ≤
      23 / 3 * (187 / 4788) * (2 * loss (w.map (FanConstantOne.mesh commonSpace activeField)) x) :=
  FanBridgeGain.bridge_read_sq_le_center commonSpace tables block_31_inner activeField_orthogonal w
    members x hx hWx

/-- `FanBridgeGain.bridge_constant_one_fails` for the Whitney fields of the square fan. -/
theorem whitney_bridge_constant_one_fails :
    let x := ∑ k, (FanBridgeGain.bridgeWitness k : ℝ) • activeField 0 k
    let w := FanBridgeGain.bridgePath.map (FanConstantOne.mesh commonSpace activeField)
    FanConstantOne.mesh commonSpace activeField 0 x = x ∧
      ‖(commonSpace ⊔ Submodule.span ℝ (Set.range (activeField 0))).starProjection read -
          commonSpace.starProjection read‖ * Real.sqrt (2 * loss w x) <
        |⟪read, wordMap w x - x⟫_ℝ| :=
  FanBridgeGain.bridge_constant_one_fails commonSpace tables activeField_orthogonal

/-- The inner product behind entry `(0, 0)` of block `(1, 0)` is not that entry raised by
`1 / 10 ^ 6`. -/
theorem perturbed_refuted :
    ⟪activeField 1 0, activeField 0 0⟫_ℝ ≠ ((block middleGram 1 0 0 0 + 1 / 10 ^ 6 : ℚ) : ℝ) := by
  have h := tables.cross 0 0 0
  simp only [zero_add] at h
  rw [h]
  push_cast
  intro e
  linarith

end

/-- The faces of fan `1`, each assigned to the face of fan `0` with the same index, fail the
containment checks. -/
theorem wrong_children :
    ¬ ∀ c i j, 0 ≤ (edgeLine (face 0 c) i).atQ ((face 1 c).vertex j) := by
  decide +kernel

end Max.WhitneyFanGeometry

/-- info: 'Max.WhitneyFanGeometry.tables' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.tables

/-- info: 'Max.WhitneyFanGeometry.whitney_constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.whitney_constant_one_fails

/-- info: 'Max.WhitneyFanGeometry.whitney_center_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.whitney_center_sharp

/-- info: 'Max.WhitneyFanGeometry.activeField_eq_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.activeField_eq_projection

/-- info: 'Max.WhitneyFanGeometry.block_31_inner' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.block_31_inner

/-- info: 'Max.WhitneyFanGeometry.whitney_bridge_read_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.whitney_bridge_read_sq_le

/-- info: 'Max.WhitneyFanGeometry.whitney_bridge_read_sq_le_center' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.whitney_bridge_read_sq_le_center

/-- info: 'Max.WhitneyFanGeometry.whitney_bridge_constant_one_fails' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFanGeometry.whitney_bridge_constant_one_fails
