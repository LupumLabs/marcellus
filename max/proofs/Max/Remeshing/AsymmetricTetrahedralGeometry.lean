import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! The oriented Whitney assembly for the asymmetric cone pair of heights one and four.
The archive supplies the embedding of the two conforming cones. -/

namespace Max.AsymmetricTetrahedralGeometry

open scoped BigOperators

set_option autoImplicit false

abbrev Side := Fin 2
abbrev Cell := Fin 6
abbrev Corner := Fin 4
abbrev Vertex := Fin 9
abbrev Edge := Fin 10
abbrev Circulation := Edge → ℝ
abbrev PointVec := Fin 3 → ℝ

private abbrev RationalVec := Fin 3 → ℚ

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.vecHead Matrix.vecTail

def vertexQ (v : Vertex) : Fin 3 → ℚ :=
  ![![0, 0, 0], ![1, 0, 0], ![2, 1/100000, 0], ![2, 1, 0], ![0, 1, 0],
    ![0, 0, 1], ![0, 0, -4], ![1/2, 1/2, 1/4], ![1/2, 1/2, -1]] v

private def apex (side : Side) : Vertex := if side = 0 then 5 else 6

def interiorVertex (side : Side) : Vertex := if side = 0 then 7 else 8

/-- The two cones share the base fan. Each last base tetrahedron is subdivided
at its interior vertex, in increasing global vertex order in every cell. -/
def cellCorner (side : Side) (cell : Cell) : Corner → Vertex :=
  ![![0, 1, 2, apex side], ![0, 2, 3, apex side], ![0, 3, 4, interiorVertex side],
    ![0, 3, apex side, interiorVertex side], ![0, 4, apex side, interiorVertex side],
    ![3, 4, apex side, interiorVertex side]] cell

/-- Free edges in the archive's order, oriented from smaller to larger vertex. -/
def freeEdge (r : Edge) : Vertex × Vertex :=
  ![(0, 2), (0, 3), (0, 7), (0, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (6, 8)] r

theorem freeEdge_increasing (r : Edge) : (freeEdge r).1 < (freeEdge r).2 := by
  fin_cases r <;> decide

def pointDot {F : Type*} [AddCommMonoid F] [Mul F] (p q : Fin 3 → F) : F :=
  ∑ k : Fin 3, p k * q k

def pointCross {F : Type*} [Mul F] [Sub F] (p q : Fin 3 → F) : Fin 3 → F :=
  ![p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

private def offsetQ (side : Side) (cell : Cell) (i : Corner) : RationalVec :=
  vertexQ (cellCorner side cell i) - vertexQ (cellCorner side cell 0)

/-- Signed determinant of the three displacement columns at corner zero. -/
def signedDetQ (side : Side) (cell : Cell) : ℚ :=
  pointDot (offsetQ side cell 1) (pointCross (offsetQ side cell 2) (offsetQ side cell 3))

theorem signedDetQ_ne_zero (side : Side) (cell : Cell) : signedDetQ side cell ≠ 0 := by
  fin_cases side <;> fin_cases cell <;> decide +kernel

private def volumeQ (side : Side) (cell : Cell) : ℚ := |signedDetQ side cell| / 6

private def dualGradientQ (side : Side) (cell : Cell) : Fin 3 → RationalVec :=
  let u := offsetQ side cell 1
  let v := offsetQ side cell 2
  let w := offsetQ side cell 3
  fun i => (signedDetQ side cell)⁻¹ • ![pointCross v w, pointCross w u, pointCross u v] i

def gradientQ (side : Side) (cell : Cell) : Corner → Fin 3 → ℚ :=
  let g := dualGradientQ side cell
  Fin.cases (-(g 0 + g 1 + g 2)) g

/-- The reciprocal cross products interpolate the barycentric weights on the
actual four corner positions of each nondegenerate cell. -/
private theorem barycentric_corner_check (side : Side) (cell : Cell) (i j : Corner) :
    (if i = 0 then 1 else 0) + pointDot (gradientQ side cell i) (offsetQ side cell j) =
      (if i = j then 1 else 0 : ℚ) := by
  fin_cases side <;> fin_cases cell <;> fin_cases i <;> fin_cases j <;> decide +kernel

private def localCorner (side : Side) (cell : Cell) (v : Vertex) : Option Corner :=
  (List.finRange 4).find? fun i => decide (cellCorner side cell i = v)

private def faceMultiplicity (a b c : Vertex) : ℕ :=
  ∑ side : Side, ∑ cell : Cell,
    if (localCorner side cell a).isSome && (localCorner side cell b).isSome &&
      (localCorner side cell c).isSome then 1 else 0

/-- A boundary triangle has three distinct vertices and belongs to one cell. -/
def isBoundaryEdge (a b : Vertex) : Prop :=
  a ≠ b ∧ ∃ c : Vertex, c ≠ a ∧ c ≠ b ∧ faceMultiplicity a b c = 1

def isBoundaryVertex (a : Vertex) : Prop :=
  ∃ b c : Vertex, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ faceMultiplicity a b c = 1

def isBoundaryFace (face : Fin 3 → Vertex) : Prop :=
  Function.Injective face ∧ faceMultiplicity (face 0) (face 1) (face 2) = 1

theorem isBoundaryFace_edge {face : Fin 3 → Vertex} (boundary : isBoundaryFace face)
    {a b : Fin 3} (distinct : a ≠ b) : isBoundaryEdge (face a) (face b) := by
  refine ⟨boundary.1.ne distinct, ?_⟩
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals first
    | refine ⟨face 0, boundary.1.ne (by decide), boundary.1.ne (by decide), ?_⟩
    | refine ⟨face 1, boundary.1.ne (by decide), boundary.1.ne (by decide), ?_⟩
    | refine ⟨face 2, boundary.1.ne (by decide), boundary.1.ne (by decide), ?_⟩
  all_goals
    rw [← boundary.2]
    unfold faceMultiplicity
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1 <;> simp only [Bool.and_eq_true] <;> apply propext <;> tauto

theorem free_edge_inventory (a b : Vertex) :
    (∃ r : Edge, freeEdge r = (a, b)) ↔
      a < b ∧
        (∃ (side : Side) (cell : Cell), (localCorner side cell a).isSome ∧
          (localCorner side cell b).isSome) ∧ ¬ isBoundaryEdge a b := by
  fin_cases a <;> fin_cases b <;> unfold isBoundaryEdge <;> decide +kernel

theorem interior_vertex_inventory (a : Vertex) :
    (∃ side : Side, interiorVertex side = a) ↔ ¬ isBoundaryVertex a := by
  fin_cases a <;> unfold isBoundaryVertex <;> decide +kernel

/-- The local indices of the two endpoints, kept in global edge orientation. -/
def orientedCellEdge (side : Side) (cell : Cell) (r : Edge) : Option (Corner × Corner) := do
  let i ← localCorner side cell (freeEdge r).1
  let j ← localCorner side cell (freeEdge r).2
  pure (i, j)

private theorem localCorner_some {s : Side} {c : Cell} {v : Vertex} {i : Corner}
    (h : localCorner s c v = some i) : cellCorner s c i = v := by
  have found := List.find?_some (p := fun a => decide (cellCorner s c a = v)) h
  exact of_decide_eq_true found

private theorem localCorner_none {s : Side} {c : Cell} {v : Vertex}
    (h : localCorner s c v = none) (i : Corner) : cellCorner s c i ≠ v := by
  simpa using List.find?_eq_none.mp h i (by simp [List.mem_finRange])

theorem orientedCellEdge_some {s : Side} {c : Cell} {r : Edge} {i j : Corner}
    (h : orientedCellEdge s c r = some (i, j)) :
    cellCorner s c i = (freeEdge r).1 ∧ cellCorner s c j = (freeEdge r).2 := by
  cases first : localCorner s c (freeEdge r).1 with
  | none => simp [orientedCellEdge, first] at h
  | some a =>
    cases second : localCorner s c (freeEdge r).2 with
    | none => simp [orientedCellEdge, first, second] at h
    | some b =>
      simp [orientedCellEdge, first, second] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨localCorner_some first, localCorner_some second⟩

theorem orientedCellEdge_none {s : Side} {c : Cell} {r : Edge}
    (h : orientedCellEdge s c r = none) :
    (∀ i, cellCorner s c i ≠ (freeEdge r).1) ∨ (∀ i, cellCorner s c i ≠ (freeEdge r).2) := by
  cases first : localCorner s c (freeEdge r).1 with
  | none => exact Or.inl (localCorner_none first)
  | some a =>
    cases second : localCorner s c (freeEdge r).2 with
    | none => exact Or.inr (localCorner_none second)
    | some b => simp [orientedCellEdge, first, second] at h

private def edgeVertexQ (side : Side) (cell : Cell) (r : Edge) (k : Corner) : RationalVec :=
  match orientedCellEdge side cell r with
  | none => 0
  | some (i, j) =>
    if k = i then gradientQ side cell j else if k = j then -gradientQ side cell i else 0

private def edgeCurlQ (side : Side) (cell : Cell) (r : Edge) : RationalVec :=
  match orientedCellEdge side cell r with
  | none => 0
  | some (i, j) => (2 : ℚ) • pointCross (gradientQ side cell i) (gradientQ side cell j)

noncomputable section

def vertex (v : Vertex) : PointVec := fun k => (vertexQ v k : ℝ)

def cellPoint (side : Side) (cell : Cell) (i : Corner) : PointVec :=
  vertex (cellCorner side cell i)

def barycentricGradient (side : Side) (cell : Cell) (i : Corner) : PointVec :=
  fun k => (gradientQ side cell i k : ℝ)

def barycentricWeight (side : Side) (cell : Cell) (i : Corner) (p : PointVec) : ℝ :=
  (if i = 0 then 1 else 0) +
    pointDot (barycentricGradient side cell i) (p - cellPoint side cell 0)

theorem barycentricWeight_corner (side : Side) (cell : Cell) (i j : Corner) :
    barycentricWeight side cell i (cellPoint side cell j) = (if i = j then 1 else 0) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (barycentric_corner_check side cell i j)
  simp only [barycentricWeight, barycentricGradient, pointDot, cellPoint, vertex, Pi.sub_apply]
  simpa only [pointDot, offsetQ, Pi.sub_apply, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_sub, apply_ite, Rat.cast_one, Rat.cast_zero] using h

theorem cellCorner_injective (s : Side) (c : Cell) : Function.Injective (cellCorner s c) := by
  intro i j equal
  by_contra distinct
  have h := barycentricWeight_corner s c i i
  have same : cellPoint s c i = cellPoint s c j := congrArg vertex equal
  rw [same, barycentricWeight_corner, if_neg distinct, if_pos rfl] at h
  exact zero_ne_one h

def absDet (side : Side) (cell : Cell) : ℝ := (|signedDetQ side cell| : ℚ)

theorem absDet_eq_matrix_det (side : Side) (cell : Cell) :
    absDet side cell =
      |Matrix.det (fun k j => cellPoint side cell j.succ k - cellPoint side cell 0 k :
        Matrix (Fin 3) (Fin 3) ℝ)| := by
  unfold absDet
  rw [Rat.cast_abs]
  congr 1
  simp [signedDetQ, offsetQ, pointCross, pointDot, Fin.sum_univ_three, Matrix.det_fin_three,
    cellPoint, vertex]
  ring

theorem absDet_pos (side : Side) (cell : Cell) : 0 < absDet side cell := by
  exact Rat.cast_pos.mpr (abs_pos.mpr (signedDetQ_ne_zero side cell))

def volume (side : Side) (cell : Cell) : ℝ := absDet side cell / 6

private theorem volume_eq_cast (side : Side) (cell : Cell) :
    volume side cell = (volumeQ side cell : ℝ) := by
  simp [volume, absDet, volumeQ]

theorem remainder_volume_lower (side : Side) (cell : Cell) (nonthin : cell ≠ 0) :
    (1 / 12 : ℝ) ≤ volume side cell := by
  rw [volume_eq_cast]
  have lower : (1 / 12 : ℚ) ≤ volumeQ side cell := by
    fin_cases side <;> fin_cases cell <;> first | contradiction | decide +kernel
  simpa using (Rat.cast_le (K := ℝ)).mpr lower

/-- The affine Whitney field has edge basis values `g_j` at corner `i`
and `-g_i` at corner `j` for a globally oriented edge `i → j`. -/
def fieldVertex (side : Side) (cell : Cell) (e : Circulation) (i : Corner) : PointVec :=
  fun k => ∑ r : Edge, e r * (edgeVertexQ side cell r i k : ℝ)

/-- The curl of each Whitney edge basis field is twice `g_i × g_j`. -/
def curlVector (side : Side) (cell : Cell) (e : Circulation) : PointVec :=
  fun k => ∑ r : Edge, e r * (edgeCurlQ side cell r k : ℝ)

def affineField (side : Side) (cell : Cell) (e : Circulation) (t : Corner → ℝ) : PointVec :=
  ∑ i : Corner, t i • fieldVertex side cell e i

theorem affineField_edges (s : Side) (c : Cell) (e : Circulation) (w : Corner → ℝ) (k : Fin 3) :
    affineField s c e w k = ∑ r : Edge, e r * match orientedCellEdge s c r with
      | none => 0
      | some (i, j) => w i * barycentricGradient s c j k - w j * barycentricGradient s c i k := by
  simp only [affineField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fieldVertex, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  cases edge : orientedCellEdge s c r with
  | none => simp [edgeVertexQ, edge]
  | some corners =>
    obtain ⟨i, j⟩ := corners
    obtain ⟨first, second⟩ := orientedCellEdge_some edge
    have distinct : i ≠ j := by
      intro h
      subst j
      exact (freeEdge_increasing r).ne (first.symm.trans second)
    have column (a : Corner) : (edgeVertexQ s c r a k : ℝ) =
        (if a = i then barycentricGradient s c j k else 0) -
          (if a = j then barycentricGradient s c i k else 0) := by
      by_cases hi : a = i
      · subst a
        simp [edgeVertexQ, edge, distinct, barycentricGradient]
      · by_cases hj : a = j
        · subst a
          simp [edgeVertexQ, edge, distinct.symm, barycentricGradient]
        · simp [edgeVertexQ, edge, hi, hj]
    simp_rw [column, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    simp
    ring

theorem curlVector_edges (s : Side) (c : Cell) (e : Circulation) (k : Fin 3) :
    curlVector s c e k = ∑ r : Edge, e r * match orientedCellEdge s c r with
      | none => 0
      | some (i, j) => 2 * pointCross (barycentricGradient s c i) (barycentricGradient s c j) k := by
  refine Finset.sum_congr rfl fun r _ => ?_
  cases edge : orientedCellEdge s c r with
  | none => simp [edgeCurlQ, edge]
  | some corners =>
    obtain ⟨i, j⟩ := corners
    fin_cases k <;> simp [edgeCurlQ, edge, pointCross, barycentricGradient, smul_eq_mul]

/-- Integrating the products of tetrahedral barycentric weights gives `V/20`
off diagonal and `2V/20` on the diagonal. -/
def vertexMassGram {F : Type*} [Field F]
    (V : F) (B C : Corner → Fin 3 → F) : F :=
  V / 20 * ((∑ i : Corner, pointDot (B i) (C i)) + pointDot (∑ i : Corner, B i) (∑ i : Corner, C i))

def cellMass (side : Side) (cell : Cell) (e f : Circulation) : ℝ :=
  vertexMassGram (volume side cell) (fieldVertex side cell e) (fieldVertex side cell f)

def cellEnergy (side : Side) (cell : Cell) (e : Circulation) : ℝ :=
  cellMass side cell e e + volume side cell * pointDot (curlVector side cell e) (curlVector side cell e)

theorem thin_absDet (side : Side) :
    absDet side 0 = (if side = 0 then 1/100000 else 1/25000 : ℝ) := by
  have h : |signedDetQ side 0| = (if side = 0 then 1/100000 else 1/25000 : ℚ) := by
    fin_cases side <;> decide +kernel
  simpa [absDet, apply_ite] using congrArg (fun q : ℚ => (q : ℝ)) h

private theorem thin_only_edge (side : Side) (r : Edge) (other : r ≠ 0) :
    orientedCellEdge side 0 r = none := by
  fin_cases side <;> fin_cases r <;> first | contradiction | decide

private theorem thin_edgeVertex (side : Side) (i : Corner) (k : Fin 3) :
    (edgeVertexQ side 0 0 i k : ℝ) =
      (![![0, 100000, 0], 0, ![1, -100000, if side = 0 then 1 else -1/4], 0] i : PointVec) k := by
  have h : edgeVertexQ side 0 0 i k =
      (![![0, 100000, 0], 0, ![1, -100000, if side = 0 then 1 else -1/4], 0] i : RationalVec) k := by
    fin_cases side <;> fin_cases i <;> fin_cases k <;> decide +kernel
  fin_cases side <;> fin_cases i <;> fin_cases k <;>
    simpa using congrArg (fun q : ℚ => (q : ℝ)) h

private theorem thin_edgeCurl (side : Side) (k : Fin 3) :
    (edgeCurlQ side 0 0 k : ℝ) = (![if side = 0 then 200000 else -50000, 0, -200000] : PointVec) k := by
  have h : edgeCurlQ side 0 0 k =
      (![if side = 0 then 200000 else -50000, 0, -200000] : RationalVec) k := by
    fin_cases side <;> fin_cases k <;> decide +kernel
  fin_cases side <;> fin_cases k <;>
    simpa using congrArg (fun q : ℚ => (q : ℝ)) h

theorem thin_fieldVertex (side : Side) (e : Circulation) (i : Corner) :
    fieldVertex side 0 e i =
      e 0 • (![![0, 100000, 0], 0, ![1, -100000, if side = 0 then 1 else -1/4], 0] i : PointVec) := by
  funext k
  simp only [fieldVertex, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (0 : Edge)]
  · rw [thin_edgeVertex]
  · intro r _ other
    simp [edgeVertexQ, thin_only_edge side r other]
  · simp

theorem thin_curlVector (side : Side) (e : Circulation) :
    curlVector side 0 e = e 0 • (![if side = 0 then 200000 else -50000, 0, -200000] : PointVec) := by
  funext k
  simp only [curlVector, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (0 : Edge)]
  · rw [thin_edgeCurl]
  · intro r _ other
    simp [edgeCurlQ, thin_only_edge side r other]
  · simp

theorem thin_field_sq (side : Side) (e : Circulation) (t : Corner → ℝ) :
    pointDot (affineField side 0 e t) (affineField side 0 e t) =
      (e 0) ^ 2 * ((if side = 0 then 2 else 17/16) * (t 2) ^ 2 +
        (100000 : ℝ) ^ 2 * (t 0 - t 2) ^ 2) := by
  fin_cases side <;> simp [affineField, thin_fieldVertex, pointDot, Fin.sum_univ_four,
    Fin.sum_univ_three, smul_eq_mul] <;> ring

theorem thin_curl_sq (side : Side) (e : Circulation) :
    pointDot (curlVector side 0 e) (curlVector side 0 e) =
      (e 0) ^ 2 * (if side = 0 then 80000000000 else 42500000000) := by
  fin_cases side <;> simp [thin_curlVector, pointDot, Fin.sum_univ_three, smul_eq_mul] <;> ring

theorem thin_cellEnergy (side : Side) (e : Circulation) :
    cellEnergy side 0 e = (if side = 0 then 405000000001/3000000 else 6960000000017/24000000) *
      (e 0) ^ 2 := by
  unfold cellEnergy
  rw [thin_curl_sq]
  fin_cases side <;> simp [cellMass, vertexMassGram, volume, thin_absDet,
    thin_fieldVertex, pointDot, Fin.sum_univ_four, Fin.sum_univ_three, smul_eq_mul] <;> ring

/-- Edge increments of the nodal function with value one at the corresponding
interior vertex and zero at every other vertex. -/
def gradientCirculation (side : Side) (r : Edge) : ℝ :=
  (if (freeEdge r).2 = interiorVertex side then 1 else 0) -
    (if (freeEdge r).1 = interiorVertex side then 1 else 0)

def massPair (e f : Circulation) : ℝ := ∑ side : Side, ∑ cell : Cell, cellMass side cell e f

/-- Orthogonality to both exact gradient incidence columns in the assembled mass. -/
def Admitted (e : Circulation) : Prop := ∀ side : Side, massPair (gradientCirculation side) e = 0

def ray : Circulation := Pi.single 0 1

private theorem fieldVertex_ray (side : Side) (cell : Cell) (i : Corner) (k : Fin 3) :
    fieldVertex side cell ray i k = (edgeVertexQ side cell 0 i k : ℝ) := by
  simp [fieldVertex, ray, Pi.single_apply, ite_mul]

private theorem curlVector_ray (side : Side) (cell : Cell) (k : Fin 3) :
    curlVector side cell ray k = (edgeCurlQ side cell 0 k : ℝ) := by
  simp [curlVector, ray, Pi.single_apply, ite_mul]

private theorem ray_edge_absent (side : Side) (cell : Cell) (h : 2 ≤ cell.val) :
    orientedCellEdge side cell 0 = none := by
  fin_cases side <;> fin_cases cell <;> first | decide | norm_num at h

private theorem gradient_vertex_absent (side g : Side) (cell : Cell) (h : cell.val < 2) :
    localCorner side cell (interiorVertex g) = none := by
  fin_cases side <;> fin_cases g <;> fin_cases cell <;> first | decide | norm_num at h

private theorem gradient_field_zero (side g : Side) (cell : Cell) (h : cell.val < 2) :
    fieldVertex side cell (gradientCirculation g) = 0 := by
  funext i k
  apply Finset.sum_eq_zero
  intro r _
  have absent := gradient_vertex_absent side g cell h
  by_cases head : (freeEdge r).2 = interiorVertex g
  · simp [edgeVertexQ, orientedCellEdge, head, absent]
  · by_cases tail : (freeEdge r).1 = interiorVertex g
    · simp [edgeVertexQ, orientedCellEdge, tail, absent]
    · simp [gradientCirculation, head, tail]

/-- Every cell has either zero ray field or zero interior gradient field. -/
theorem ray_admitted : Admitted ray := by
  intro g
  apply Finset.sum_eq_zero
  intro side _
  apply Finset.sum_eq_zero
  intro cell _
  by_cases early : cell.val < 2
  · simp [cellMass, gradient_field_zero side g cell early, vertexMassGram, pointDot]
  · have absent := ray_edge_absent side cell (by omega)
    have zero : fieldVertex side cell ray = 0 := by
      funext i k
      simp [fieldVertex_ray, edgeVertexQ, absent]
    simp [cellMass, zero, vertexMassGram, pointDot]

private def rayEnergyQ (side : Side) (cell : Cell) : ℚ :=
  vertexMassGram (volumeQ side cell) (edgeVertexQ side cell 0) (edgeVertexQ side cell 0) +
    volumeQ side cell * pointDot (edgeCurlQ side cell 0) (edgeCurlQ side cell 0)

private theorem ray_cellEnergy_eq_cast (side : Side) (cell : Cell) :
    cellEnergy side cell ray = (rayEnergyQ side cell : ℝ) := by
  simp [cellEnergy, cellMass, rayEnergyQ, vertexMassGram, pointDot, volume_eq_cast,
    fieldVertex_ray, curlVector_ray, Finset.sum_apply, Rat.cast_sum]

theorem upper_ray_remainder_energy :
    (∑ c : Fin 5, cellEnergy 0 c.succ ray) = 501999780001 / 239997600000 := by
  have checked : (∑ c : Fin 5, rayEnergyQ 0 c.succ) = (501999780001 / 239997600000 : ℚ) := by
    decide +kernel
  simpa [ray_cellEnergy_eq_cast, Rat.cast_sum] using congrArg (fun q : ℚ => (q : ℝ)) checked

end

end Max.AsymmetricTetrahedralGeometry
