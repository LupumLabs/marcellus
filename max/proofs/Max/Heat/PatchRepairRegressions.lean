import Max.Remeshing.AffineTetrahedralOverlap
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-! Exact controls for supported mass-row repair. -/

namespace Max.PatchRepairRegressions

open scoped BigOperators Matrix

set_option autoImplicit false

abbrev Coordinates := ℚ × ℚ

private def massPair (u v : Coordinates) : ℚ := u.1 * v.1 + u.2 * v.2

private def oblique (u : Coordinates) : Coordinates := (u.1 + u.2, 0)

/-- An idempotent operator can fix the gradient subspace and change
the mass row associated with its generator. -/
theorem gradient_preservation_can_change_mass_row :
    (∀ u, oblique (oblique u) = oblique u) ∧
    (∀ a : ℚ, oblique (a, 0) = (a, 0)) ∧
    massPair (1, 0) (oblique (0, 1)) ≠ massPair (1, 0) (0, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp [oblique]
  · intro a
    simp [oblique]
  · norm_num [massPair, oblique]

namespace DefectiveStar

abbrev Vertex := Fin 7
abbrev Cell := Fin 9
abbrev Corner := Fin 4
abbrev Edge := Vertex × Vertex
private abbrev Face := Vertex × Vertex × Vertex
private abbrev Point := Fin 3 → ℚ

private def vertices := List.finRange 7
private def cells := List.finRange 9

/-- The coordinates and ordered cells of the defective Whitney star, with the
split point at vertex six. Cells numbered zero through five belong to the left. -/
private def point (v : Vertex) : Point :=
  ![![1, 1, 0], ![0, 0, 0], ![3, 0, 0], ![0, 3, 0], ![1, 1, 1], ![1, 1, -1], ![1, 1, 1/2]] v

private def cellVertex (c : Cell) : Corner → Vertex :=
  ![![0, 1, 2, 6], ![1, 2, 4, 6], ![0, 2, 3, 6], ![2, 3, 4, 6], ![0, 1, 3, 6],
    ![1, 3, 4, 6], ![0, 1, 2, 5], ![0, 2, 3, 5], ![0, 1, 3, 5]] c

private def ownedLeft (c : Cell) : Bool := decide (c.val < 6)

private def localCorner (c : Cell) (v : Vertex) : Option Corner :=
  (List.finRange 4).find? fun k => cellVertex c k == v

private def incident (c : Cell) (v : Vertex) : Bool := (localCorner c v).isSome

private def edgeSupport (e : Edge) : List Cell :=
  cells.filter fun c => incident c e.1 && incident c e.2

private def faceSupport (f : Face) : List Cell :=
  cells.filter fun c => incident c f.1 && incident c f.2.1 && incident c f.2.2

private def faceContains (v : Vertex) (f : Face) : Bool :=
  v == f.1 || v == f.2.1 || v == f.2.2

private def boundaryFaces : List Face :=
  (vertices.flatMap fun a => vertices.flatMap fun b => vertices.map fun c => (a, b, c)).filter
    fun f => decide (f.1 < f.2.1 ∧ f.2.1 < f.2.2) && (faceSupport f).length == 1

private theorem boundaryFaces_exact :
    boundaryFaces = [(1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5), (2, 3, 4), (2, 3, 5)] := by
  decide +kernel

/-- The free edges in increasing global orientation and lexicographic order. -/
def freeEdges : List Edge :=
  (vertices.flatMap fun a => vertices.map fun b => (a, b)).filter fun e =>
    decide (e.1 < e.2) && !(edgeSupport e).isEmpty &&
      !boundaryFaces.any (fun f => faceContains e.1 f && faceContains e.2 f)

theorem freeEdges_exact :
    freeEdges = [(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6)] := by
  unfold freeEdges
  rw [boundaryFaces_exact]
  decide +kernel

/-- Boundary hats are grounded, so the remaining rows are indexed by the
interior vertex list in increasing order. -/
def interiorVertices : List Vertex :=
  vertices.filter fun v => !boundaryFaces.any (faceContains v)

theorem interiorVertices_exact : interiorVertices = [0, 6] := by
  unfold interiorVertices
  rw [boundaryFaces_exact]
  decide +kernel

private def mixedVertices : List Vertex :=
  interiorVertices.filter fun v =>
    cells.any (fun c => ownedLeft c && incident c v) &&
      cells.any (fun c => !ownedLeft c && incident c v)

private theorem mixedVertices_exact : mixedVertices = [0] := by
  unfold mixedVertices
  rw [interiorVertices_exact]
  decide +kernel

private def leftDepthZeroCells : List Cell :=
  cells.filter fun c => ownedLeft c && mixedVertices.any (incident c)

private theorem leftDepthZeroCells_exact : leftDepthZeroCells = [0, 2, 4] := by
  unfold leftDepthZeroCells
  rw [mixedVertices_exact]
  decide +kernel

private def leftPrivateEdges : List Edge :=
  freeEdges.filter fun e => (edgeSupport e).all ownedLeft

private def rightPrivateEdges : List Edge :=
  freeEdges.filter fun e => (edgeSupport e).all (fun c => !ownedLeft c)

private theorem privateEdges_exact :
    leftPrivateEdges = [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6)] ∧
      rightPrivateEdges = [(0, 5)] := by
  unfold leftPrivateEdges rightPrivateEdges
  rw [freeEdges_exact]
  decide +kernel

/-- The basis support of each retained private edge lies wholly in the
left depth-zero halo. Incidence is taken over the full mesh. -/
def eligibleEdges : List Edge :=
  leftPrivateEdges.filter fun e => (edgeSupport e).all (leftDepthZeroCells.contains ·)

theorem eligibleEdges_exact : eligibleEdges = [(0, 6)] := by
  unfold eligibleEdges leftPrivateEdges
  rw [freeEdges_exact, leftDepthZeroCells_exact]
  decide +kernel

private def rowVertex (r : Fin 2) : Vertex :=
  interiorVertices[r.val]'(by simpa only [interiorVertices_exact, List.length_cons,
    List.length_nil] using r.isLt)

private theorem rowVertex_zero : rowVertex 0 = 0 := by
  simp [rowVertex, interiorVertices_exact]

private theorem rowVertex_one : rowVertex 1 = 6 := by
  simp [rowVertex, interiorVertices_exact]

/-- The required row is the indicator of the mixed interior hat. -/
def target : Coordinates :=
  (if mixedVertices.contains (rowVertex 0) then 1 else 0,
    if mixedVertices.contains (rowVertex 1) then 1 else 0)

theorem target_exact : target = (1, 0) := by
  rw [target, rowVertex_zero, rowVertex_one, mixedVertices_exact]
  decide +kernel

private def offset (c : Cell) (i : Corner) : Point :=
  point (cellVertex c i) - point (cellVertex c 0)

private def signedDet (c : Cell) : ℚ :=
  offset c 1 ⬝ᵥ crossProduct (offset c 2) (offset c 3)

private theorem signedDet_ne_zero (c : Cell) : signedDet c ≠ 0 := by
  fin_cases c <;> decide +kernel

private def cellVolume (c : Cell) : ℚ := |signedDet c| / 6

private def gradient (c : Cell) : Corner → Point :=
  let a := offset c 1
  let b := offset c 2
  let d := offset c 3
  let g₁ := (signedDet c)⁻¹ • crossProduct b d
  let g₂ := (signedDet c)⁻¹ • crossProduct d a
  let g₃ := (signedDet c)⁻¹ • crossProduct a b
  ![-(g₁ + g₂ + g₃), g₁, g₂, g₃]

/-- The computed affine barycentric functions interpolate their corner
indicators in the physical coordinates of each tetrahedron. -/
private theorem barycentric_corner (c : Cell) (i j : Corner) :
    (if i = 0 then 1 else 0) + gradient c i ⬝ᵥ offset c j = (if i = j then 1 else 0) := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;> decide +kernel

/-- Integrate the constant hat gradient against the oriented Whitney edge
field. Every barycentric coordinate has integral one quarter of the cell volume. -/
private def cellRow (c : Cell) (v : Vertex) (e : Edge) : ℚ :=
  match localCorner c v, localCorner c e.1, localCorner c e.2 with
  | some k, some i, some j =>
      cellVolume c / 4 * (gradient c k ⬝ᵥ (gradient c j - gradient c i))
  | _, _, _ => 0

private def massRow (v : Vertex) (e : Edge) : ℚ := ∑ c : Cell, cellRow c v e

def whitneyColumn (e : Edge) : Coordinates :=
  (massRow (rowVertex 0) e, massRow (rowVertex 1) e)

theorem eligibleColumn_exact : whitneyColumn (0, 6) = (-(7 / 4), 3 / 2) := by
  rw [whitneyColumn, rowVertex_zero, rowVertex_one]
  decide +kernel

def castRows {K : Type*} [DivisionRing K] [CharZero K] (rows : Coordinates) : K × K :=
  ((rows.1 : K), (rows.2 : K))

/-- Apply the physical mass rows to global coefficients, embedding their exact
rational entries into the coefficient field. -/
def assembledRows {K : Type*} [Field K] [CharZero K] (u : Edge → K) : K × K :=
  ∑ e ∈ freeEdges.toFinset, u e • castRows (whitneyColumn e)

def DepthZeroSupported {K : Type*} [Zero K] (u : Edge → K) : Prop :=
  ∀ e ∉ eligibleEdges, u e = 0

private theorem eligibleEdges_subset_freeEdges :
    eligibleEdges.toFinset ⊆ freeEdges.toFinset := by
  intro e he
  exact List.mem_toFinset.mpr (List.mem_of_mem_filter
    (List.mem_of_mem_filter (List.mem_toFinset.mp he)))

theorem assembledRows_of_depthZeroSupported {K : Type*} [Field K] [CharZero K]
    (u : Edge → K) (supported : DepthZeroSupported u) :
    assembledRows u = u (0, 6) • castRows (whitneyColumn (0, 6)) := by
  calc
    assembledRows u = ∑ e ∈ eligibleEdges.toFinset, u e • castRows (whitneyColumn e) := by
      symm
      exact Finset.sum_subset eligibleEdges_subset_freeEdges fun e _ he => by
        rw [supported e (fun h => he (List.mem_toFinset.mpr h)), zero_smul]
    _ = _ := by simp [eligibleEdges_exact]

theorem depthZero_left_null {K : Type*} [Field K] [CharZero K]
    (u : Edge → K) (supported : DepthZeroSupported u) :
    6 * (assembledRows u).1 + 7 * (assembledRows u).2 = 0 := by
  rw [assembledRows_of_depthZeroSupported u supported, eligibleColumn_exact]
  simp [castRows, smul_eq_mul]
  ring

noncomputable section

open MeasureTheory
open Max.AffineTetrahedralOverlap (Tet volumeQ coord physicalPoint coord_physicalPoint carrier
  chart realVolume compact_carrier)
open Max.TetrahedronMoments (reference barycentric monomial integral_monomial integral_affine_image)

private abbrev PhysicalPoint := Max.TetrahedronMoments.Point

private def cellTet (c : Cell) : Tet where
  vertex i := point (cellVertex c i)
  nondegenerate := by
    change signedDet c ≠ 0
    exact signedDet_ne_zero c

private theorem cellTet_volumeQ (c : Cell) : volumeQ (cellTet c) = cellVolume c := rfl

private def castVector (v : Point) : Fin 3 → ℝ := fun k => (v k : ℝ)

private theorem cast_dotProduct (u v : Point) :
    (↑(u ⬝ᵥ v) : ℝ) = castVector u ⬝ᵥ castVector v := by
  simp [dotProduct, castVector]

private def dotFunctional (g : Fin 3 → ℝ) : PhysicalPoint →L[ℝ] ℝ :=
  let first := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let rest := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  g 0 • first + g 1 • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp rest) +
    g 2 • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp rest)

private theorem dotFunctional_apply (g : Fin 3 → ℝ) (x : PhysicalPoint) :
    dotFunctional g x = g ⬝ᵥ coord x := by
  simp [dotFunctional, dotProduct, Fin.sum_univ_three, coord, Matrix.cons_val]

private def cellWeight (c : Cell) (i : Corner) (x : PhysicalPoint) : ℝ :=
  let g := castVector (gradient c i)
  dotFunctional g x + ((if i = 0 then 1 else 0) - g ⬝ᵥ castVector (point (cellVertex c 0)))

private theorem cellWeight_hasFDerivAt (c : Cell) (i : Corner) (x : PhysicalPoint) :
    HasFDerivAt (cellWeight c i) (dotFunctional (castVector (gradient c i))) x :=
  (dotFunctional (castVector (gradient c i))).hasFDerivAt.add_const _

private def axis (k : Fin 3) : PhysicalPoint := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] k

private def physicalGradient (c : Cell) (i : Corner) (x : PhysicalPoint) : Fin 3 → ℝ :=
  fun k => fderiv ℝ (cellWeight c i) x (axis k)

private theorem physicalGradient_eq (c : Cell) (i : Corner) (x : PhysicalPoint) :
    physicalGradient c i x = castVector (gradient c i) := by
  funext k
  rw [physicalGradient, (cellWeight_hasFDerivAt c i x).fderiv, dotFunctional_apply]
  fin_cases k <;> simp [axis, dotProduct, Fin.sum_univ_three, coord, Matrix.cons_val]

private theorem cellWeight_pullback (c : Cell) (i : Corner) (p : PhysicalPoint) :
    cellWeight c i (physicalPoint (cellTet c) p) = barycentric p i := by
  calc
    _ = ∑ j : Corner, barycentric p j *
          ((if i = 0 then 1 else 0) + castVector (gradient c i) ⬝ᵥ castVector (offset c j)) := by
      by_cases hi : i = 0 <;>
        simp [cellWeight, dotFunctional_apply, dotProduct, castVector, offset, coord_physicalPoint,
          cellTet, Fin.sum_univ_three, Fin.sum_univ_four, barycentric, Matrix.cons_val, hi] <;> ring
    _ = _ := by
      have normalized (j : Corner) :
          (if i = 0 then 1 else 0) + castVector (gradient c i) ⬝ᵥ castVector (offset c j) =
            (if i = j then 1 else 0 : ℝ) := by
        have h := congrArg (fun a : ℚ => (a : ℝ)) (barycentric_corner c i j)
        simpa [cast_dotProduct, apply_ite] using h
      simp_rw [normalized]
      simp [mul_ite]

private def origin (c : Cell) : PhysicalPoint :=
  let v := point (cellVertex c 0)
  (v 0, v 1, v 2)

private theorem chart_abs_det (c : Cell) :
    |(chart (cellTet c)).toContinuousLinearMap.det| = 6 * (cellVolume c : ℝ) := by
  have ref_one : (∫ _ in reference, (1 : ℝ)) = 1 / 6 := by
    simpa [monomial, Nat.factorial_succ] using integral_monomial 0 0 0 0
  have h := integral_affine_image (chart (cellTet c)) (origin c) (fun _ => (1 : ℝ))
  change (∫ _ in carrier (cellTet c), (1 : ℝ)) =
    |(chart (cellTet c)).toContinuousLinearMap.det| * (∫ _ in reference, (1 : ℝ)) at h
  rw [setIntegral_const, smul_eq_mul, mul_one, realVolume, cellTet_volumeQ, ref_one] at h
  linarith only [h]

private theorem reference_firstMoment (i : Corner) : (∫ p in reference, barycentric p i) = 1 / 24 := by
  fin_cases i
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 1 0 0 0
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 0 1 0 0
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 0 0 1 0
  · simpa [barycentric, monomial, Nat.factorial_succ] using integral_monomial 0 0 0 1

private theorem integral_cellWeight (c : Cell) (i : Corner) :
    (∫ x in carrier (cellTet c), cellWeight c i x) = (cellVolume c : ℝ) / 4 := by
  change (∫ x in (fun p => chart (cellTet c) p + origin c) '' reference, cellWeight c i x) = _
  rw [integral_affine_image]
  change |(chart (cellTet c)).toContinuousLinearMap.det| *
    (∫ p in reference, cellWeight c i (physicalPoint (cellTet c) p)) = _
  simp_rw [cellWeight_pullback]
  rw [reference_firstMoment, chart_abs_det]
  ring

private theorem cellWeight_integrable (c : Cell) (i : Corner) :
    IntegrableOn (cellWeight c i) (carrier (cellTet c)) := by
  have h : Continuous (cellWeight c i) :=
    (dotFunctional (castVector (gradient c i))).continuous.add continuous_const
  exact h.continuousOn.integrableOn_compact (compact_carrier (cellTet c))

private def localHatGradient (c : Cell) (v : Vertex) (x : PhysicalPoint) : Fin 3 → ℝ :=
  match localCorner c v with
  | some k => physicalGradient c k x
  | none => 0

private def orientedWhitneyField (c : Cell) (e : Edge) (x : PhysicalPoint) : Fin 3 → ℝ :=
  match localCorner c e.1, localCorner c e.2 with
  | some i, some j =>
      cellWeight c i x • physicalGradient c j x - cellWeight c j x • physicalGradient c i x
  | _, _ => 0

private theorem integral_whitney_pair (c : Cell) (k i j : Corner) :
    (∫ x in carrier (cellTet c), physicalGradient c k x ⬝ᵥ
      (cellWeight c i x • physicalGradient c j x - cellWeight c j x • physicalGradient c i x)) =
      (↑(cellVolume c / 4 * (gradient c k ⬝ᵥ (gradient c j - gradient c i))) : ℝ) := by
  simp_rw [physicalGradient_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [integral_sub ((cellWeight_integrable c i).mul_const _)
    ((cellWeight_integrable c j).mul_const _), integral_mul_const, integral_mul_const,
    integral_cellWeight, integral_cellWeight]
  simp [cast_dotProduct]
  ring

/-- The actual Lebesgue pairing on an affine tetrahedral carrier. -/
def physicalCellRow (c : Cell) (v : Vertex) (e : Edge) : ℝ :=
  ∫ x in carrier (cellTet c), localHatGradient c v x ⬝ᵥ orientedWhitneyField c e x

theorem physicalCellRow_eq_cast (c : Cell) (v : Vertex) (e : Edge) :
    physicalCellRow c v e = (cellRow c v e : ℝ) := by
  cases hv : localCorner c v <;> cases ht : localCorner c e.1 <;> cases hh : localCorner c e.2 <;>
    simp only [physicalCellRow, cellRow, localHatGradient, orientedWhitneyField, hv, ht, hh,
      zero_dotProduct, dotProduct_zero, integral_zero, Rat.cast_zero]
  exact integral_whitney_pair _ _ _ _

private def physicalColumn (e : Edge) : ℝ × ℝ :=
  (∑ c : Cell, physicalCellRow c (rowVertex 0) e, ∑ c : Cell, physicalCellRow c (rowVertex 1) e)

private theorem physicalColumn_eq_cast (e : Edge) : physicalColumn e = castRows (whitneyColumn e) := by
  simp [physicalColumn, physicalCellRow_eq_cast, castRows, whitneyColumn, massRow]

/-- The assembled mass rows obtained from the real cell integrals. -/
def physicalRows (u : Edge → ℝ) : ℝ × ℝ :=
  ∑ e ∈ freeEdges.toFinset, u e • physicalColumn e

theorem physicalRows_eq_assembledRows (u : Edge → ℝ) : physicalRows u = assembledRows u := by
  simp [physicalRows, assembledRows, physicalColumn_eq_cast]

private def leftLift (e : Edge) : ℚ :=
  if e = (0, 6) then -4 / 7 else if e = (4, 6) then 2 / 7 else 0

private def rightLift (e : Edge) : ℚ :=
  if e = (0, 5) then -4 / 5 else 0

private theorem lifts_supported :
    (∀ e ∉ leftPrivateEdges, leftLift e = 0) ∧
      (∀ e ∉ rightPrivateEdges, rightLift e = 0) := by
  rw [privateEdges_exact.1, privateEdges_exact.2]
  decide +kernel

private theorem lifts_realize :
    assembledRows leftLift = castRows target ∧ assembledRows rightLift = castRows target := by
  unfold assembledRows
  rw [freeEdges_exact, target_exact]
  decide +kernel

private theorem physicalRows_of_rat (u : Edge → ℚ) :
    physicalRows (fun e => (u e : ℝ)) = castRows (assembledRows u) := by
  rw [physicalRows_eq_assembledRows]
  let cast : (ℚ × ℚ) →+ (ℝ × ℝ) :=
    (Rat.castHom ℝ).toAddMonoidHom.prodMap (Rat.castHom ℝ).toAddMonoidHom
  change (∑ e ∈ freeEdges.toFinset, (u e : ℝ) • castRows (whitneyColumn e)) =
    cast (∑ e ∈ freeEdges.toFinset, u e • castRows (whitneyColumn e))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  ext <;> simp [cast, castRows, smul_eq_mul]

/-- Both complete private charts realize the same target under the physical mass pairing. -/
theorem full_private_realizes_target :
    ∃ u v : Edge → ℝ,
      (∀ e ∉ leftPrivateEdges, u e = 0) ∧ (∀ e ∉ rightPrivateEdges, v e = 0) ∧
      physicalRows u = castRows target ∧ physicalRows v = castRows target := by
  refine ⟨fun e => (leftLift e : ℝ), fun e => (rightLift e : ℝ), ?_, ?_, ?_, ?_⟩
  · intro e he
    simp [lifts_supported.1 e he]
  · intro e he
    simp [lifts_supported.2 e he]
  · rw [physicalRows_of_rat, lifts_realize.1]
    simp [castRows]
  · rw [physicalRows_of_rat, lifts_realize.2]
    simp [castRows]

end

end DefectiveStar

/-- The exact annihilator (6, 7) obstructs the assembled depth-zero rows. -/
theorem defective_star_depth_zero_infeasible {K : Type*} [Field K] [CharZero K]
    (u : DefectiveStar.Edge → K)
    (supported : DefectiveStar.DepthZeroSupported u) :
    DefectiveStar.assembledRows u ≠ DefectiveStar.castRows DefectiveStar.target := by
  intro feasible
  have h := DefectiveStar.depthZero_left_null u supported
  rw [feasible] at h
  norm_num [DefectiveStar.castRows, DefectiveStar.target_exact] at h

/-- No depth-zero left lift realizes the target against the physical Whitney
mass rows of the defective star. -/
theorem defective_star_physical_depth_zero_infeasible (u : DefectiveStar.Edge → ℝ)
    (supported : DefectiveStar.DepthZeroSupported u) :
    DefectiveStar.physicalRows u ≠ DefectiveStar.castRows DefectiveStar.target := by
  rw [DefectiveStar.physicalRows_eq_assembledRows]
  exact defective_star_depth_zero_infeasible u supported

/-- The common physical residual is realized by both full charts and
excluded by the left depth-zero halo. -/
theorem defective_star_common_residual_obstructs_depth_zero :
    (∃ u v : DefectiveStar.Edge → ℝ,
      (∀ e ∉ DefectiveStar.leftPrivateEdges, u e = 0) ∧
      (∀ e ∉ DefectiveStar.rightPrivateEdges, v e = 0) ∧
      DefectiveStar.physicalRows u = DefectiveStar.castRows DefectiveStar.target ∧
      DefectiveStar.physicalRows v = DefectiveStar.castRows DefectiveStar.target) ∧
    ∀ u : DefectiveStar.Edge → ℝ, DefectiveStar.DepthZeroSupported u →
      DefectiveStar.physicalRows u ≠ DefectiveStar.castRows DefectiveStar.target :=
  ⟨DefectiveStar.full_private_realizes_target, defective_star_physical_depth_zero_infeasible⟩

private def row (u : Coordinates) : ℚ := u.1 + u.2
private def mass (u : Coordinates) : ℚ := massPair u u
private def curlCost (n : ℚ) (u : Coordinates) : ℚ := u.1 ^ 2 + u.2 ^ 2 / n
private def graphCost (n weight : ℚ) (u : Coordinates) : ℚ := mass u + weight * curlCost n u

/-- Fixed rank, supported feasibility and positive endpoint energies on
each instance give no uniform factor across an abstract family. -/
theorem positive_endpoints_do_not_give_an_instance_uniform_factor (F : ℚ) (hF : 0 ≤ F) :
    ∃ n : ℚ, 0 < n ∧
      (∃ u : Coordinates, row u = 1 ∧ u.2 = 0) ∧
      (∀ u, row u = 1 → 0 < mass u ∧ 0 < curlCost n u) ∧
      row (0, 1) = 1 ∧ graphCost n n (0, 1) = 2 ∧
      ∀ u, row u = 1 → u.2 = 0 → F * graphCost n n (0, 1) < graphCost n n u := by
  let n := 2 * F + 1
  have hn : 0 < n := by dsimp [n]; linarith
  have fullCost : graphCost n n (0, 1) = 2 := by
    norm_num [graphCost, mass, massPair, curlCost, hn.ne']
  refine ⟨n, hn, ⟨(1, 0), by norm_num [row], rfl⟩, ?_, by norm_num [row], fullCost, ?_⟩
  · intro ⟨x, y⟩ hu
    change x + y = 1 at hu
    change 0 < x * x + y * y ∧ 0 < x ^ 2 + y ^ 2 / n
    rcases eq_or_ne x 0 with rfl | hx
    · have hy : y = 1 := by simpa using hu
      simp [hy, hn]
    · constructor
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg y)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (div_nonneg (sq_nonneg y) hn.le)
  · intro ⟨x, y⟩ hu hy
    change x + y = 1 at hu
    change y = 0 at hy
    subst y
    have hx : x = 1 := by simpa using hu
    subst x
    rw [fullCost]
    simp [graphCost, mass, massPair, curlCost, n]
    linarith

end Max.PatchRepairRegressions
